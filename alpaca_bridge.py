#!/usr/bin/env python3
"""
alpaca_bridge.py — Alpaca Paper/Live Trading Bridge for Ultra Mean Reversion Trader
====================================================================================
Handles all order execution, position monitoring, and exit management.

Features:
  - Limit orders at mid-price (bid/ask midpoint) for better fills
  - Take-profit (TP), stop-loss (SL), trailing-TP, and time-stop monitors
  - Daily loss limit enforcement (halts all trading when breached)
  - Concurrent position monitor threads (one per open position)
  - CSV trade log (appended after every exit)
  - Telegram notifications on fills and exits
  - Full support for options symbols in OCC format

Interface consumed by MeanReversion.py:
  AlpacaBridge(tp_pct, sl_pct, mode_label, telegram_notifier,
               max_positions, time_stop_bars)
    .on_signal(result)    — Called on every STRONG signal; places order
    .close_all()          — Emergency close of all open positions

Credentials read from environment:
  ALPACA_API_KEY
  ALPACA_SECRET_KEY
  ALPACA_BASE_URL        (paper: https://paper-api.alpaca.markets)
  ALPACA_DAILY_LOSS_PCT  (default 0.04)
  KELLY_BANKROLL         (default 10000)
  SIGNAL_LOG_FILE        (default signal_log_ultra.csv)

Author: rebuilt for Ultra Mean Reversion Trader v1.0
"""

import os
import csv
import time
import logging
import threading
from datetime import datetime, timedelta
from typing   import Dict, List, Optional

log = logging.getLogger("AlpacaBridge")

# ── Env reads ─────────────────────────────────────────────────────────────────
ALPACA_API_KEY      = os.getenv("ALPACA_API_KEY",      "")
ALPACA_SECRET_KEY   = os.getenv("ALPACA_SECRET_KEY",   "")
ALPACA_BASE_URL     = os.getenv("ALPACA_BASE_URL",     "https://paper-api.alpaca.markets")
DAILY_LOSS_PCT      = float(os.getenv("ALPACA_DAILY_LOSS_PCT", "0.04"))
KELLY_BANKROLL      = float(os.getenv("KELLY_BANKROLL",        "10000"))
TRADE_LOG_FILE      = os.getenv("SIGNAL_LOG_FILE",     "signal_log_ultra.csv")

# ── Trade log CSV headers ──────────────────────────────────────────────────────
_LOG_HEADERS = [
    "timestamp", "ticker", "signal_type", "contract_type", "strike",
    "expiration", "dte", "entry_price", "exit_price", "exit_reason",
    "pnl_usd", "pnl_pct", "contracts", "win", "score", "session",
    "iv_rank", "regime", "kelly_f", "mode_label", "notes",
]


def _ensure_log(filepath: str):
    if not os.path.exists(filepath):
        with open(filepath, "w", newline="") as f:
            csv.writer(f).writerow(_LOG_HEADERS)


def _append_log(filepath: str, row: dict):
    try:
        with open(filepath, "a", newline="") as f:
            w = csv.DictWriter(f, fieldnames=_LOG_HEADERS, extrasaction="ignore")
            w.writerow(row)
    except Exception as e:
        log.error("Trade log append failed: %s", e)


# ══════════════════════════════════════════════════════════════════════════════
#  AlpacaBridge
# ══════════════════════════════════════════════════════════════════════════════

class AlpacaBridge:
    """
    Bridges signal results from UltraTrader to Alpaca for paper/live execution.

    Each accepted signal spawns a background monitor thread that polls the
    position and applies TP / SL / trailing-TP / time-stop exit logic.
    """

    def __init__(
        self,
        tp_pct:            float = 0.50,
        sl_pct:            float = 0.30,
        mode_label:        str   = "0DTE",
        telegram_notifier         = None,
        max_positions:     int   = 8,
        time_stop_bars:    int   = 6,
    ):
        self.tp_pct          = tp_pct
        self.sl_pct          = sl_pct
        self.mode_label      = mode_label
        self.notifier        = telegram_notifier
        self.max_positions   = max_positions
        self.time_stop_bars  = time_stop_bars   # bars before forced exit (0 = disabled)

        self._positions: Dict[str, dict] = {}   # occ_symbol → position info
        self._lock           = threading.Lock()
        self._daily_pnl      = 0.0
        self._daily_start    = datetime.now().date()
        self._trading_halted = False

        self._api = self._init_api()
        _ensure_log(TRADE_LOG_FILE)

        if self._api:
            log.info("AlpacaBridge ready — %s  TP:%.0f%%  SL:%.0f%%  MaxPos:%d",
                     ALPACA_BASE_URL, tp_pct * 100, sl_pct * 100, max_positions)
        else:
            log.warning("AlpacaBridge: Alpaca SDK not available or credentials missing "
                        "— orders will be logged but NOT submitted.")

    # ── Internal: Alpaca SDK init ──────────────────────────────────────────────

    def _init_api(self):
        """Try to initialise the alpaca-py REST client. Returns None on failure."""
        if not ALPACA_API_KEY or not ALPACA_SECRET_KEY:
            log.warning("ALPACA_API_KEY / ALPACA_SECRET_KEY not set — paper trading disabled")
            return None
        try:
            from alpaca.trading.client      import TradingClient
            from alpaca.trading.requests    import MarketOrderRequest, LimitOrderRequest
            from alpaca.trading.enums       import OrderSide, TimeInForce
            api = TradingClient(ALPACA_API_KEY, ALPACA_SECRET_KEY,
                                paper=(ALPACA_BASE_URL.startswith("https://paper")))
            # Quick connectivity check
            account = api.get_account()
            log.info("Alpaca account: equity=$%.2f  buying_power=$%.2f",
                     float(account.equity), float(account.buying_power))
            self._equity = float(account.equity)
            return api
        except ImportError:
            log.warning("alpaca-py not installed. Run: pip install alpaca-py")
            return None
        except Exception as e:
            log.error("Alpaca init failed: %s", e)
            return None

    # ── Daily loss guard ───────────────────────────────────────────────────────

    def _check_daily_reset(self):
        today = datetime.now().date()
        if today != self._daily_start:
            self._daily_pnl      = 0.0
            self._daily_start    = today
            self._trading_halted = False
            log.info("Daily P&L reset for new trading day")

    def _record_pnl(self, pnl_usd: float):
        self._daily_pnl += pnl_usd
        max_loss = KELLY_BANKROLL * DAILY_LOSS_PCT
        if self._daily_pnl <= -max_loss and not self._trading_halted:
            self._trading_halted = True
            msg = (f"🛑 DAILY LOSS LIMIT BREACHED — P&L: ${self._daily_pnl:+.2f} "
                   f"(limit: ${max_loss:.2f}). Trading halted for today.")
            log.warning(msg)
            self._notify(msg)

    # ── Public API ─────────────────────────────────────────────────────────────

    def on_signal(self, result: dict):
        """
        Called by UltraTrader when a STRONG signal fires.
        Validates position limits, builds OCC symbol, places order.
        """
        self._check_daily_reset()

        if self._trading_halted:
            log.warning("on_signal: trading halted (daily loss limit). Skipping %s",
                        result.get("ticker"))
            return

        with self._lock:
            if len(self._positions) >= self.max_positions:
                log.info("on_signal: max positions (%d) reached. Skipping %s",
                         self.max_positions, result.get("ticker"))
                return

        rec    = result.get("recommendation") or {}
        ticker = result.get("ticker", "")
        if not rec or rec.get("action") == "N/A":
            return

        contract_type = rec.get("contract_type", "")
        strike        = rec.get("strike", 0)
        expiration    = rec.get("expiration", "")
        dte           = rec.get("dte", 1)
        greeks        = rec.get("greeks") or {}
        kelly         = result.get("kelly") or {}
        contracts     = max(1, int(kelly.get("contracts", 1)))

        if not (ticker and contract_type and strike and expiration):
            log.warning("on_signal: incomplete recommendation for %s", ticker)
            return

        # Build OCC option symbol: AAPL230120C00150000
        occ_symbol = self._build_occ(ticker, expiration, contract_type, strike)

        with self._lock:
            if occ_symbol in self._positions:
                log.info("on_signal: already in position %s", occ_symbol)
                return

        # Mid-price entry
        bid = float(greeks.get("bid", 0) or 0)
        ask = float(greeks.get("ask", 0) or 0)
        if bid > 0 and ask > 0:
            entry_price = round((bid + ask) / 2, 2)
        else:
            entry_price = float(greeks.get("theoretical_price", 0) or 0.50)
        entry_price = max(entry_price, 0.01)

        log.info("SIGNAL → %s  %s $%s %s exp:%s  entry:$%.2f  qty:%d",
                 ticker, contract_type, strike, self.mode_label,
                 expiration, entry_price, contracts)

        # Register position before submitting (prevents race with monitor thread)
        trade_mode = result.get("trade_mode", "MR")   # "TREND" or "MR"
        atr_val    = float(result.get("atr", 0) or 0)
        pos_info = {
            "ticker":        ticker,
            "occ_symbol":    occ_symbol,
            "contract_type": contract_type,
            "strike":        strike,
            "expiration":    expiration,
            "dte":           dte,
            "entry_price":   entry_price,
            "contracts":     contracts,
            "entry_time":    datetime.now(),
            "peak_price":    entry_price,
            "trail_armed":   False,
            "bars_held":     0,
            "signal_type":   result.get("signal_type", ""),
            "score":         result.get("score", 0),
            "session":       (result.get("session") or {}).get("session", ""),
            "iv_rank":       (result.get("iv_analysis") or {}).get("iv_rank", ""),
            "regime":        (result.get("regime") or {}).get("state", ""),
            "kelly_f":       kelly.get("kelly_f", 0),
            # v3 Hybrid: asymmetric exit routing
            "trade_mode":    trade_mode,
            "atr":           atr_val,
        }

        order_id = self._place_limit_order(occ_symbol, contracts, entry_price)
        pos_info["order_id"] = order_id

        with self._lock:
            self._positions[occ_symbol] = pos_info

        # Notify — show exit mode so user knows which strategy is active
        exit_mode_str = (f"ATR Trail {os.getenv('TREND_TRAIL_ATR_MULT','1.5')}x (Trend Runner)"
                         if trade_mode == "TREND"
                         else f"TP: +{self.tp_pct*100:.0f}%  SL: -{self.sl_pct*100:.0f}%")
        self._notify(
            f"📥 <b>ORDER PLACED</b> [{self.mode_label}] {'⚡TREND' if trade_mode=='TREND' else '🔄MR'}\n"
            f"  {ticker} {contract_type} ${strike} exp {expiration}\n"
            f"  Entry: ${entry_price:.2f}  Qty: {contracts}  Score: {result.get('score')}\n"
            f"  Exit: {exit_mode_str}"
        )

        # Spawn exit monitor thread
        t = threading.Thread(
            target=self._monitor_position,
            args=(occ_symbol, pos_info),
            daemon=True,
            name=f"monitor-{occ_symbol}",
        )
        t.start()

    def close_all(self):
        """Emergency close all tracked open positions."""
        log.warning("close_all() called — closing %d positions", len(self._positions))
        with self._lock:
            symbols = list(self._positions.keys())
        for sym in symbols:
            self._close_position(sym, "EMERGENCY_CLOSE", 0.0)

    # ── Order helpers ──────────────────────────────────────────────────────────

    def _place_limit_order(self, occ_symbol: str, qty: int,
                            limit_price: float) -> Optional[str]:
        """Submit a limit buy order. Returns order ID or None."""
        if not self._api:
            log.info("[PAPER_SIM] BUY %d × %s @ $%.2f (no Alpaca connection)",
                     qty, occ_symbol, limit_price)
            return f"sim_{occ_symbol}_{int(time.time())}"
        try:
            from alpaca.trading.requests import LimitOrderRequest
            from alpaca.trading.enums    import OrderSide, TimeInForce
            req = LimitOrderRequest(
                symbol        = occ_symbol,
                qty           = qty,
                side          = OrderSide.BUY,
                type          = "limit",
                limit_price   = limit_price,
                time_in_force = TimeInForce.DAY,
            )
            order = self._api.submit_order(req)
            log.info("Order submitted: %s  id=%s", occ_symbol, order.id)
            return str(order.id)
        except Exception as e:
            log.error("Order submission failed for %s: %s", occ_symbol, e)
            return None

    def _close_position(self, occ_symbol: str, reason: str, current_price: float):
        """Submit market sell order and record exit in trade log."""
        with self._lock:
            pos = self._positions.pop(occ_symbol, None)
        if not pos:
            return

        contracts   = pos.get("contracts", 1)
        entry_price = pos.get("entry_price", 0)

        # Place market sell
        if self._api and not occ_symbol.startswith("sim_"):
            try:
                from alpaca.trading.requests import MarketOrderRequest
                from alpaca.trading.enums    import OrderSide, TimeInForce
                req = MarketOrderRequest(
                    symbol        = occ_symbol,
                    qty           = contracts,
                    side          = OrderSide.SELL,
                    time_in_force = TimeInForce.DAY,
                )
                self._api.submit_order(req)
            except Exception as e:
                log.error("Close order failed for %s: %s", occ_symbol, e)
        else:
            log.info("[PAPER_SIM] SELL %d × %s @ $%.2f reason=%s",
                     contracts, occ_symbol, current_price, reason)

        # P&L
        pnl_per    = (current_price - entry_price) * 100 if entry_price > 0 else 0.0
        pnl_total  = pnl_per * contracts
        pnl_pct    = (current_price - entry_price) / entry_price * 100 if entry_price > 0 else 0.0
        won        = current_price > entry_price

        self._record_pnl(pnl_total)

        win_icon = "✅" if won else "❌"
        log.info("%s EXIT %s [%s]  entry:$%.2f  exit:$%.2f  P&L:$%+.2f (%+.1f%%)",
                 win_icon, occ_symbol, reason, entry_price, current_price,
                 pnl_total, pnl_pct)

        self._notify(
            f"{win_icon} <b>CLOSED</b> {occ_symbol}\n"
            f"  Reason: {reason}  P&L: ${pnl_total:+.2f} ({pnl_pct:+.1f}%)\n"
            f"  Daily P&L: ${self._daily_pnl:+.2f}"
        )

        # Log to CSV
        _append_log(TRADE_LOG_FILE, {
            "timestamp":     datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            "ticker":        pos.get("ticker", ""),
            "signal_type":   pos.get("signal_type", ""),
            "contract_type": pos.get("contract_type", ""),
            "strike":        pos.get("strike", ""),
            "expiration":    pos.get("expiration", ""),
            "dte":           pos.get("dte", ""),
            "entry_price":   round(entry_price, 4),
            "exit_price":    round(current_price, 4),
            "exit_reason":   reason,
            "pnl_usd":       round(pnl_total, 2),
            "pnl_pct":       round(pnl_pct, 1),
            "contracts":     contracts,
            "win":           "W" if won else "L",
            "score":         pos.get("score", ""),
            "session":       pos.get("session", ""),
            "iv_rank":       pos.get("iv_rank", ""),
            "regime":        pos.get("regime", ""),
            "kelly_f":       pos.get("kelly_f", ""),
            "mode_label":    self.mode_label,
            "notes":         "",
        })

    # ── Position monitor thread ────────────────────────────────────────────────

    def _get_current_option_price(self, occ_symbol: str, pos: dict) -> Optional[float]:
        """
        Fetch current mark price for an option.
        Tries Alpaca snapshot first, falls back to yfinance mid.
        """
        # ── Try Alpaca snapshot ──────────────────────────────────────────────
        if self._api:
            try:
                from alpaca.data.historical import OptionHistoricalDataClient
                from alpaca.data.requests   import OptionLatestQuoteRequest
                data_client = OptionHistoricalDataClient(ALPACA_API_KEY, ALPACA_SECRET_KEY)
                req    = OptionLatestQuoteRequest(symbol_or_symbols=occ_symbol)
                quotes = data_client.get_option_latest_quote(req)
                q      = quotes.get(occ_symbol)
                if q:
                    bid = float(q.bid_price or 0)
                    ask = float(q.ask_price or 0)
                    if bid > 0 and ask > 0:
                        return round((bid + ask) / 2, 4)
            except Exception as e:
                log.debug("Alpaca option quote failed (%s): %s", occ_symbol, e)

        # ── yfinance fallback — fetch ATM option from chain ──────────────────
        try:
            import yfinance as yf
            ticker     = pos.get("ticker", "")
            expiration = pos.get("expiration", "")
            strike     = float(pos.get("strike", 0))
            ctype      = pos.get("contract_type", "CALL")
            if not (ticker and expiration and strike):
                return None
            chain_side = getattr(yf.Ticker(ticker).option_chain(expiration),
                                 "calls" if ctype == "CALL" else "puts")
            if chain_side.empty:
                return None
            chain_side = chain_side.copy()
            chain_side["_diff"] = (chain_side["strike"] - strike).abs()
            row = chain_side.loc[chain_side["_diff"].idxmin()]
            bid = float(row.get("bid", 0) or 0)
            ask = float(row.get("ask", 0) or 0)
            if bid > 0 and ask > 0:
                return round((bid + ask) / 2, 4)
            last = float(row.get("lastPrice", 0) or 0)
            return last if last > 0 else None
        except Exception as e:
            log.debug("yfinance option price fallback failed: %s", e)
            return None

    def _monitor_position(self, occ_symbol: str, pos: dict):
        """
        Background thread: polls position every 60s and applies exit logic.

        v3 Hybrid — Asymmetric exits:
          MR trade   → fixed TP + 15% trailing from peak + time stop (quick snap)
          TREND trade → NO fixed TP; ATR-based trailing stop (profit runner)
                        Trail distance = TREND_TRAIL_ATR_MULT × underlying ATR
                        Arm trailing when up 10% (lower bar than MR to let trends run)

        Exit conditions checked in order:
          1. EOD     — exit at 15:44 ET regardless
          2. TP      — (MR only) price >= entry × (1 + tp_pct)
          3. ATR Trail— price drops > trail_distance from peak (both modes, but
                        MR uses 15%-from-peak, TREND uses ATR×mult from peak)
          4. SL      — price <= entry × (1 - sl_pct)  [hard floor for both]
          5. Time    — (MR only) exit after time_stop_bars bars
        """
        POLL_INTERVAL      = 60     # seconds between price checks
        MR_TRAIL_ACTIVATE  = 0.20   # MR: arm at +20% gain
        MR_TRAIL_PCT       = 0.15   # MR: trail 15% from peak
        TREND_TRAIL_ACTIVATE = 0.10 # TREND: arm sooner at +10% — let it run

        entry_price = pos["entry_price"]
        trade_mode  = pos.get("trade_mode", "MR")
        atr_val     = float(pos.get("atr", 0) or 0)
        trail_atr_mult = float(os.getenv("TREND_TRAIL_ATR_MULT", "1.5"))
        trend_tp_disabled = os.getenv("TREND_TP_DISABLED", "true").lower() == "true"

        # ── Exit price setup (asymmetric) ─────────────────────────────────────
        if trade_mode == "TREND" and trend_tp_disabled:
            tp_price = None    # No fixed TP — ride the trend
            log.info("TREND exit mode for %s: ATR trailing %.1fx (ATR=%.4f), no fixed TP",
                     occ_symbol, trail_atr_mult, atr_val)
        else:
            tp_price = entry_price * (1 + self.tp_pct)

        sl_price    = entry_price * (1 - self.sl_pct)
        bars_held   = 0
        peak_price  = entry_price
        trail_armed = False

        log.info("Monitor started: %s [%s]  TP:%s  SL:$%.2f  time_stop:%d bars",
                 occ_symbol, trade_mode,
                 f"${tp_price:.2f}" if tp_price else "ATR_TRAIL",
                 sl_price, self.time_stop_bars)

        while True:
            # Check position still tracked
            with self._lock:
                if occ_symbol not in self._positions:
                    log.info("Monitor: %s no longer tracked — exiting thread", occ_symbol)
                    return

            time.sleep(POLL_INTERVAL)

            # EOD check (15:44 ET)
            now = datetime.now()
            if now.hour > 15 or (now.hour == 15 and now.minute >= 44):
                self._close_position(occ_symbol, "EOD", entry_price)
                return

            current_price = self._get_current_option_price(occ_symbol, pos)
            if current_price is None or current_price <= 0:
                log.debug("Monitor: could not fetch price for %s — skipping bar", occ_symbol)
                continue

            bars_held += 1

            # Update peak / arm trailing stop
            if current_price > peak_price:
                peak_price = current_price

            activate_pct = TREND_TRAIL_ACTIVATE if trade_mode == "TREND" else MR_TRAIL_ACTIVATE
            if not trail_armed and (current_price - entry_price) / entry_price >= activate_pct:
                trail_armed = True
                log.info("Monitor: trail armed for %s [%s] at $%.4f (peak)",
                         occ_symbol, trade_mode, current_price)

            # ── Exit 1: Fixed TP (MR only) ────────────────────────────────────
            if tp_price is not None and current_price >= tp_price:
                self._close_position(occ_symbol, "TP", current_price)
                return

            # ── Exit 2: Trailing stop ─────────────────────────────────────────
            # TREND: trail by ATR×multiplier from peak (dollar-based, not %)
            # MR:    trail by 15% from peak (existing behaviour)
            if trail_armed:
                if trade_mode == "TREND" and atr_val > 0:
                    trail_distance = trail_atr_mult * atr_val
                    trail_floor    = peak_price - trail_distance
                    if current_price <= trail_floor:
                        self._close_position(occ_symbol, "ATR_TRAIL_STOP", current_price)
                        return
                else:
                    if current_price <= peak_price * (1 - MR_TRAIL_PCT):
                        self._close_position(occ_symbol, "TRAIL_TP", current_price)
                        return

            # ── Exit 3: Hard stop loss (both modes) ───────────────────────────
            if current_price <= sl_price:
                self._close_position(occ_symbol, "SL", current_price)
                return

            # ── Exit 4: Time stop (MR only — trends should be given room) ─────
            if trade_mode == "MR" and self.time_stop_bars > 0 and bars_held >= self.time_stop_bars:
                self._close_position(occ_symbol, "TIME_STOP", current_price)
                return

            log.debug("Monitor: %s [%s]  price=$%.4f  peak=$%.4f  trail=%s  bars=%d",
                      occ_symbol, trade_mode, current_price, peak_price,
                      trail_armed, bars_held)

    # ── Notify helper ──────────────────────────────────────────────────────────

    def _notify(self, msg: str):
        if self.notifier:
            try:
                self.notifier.send(msg)
            except Exception as e:
                log.debug("Telegram notify failed: %s", e)
        else:
            print(f"\n[AlpacaBridge] {msg}")

    # ── OCC symbol builder ─────────────────────────────────────────────────────

    @staticmethod
    def _build_occ(ticker: str, expiration: str, contract_type: str,
                   strike: float) -> str:
        """
        Build OCC option symbol: e.g. AAPL230120C00150000
        Format: TICKER (6 chars padded) + YYMMDD + C/P + strike * 1000 (8 digits)
        """
        try:
            exp_date = datetime.strptime(expiration, "%Y-%m-%d")
            exp_str  = exp_date.strftime("%y%m%d")
            cp       = "C" if contract_type.upper() == "CALL" else "P"
            strike_i = int(round(float(strike) * 1000))
            padded   = ticker.upper().ljust(6)
            return f"{padded}{exp_str}{cp}{strike_i:08d}"
        except Exception as e:
            log.error("OCC symbol build failed: %s", e)
            return f"{ticker}_{expiration}_{contract_type}_{strike}"

    # ── Status / debug ─────────────────────────────────────────────────────────

    def status(self) -> dict:
        """Return snapshot of current state for debugging."""
        with self._lock:
            return {
                "open_positions":  len(self._positions),
                "daily_pnl":       round(self._daily_pnl, 2),
                "trading_halted":  self._trading_halted,
                "positions":       list(self._positions.keys()),
                "alpaca_connected": self._api is not None,
            }
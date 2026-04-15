#!/usr/bin/env python3
"""
dynamic_scanner.py — Volatility × Volume Dynamic Ticker Rotator
================================================================
Replaces the static WATCHLIST with a daily-refreshed, scored universe.

PIPELINE (runs once per trading day at market open):
  1. Seed Universe
     a. Alpaca MostActives-by-volume (top SCANNER_ALPACA_TOP)        — liquid large/mid caps
     b. Alpaca MostActives-by-trades (top SCANNER_ALPACA_TOP)        — active small caps
     c. Extended pool: SCANNER_EXTENDED_UNIVERSE env var             — user-curated candidates
     d. PERMANENT_BEST_RETURNERS                                     — always kept
  2. Pre-filter
     • Minimum price  ≥ SCANNER_MIN_PRICE  (default $1.00, so small caps qualify)
     • Must have an options chain with ≥ 1 expiry in [0, SCANNER_MAX_DTE] days
     • Reject ETFs that structurally trend (configurable SCANNER_BANNED_TICKERS)
  3. Score every candidate (parallelised, SCANNER_WORKERS threads)
     • avg_dollar_vol   = mean(Close × Volume) over last 5 days of 5m bars
     • realized_vol     = Yang-Zhang annualised vol on same bars  (× √(390/5) to annualise from 5m)
     • composite_score  = avg_dollar_vol^SCANNER_VOL_WEIGHT × realized_vol^SCANNER_VOLAT_WEIGHT
     • Normalised to [0, 1] across the candidate pool
  4. Options liquidity gate
     • Fetch near-ATM call/put for nearest expiry
     • Require bid > SCANNER_MIN_OPTION_BID  (default $0.05) — filters illiquid small caps
     • Require open interest ≥ SCANNER_MIN_OI  (default 50)
  5. Final ranking: top SCANNER_MAX_TICKERS by composite score
     PERMANENT_BEST_RETURNERS prepended (always survive even if score is lower)

ENV VARS (all optional — sane defaults):
  SCANNER_ALPACA_TOP          int    40       Number of most-actives pulled per Alpaca query
  SCANNER_MAX_TICKERS         int    30       Max tickers in final watchlist
  SCANNER_MIN_PRICE           float  1.0      Minimum stock price (set low to include small caps)
  SCANNER_MAX_DTE             int    35       Max DTE for options chain filter
  SCANNER_MIN_OPTION_BID      float  0.05     Minimum option bid for liquidity gate
  SCANNER_MIN_OI              int    50       Minimum near-ATM open interest
  SCANNER_WORKERS             int    12       Parallel threads for scoring
  SCANNER_REFRESH_MINUTES     int    60       How often to re-run intraday (0 = once per day)
  SCANNER_VOL_WEIGHT          float  0.55     Exponent on avg_dollar_vol in composite score
  SCANNER_VOLAT_WEIGHT        float  0.45     Exponent on realized_vol in composite score
  SCANNER_EXTENDED_UNIVERSE   str    ""       Comma-separated extra tickers to always score
  SCANNER_BANNED_TICKERS      str    see code Tickers permanently excluded (known structural losers)
  PERMANENT_BEST_RETURNERS    str    see code Always appear first regardless of score
  DAILY_SCANNER_ENABLED       bool   true     Set false to use static WATCHLIST instead

Author: dynamic_scanner.py v1.0 for Ultra Mean Reversion Trader
"""

import os
import math
import time
import logging
import threading
from datetime import datetime, timedelta
from typing   import Dict, List, Optional, Tuple

import pandas as pd
import numpy  as np

# Import the shared yfinance rate-limiter from data_client so that
# scanner threads and the main trader threads share the same 2 req/s budget.
try:
    from data_client import _yf_throttle as _throttle_yf
except ImportError:
    import time as _time
    import threading as _threading
    _yf_lock_fb = _threading.Lock()
    _yf_last_fb = [0.0]
    def _throttle_yf():
        with _yf_lock_fb:
            gap = 0.5
            elapsed = _time.time() - _yf_last_fb[0]
            if elapsed < gap:
                _time.sleep(gap - elapsed)
            _yf_last_fb[0] = _time.time()

log = logging.getLogger("DynamicScanner")

# ── ENV-DRIVEN CONFIG ─────────────────────────────────────────────────────────

SCANNER_ALPACA_TOP       = int(os.getenv("SCANNER_ALPACA_TOP",       "40"))
SCANNER_MAX_TICKERS      = int(os.getenv("SCANNER_MAX_TICKERS",      "30"))
SCANNER_MIN_PRICE        = float(os.getenv("SCANNER_MIN_PRICE",       "1.0"))
SCANNER_MAX_DTE          = int(os.getenv("SCANNER_MAX_DTE",           "35"))
SCANNER_MIN_OPTION_BID   = float(os.getenv("SCANNER_MIN_OPTION_BID",  "0.05"))
SCANNER_MIN_OI           = int(os.getenv("SCANNER_MIN_OI",            "50"))
SCANNER_WORKERS          = int(os.getenv("SCANNER_WORKERS",           "12"))
SCANNER_REFRESH_MINUTES  = int(os.getenv("SCANNER_REFRESH_MINUTES",   "60"))
SCANNER_VOL_WEIGHT       = float(os.getenv("SCANNER_VOL_WEIGHT",      "0.55"))
SCANNER_VOLAT_WEIGHT     = float(os.getenv("SCANNER_VOLAT_WEIGHT",    "0.45"))
SCANNER_EXTENDED_UNIVERSE= [t.strip().upper() for t in os.getenv(
    "SCANNER_EXTENDED_UNIVERSE", ""
).split(",") if t.strip()]
DAILY_SCANNER_ENABLED    = os.getenv("DAILY_SCANNER_ENABLED", "true").lower() == "true"

# Tickers known to structurally trend or have illiquid options — permanently excluded.
# Override via env: SCANNER_BANNED_TICKERS=SPY,QQQ,AMD,...
_DEFAULT_BANNED = (
    "SPY,QQQ,AMD,AAPL,AMZN,GLD,SLV,USO,TLT,IEF,DIA,"   # structural trendors
    "UVXY,SVXY,SVOL,BOIL,KOLD,SQQQ,TQQQ,SOXS,SOXL"      # leveraged ETFs (vol crush)
)
SCANNER_BANNED_TICKERS = {
    t.strip().upper()
    for t in os.getenv("SCANNER_BANNED_TICKERS", _DEFAULT_BANNED).split(",")
    if t.strip()
}

PERMANENT_BEST_RETURNERS = [t.strip().upper() for t in os.getenv(
    "PERMANENT_BEST_RETURNERS", "PLTR,TSLA,SNOW,CRWD,NVDA,COIN"
).split(",") if t.strip()]


# ══════════════════════════════════════════════════════════════════════════════
#  Scoring helpers (no external dependencies beyond yfinance + numpy)
# ══════════════════════════════════════════════════════════════════════════════

def _yang_zhang_vol(df: pd.DataFrame, window: int = 20) -> float:
    """
    Yang-Zhang annualised realised volatility on 5-min bars.
    Returns 0.0 on failure.

    Annualisation factor: 5m bars → 78 bars/day → 252 trading days.
    """
    try:
        if len(df) < window + 2:
            return 0.0
        df = df.copy()
        for col in ("Open", "High", "Low", "Close"):
            df[col] = pd.to_numeric(df[col], errors="coerce")
        df = df.dropna(subset=["Open", "High", "Low", "Close"])
        if len(df) < window + 2:
            return 0.0

        log_oc  = np.log(df["Open"]  / df["Close"].shift(1)).dropna()
        log_co  = np.log(df["Close"] / df["Open"]).dropna()
        log_ho  = np.log(df["High"]  / df["Open"]).dropna()
        log_lo  = np.log(df["Low"]   / df["Open"]).dropna()

        n   = window
        k   = 0.34 / (1.34 + (n + 1) / (n - 1))
        oh  = log_ho.rolling(n).mean()
        ol  = log_lo.rolling(n).mean()

        sig_oc = log_oc.rolling(n).var()
        sig_co = log_co.rolling(n).var()
        sig_rs = (log_ho * (log_ho - log_co) + log_lo * (log_lo - log_co)).rolling(n).mean()

        yz     = np.sqrt((sig_oc + k * sig_co + (1 - k) * sig_rs).clip(lower=0))
        bars_per_year = 78 * 252      # 78 five-minute bars per trading day
        ann_yz = float(yz.iloc[-1]) * math.sqrt(bars_per_year)
        return round(ann_yz, 4) if np.isfinite(ann_yz) else 0.0
    except Exception:
        return 0.0


def _avg_dollar_volume(df: pd.DataFrame, window: int = 78 * 5) -> float:
    """Average dollar volume over the last `window` 5-min bars (~5 trading days)."""
    try:
        if df.empty:
            return 0.0
        dv = pd.to_numeric(df["Close"], errors="coerce") * pd.to_numeric(df["Volume"], errors="coerce")
        return float(dv.tail(window).mean())
    except Exception:
        return 0.0


def _check_options_liquidity(ticker: str, max_dte: int) -> Tuple[bool, str]:
    """
    Returns (passes: bool, reason: str).
    Checks:
      • Has ≥ 1 expiry within max_dte days
      • Near-ATM option bid ≥ SCANNER_MIN_OPTION_BID
      • Near-ATM OI ≥ SCANNER_MIN_OI
    """
    try:
        import yfinance as yf
        t     = yf.Ticker(ticker)
        exps  = t.options
        if not exps:
            return False, "no_options_chain"

        today    = datetime.now().date()
        valid    = []
        for exp_str in exps:
            try:
                dte = (datetime.strptime(exp_str, "%Y-%m-%d").date() - today).days
                if 0 <= dte <= max_dte:
                    valid.append((dte, exp_str))
            except ValueError:
                continue
        if not valid:
            return False, f"no_expiry_within_{max_dte}dte"

        # Use the nearest expiry
        valid.sort()
        _, exp_str = valid[0]

        chain = t.option_chain(exp_str)
        if chain is None:
            return False, "chain_fetch_failed"

        # Determine near-ATM: find current price, pick closest strike
        try:
            fi    = t.fast_info
            price = float(getattr(fi, "last_price", None) or getattr(fi, "lastPrice", None) or 0)
        except Exception:
            price = 0.0
        if price <= 0:
            try:
                price = float(t.info.get("regularMarketPrice") or t.info.get("currentPrice") or 0)
            except Exception:
                pass

        def _nearest_atm(df_chain):
            if df_chain is None or df_chain.empty or price <= 0:
                return None
            df_chain = df_chain.copy()
            df_chain["dist"] = (df_chain["strike"] - price).abs()
            return df_chain.loc[df_chain["dist"].idxmin()]

        for side in (chain.calls, chain.puts):
            row = _nearest_atm(side)
            if row is None:
                continue
            bid = float(row.get("bid", 0) or 0)
            oi  = float(row.get("openInterest", 0) or 0)
            if bid >= SCANNER_MIN_OPTION_BID and oi >= SCANNER_MIN_OI:
                return True, "ok"

        return False, f"low_liquidity(bid<{SCANNER_MIN_OPTION_BID} or OI<{SCANNER_MIN_OI})"
    except Exception as e:
        return False, f"error:{e}"


# ══════════════════════════════════════════════════════════════════════════════
#  Per-ticker scoring (called from thread pool)
# ══════════════════════════════════════════════════════════════════════════════

def _score_ticker(ticker: str, data_client=None) -> Optional[Dict]:
    """
    Full scoring pipeline for a single ticker.
    Returns None if the ticker fails any filter.
    """
    try:
        import yfinance as yf

        # ── Price filter ──────────────────────────────────────────────────────
        try:
            _throttle_yf()
            fi    = yf.Ticker(ticker).fast_info
            price = float(getattr(fi, "last_price", None) or getattr(fi, "lastPrice", None) or 0)
        except Exception:
            price = 0.0
        if price <= 0:
            try:
                price = float(yf.Ticker(ticker).info.get("regularMarketPrice") or 0)
            except Exception:
                pass
        if price < SCANNER_MIN_PRICE:
            log.debug("%-6s  skip  price=%.2f < %.2f", ticker, price, SCANNER_MIN_PRICE)
            return None

        # ── Bar data ──────────────────────────────────────────────────────────
        if data_client is not None:
            df = data_client.get_bars(ticker, interval="5m", days=5)
        else:
            _throttle_yf()   # shared rate limiter
            df = yf.Ticker(ticker).history(period="5d", interval="5m")
        if df.empty or len(df) < 30:
            log.debug("%-6s  skip  insufficient bars (%d)", ticker, len(df))
            return None
        df = df.rename(columns={c: c.title() for c in df.columns})

        # ── Volume & vol scores ───────────────────────────────────────────────
        adv    = _avg_dollar_volume(df)
        yz_vol = _yang_zhang_vol(df)

        if adv <= 0 or yz_vol <= 0:
            log.debug("%-6s  skip  adv=%.0f yz=%.4f", ticker, adv, yz_vol)
            return None

        # composite = adv^vol_wt × yz^volat_wt  (both must be > 0)
        composite = (adv ** SCANNER_VOL_WEIGHT) * (yz_vol ** SCANNER_VOLAT_WEIGHT)

        # ── Options liquidity gate ─────────────────────────────────────────────
        passes, reason = _check_options_liquidity(ticker, SCANNER_MAX_DTE)
        if not passes:
            log.debug("%-6s  skip  options=%s", ticker, reason)
            return None

        log.debug("%-6s  score=%.4e  adv=%.0f  yz_vol=%.3f", ticker, composite, adv, yz_vol)
        return {
            "ticker":    ticker,
            "composite": composite,
            "adv":       round(adv, 0),
            "yz_vol":    round(yz_vol, 4),
            "price":     round(price, 2),
        }
    except Exception as e:
        log.debug("%-6s  score_error: %s", ticker, e)
        return None


# ══════════════════════════════════════════════════════════════════════════════
#  DynamicTickerScanner  (drop-in replacement for DailyScanner)
# ══════════════════════════════════════════════════════════════════════════════

class DynamicTickerScanner:
    """
    Dynamic watchlist generator — refreshes once per trading day (or every
    SCANNER_REFRESH_MINUTES if set > 0).

    Drop-in replacement for DailyScanner.  Exposes the same interface:
        scanner = DynamicTickerScanner(fallback_watchlist)
        tickers = scanner.get_watchlist(timezone=...)    # call every scan cycle

    Differences vs DailyScanner:
      • Ranks candidates by composite volume × volatility score
      • Options liquidity gate (bid ≥ MIN_BID, OI ≥ MIN_OI)
      • Price floor is configurable — small caps (≥ $1) are included
      • Alpaca seeds universe from BOTH volume-actives and trades-actives
      • Extended universe (env SCANNER_EXTENDED_UNIVERSE) always scored
    """

    def __init__(self, fallback_watchlist: List[str]):
        self._fallback          = list(fallback_watchlist)
        self._watchlist: List[str]         = []
        self._last_refresh: Optional[datetime] = None
        self._lock              = threading.Lock()

    # ── Public ────────────────────────────────────────────────────────────────

    def get_watchlist(self, timezone=None) -> List[str]:
        """Return scored watchlist; auto-refreshes on schedule."""
        if not DAILY_SCANNER_ENABLED:
            return list(self._fallback)

        now = datetime.now(timezone) if timezone else datetime.now()
        with self._lock:
            if self._needs_refresh(now):
                self._refresh(now)
            return list(self._watchlist) if self._watchlist else list(self._fallback)

    # ── Internal ──────────────────────────────────────────────────────────────

    def _needs_refresh(self, now: datetime) -> bool:
        if self._last_refresh is None:
            return True
        if SCANNER_REFRESH_MINUTES > 0:
            return (now - self._last_refresh).total_seconds() >= SCANNER_REFRESH_MINUTES * 60
        # Refresh once per calendar day
        return self._last_refresh.date() != now.date()

    def _refresh(self, now: datetime):
        log.info("DynamicScanner: refreshing universe ...")
        try:
            # Lazily create a shared data client (cached on self to reuse its cache)
            if not hasattr(self, "_data_client"):
                try:
                    from data_client import MarketDataAggregator
                    self._data_client = MarketDataAggregator()
                except Exception:
                    self._data_client = None

            candidates = self._build_universe()
            log.info("DynamicScanner: %d candidates to score", len(candidates))

            results = self._parallel_score(candidates, self._data_client)

            # Normalise composite to [0, 1] for logging clarity
            if results:
                max_c = max(r["composite"] for r in results)
                for r in results:
                    r["norm_score"] = round(r["composite"] / max_c, 4) if max_c > 0 else 0.0

            # Sort by composite desc
            results.sort(key=lambda r: r["composite"], reverse=True)

            # Take top N, prepend permanents
            scored_tickers = [r["ticker"] for r in results][:SCANNER_MAX_TICKERS]
            final = list(dict.fromkeys(PERMANENT_BEST_RETURNERS + scored_tickers))

            # Log the top 15 for visibility
            print(f"\n{'─'*65}")
            print(f"  🔄 DYNAMIC SCANNER — {now.strftime('%Y-%m-%d %H:%M')}  "
                  f"({len(results)} passed / {len(candidates)} scored)")
            print(f"  {'TICKER':<7} {'SCORE':>6} {'ADV ($M)':>10} {'YZ_VOL':>8} {'PRICE':>7}")
            print(f"  {'─'*50}")
            for r in results[:15]:
                adv_m = r["adv"] / 1_000_000
                perm  = "★" if r["ticker"] in PERMANENT_BEST_RETURNERS else " "
                print(f"  {perm}{r['ticker']:<6} {r.get('norm_score',0):>6.3f} "
                      f"{adv_m:>10.1f} {r['yz_vol']:>8.4f} ${r['price']:>6.2f}")
            print(f"{'─'*65}\n")

            self._watchlist    = final
            self._last_refresh = now
            log.info("DynamicScanner: final watchlist (%d): %s …",
                     len(final), ", ".join(final[:12]))
        except Exception as e:
            log.error("DynamicScanner refresh failed: %s — keeping previous list", e)
            if not self._watchlist:
                self._watchlist = list(self._fallback)

    def _build_universe(self) -> List[str]:
        """Collect all candidate tickers from all sources, deduplicated."""
        pool: List[str] = []

        # Source 1: Alpaca MostActives by volume
        pool.extend(self._alpaca_most_actives("volume"))
        # Source 2: Alpaca MostActives by trades (often surfaces active small caps)
        pool.extend(self._alpaca_most_actives("trades"))
        # Source 3: User-defined extended universe
        pool.extend(SCANNER_EXTENDED_UNIVERSE)
        # Source 4: Permanent best returners (always scored)
        pool.extend(PERMANENT_BEST_RETURNERS)
        # Source 5: Fallback watchlist (score current list too)
        pool.extend(self._fallback)

        # Deduplicate, remove banned, uppercase
        seen  = set()
        clean = []
        for t in pool:
            t = t.strip().upper()
            if t and t not in seen and t not in SCANNER_BANNED_TICKERS:
                seen.add(t)
                clean.append(t)
        return clean

    def _alpaca_most_actives(self, by: str) -> List[str]:
        """Fetch top tickers from Alpaca MostActives. Returns [] on failure.

        Handles alpaca-py SDK version differences:
          - Current SDK : StockScreenerClient.get_most_actives(req)
          - Older SDK   : StockHistoricalDataClient.get_stock_most_actives(req)
        """
        api_key    = os.getenv("ALPACA_API_KEY",    "")
        secret_key = os.getenv("ALPACA_SECRET_KEY", "")
        try:
            from alpaca.data.requests import MostActivesRequest
            req = MostActivesRequest(top=SCANNER_ALPACA_TOP, by=by)

            # ── Attempt 1: StockScreenerClient (current alpaca-py) ────────────
            try:
                from alpaca.data.historical.screener import StockScreenerClient
                client = StockScreenerClient(api_key=api_key, secret_key=secret_key)
                resp   = client.get_most_actives(req)
                items  = getattr(resp, "most_actives", None) or resp
                tickers = [item.symbol for item in items if getattr(item, "symbol", None)]
                log.info("Alpaca MostActives (screener) by=%s → %d tickers", by, len(tickers))
                return tickers
            except (ImportError, AttributeError):
                pass  # fall through to legacy client

            # ── Attempt 2: StockHistoricalDataClient (older SDK) ─────────────
            from alpaca.data.historical import StockHistoricalDataClient
            client = StockHistoricalDataClient(api_key=api_key, secret_key=secret_key)

            candidates_method = None
            for name in ("get_most_actives", "get_stock_most_actives",
                         "get_most_active_stocks"):
                if hasattr(client, name):
                    candidates_method = getattr(client, name)
                    break
            if candidates_method is None:
                # Last resort: scan for any method containing 'active'
                for name in dir(client):
                    if "active" in name.lower() and not name.startswith("_"):
                        candidates_method = getattr(client, name)
                        log.info("Alpaca: found method via scan: %s", name)
                        break
            if candidates_method is None:
                avail = [m for m in dir(client) if not m.startswith("_")]
                raise AttributeError(
                    f"No most-actives method found. Available: {avail}"
                )

            resp    = candidates_method(req)
            items   = getattr(resp, "most_actives", None) or resp
            tickers = [item.symbol for item in items if getattr(item, "symbol", None)]
            log.info("Alpaca MostActives (historical) by=%s → %d tickers", by, len(tickers))
            return tickers
        except Exception as e:
            log.warning("Alpaca MostActives (by=%s) failed: %s", by, e)
            return []

    def _parallel_score(self, candidates: List[str], data_client=None) -> List[Dict]:
        """Score all candidates in parallel, return list of scored dicts."""
        from concurrent.futures import ThreadPoolExecutor, as_completed

        workers = min(SCANNER_WORKERS, len(candidates))
        results = []
        with ThreadPoolExecutor(max_workers=workers) as ex:
            futures = {ex.submit(_score_ticker, t, data_client): t for t in candidates}
            for fut in as_completed(futures):
                r = fut.result()
                if r is not None:
                    results.append(r)
        return results


# ══════════════════════════════════════════════════════════════════════════════
#  Convenience: expose a module-level singleton for import by MeanReversion.py
# ══════════════════════════════════════════════════════════════════════════════

_scanner_instance: Optional[DynamicTickerScanner] = None

def get_scanner(fallback_watchlist: Optional[List[str]] = None) -> DynamicTickerScanner:
    """Return the module-level scanner singleton (lazily created)."""
    global _scanner_instance
    if _scanner_instance is None:
        _scanner_instance = DynamicTickerScanner(fallback_watchlist or [])
    return _scanner_instance


# ══════════════════════════════════════════════════════════════════════════════
#  Standalone test (python dynamic_scanner.py)
# ══════════════════════════════════════════════════════════════════════════════

if __name__ == "__main__":
    import sys
    logging.basicConfig(level=logging.INFO,
                        format="%(asctime)s [%(levelname)s] %(name)s — %(message)s",
                        datefmt="%H:%M:%S")

    fallback = [
        "NVDA","MSFT","TSLA","GOOG","META",
        "IWM","XLF","XLE","SMH","ARKK",
        "PLTR","COIN","MARA","RIVN","SOFI",
        "VXX","CRWD","SNOW","DDOG","XLRE",
    ]

    print("\n  Testing DynamicTickerScanner …")
    print(f"  Min price  : ${SCANNER_MIN_PRICE}")
    print(f"  Max DTE    : {SCANNER_MAX_DTE}")
    print(f"  Min bid    : ${SCANNER_MIN_OPTION_BID}")
    print(f"  Min OI     : {SCANNER_MIN_OI}")
    print(f"  Max tickers: {SCANNER_MAX_TICKERS}")
    print(f"  VOL weight : {SCANNER_VOL_WEIGHT}  VOLAT weight: {SCANNER_VOLAT_WEIGHT}\n")

    scanner  = DynamicTickerScanner(fallback)
    watchlist = scanner.get_watchlist()
    print(f"\n  Final watchlist ({len(watchlist)} tickers):")
    for i, t in enumerate(watchlist, 1):
        perm = " ★" if t in PERMANENT_BEST_RETURNERS else ""
        print(f"    {i:>3}. {t}{perm}")
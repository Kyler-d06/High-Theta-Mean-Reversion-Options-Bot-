#!/usr/bin/env python3
"""
data_client.py — Market Data Aggregator for Ultra Mean Reversion Trader
========================================================================
Provides a unified interface for all market data needs:
  - OHLCV bars (yfinance, with intelligent caching)
  - Options chains
  - VIX / market regime inputs (SPY, QQQ, ES futures, premarket)
  - Intelligent per-ticker caching with TTL expiry

All data sourced from yfinance (free, no API key required).

Interface consumed by MeanReversion.py:
  MarketDataAggregator()
    .get_bars(ticker, interval, days)        → pd.DataFrame  (OHLCV)
    .get_options_chain(ticker)               → dict
    .get_market_regime_inputs()              → dict
    .clear_cache()                           → None

Author: rebuilt for Ultra Mean Reversion Trader v1.0
"""

import os
import logging
import threading
import time
from datetime  import datetime, timedelta
from typing    import Dict, Optional

import pandas  as pd
import numpy   as np

log = logging.getLogger("DataClient")

# ── Cache TTL (seconds) ────────────────────────────────────────────────────────
# 5-min bars change at most every 5 minutes — cache for 4m30s so the data is
# always fresh enough while preventing a stampede on every scan cycle.
_BAR_TTL_SECONDS     = 270     # 4m30s  (was 60s — caused per-cycle cache misses)
_CHAIN_TTL_SECONDS   = 180     # 3 min  (was 2 min)
_REGIME_TTL_SECONDS  = 60      # 1 min  (was 30s)


# ── Global yfinance rate limiter (token bucket) ────────────────────────────────
# Yahoo Finance tolerates roughly 2 requests/second sustained.
# This serialises all yf.history() calls across every thread so we never
# fire a burst larger than _YF_RATE_LIMIT_RPS requests per second.
_YF_RATE_LIMIT_RPS   = 2.0     # max requests per second to yfinance
_yf_lock             = threading.Lock()
_yf_last_call        = 0.0     # timestamp of the last completed call

def _yf_throttle():
    """Block until it is safe to make the next yfinance request."""
    global _yf_last_call
    with _yf_lock:
        gap     = 1.0 / _YF_RATE_LIMIT_RPS
        elapsed = time.time() - _yf_last_call
        if elapsed < gap:
            time.sleep(gap - elapsed)
        _yf_last_call = time.time()


# ══════════════════════════════════════════════════════════════════════════════
#  Simple TTL cache
# ══════════════════════════════════════════════════════════════════════════════

class _Cache:
    def __init__(self):
        self._store: Dict[str, dict] = {}
        self._lock  = threading.Lock()

    def get(self, key: str):
        with self._lock:
            entry = self._store.get(key)
            if entry and time.time() < entry["expires"]:
                return entry["value"]
            return None

    def set(self, key: str, value, ttl: int):
        with self._lock:
            self._store[key] = {"value": value, "expires": time.time() + ttl}

    def clear(self):
        with self._lock:
            self._store.clear()


# ══════════════════════════════════════════════════════════════════════════════
#  MarketDataAggregator
# ══════════════════════════════════════════════════════════════════════════════

class MarketDataAggregator:
    """
    Central market data hub used by UltraTrader and StockDataFetcher.

    All data is fetched from yfinance and cached with short TTLs to avoid
    hammering the API during rapid multi-ticker scans.
    """

    def __init__(self):
        self._cache = _Cache()
        log.info("MarketDataAggregator initialised (yfinance backend, no API key required)")

    # ── Public API ─────────────────────────────────────────────────────────────

    def get_bars(self, ticker: str, interval: str = "5m", days: int = 5) -> pd.DataFrame:
        """
        Fetch OHLCV bars for a ticker.

        Parameters
        ----------
        ticker   : str  — e.g. "AAPL"
        interval : str  — yfinance interval string, e.g. "5m", "1h", "1d"
        days     : int  — lookback window in calendar days

        Returns
        -------
        pd.DataFrame with columns: Open, High, Low, Close, Volume
        Returns empty DataFrame on failure.
        """
        cache_key = f"bars:{ticker}:{interval}:{days}"
        cached    = self._cache.get(cache_key)
        if cached is not None:
            return cached

        _MAX_RETRIES = 4
        _BASE_DELAY  = 2.0   # seconds; doubles each retry (2→4→8→16)
        for attempt in range(_MAX_RETRIES):
            try:
                import yfinance as yf
                _yf_throttle()   # global rate limiter: max 2 req/s across all threads
                period = f"{min(days, 59)}d"   # yfinance 5m cap is 60d
                df     = yf.Ticker(ticker).history(period=period, interval=interval)
                if df.empty:
                    log.warning("get_bars: empty result for %s (%s, %s)", ticker, interval, period)
                    return pd.DataFrame()
                df = df.rename(columns={c: c.title() for c in df.columns})
                self._cache.set(cache_key, df, _BAR_TTL_SECONDS)
                return df
            except Exception as e:
                err_str = str(e)
                if "Too Many Requests" in err_str or "429" in err_str:
                    delay = _BASE_DELAY * (2 ** attempt)
                    log.warning("get_bars rate-limited for %s (attempt %d/%d) — retrying in %.1fs",
                                ticker, attempt + 1, _MAX_RETRIES, delay)
                    time.sleep(delay)
                else:
                    log.error("get_bars failed for %s: %s", ticker, e)
                    return pd.DataFrame()
        log.error("get_bars failed for %s after %d retries: rate limited", ticker, _MAX_RETRIES)
        return pd.DataFrame()

    def get_options_chain(self, ticker: str) -> dict:
        """
        Fetch nearest available options expirations and current price.

        Returns
        -------
        {
            "ticker":         str,
            "current_price":  float,
            "expirations":    [{"expiration": "YYYY-MM-DD", "dte": int}, ...]
        }
        or empty dict on failure.
        """
        cache_key = f"chain:{ticker}"
        cached    = self._cache.get(cache_key)
        if cached is not None:
            return cached

        try:
            import yfinance as yf
            stock = yf.Ticker(ticker)
            exps  = stock.options
            if not exps:
                return {}

            today    = datetime.now().date()
            near_exp = []
            for exp_str in exps:
                try:
                    exp_date = datetime.strptime(exp_str, "%Y-%m-%d").date()
                    dte      = (exp_date - today).days
                    if dte >= 0:
                        near_exp.append({"expiration": exp_str, "dte": dte})
                except ValueError:
                    continue
            near_exp.sort(key=lambda x: x["dte"])

            price = 0.0
            try:
                fi    = stock.fast_info
                # fast_info is an attribute object, not a dict — use getattr
                price = float(
                    getattr(fi, "last_price",          None) or
                    getattr(fi, "lastPrice",            None) or
                    getattr(fi, "regular_market_price", None) or 0
                )
            except Exception:
                pass
            if price <= 0:
                try:
                    # ETFs (IWM, XLE, SMH, etc.) lack quoteSummary fundamentals;
                    # suppress yfinance's 404 noise by silencing its logger briefly.
                    import logging as _logging
                    _yf_log = _logging.getLogger("yfinance")
                    _prev   = _yf_log.level
                    _yf_log.setLevel(_logging.CRITICAL)
                    try:
                        info  = stock.info
                        price = float(info.get("currentPrice") or
                                      info.get("regularMarketPrice") or 0)
                    finally:
                        _yf_log.setLevel(_prev)
                except Exception:
                    pass

            result = {"ticker": ticker, "current_price": price, "expirations": near_exp}
            self._cache.set(cache_key, result, _CHAIN_TTL_SECONDS)
            return result
        except Exception as e:
            log.error("get_options_chain failed for %s: %s", ticker, e)
            return {}

    def get_market_regime_inputs(self) -> dict:
        """
        Assemble the regime input dict consumed by MarketRegime.classify().

        Returns
        -------
        {
            "SPY":           {"change_pct": float},
            "QQQ":           {"change_pct": float},
            "vix":           float,
            "spy_premarket": {"premarket_change_pct": float},
            "futures":       {"ES": {"change_pct": float}},
        }
        """
        cache_key = "regime_inputs"
        cached    = self._cache.get(cache_key)
        if cached is not None:
            return cached

        import yfinance as yf

        result: dict = {
            "SPY":           {"change_pct": 0.0},
            "QQQ":           {"change_pct": 0.0},
            "vix":           0.0,
            "spy_premarket": {"premarket_change_pct": 0.0},
            "futures":       {"ES": {"change_pct": 0.0}},
        }

        # ── SPY & QQQ intraday change ─────────────────────────────────────────
        for sym in ("SPY", "QQQ"):
            try:
                _yf_throttle()
                df = yf.Ticker(sym).history(period="2d", interval="1d")
                if len(df) >= 2:
                    prev_close = float(df["Close"].iloc[-2])
                    last_close = float(df["Close"].iloc[-1])
                    pct        = (last_close - prev_close) / prev_close * 100
                    result[sym] = {"change_pct": round(pct, 3)}
            except Exception as e:
                log.debug("Regime %s fetch failed: %s", sym, e)

        # ── VIX ───────────────────────────────────────────────────────────────
        try:
            _yf_throttle()
            vix_df = yf.Ticker("^VIX").history(period="2d", interval="1d")
            if not vix_df.empty:
                result["vix"] = round(float(vix_df["Close"].iloc[-1]), 2)
        except Exception as e:
            log.debug("VIX fetch failed: %s", e)

        # ── SPY premarket via fast_info ───────────────────────────────────────
        try:
            fi = yf.Ticker("SPY").fast_info
            # fast_info exposes pre/post market prices in newer yfinance versions
            pre_price   = float(getattr(fi, "pre_market_price",  None) or 0)
            prev_close  = float(getattr(fi, "previous_close",    None) or
                                getattr(fi, "regular_market_previous_close", None) or 0)
            if pre_price > 0 and prev_close > 0:
                pm_chg = (pre_price - prev_close) / prev_close * 100
                result["spy_premarket"] = {"premarket_change_pct": round(pm_chg, 3)}
        except Exception as e:
            log.debug("SPY premarket fetch failed: %s", e)

        # ── ES futures via yfinance (ES=F) ────────────────────────────────────
        try:
            _yf_throttle()
            es_df = yf.Ticker("ES=F").history(period="2d", interval="1d")
            if len(es_df) >= 2:
                prev = float(es_df["Close"].iloc[-2])
                last = float(es_df["Close"].iloc[-1])
                pct  = (last - prev) / prev * 100
                result["futures"] = {"ES": {"change_pct": round(pct, 3)}}
        except Exception as e:
            log.debug("ES futures fetch failed: %s", e)

        self._cache.set(cache_key, result, _REGIME_TTL_SECONDS)
        log.debug("Regime inputs: SPY=%.2f%% QQQ=%.2f%% VIX=%.1f",
                  result["SPY"]["change_pct"],
                  result["QQQ"]["change_pct"],
                  result["vix"])
        return result

    def clear_cache(self):
        """Wipe the entire cache — called at the start of each monitor scan cycle."""
        self._cache.clear()
        log.debug("Cache cleared")
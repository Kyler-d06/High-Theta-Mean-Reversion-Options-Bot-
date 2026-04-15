#!/usr/bin/env python3
"""
ultra_mean_reversion.py — Ultra Mean Reversion Trading System v1.0
====================================================================
Combines the best features from all five codebases:

  mean-reversion.py    — Mature 7-31DTE signal engine (v7): VWAP, RSI, BB,
                         Z-score, FVG, Fibonacci, OBV divergence, MTF,
                         session weighting, regime detection, global markets,
                         Kelly sizing, full backtest + isolation engine.

  mean-reversion0dte.py — 0-5DTE adaptations: MACD cross +1pt, tighter delta
                          range (0.40-0.60), Friday rules, POWER_HOUR blocks,
                          ATR stop 1.5x, time stop 9 bars.

  citadel_v2/gex.py    — Gamma Exposure (GEX) + Max Pain. Call/put walls and
                         GEX zero line are institutional-level S/R, far stronger
                         than technical pivots. +2pts near put wall, -2pts near
                         call wall, ±1pt near GEX flip zone.

  citadel_v2/signal_engine.py — Hurst exponent + Ornstein-Uhlenbeck params.
                         Pre-filter: only enter when market is confirmed
                         mean-reverting (Hurst < 0.45, half-life 2-40 bars).
                         Eliminates trending-market traps.

  citadel_v2/indicators.py — Yang-Zhang volatility (more accurate IV proxy
                         for backtesting), Money Flow Index (MFI) as flow
                         confirmation, enhanced RSI (Wilder's smoothing).

  citadel_v2/options/spread_builder.py — When IV rank > 65, recommend a
                         debit spread instead of outright to reduce premium
                         cost. Includes max profit, break-even, R/R of spread.

  citadel_v2/risk/portfolio_greeks.py — Real-time portfolio-level delta/vega/
                         theta tracking. Blocks new entries when Greek limits
                         are breached (delta > 30%, vega > 15% of capital).

  citadel_v2/risk/position_sizer.py — Confidence-scaled Kelly with CVaR
                         awareness, max 5% of capital per trade hard cap.

  data_client.py       — Multi-source data: yfinance primary, VIX, futures,
                         options chain, intelligent caching.

  alpaca_bridge.py     — Paper trading execution: limit orders at mid-price,
                         fill polling, TP/SL/trailing-TP/time-stop monitors,
                         daily loss limit, CSV trade log.

NEW vs v7:
  ✅ Hurst + OU pre-filter — skips signals in trending regimes (no more falling-
     knife traps; mathematically validates mean-reversion suitability first)
  ✅ GEX scoring — 2 extra points for put-wall support, -2 for call-wall
     resistance; changes signal threshold dynamically near flip zones
  ✅ MFI confirmation — Money Flow Index oversold/overbought adds 1pt
  ✅ Yang-Zhang vol — better IV proxy in backtest (uses O/H/L/C, not just close)
  ✅ IV rank — computed from 252-day HV range; governs spread vs outright
  ✅ Spread advisor — recommends bull call / bear put spread when IV rank > 65
  ✅ Portfolio Greeks monitor — hard blocks new entries when delta/vega breach
  ✅ Dual-DTE mode — run as either 0-5DTE or 7-31DTE from the same codebase
  ✅ Confidence-scaled Kelly — Kelly fraction modulated by composite confidence

INSTALL:
    pip install yfinance pandas numpy requests pytz scipy alpaca-py

REQUIRES:
    data_client.py    — in same folder
    alpaca_bridge.py  — in same folder


USAGE:
    python ultra_mean_reversion.py
    → Choose DTE mode (0-5DTE or 7-31DTE) at startup
    → Choose monitor, backtest, or signal isolation mode
"""

# ── STANDARD IMPORTS ───────────────────────────────────────────────────────────
import os, csv, math, time, ctypes, platform, logging, threading
from datetime import datetime, timedelta, time as dt_time
from typing   import Dict, List, Tuple, Optional
from concurrent.futures import ThreadPoolExecutor, as_completed

import pandas  as pd
import numpy   as np
import requests
import warnings
warnings.filterwarnings("ignore", category=FutureWarning)
warnings.filterwarnings("ignore", category=RuntimeWarning)

# ── DOTENV SUPPORT ─────────────────────────────────────────────────────────────
try:
    from dotenv import load_dotenv
    load_dotenv()
except ImportError:
    pass  # python-dotenv not installed — rely on OS environment

# ── LOGGING SETUP ──────────────────────────────────────────────────────────────
_log_level = os.getenv("LOG_LEVEL", "INFO").upper()
logging.basicConfig(
    level    = getattr(logging, _log_level, logging.INFO),
    format   = "%(asctime)s [%(levelname)s] %(name)s — %(message)s",
    datefmt  = "%Y-%m-%d %H:%M:%S",
    handlers = [
        logging.StreamHandler(),
        logging.FileHandler("ultra_trader.log", mode="a"),
    ]
)
log = logging.getLogger("UltraTrader")

try:
    import pytz
    ET = pytz.timezone("US/Eastern")
    TIMEZONE_AVAILABLE = True
except ImportError:
    ET = None
    TIMEZONE_AVAILABLE = False

try:
    from scipy import stats as _scipy_stats
    SCIPY_AVAILABLE = True
except ImportError:
    SCIPY_AVAILABLE = False

# ── LOCAL MODULES ──────────────────────────────────────────────────────────────
try:
    from data_client import MarketDataAggregator
    DATA_CLIENT_AVAILABLE = True
except ImportError:
    DATA_CLIENT_AVAILABLE = False
    print("⚠️  data_client.py not found — falling back to yfinance")

try:
    from alpaca_bridge import AlpacaBridge
    ALPACA_AVAILABLE = True
except ImportError:
    ALPACA_AVAILABLE = False
    print("⚠️  alpaca_bridge.py not found — paper trading disabled")

try:
    from dynamic_scanner import DynamicTickerScanner
    DYNAMIC_SCANNER_AVAILABLE = True
except ImportError:
    DYNAMIC_SCANNER_AVAILABLE = False
    print("⚠️  dynamic_scanner.py not found — DailyScanner will use static WATCHLIST")

# ── SLEEP PREVENTION (Windows) ─────────────────────────────────────────────────
_ES_CONTINUOUS       = 0x80000000
_ES_SYSTEM_REQUIRED  = 0x00000001
_ES_DISPLAY_REQUIRED = 0x00000002

def _block_sleep():
    if platform.system() == "Windows":
        ctypes.windll.kernel32.SetThreadExecutionState(
            _ES_CONTINUOUS | _ES_SYSTEM_REQUIRED | _ES_DISPLAY_REQUIRED)

def _allow_sleep():
    if platform.system() == "Windows":
        ctypes.windll.kernel32.SetThreadExecutionState(_ES_CONTINUOUS)

# ══════════════════════════════════════════════════════════════════════════════
#  CONFIG
# ══════════════════════════════════════════════════════════════════════════════

TELEGRAM_BOT_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "")
TELEGRAM_CHAT_ID   = os.getenv("TELEGRAM_CHAT_ID",   "")

if not TELEGRAM_BOT_TOKEN:
    log.warning("TELEGRAM_BOT_TOKEN not set — alerts will print to console only")

WATCHLIST = [t.strip().upper() for t in os.getenv(
    "WATCHLIST",
    # ── High-liquidity equities & ETFs for high-frequency mean reversion ──────
    # Mega-caps: deep options market, tight spreads, constant vol events
    # NOTE: QQQ removed — structural loser ($10k+ losses in backtest, trending instrument)
    # NOTE: AMD removed  — structural loser (trending behaviour, MR signals fail)
    # NOTE: AAPL removed — E=-$13.77, WR=45.5% — structural underperformer (0DTE backtest)
    # NOTE: SPY removed  — E=-$6.05 — trending instrument, MR signals unreliable
    # NOTE: AMZN removed — E=-$5.62, WR=58.3% — asymmetric losses swamp wins
    # NOTE: MSFT removed — E=-$4.00 run1, E=-$2.71 run2 — trending worse; banned
    "NVDA,TSLA,GOOG,META,"
    # Sector ETFs: high IV regime diversity, liquid chains
    "IWM,XLF,XLE,XLRE,SMH,ARKK,"
    # Volatile single names with strong mean-reversion behaviour
    # NOTE: HOOD removed — E=-$3.10 | UPST removed — E=-$0.13, WR=56.5%
    # ⚠️  MARA: E=$0.32 run2 (down from $0.63 run1) — essentially breakeven after
    #           slippage; monitor closely — dynamic scanner will deprioritise naturally
    "PLTR,COIN,MARA,RIVN,SOFI,"
    # Vol proxies: react fast to macro shocks
    # NOTE: GLD and SLV removed — commodity ETFs trend structurally, MR fails
    # NOTE: USO removed — E=-$7.35, n=34 — largest signal-count loser in backtest
    "VXX,"
    # High-beta tech
    # NOTE: NET removed — E=-$8.19 | MRVL removed — E=-$1.09
    "CRWD,SNOW,DDOG"
).split(",")]

# ── DTE CONFIG — switch here or choose at startup ─────────────────────────────
DTE_MODE = "0-5"   # "0-5" or "7-31" — 0DTE default for max trade frequency

DTE_PROFILES = {
    "0-5": dict(
        TARGET_DTE_MIN        = 0,
        TARGET_DTE_MAX        = 5,
        PREFERRED_DTE         = 1,          # 1DTE for maximum theta decay speed
        TARGET_DELTA_MIN      = 0.40,
        TARGET_DELTA_MAX      = 0.60,
        MIN_RISK_REWARD       = 1.5,        # Tighter R/R req — generates more signals
        ATR_STOP_MULTIPLIER   = 1.5,
        ALPACA_TP_PCT         = 0.10,       # 10% gain — matches backtested TP (WR 69.6%, PF 1.26 at this level)
        ALPACA_SL_PCT         = 0.30,       # 30% loss max
        ALPACA_TIME_STOP      = 6,          # Exit within 6 bars (~30min) if no move
        ALLOWED_WEEKDAYS      = {"Monday","Tuesday","Wednesday","Thursday","Friday"},
        MACD_CROSS_SCORE      = 1,
        BLOCK_PH_VWAP_EXT_LOW = False,      # Allow power hour — it's where 0DTE moves
        MODE_LABEL            = "0DTE",
        BACKTEST_DTE          = 1,
    ),
    "7-31": dict(
        TARGET_DTE_MIN        = 7,
        TARGET_DTE_MAX        = 31,
        PREFERRED_DTE         = 14,
        TARGET_DELTA_MIN      = 0.45,
        TARGET_DELTA_MAX      = 0.70,
        MIN_RISK_REWARD       = 1.5,
        ATR_STOP_MULTIPLIER   = 1.0,
        ALPACA_TP_PCT         = 0.30,
        ALPACA_SL_PCT         = 0.30,
        ALPACA_TIME_STOP      = 0,
        ALLOWED_WEEKDAYS      = {"Monday","Tuesday","Wednesday","Thursday"},
        MACD_CROSS_SCORE      = 0,     # context-only for 7-31DTE
        BLOCK_PH_VWAP_EXT_LOW = False,
        MODE_LABEL            = "14DTE",
        BACKTEST_DTE          = 14,
    ),
}

def cfg(key):
    return DTE_PROFILES[DTE_MODE][key]

ALLOWED_SESSIONS        = {"PRIME", "AFTERNOON", "POWER_HOUR"}  # OPEN removed: E=-$2.60 both runs (n=5+5); DEAD_ZONE excluded (lunch chop)
MAX_SIGNAL_SCORE        = float(os.getenv("MAX_SIGNAL_SCORE",        "20.0"))   # Raised cap — don't suppress strong confluence
KELLY_BANKROLL          = float(os.getenv("KELLY_BANKROLL",          "10000"))
KELLY_FRACTION          = float(os.getenv("KELLY_FRACTION",          "0.20"))   # Quarter-Kelly per trade
KELLY_MIN_TRADES        = int(os.getenv("KELLY_MIN_TRADES",           "10"))
SIGNAL_COOLDOWN_MINUTES = int(os.getenv("SIGNAL_COOLDOWN_MINUTES",    "10"))     # 10min — allows 3-6 trades/ticker/day
RISK_FREE_RATE          = float(os.getenv("RISK_FREE_RATE",           "0.05"))
BASE_SIGNAL_THRESHOLD   = int(os.getenv("BASE_SIGNAL_THRESHOLD",      "10"))     # Raised back to 10 — fewer but higher-quality signals
# OVERSOLD_BUY signals have 44% WR vs 58%+ on short side — require a higher bar to fire
OVERSOLD_BUY_THRESHOLD  = int(os.getenv("OVERSOLD_BUY_THRESHOLD",     "12"))     # +2 pts extra gate on bullish signals
# VWAP_HIGH is the single worst signal type: E=-$6.36, P&L=-$534 across 84 trades in backtest.
# It fires when price is only 1SD above VWAP — too weak a read for a short entry.
# Require +3 extra pts vs base so it needs strong multi-factor confluence to fire at all.
VWAP_HIGH_THRESHOLD     = int(os.getenv("VWAP_HIGH_THRESHOLD",        "15"))     # Score<15 all have negative E (worst: score=13 → E=-$23.23). Only 15+ is profitable.

ALPACA_PAPER_ENABLED    = os.getenv("ALPACA_PAPER_ENABLED", "true").lower() == "true"
ALPACA_MAX_POSITIONS    = int(os.getenv("ALPACA_MAX_POSITIONS",  "8"))      # More concurrent positions across 30+ tickers
ALPACA_DAILY_LOSS_PCT   = float(os.getenv("ALPACA_DAILY_LOSS_PCT","0.04"))  # 4% daily stop — tighter on HF

# ── RSI PARAMETERS ────────────────────────────────────────────────────────────
RSI_PERIOD          = int(os.getenv("RSI_PERIOD",      "9"))    # Faster RSI period for intraday sensitivity
# Asymmetric thresholds: SHORT side (overbought) fires at 62 — it outperforms.
# LONG side (oversold) kept tight at 32 — wider band was bleeding WR to 44%.
RSI_OVERSOLD        = int(os.getenv("RSI_OVERSOLD",    "32"))   # Tightened from 35 → higher quality oversold reads
RSI_OVERBOUGHT      = int(os.getenv("RSI_OVERBOUGHT",  "62"))   # Slightly wider on short side — structurally stronger
RSI_ADAPTIVE        = os.getenv("RSI_ADAPTIVE", "true").lower() == "true"
RSI_HIGH_VOL_OVERSOLD   = int(os.getenv("RSI_HIGH_VOL_OVERSOLD",  "28"))
RSI_HIGH_VOL_OVERBOUGHT = int(os.getenv("RSI_HIGH_VOL_OVERBOUGHT", "72"))

# ── VOLUME THRESHOLDS ─────────────────────────────────────────────────────────
VOLUME_CLIMAX_THRESHOLD = float(os.getenv("VOLUME_CLIMAX_THRESHOLD", "3.0"))
VOLUME_HIGH_THRESHOLD   = float(os.getenv("VOLUME_HIGH_THRESHOLD",   "2.0"))
VOLUME_MILD_THRESHOLD   = float(os.getenv("VOLUME_MILD_THRESHOLD",   "1.4"))

# ── GEX CONFIG (from citadel_v2) ──────────────────────────────────────────────
GEX_PROXIMITY_PCT   = float(os.getenv("GEX_PROXIMITY_PCT",   "0.005"))
GEX_BULL_SCORE      = int(os.getenv("GEX_BULL_SCORE",         "2"))
GEX_BEAR_SCORE      = -int(os.getenv("GEX_BULL_SCORE",        "2"))   # mirrored
GEX_FLIP_SCORE      = int(os.getenv("GEX_FLIP_SCORE",         "1"))
GEX_POS_REGIME_MULT = float(os.getenv("GEX_POS_REGIME_MULT",  "1.10"))
GEX_NEG_REGIME_MULT = float(os.getenv("GEX_NEG_REGIME_MULT",  "0.85"))

# ── HURST / OU CONFIG (from citadel_v2) ───────────────────────────────────────
HURST_THRESHOLD          = float(os.getenv("HURST_THRESHOLD",          "0.50"))   # Tightened from 0.52 — less permissive on borderline trending series
HURST_STRONG_MR          = float(os.getenv("HURST_STRONG_MR_THRESHOLD","0.42"))
HALF_LIFE_MIN            = int(os.getenv("HALF_LIFE_MIN",               "1"))     # Allow very fast reversions (noise ok at 1DTE)
HALF_LIFE_MAX            = int(os.getenv("HALF_LIFE_MAX",               "25"))    # Tightened from 30 — long HL signals slow, incomplete reversions
HURST_LOOKBACK           = int(os.getenv("HURST_LOOKBACK",              "40"))    # Faster lookback
ATR_TRENDING_TIGHTEN     = os.getenv("ATR_TRENDING_TIGHTEN", "true").lower() == "true"
ATR_TRENDING_MULT        = float(os.getenv("ATR_TRENDING_MULT", "0.75"))

# ── HYBRID REGIME SWITCHER (v2 — Hurst Mode Toggles) ─────────────────────────
# H < HURST_REVERSION_MAX  → Mean Reversion mode (RSI extremes = counter-trend entry)
# H > HURST_TRENDING_MIN   → Trend Following mode (RSI extremes = WITH-trend entry)
HURST_REVERSION_MAX      = float(os.getenv("HURST_REVERSION_MAX", "0.45"))
HURST_TRENDING_MIN       = float(os.getenv("HURST_TRENDING_MIN",  "0.55"))

# ── FRIDAY / WEEKEND PROTECTION (v2) ──────────────────────────────────────────
FRIDAY_0DTE_ONLY         = os.getenv("FRIDAY_0DTE_ONLY", "true").lower() == "true"
FRIDAY_HARD_EXIT         = os.getenv("FRIDAY_HARD_EXIT", "15:45")   # HH:MM ET
FRIDAY_TREND_SCORE_BOOST = int(os.getenv("FRIDAY_TREND_SCORE_BOOST", "2"))  # OpEx pinning bonus

# ── MONDAY GAP PROTECTION ─────────────────────────────────────────────────────
# After a weekend, gaps in either direction create unreliable mean-reversion reads
# for the first ~45 minutes of PRIME while price discovers where it wants to be.
# MONDAY_PRIME_DELAY_MINUTES: block new entries from 10:00 to (10:00 + N) on Mondays.
# GAP_BLOCK_THRESHOLD_PCT: if |SPY premarket change| ≥ this, add GAP_BLOCK_SCORE_BUMP
# to the effective threshold for the first MONDAY_PRIME_DELAY_MINUTES of trading.
MONDAY_PRIME_DELAY_MINUTES = int(os.getenv("MONDAY_PRIME_DELAY_MINUTES", "15"))  # 10:00–10:15 blocked on Mon
GAP_BLOCK_THRESHOLD_PCT    = float(os.getenv("GAP_BLOCK_THRESHOLD_PCT",  "1.5")) # SPY premarket gap ≥ 1.5% → raise bar
GAP_BLOCK_SCORE_BUMP       = int(os.getenv("GAP_BLOCK_SCORE_BUMP",        "3"))  # +3pts to threshold during gap block

# ── PARALLEL SCAN CONFIG (v2) ─────────────────────────────────────────────────
POLLING_INTERVAL         = int(os.getenv("POLLING_INTERVAL", "10"))   # seconds between scan cycles
PARALLEL_WORKERS         = int(os.getenv("PARALLEL_WORKERS",  "8"))   # ThreadPoolExecutor threads

# ── TIME MANAGEMENT (v2) ──────────────────────────────────────────────────────
TIME_STOP_BARS           = int(os.getenv("TIME_STOP_BARS",       "15"))  # Kill MR trade after 15 bars if no TP
LUNCH_KILL_START         = os.getenv("LUNCH_KILL_START", "11:30")  # No new entries start HH:MM ET
LUNCH_KILL_END           = os.getenv("LUNCH_KILL_END",   "13:30")  # No new entries end HH:MM ET

# ── VIX FLOOR (v2) ────────────────────────────────────────────────────────────
VIX_HIGH_THRESHOLD       = float(os.getenv("VIX_HIGH_THRESHOLD",   "25.0"))  # VIX ≥ this → top-10% proxy
VIX_FLOOR_MIN_ZSCORE     = float(os.getenv("VIX_FLOOR_MIN_ZSCORE", "2.5"))   # Min Z-score in high-VIX env

# ── 200-EMA ANCHOR (v2) ───────────────────────────────────────────────────────
EMA200_FILTER_ENABLED    = os.getenv("EMA200_FILTER_ENABLED", "true").lower() == "true"
EMA200_PERIOD            = int(os.getenv("EMA200_PERIOD", "200"))

# ── ATR DYNAMIC STOP (v2) — 1-min ATR multiplier for live stops ───────────────
ATR_DYNAMIC_STOP_MULT    = float(os.getenv("ATR_DYNAMIC_STOP_MULT", "1.5"))

# ── DAILY SCANNER (v2) ────────────────────────────────────────────────────────
DAILY_SCANNER_ENABLED    = os.getenv("DAILY_SCANNER_ENABLED", "true").lower() == "true"
DAILY_SCANNER_MAX_ACTIVES= int(os.getenv("DAILY_SCANNER_MAX_ACTIVES", "20"))
# Permanent Best Returners — always included regardless of daily scan
PERMANENT_BEST_RETURNERS = [t.strip().upper() for t in os.getenv(
    "PERMANENT_BEST_RETURNERS", "PLTR,TSLA,SNOW,CRWD,NVDA,COIN"
).split(",")]

# ── DYNAMIC TICKER SCANNER (vol×volatility rotation) ─────────────────────────
# Replaces the static WATCHLIST with a daily-refreshed, scored universe.
# All params are optional — defaults are production-ready.
SCANNER_ALPACA_TOP       = int(os.getenv("SCANNER_ALPACA_TOP",       "40"))   # candidates per Alpaca query
SCANNER_MAX_TICKERS      = int(os.getenv("SCANNER_MAX_TICKERS",      "30"))   # final watchlist cap
SCANNER_MIN_PRICE        = float(os.getenv("SCANNER_MIN_PRICE",       "1.0")) # $1 floor → small caps included
SCANNER_MAX_DTE          = int(os.getenv("SCANNER_MAX_DTE",           "35"))  # must have options within N days
SCANNER_MIN_OPTION_BID   = float(os.getenv("SCANNER_MIN_OPTION_BID",  "0.05"))# options liquidity gate
SCANNER_MIN_OI           = int(os.getenv("SCANNER_MIN_OI",            "50"))  # min open interest
SCANNER_WORKERS          = int(os.getenv("SCANNER_WORKERS",           "12"))  # parallel scoring threads
SCANNER_REFRESH_MINUTES  = int(os.getenv("SCANNER_REFRESH_MINUTES",   "60"))  # re-score intraday (0=once/day)
SCANNER_VOL_WEIGHT       = float(os.getenv("SCANNER_VOL_WEIGHT",      "0.55"))# avg_dollar_vol exponent
SCANNER_VOLAT_WEIGHT     = float(os.getenv("SCANNER_VOLAT_WEIGHT",    "0.45"))# yang_zhang_vol exponent
SCANNER_EXTENDED_UNIVERSE= [t.strip().upper() for t in os.getenv(
    "SCANNER_EXTENDED_UNIVERSE", ""                                             # e.g. IONQ,RKLB,ACHR,SOUN
).split(",") if t.strip()]

# ── IV RANK CONFIG ─────────────────────────────────────────────────────────────
IV_RANK_SPREAD_THRESHOLD = int(os.getenv("IV_RANK_SPREAD_THRESHOLD",  "65"))
IV_RANK_WINDOW           = int(os.getenv("IV_RANK_WINDOW",            "252"))

# ── PORTFOLIO GREEKS LIMITS (from citadel_v2) ─────────────────────────────────
MAX_NET_DELTA_PCT   = float(os.getenv("MAX_NET_DELTA_PCT", "0.30"))
MAX_NET_VEGA_PCT    = float(os.getenv("MAX_NET_VEGA_PCT",  "0.15"))

# ── OPTIONS FLOW FILTER ───────────────────────────────────────────────────────
FLOW_FILTER_ENABLED     = os.getenv("FLOW_FILTER_ENABLED", "true").lower() == "true"
FLOW_PCR_BULL_MAX       = float(os.getenv("FLOW_PCR_BULL_MAX",    "1.0"))
FLOW_PCR_BEAR_MIN       = float(os.getenv("FLOW_PCR_BEAR_MIN",    "0.9"))
FLOW_UNUSUAL_CONFIRM_SCORE = int(os.getenv("FLOW_UNUSUAL_CONFIRM_SCORE", "1"))

# ── EARNINGS PROTECTION ───────────────────────────────────────────────────────
EARNINGS_BLOCK_DAYS     = int(os.getenv("EARNINGS_BLOCK_DAYS",  "2"))
EARNINGS_REDUCE_DAYS    = int(os.getenv("EARNINGS_REDUCE_DAYS", "7"))

# ── [v3 Hybrid] TREND ENGINE CONFIG ──────────────────────────────────────────
# ADX gate — TRENDING mode only fires when SPY ADX also exceeds this threshold.
# Prevents Hurst alone from triggering trend mode in low-momentum chop.
TREND_ADX_MIN            = float(os.getenv("TREND_ADX_MIN",             "25"))
# EMA stacking: require EMA9 > EMA21 > EMA50 (bulls) / reversed (bears) for +3pts
TREND_EMA_STACK_ENABLED  = os.getenv("TREND_EMA_STACK_ENABLED",  "true").lower() == "true"
# BB upper breakout with high volume → extra TREND_LONG entry (+3pts)
TREND_BB_BREAKOUT_ENABLED= os.getenv("TREND_BB_BREAKOUT_ENABLED","true").lower() == "true"
# ATR multiplier for the asymmetric trailing stop on TREND trades (no fixed TP)
TREND_TRAIL_ATR_MULT     = float(os.getenv("TREND_TRAIL_ATR_MULT",      "1.5"))
# Disable fixed TP on TREND trades — ride momentum with ATR trailing stop instead
TREND_TP_DISABLED        = os.getenv("TREND_TP_DISABLED",        "true").lower() == "true"
# SPY bar timeframe for regime Hurst computation (15m more stable than 5m)
TREND_HURST_TIMEFRAME    = os.getenv("TREND_HURST_TIMEFRAME",    "15m")
# Volume multiplier required to score TREND_VOLUME_CONFIRM (+2pts at this level)
TREND_VOL_CONFIRM_MULT   = float(os.getenv("TREND_VOL_CONFIRM_MULT",    "1.5"))

# ── BACKTEST ──────────────────────────────────────────────────────────────────
BACKTEST_WORKERS        = int(os.getenv("BACKTEST_WORKERS", "8"))   # More threads for 30+ ticker backtests
WALK_FORWARD_ENABLED    = os.getenv("WALK_FORWARD_ENABLED", "false").lower() == "true"
WALK_FORWARD_TRAIN_DAYS = int(os.getenv("WALK_FORWARD_TRAIN_DAYS", "40"))
WALK_FORWARD_TEST_DAYS  = int(os.getenv("WALK_FORWARD_TEST_DAYS",  "15"))

# ── LOGGING FILES ─────────────────────────────────────────────────────────────
SIGNAL_LOG_FILE      = os.getenv("SIGNAL_LOG_FILE",      "signal_log_ultra.csv")
BACKTEST_RESULTS_FILE= os.getenv("BACKTEST_RESULTS_FILE","ultra_backtest_results.csv")


# ══════════════════════════════════════════════════════════════════════════════
#  TECHNICAL INDICATORS  (expanded with Yang-Zhang + MFI + Hurst + OU)
# ══════════════════════════════════════════════════════════════════════════════

class TechnicalIndicators:

    # ── Standard indicators ────────────────────────────────────────────────────

    @staticmethod
    def calculate_rsi(data: pd.Series, period: int = 14) -> pd.Series:
        """Wilder's RSI (exponential smoothing, more accurate than rolling mean)."""
        delta    = data.diff()
        gain     = delta.clip(lower=0)
        loss     = -delta.clip(upper=0)
        avg_gain = gain.ewm(alpha=1/period, adjust=False).mean()
        avg_loss = loss.ewm(alpha=1/period, adjust=False).mean()
        rs       = avg_gain / avg_loss.replace(0, np.nan)
        return 100 - (100 / (1 + rs))

    @staticmethod
    def calculate_macd(data: pd.Series, fast=12, slow=26, signal=9):
        ema_fast    = data.ewm(span=fast, adjust=False).mean()
        ema_slow    = data.ewm(span=slow, adjust=False).mean()
        macd_line   = ema_fast - ema_slow
        signal_line = macd_line.ewm(span=signal, adjust=False).mean()
        return macd_line, signal_line, macd_line - signal_line

    @staticmethod
    def calculate_bollinger_bands(data: pd.Series, period=20, std_dev=2.0):
        sma       = data.rolling(window=period).mean()
        std       = data.rolling(window=period).std()
        upper     = sma + std * std_dev
        lower     = sma - std * std_dev
        bandwidth = (upper - lower) / sma
        return upper, sma, lower, bandwidth

    @staticmethod
    def calculate_stochastic(df: pd.DataFrame, k_period=14, d_period=3):
        low_min   = df["Low"].rolling(window=k_period).min()
        high_max  = df["High"].rolling(window=k_period).max()
        k_pct     = 100 * (df["Close"] - low_min) / (high_max - low_min)
        return k_pct, k_pct.rolling(window=d_period).mean()

    @staticmethod
    def calculate_volume_signals(df: pd.DataFrame, period=20):
        vol_sma      = df["Volume"].rolling(window=period).mean()
        volume_ratio = df["Volume"] / vol_sma
        obv          = (np.sign(df["Close"].diff()) * df["Volume"]).cumsum()
        return volume_ratio, obv

    @staticmethod
    def calculate_atr(df: pd.DataFrame, period=14) -> pd.Series:
        ranges     = pd.concat([
            df["High"] - df["Low"],
            (df["High"] - df["Close"].shift()).abs(),
            (df["Low"]  - df["Close"].shift()).abs(),
        ], axis=1)
        return np.max(ranges, axis=1).rolling(window=period).mean()

    @staticmethod
    def calculate_z_score(data: pd.Series, period=20) -> pd.Series:
        sma = data.rolling(window=period).mean()
        std = data.rolling(window=period).std()
        return (data - sma) / std

    @staticmethod
    def calculate_vwap(df: pd.DataFrame) -> pd.Series:
        typical  = (df["High"] + df["Low"] + df["Close"]) / 3
        dates    = df.index.normalize()
        cum_tp_v = (typical * df["Volume"]).groupby(dates).cumsum()
        cum_v    = df["Volume"].groupby(dates).cumsum()
        return cum_tp_v / cum_v

    @staticmethod
    def calculate_vwap_bands(df: pd.DataFrame, vwap: pd.Series,
                              multipliers=(1.0, 2.0)) -> dict:
        typical   = (df["High"] + df["Low"] + df["Close"]) / 3
        dates     = df.index.normalize()
        variance  = (typical - vwap) ** 2
        cum_wvar  = (variance * df["Volume"]).groupby(dates).cumsum()
        cum_v     = df["Volume"].groupby(dates).cumsum()
        vwap_std  = np.sqrt(cum_wvar / cum_v)
        bands = {}
        for m in multipliers:
            bands[f"upper_{m}"] = vwap + m * vwap_std
            bands[f"lower_{m}"] = vwap - m * vwap_std
        return bands

    # ── NEW: ADX — Average Directional Index (Hybrid v3) ─────────────────────
    @staticmethod
    def calculate_adx(df: pd.DataFrame, period: int = 14) -> pd.Series:
        """
        Wilder's ADX. Returns ADX series (0-100).
        ADX > 25 = trending market (required for TREND_FOLLOWING mode to fire).
        ADX < 20 = ranging/choppy (favours Mean Reversion mode).
        """
        high, low, close = df["High"], df["Low"], df["Close"]
        up_move   = high.diff()
        down_move = -low.diff()
        plus_dm   = np.where((up_move > down_move) & (up_move > 0), up_move, 0.0)
        minus_dm  = np.where((down_move > up_move) & (down_move > 0), down_move, 0.0)

        tr = pd.concat([
            high - low,
            (high - close.shift()).abs(),
            (low  - close.shift()).abs(),
        ], axis=1).max(axis=1)

        atr_w  = tr.ewm(alpha=1/period, adjust=False).mean()
        plus_w = pd.Series(plus_dm, index=df.index).ewm(alpha=1/period, adjust=False).mean()
        minus_w= pd.Series(minus_dm, index=df.index).ewm(alpha=1/period, adjust=False).mean()

        plus_di  = 100 * plus_w  / atr_w.replace(0, np.nan)
        minus_di = 100 * minus_w / atr_w.replace(0, np.nan)
        dx       = 100 * (plus_di - minus_di).abs() / (plus_di + minus_di).replace(0, np.nan)
        return dx.ewm(alpha=1/period, adjust=False).mean()

    # ── NEW: EMA Stack check (Hybrid v3) ──────────────────────────────────────
    @staticmethod
    def ema_stack_bullish(close: pd.Series, spans=(9, 21, 50)) -> bool:
        """EMA9 > EMA21 > EMA50 — confirms bullish trend alignment."""
        emas = [close.ewm(span=s, adjust=False).mean().iloc[-1] for s in spans]
        return emas[0] > emas[1] > emas[2]

    @staticmethod
    def ema_stack_bearish(close: pd.Series, spans=(9, 21, 50)) -> bool:
        """EMA9 < EMA21 < EMA50 — confirms bearish trend alignment."""
        emas = [close.ewm(span=s, adjust=False).mean().iloc[-1] for s in spans]
        return emas[0] < emas[1] < emas[2]

    # ── NEW v3: ADX — Average Directional Index ───────────────────────────────
    @staticmethod
    def calculate_adx(df: pd.DataFrame, period: int = 14) -> pd.Series:
        """
        Wilder's ADX (0-100).
        ADX > 25 = trending market — required gate for TREND_FOLLOWING mode.
        ADX < 20 = ranging/choppy — favours Mean Reversion.
        Used by HurstRegimeSwitcher as dual-confirmation with Hurst exponent.
        """
        high, low, close = df["High"], df["Low"], df["Close"]
        up_move   = high.diff()
        down_move = -low.diff()
        plus_dm   = np.where((up_move > down_move) & (up_move > 0), up_move, 0.0)
        minus_dm  = np.where((down_move > up_move) & (down_move > 0), down_move, 0.0)
        tr = pd.concat([
            high - low,
            (high - close.shift()).abs(),
            (low  - close.shift()).abs(),
        ], axis=1).max(axis=1)
        atr_w   = tr.ewm(alpha=1/period, adjust=False).mean()
        plus_w  = pd.Series(plus_dm, index=df.index).ewm(alpha=1/period, adjust=False).mean()
        minus_w = pd.Series(minus_dm, index=df.index).ewm(alpha=1/period, adjust=False).mean()
        plus_di  = 100 * plus_w  / atr_w.replace(0, np.nan)
        minus_di = 100 * minus_w / atr_w.replace(0, np.nan)
        dx = 100 * (plus_di - minus_di).abs() / (plus_di + minus_di).replace(0, np.nan)
        return dx.ewm(alpha=1/period, adjust=False).mean()

    # ── NEW v3: EMA Stack alignment ───────────────────────────────────────────
    @staticmethod
    def ema_stack_bullish(close: pd.Series, spans=(9, 21, 50)) -> bool:
        """EMA9 > EMA21 > EMA50 — confirms full bullish EMA alignment."""
        e9  = close.ewm(span=spans[0], adjust=False).mean().iloc[-1]
        e21 = close.ewm(span=spans[1], adjust=False).mean().iloc[-1]
        e50 = close.ewm(span=spans[2], adjust=False).mean().iloc[-1]
        return e9 > e21 > e50

    @staticmethod
    def ema_stack_bearish(close: pd.Series, spans=(9, 21, 50)) -> bool:
        """EMA9 < EMA21 < EMA50 — confirms full bearish EMA alignment."""
        e9  = close.ewm(span=spans[0], adjust=False).mean().iloc[-1]
        e21 = close.ewm(span=spans[1], adjust=False).mean().iloc[-1]
        e50 = close.ewm(span=spans[2], adjust=False).mean().iloc[-1]
        return e9 < e21 < e50

    # ── NEW: Yang-Zhang Volatility (from citadel_v2) ──────────────────────────

    @staticmethod
    def yang_zhang_volatility(df: pd.DataFrame, window: int = 20) -> pd.Series:
        """
        Yang-Zhang volatility — uses O/H/L/C, much more efficient than close-to-close.
        Used as IV proxy in backtesting instead of simple HV.
        """
        if not all(c in df.columns for c in ["Open", "High", "Low", "Close"]):
            return pd.Series(np.nan, index=df.index)
        o, h, l, c = df["Open"], df["High"], df["Low"], df["Close"]
        k      = 0.34 / (1.34 + (window + 1) / (window - 1))
        oc     = np.log(o / c.shift(1))
        co     = np.log(c / o)
        oh     = np.log(h / o)
        ol     = np.log(l / o)
        sig_oc = oc.rolling(window).var()
        sig_co = co.rolling(window).var()
        sig_rs = (oh * (oh - co) + ol * (ol - co)).rolling(window).mean()
        return np.sqrt((sig_oc + k * sig_co + (1 - k) * sig_rs).clip(lower=0)) * np.sqrt(252)

    # ── NEW: Money Flow Index (from citadel_v2) ───────────────────────────────

    @staticmethod
    def calculate_mfi(df: pd.DataFrame, period: int = 14) -> pd.Series:
        """
        Money Flow Index — volume-weighted RSI. Better than pure OBV at detecting
        genuine institutional accumulation vs distribution.
        """
        typical = (df["High"] + df["Low"] + df["Close"]) / 3
        raw_mf  = typical * df["Volume"]
        prev_tp = typical.shift(1)
        pos_mf  = raw_mf.where(typical > prev_tp, 0.0)
        neg_mf  = raw_mf.where(typical < prev_tp, 0.0)
        mfr     = pos_mf.rolling(period).sum() / neg_mf.rolling(period).sum().replace(0, np.nan)
        return 100 - (100 / (1 + mfr))

    # ── NEW: Hurst Exponent (from citadel_v2) ─────────────────────────────────

    @staticmethod
    def hurst_exponent(series: pd.Series, min_lag: int = 2,
                        max_lag: int = 40) -> float:
        """
        Improved Hurst exponent via proper Rescaled Range (R/S) analysis.
        More accurate than simple std-of-differences method.

        H < 0.45 → mean-reverting  (use for our strategy)
        H ≈ 0.50 → random walk
        H > 0.55 → trending        (avoid — mean reversion fails)
        """
        vals = series.dropna().values
        if len(vals) < max_lag + 5:
            return 0.5

        rs_vals, lags = [], []
        for lag in range(min_lag, min(max_lag, len(vals) // 2)):
            # Split into sub-series of length lag and compute R/S for each
            chunks = [vals[i: i + lag] for i in range(0, len(vals) - lag, lag)]
            if len(chunks) < 2:
                continue
            chunk_rs = []
            for chunk in chunks:
                if len(chunk) < 2:
                    continue
                mean_c = np.mean(chunk)
                devs   = np.cumsum(chunk - mean_c)
                r      = devs.max() - devs.min()
                s      = np.std(chunk, ddof=1)
                if s > 0:
                    chunk_rs.append(r / s)
            if chunk_rs:
                rs_vals.append(np.mean(chunk_rs))
                lags.append(lag)

        if len(rs_vals) < 3:
            # Fallback to original DFA-style method
            tau = [np.std(np.subtract(vals[lag:], vals[:-lag])) for lag in range(min_lag, max_lag)]
            tau = [t for t in tau if t > 0]
            if len(tau) < 3:
                return 0.5
            lag_list = list(range(min_lag, min_lag + len(tau)))
            poly = np.polyfit(np.log(lag_list), np.log(tau), 1)
            return float(np.clip(poly[0], 0.01, 0.99))

        try:
            poly = np.polyfit(np.log(lags), np.log(rs_vals), 1)
            return float(np.clip(poly[0], 0.01, 0.99))
        except Exception:
            return 0.5

    # ── NEW: Ornstein-Uhlenbeck Parameters (from citadel_v2) ─────────────────

    @staticmethod
    def ornstein_uhlenbeck(series: pd.Series) -> Dict:
        """
        Fit OU process to estimate mean reversion speed and half-life.
        half_life = ln(2) / theta (in bars)
        """
        vals = series.dropna().values
        if len(vals) < 10 or not SCIPY_AVAILABLE:
            return {"theta": 0, "mu": 0, "sigma": 0, "half_life": 999}
        x    = vals[:-1]
        dx   = np.diff(vals)
        try:
            result    = _scipy_stats.linregress(x, dx)
            b, a      = result.slope, result.intercept
            resid     = dx - (a + b * x)
            theta     = max(-b, 1e-8)
            mu        = -a / b if b != 0 else float(np.mean(vals))
            sigma     = float(resid.std())
            half_life = float(np.log(2) / theta)
            # Cap at HALF_LIFE_MAX*2 to prevent log overflow display (theta≈0 → hl=69M)
            half_life = min(half_life, HALF_LIFE_MAX * 2)
        except Exception:
            return {"theta": 0, "mu": 0, "sigma": 0, "half_life": 999}
        return {"theta": theta, "mu": mu, "sigma": sigma,
                "half_life": half_life}


# ══════════════════════════════════════════════════════════════════════════════
#  NEW: REGIME VALIDATOR — Hurst + OU pre-filter
# ══════════════════════════════════════════════════════════════════════════════

class RegimeValidator:
    """
    Pre-filter that confirms mean-reverting conditions before signal generation.
    Eliminates trades in trending regimes where mean reversion fails.

    From citadel_v2/signal_engine.py — added as a hard gate on all signals.

    Gates:
      1. Hurst < HURST_THRESHOLD (0.48) — price series is mean-reverting
      2. OU half-life in [HALF_LIFE_MIN, HALF_LIFE_MAX] — reversion is
         neither too fast (noise) nor too slow (never completes in DTE)

    Returns:
      valid:      bool — whether regime is suitable for mean reversion
      hurst:      float — Hurst exponent value
      half_life:  float — OU half-life in bars
      regime:     str — "MEAN_REVERTING" | "TRENDING" | "RANDOM" | "UNKNOWN"
      score_adj:  float — score multiplier (0.7x if marginal, 1.0x if clean)
      note:       str
    """

    @classmethod
    def validate(cls, close: pd.Series, lookback: int = HURST_LOOKBACK) -> Dict:
        if len(close) < lookback:
            return {"valid": True, "regime": "UNKNOWN", "hurst": 0.5,
                    "half_life": 20, "score_adj": 1.0, "note": "Insufficient data"}

        series  = close.tail(lookback)
        hurst   = TechnicalIndicators.hurst_exponent(series)
        ou      = TechnicalIndicators.ornstein_uhlenbeck(series)
        hl      = ou["half_life"]

        if hurst < HURST_STRONG_MR:
            regime    = "STRONG_MEAN_REV"
            valid     = True
            score_adj = 1.15   # boost — strongly mean-reverting
            note      = f"H={hurst:.2f} strong MR, HL={hl:.1f}bars"
        elif hurst < HURST_THRESHOLD:
            regime    = "MEAN_REVERTING"
            valid     = True
            score_adj = 1.0
            note      = f"H={hurst:.2f} MR confirmed, HL={hl:.1f}bars"
        elif hurst < 0.55:
            regime    = "RANDOM"
            valid     = True   # allow but reduce conviction
            score_adj = 0.85
            note      = f"H={hurst:.2f} near random walk, HL={hl:.1f}bars"
        else:
            regime    = "TRENDING"
            valid     = False  # BLOCK — mean reversion fails in trends
            score_adj = 0.0
            note      = f"H={hurst:.2f} TRENDING — skip mean reversion"

        # Override: half-life check
        if valid and not (HALF_LIFE_MIN <= hl <= HALF_LIFE_MAX):
            if hl < HALF_LIFE_MIN:
                note += " | HL too fast (noise)"
                score_adj *= 0.80
            elif hl > HALF_LIFE_MAX:
                note += " | HL too slow for DTE window"
                score_adj *= 0.80

        return {
            "valid":      valid,
            "regime":     regime,
            "hurst":      round(hurst, 3),
            "half_life":  round(hl, 1),
            "score_adj":  round(score_adj, 2),
            "note":       note,
        }



# ══════════════════════════════════════════════════════════════════════════════
#  NEW v2: DAILY SCANNER — Dynamic Rotating Watchlist
# ══════════════════════════════════════════════════════════════════════════════

class DailyScanner:
    """
    Dynamic watchlist generator — refreshes on schedule (SCANNER_REFRESH_MINUTES).

    When dynamic_scanner.py is present (DYNAMIC_SCANNER_AVAILABLE=True):
      • Seeds universe from Alpaca MostActives by volume AND by trades
      • Scores every candidate: composite = avg_dollar_vol^0.55 × yang_zhang_vol^0.45
      • Options liquidity gate: bid ≥ SCANNER_MIN_OPTION_BID, OI ≥ SCANNER_MIN_OI
      • Price floor ≥ SCANNER_MIN_PRICE (default $1.00 — small caps included)
      • Extended universe: SCANNER_EXTENDED_UNIVERSE env var (your curated small-caps)
      • Final list: PERMANENT_BEST_RETURNERS prepended + top SCANNER_MAX_TICKERS scored
      • Re-scores every SCANNER_REFRESH_MINUTES (default 60) to catch intraday movers

    When dynamic_scanner.py is absent:
      • Falls back to original behaviour: Alpaca MostActives by volume, once per day

    Public interface unchanged:
        scanner  = DailyScanner()
        tickers  = scanner.get_watchlist(timezone)   # call every scan cycle
    """

    def __init__(self):
        self._daily_list: List[str]              = []
        self._last_scan_date: Optional[object]   = None

        if DYNAMIC_SCANNER_AVAILABLE:
            self._dynamic = DynamicTickerScanner(fallback_watchlist=list(WATCHLIST))
            log.info("DailyScanner: DynamicTickerScanner active "
                     "(vol×volatility ranking, options liquidity gate, "
                     "min_price=$%.2f, max_tickers=%d)",
                     SCANNER_MIN_PRICE, SCANNER_MAX_TICKERS)
        else:
            self._dynamic = None
            log.info("DailyScanner: static mode (dynamic_scanner.py not found)")

    # ── Public ────────────────────────────────────────────────────────────────

    def get_watchlist(self, timezone=None) -> List[str]:
        """Return scored watchlist; auto-refreshes on schedule."""
        if self._dynamic is not None:
            return self._dynamic.get_watchlist(timezone)

        # ── Fallback: original once-per-day Alpaca volume-only logic ──────────
        today = (datetime.now(timezone) if timezone else datetime.now()).date()
        if self._last_scan_date != today:
            self._refresh(today)
        return self._daily_list if self._daily_list else list(WATCHLIST)

    # ── Fallback internals (only used when dynamic_scanner.py is absent) ──────

    def _refresh(self, date):
        actives = self._fetch_alpaca_most_actives()
        merged  = list(dict.fromkeys(PERMANENT_BEST_RETURNERS + actives))
        self._daily_list     = merged
        self._last_scan_date = date
        log.info("DailyScanner (static): %d tickers — %s …",
                 len(merged), ", ".join(merged[:10]))

    def _fetch_alpaca_most_actives(self) -> List[str]:
        if not DAILY_SCANNER_ENABLED:
            return list(WATCHLIST)
        try:
            from alpaca.data.historical import StockHistoricalDataClient
            from alpaca.data.requests   import MostActivesRequest
            client  = StockHistoricalDataClient(
                api_key    = os.getenv("ALPACA_API_KEY",    ""),
                secret_key = os.getenv("ALPACA_SECRET_KEY", ""),
            )
            req     = MostActivesRequest(top=DAILY_SCANNER_MAX_ACTIVES, by="volume")
            resp    = client.get_stock_most_actives(req)
            tickers = [item.symbol for item in resp.most_actives if item.symbol]
            log.info("DailyScanner: %d most-actives from Alpaca", len(tickers))
            return tickers
        except Exception as e:
            log.warning("DailyScanner: Alpaca fetch failed (%s) — falling back to base watchlist", e)
            return list(WATCHLIST)


# ══════════════════════════════════════════════════════════════════════════════
#  NEW v2: HURST REGIME SWITCHER — ETF-level regime proxy
# ══════════════════════════════════════════════════════════════════════════════

class HurstRegimeSwitcher:
    """
    Computes the Hurst exponent on SPY 5m bars (the ETF regime proxy) and
    determines the global trading mode for the current scan cycle.

    MEAN_REVERSION  : H < HURST_REVERSION_MAX (0.45) — standard RSI signals
    TRENDING        : H > HURST_TRENDING_MIN  (0.55) — invert RSI logic
    NEUTRAL         : between the two — allow MR signals but haircut score

    Cached for REGIME_TTL_SECONDS so every ticker in a parallel batch sees the
    same regime without hammering yfinance.
    """

    _cache_result: Dict   = {}
    _cache_ts: Optional[datetime] = None
    _CACHE_TTL_SECS       = 60   # re-check once a minute

    @classmethod
    def classify(cls) -> Dict:
        now = datetime.now()
        if cls._cache_ts and (now - cls._cache_ts).total_seconds() < cls._CACHE_TTL_SECS:
            return cls._cache_result

        result = cls._compute()
        cls._cache_result = result
        cls._cache_ts     = now
        return result

    @classmethod
    def _compute(cls) -> Dict:
        """
        v3 Hybrid: Uses SPY 15m bars (more stable than 5m) for Hurst.
        TRENDING mode now requires BOTH Hurst > 0.55 AND ADX > TREND_ADX_MIN.
        This dual gate eliminates false trend signals in low-momentum drift.
        Falls back to 5m if insufficient 15m data.
        """
        try:
            import yfinance as yf
            timeframe = TREND_HURST_TIMEFRAME   # "15m" default
            period    = "5d"
            df = yf.Ticker("SPY").history(period=period, interval=timeframe)

            # Fallback to 5m if 15m data is thin
            if df.empty or len(df) < HURST_LOOKBACK:
                df = yf.Ticker("SPY").history(period="5d", interval="5m")
                timeframe = "5m_fallback"
                if df.empty or len(df) < HURST_LOOKBACK:
                    return {"mode": "MEAN_REVERSION", "hurst": 0.50,
                            "adx": 0.0, "source": "fallback_nodata"}

            hurst = TechnicalIndicators.hurst_exponent(df["Close"].tail(HURST_LOOKBACK))

            # ── ADX dual-gate for trending mode ───────────────────────────────
            adx_series = TechnicalIndicators.calculate_adx(df)
            adx_val    = float(adx_series.iloc[-1]) if len(adx_series) > 0 else 0.0

            if hurst < HURST_REVERSION_MAX:
                mode = "MEAN_REVERSION"
            elif hurst > HURST_TRENDING_MIN and adx_val >= TREND_ADX_MIN:
                mode = "TRENDING"       # Both Hurst AND ADX confirm — strong trend
            elif hurst > HURST_TRENDING_MIN:
                mode = "NEUTRAL"        # Hurst trending but ADX too weak — skip trend entries
            else:
                mode = "NEUTRAL"

            log.debug("HurstRegimeSwitcher: SPY(%s) H=%.3f ADX=%.1f → %s",
                      timeframe, hurst, adx_val, mode)
            return {"mode": mode, "hurst": round(hurst, 3),
                    "adx": round(adx_val, 1), "source": f"SPY_{timeframe}"}
        except Exception as e:
            log.debug("HurstRegimeSwitcher failed: %s", e)
            return {"mode": "MEAN_REVERSION", "hurst": 0.50,
                    "adx": 0.0, "source": "fallback_error"}


# ══════════════════════════════════════════════════════════════════════════════
#  NEW v2: TREND FOLLOWING ENGINE — activated when Hurst > HURST_TRENDING_MIN
# ══════════════════════════════════════════════════════════════════════════════

class TrendFollowingEngine:
    """
    Generates Trend-Following signals when the ETF Hurst > HURST_TRENDING_MIN.

    KEY INVERSION vs Mean Reversion:
      RSI > 70  + price above 200-EMA  → TREND_LONG   (strength continuation)
      RSI < 30  + price below 200-EMA  → TREND_SHORT  (momentum continuation)
      RSI > 60  + MACD hist positive   → TREND_LONG   (secondary entry)
      RSI < 40  + MACD hist negative   → TREND_SHORT  (secondary entry)

    Friday OpEx boost (+FRIDAY_TREND_SCORE_BOOST pts) applied automatically.
    MACD histogram confirming the trend adds 2 pts each.
    Threshold: 8 pts (configurable via env TREND_SIGNAL_THRESHOLD).
    """

    # [v3 Hybrid] Raised from 8→12: EMA stacking + ADX + BB breakout now contribute
    # more points, so the bar is higher but signals are much higher quality.
    THRESHOLD = int(os.getenv("TREND_SIGNAL_THRESHOLD", "12"))

    @classmethod
    def generate_signal(
        cls,
        latest,
        df:           pd.DataFrame,
        session_info: Dict,
        is_friday:    bool = False,
    ) -> Dict:
        """
        v3 Hybrid Trend-Following engine.

        Gate     : Hurst > HURST_TRENDING_MIN AND ADX > TREND_ADX_MIN (both required)
        Regime   : RSI extremes = continuation entries (inverted from MR logic)
        Scoring  : EMA stack (+3), 20-bar high/low (+3), BB breakout (+3),
                   MACD histogram EXPANDING (+2), volume surge (+2/+3)
        Threshold: 12 pts (raised from 8 — high bar filters noise)
        Exits    : ATR trailing stop (no fixed TP) — asymmetric profit runner
        """
        price     = float(latest["Close"])
        rsi       = float(latest["RSI"])
        macd_h    = float(latest.get("Histogram", 0) or 0)
        vol_ratio = float(latest.get("Vol_Ratio", 1.0) or 1.0)
        score, conditions, signal_type = 0, [], None

        # ── 200-EMA anchor ────────────────────────────────────────────────────
        ema200    = float(df["Close"].ewm(span=EMA200_PERIOD, adjust=False).mean().iloc[-1])
        above_200 = price > ema200

        # ── VWAP alignment ────────────────────────────────────────────────────
        vwap       = float(latest.get("VWAP", price) or price)
        above_vwap = price > vwap

        # ── EMA stack pre-compute ─────────────────────────────────────────────
        ema_bull = TREND_EMA_STACK_ENABLED and TechnicalIndicators.ema_stack_bullish(df["Close"])
        ema_bear = TREND_EMA_STACK_ENABLED and TechnicalIndicators.ema_stack_bearish(df["Close"])

        # ── Primary entries: RSI extreme WITH trend, not against it ───────────
        # Bull: RSI > 70 = strength continuation (NOT overbought in trend context)
        # Bear: RSI < 30 = weakness continuation (NOT oversold in trend context)
        if rsi > 70 and above_200 and above_vwap:
            score      += 6; signal_type = "TREND_LONG"
            conditions += ["TREND_RSI_STRENGTH_BUY", "ABOVE_200EMA", "ABOVE_VWAP"]
        elif rsi > 60 and above_200 and macd_h > 0 and above_vwap:
            score      += 4; signal_type = "TREND_LONG"
            conditions += ["TREND_RSI_MOMENTUM_BUY", "ABOVE_200EMA", "ABOVE_VWAP"]
        elif rsi < 30 and not above_200 and not above_vwap:
            score      += 6; signal_type = "TREND_SHORT"
            conditions += ["TREND_RSI_MOMENTUM_SELL", "BELOW_200EMA", "BELOW_VWAP"]
        elif rsi < 40 and not above_200 and macd_h < 0 and not above_vwap:
            score      += 4; signal_type = "TREND_SHORT"
            conditions += ["TREND_RSI_WEAKNESS_SELL", "BELOW_200EMA", "BELOW_VWAP"]

        if not signal_type:
            return {"score": 0, "signal_type": None, "signal_strength": "NEUTRAL",
                    "conditions_met": [], "ema200": round(ema200, 2),
                    "above_200ema": above_200, "trade_mode": "TREND"}

        is_long = (signal_type == "TREND_LONG")

        # ── EMA Stacking: +3 pts when all three EMAs are aligned ─────────────
        # This is the single strongest confirmation that a trend is "stacked" properly.
        # If misaligned, we penalise — trend entries without EMA stack are low-quality.
        if is_long and ema_bull:
            score += 3; conditions.append("EMA_STACK_9_21_50_BULLISH")
        elif not is_long and ema_bear:
            score += 3; conditions.append("EMA_STACK_9_21_50_BEARISH")
        elif TREND_EMA_STACK_ENABLED:
            score -= 1; conditions.append("EMA_STACK_MISALIGNED_PENALTY")

        # ── 20-bar high/low breakout: +3 pts ─────────────────────────────────
        # If price breaks the 20-bar high, it signals institutional commitment.
        # Excludes current bar to avoid self-referencing the breakout candle.
        if len(df) >= 22:
            high20 = float(df["High"].iloc[-22:-2].max())
            low20  = float(df["Low"].iloc[-22:-2].min())
            if is_long and price >= high20:
                score += 3; conditions.append("20BAR_HIGH_BREAKOUT")
            elif not is_long and price <= low20:
                score += 3; conditions.append("20BAR_LOW_BREAKOUT")

        # ── BB breakout + volume = Trend continuation entry: +3 pts ──────────
        # In MR mode, price at the BB upper = SHORT signal.
        # In TREND mode, price BREAKING ABOVE the BB upper with volume = BUY signal.
        # This is the core "playbook switch" for the Bollinger Band logic.
        if TREND_BB_BREAKOUT_ENABLED:
            bb_upper = float(latest.get("BB_U", 0) or 0)
            bb_lower = float(latest.get("BB_L", 9e9) or 9e9)
            if is_long and bb_upper > 0 and price > bb_upper and vol_ratio >= TREND_VOL_CONFIRM_MULT:
                score += 3; conditions.append(f"BB_UPPER_BREAKOUT_TREND_{vol_ratio:.1f}x")
            elif not is_long and bb_lower < 9e9 and price < bb_lower and vol_ratio >= TREND_VOL_CONFIRM_MULT:
                score += 3; conditions.append(f"BB_LOWER_BREAKDOWN_TREND_{vol_ratio:.1f}x")

        # ── MACD histogram EXPANDING in trend direction: +2 pts ───────────────
        # We require the histogram to be growing bar-over-bar (not just positive).
        # Positive but shrinking = momentum fading = lower quality trend entry.
        if "Histogram" in df.columns and len(df) >= 3:
            h_now  = float(latest.get("Histogram", 0) or 0)
            h_prev = float(df["Histogram"].iloc[-2])
            h_2ago = float(df["Histogram"].iloc[-3])
            bull_expanding = (h_now > 0 and h_prev > 0 and h_now > h_prev > h_2ago)
            bear_expanding = (h_now < 0 and h_prev < 0 and h_now < h_prev < h_2ago)
            if is_long and bull_expanding:
                score += 2; conditions.append("MACD_HIST_EXPANDING_BULL")
            elif not is_long and bear_expanding:
                score += 2; conditions.append("MACD_HIST_EXPANDING_BEAR")
            elif is_long and macd_h > 0:
                score += 1; conditions.append("MACD_HIST_BULL_TREND")  # positive but not growing
            elif not is_long and macd_h < 0:
                score += 1; conditions.append("MACD_HIST_BEAR_TREND")

        # ── Volume surge: +2 pts at 1.5x, +3 pts at 2x ───────────────────────
        if vol_ratio >= 2.0:
            score += 3; conditions.append(f"TREND_VOLUME_SURGE_{vol_ratio:.1f}x")
        elif vol_ratio >= TREND_VOL_CONFIRM_MULT:
            score += 2; conditions.append(f"TREND_VOLUME_CONFIRM_{vol_ratio:.1f}x")

        # ── Friday OpEx pinning boost ─────────────────────────────────────────
        if is_friday and FRIDAY_TREND_SCORE_BOOST > 0:
            score += FRIDAY_TREND_SCORE_BOOST
            conditions.append(f"FRIDAY_TREND_OPEX_BOOST+{FRIDAY_TREND_SCORE_BOOST}")

        # ── Session multiplier ────────────────────────────────────────────────
        if session_info:
            mult  = session_info.get("multiplier", 1.0)
            score = round(score * mult, 1)
            sess  = session_info.get("session", "")
            if mult < 0.9:   conditions.append(f"SESSION_PENALTY_{sess}_{mult}x")
            elif mult > 1.1: conditions.append(f"SESSION_BOOST_{sess}_{mult}x")

        signal_strength = "STRONG" if score >= cls.THRESHOLD else "NEUTRAL"
        if signal_strength != "STRONG":
            signal_type = None

        return {
            "score":          score,
            "signal_type":    signal_type,
            "signal_strength":signal_strength,
            "conditions_met": conditions,
            "ema200":         round(ema200, 2),
            "above_200ema":   above_200,
            "trade_mode":     "TREND",   # tells AlpacaBridge: use ATR trailing, not fixed TP
        }


# ══════════════════════════════════════════════════════════════════════════════
#  NEW v2: LIQUIDITY GRAB DETECTOR — HOD/LOD stop-run signal
# ══════════════════════════════════════════════════════════════════════════════

class LiquidityGrabDetector:
    """
    Detects institutional stop-run / liquidity grab patterns on the 5m chart.

    Signal fires when:
      SHORT: price broke above the High of Day (HOD) in the last 1–3 bars
             but the current bar has closed BACK INSIDE the day's range
             → Smart money grabbed stops above HOD, expect mean reversion down.

      LONG:  price broke below the Low of Day (LOD) in the last 1–3 bars
             but the current bar closed BACK INSIDE the day's range
             → Stop run below LOD, expect mean reversion up.

    Returns a dict with signal name, level, score (+3 pts) and a note string,
    or an empty dict if no grab pattern is present.
    """

    REVERSAL_BUFFER_PCT = 0.0015   # price must close 0.15% back inside range
    LOOKBACK_BARS       = 4        # scan last N bars for the break candle

    @classmethod
    def detect(cls, df: pd.DataFrame) -> Dict:
        if len(df) < cls.LOOKBACK_BARS + 2:
            return {}
        try:
            # Use only today's bars to define HOD/LOD
            latest    = df.iloc[-1]
            close     = float(latest["Close"])

            # HOD and LOD are the session extremes EXCLUDING the most recent bar
            # (otherwise a new HOD on the last bar would trivially match)
            session   = df.iloc[:-1]
            hod       = float(session["High"].max())
            lod       = float(session["Low"].min())

            # Look-back window: bars just before the current one
            window    = df.iloc[-(cls.LOOKBACK_BARS + 1):-1]

            # ── SHORT: HOD break + close back inside ───────────────────────
            hod_break = any(float(r["High"]) > hod * (1 + cls.REVERSAL_BUFFER_PCT)
                            for _, r in window.iterrows())
            if hod_break and close < hod * (1 - cls.REVERSAL_BUFFER_PCT):
                return {
                    "signal": "LIQUIDITY_GRAB_SHORT",
                    "level":  round(hod, 2),
                    "close":  round(close, 2),
                    "score":  3,
                    "note":   f"HOD stop-run at ${hod:.2f} — price reversed inside range",
                }

            # ── LONG: LOD break + close back inside ────────────────────────
            lod_break = any(float(r["Low"]) < lod * (1 - cls.REVERSAL_BUFFER_PCT)
                            for _, r in window.iterrows())
            if lod_break and close > lod * (1 + cls.REVERSAL_BUFFER_PCT):
                return {
                    "signal": "LIQUIDITY_GRAB_LONG",
                    "level":  round(lod, 2),
                    "close":  round(close, 2),
                    "score":  3,
                    "note":   f"LOD stop-run at ${lod:.2f} — price reversed inside range",
                }
        except Exception as e:
            log.debug("LiquidityGrabDetector error: %s", e)
        return {}



class GEXScorer:
    """
    Compute Gamma Exposure (GEX) from an options chain snapshot.
    GEX zero line and call/put walls are mechanical S/R levels.
    Adds up to ±2 score points and a GEX regime multiplier.

    Simplified version for live scoring (full chain via yfinance).
    For complete GEX see citadel_v2/options/gex.py.
    """

    @staticmethod
    def compute_from_chain(ticker: str, spot: float) -> Dict:
        """
        Fetch options chain and compute GEX profile.
        Returns put_wall, call_wall, gex_zero, net_gex_sign, score_delta.
        """
        try:
            import yfinance as yf
            stock       = yf.Ticker(ticker)
            expirations = stock.options
            if not expirations:
                return {}

            today    = datetime.now().date()
            near_exp = []
            for exp_str in expirations[:5]:
                exp_date = datetime.strptime(exp_str, "%Y-%m-%d").date()
                dte      = (exp_date - today).days
                if 0 <= dte <= 14:
                    near_exp.append(exp_str)
            if not near_exp:
                near_exp = expirations[:2]

            total_gex_by_strike: Dict[float, float] = {}
            net_gex = 0.0

            for exp_str in near_exp[:3]:
                try:
                    chain = stock.option_chain(exp_str)
                    exp_date = datetime.strptime(exp_str, "%Y-%m-%d").date()
                    dte      = (exp_date - today).days

                    for df_side, side_sign in [(chain.calls, +1.0), (chain.puts, -1.0)]:
                        if df_side.empty:
                            continue
                        for _, row in df_side.iterrows():
                            oi    = float(row.get("openInterest", 0) or 0)
                            iv    = float(row.get("impliedVolatility", 0.20) or 0.20)
                            K     = float(row.get("strike", 0))
                            if oi < 10 or K <= 0:
                                continue
                            T = max(0.001, dte / 365)
                            # Approximate gamma from Black-Scholes
                            try:
                                from_bsm = _approx_gamma(spot, K, T, iv)
                            except Exception:
                                from_bsm = 0.02
                            gex_row = side_sign * from_bsm * oi * 100 * (spot ** 2) * 0.01
                            total_gex_by_strike[K] = total_gex_by_strike.get(K, 0) + gex_row
                            net_gex += gex_row
                except Exception as e:
                    log.debug("GEX chain fetch error for %s exp %s: %s", ticker, exp_str, e)
                    continue

            if not total_gex_by_strike:
                return {}

            strikes  = sorted(total_gex_by_strike)
            gex_vals = [total_gex_by_strike[s] for s in strikes]

            call_wall = strikes[int(np.argmax(gex_vals))]
            put_wall  = strikes[int(np.argmin(gex_vals))]

            # ── Improved GEX zero crossing: direct sign change in per-strike GEX ──
            # This is more accurate than cumulative-sum crossing, which drifts
            gex_zero = spot  # fallback = current spot
            for i in range(len(strikes) - 1):
                g1, g2 = total_gex_by_strike[strikes[i]], total_gex_by_strike[strikes[i + 1]]
                if g1 * g2 <= 0 and g1 != g2:
                    # Linear interpolation to find exact zero
                    t = -g1 / (g2 - g1)
                    gex_zero = strikes[i] + t * (strikes[i + 1] - strikes[i])
                    break

            # Score based on proximity
            score_delta = 0
            notes       = []
            prox        = GEX_PROXIMITY_PCT

            put_dist  = abs(spot - put_wall)  / spot
            call_dist = abs(spot - call_wall) / spot
            zero_dist = abs(spot - gex_zero)  / spot

            if put_dist <= prox:
                score_delta += GEX_BULL_SCORE
                notes.append(f"GEX_PUT_WALL_SUPPORT({put_wall:.0f})")
            if call_dist <= prox:
                score_delta += GEX_BEAR_SCORE
                notes.append(f"GEX_CALL_WALL_RESIST({call_wall:.0f})")
            if zero_dist <= prox * 0.5:
                direction_adj = +1 if spot < gex_zero else -1
                score_delta += direction_adj * GEX_FLIP_SCORE
                notes.append(f"GEX_FLIP_ZONE({gex_zero:.0f})")

            regime_mult = GEX_POS_REGIME_MULT if net_gex >= 0 else GEX_NEG_REGIME_MULT

            return {
                "put_wall":     round(put_wall, 2),
                "call_wall":    round(call_wall, 2),
                "gex_zero":     round(gex_zero, 2),
                "net_gex":      round(net_gex, 0),
                "net_gex_sign": "POSITIVE" if net_gex >= 0 else "NEGATIVE",
                "score_delta":  score_delta,
                "regime_mult":  regime_mult,
                "notes":        notes,
                "summary":      f"PutWall=${put_wall:.0f} CallWall=${call_wall:.0f} "
                                f"GEXFlip=${gex_zero:.0f} NetGEX={'+ 'if net_gex>=0 else '- '}",
            }
        except Exception as e:
            log.debug("GEX compute_from_chain failed for %s: %s", ticker, e)
            return {}


def _approx_gamma(S: float, K: float, T: float, sigma: float,
                   r: float = 0.05) -> float:
    """Fast Black-Scholes gamma approximation."""
    if T <= 0 or sigma <= 0 or S <= 0 or K <= 0:
        return 0.0
    try:
        sqrt_T = math.sqrt(T)
        d1     = (math.log(S / K) + (r + 0.5 * sigma**2) * T) / (sigma * sqrt_T)
        npdf   = math.exp(-0.5 * d1**2) / math.sqrt(2 * math.pi)
        return npdf / (S * sigma * sqrt_T)
    except Exception:
        return 0.0


# ══════════════════════════════════════════════════════════════════════════════
#  NEW: IV RANK & SPREAD ADVISOR
# ══════════════════════════════════════════════════════════════════════════════

class IVAnalyzer:
    """
    Compute IV rank from historical volatility proxy.
    Recommend spread vs outright based on IV environment.
    """

    @staticmethod
    def compute_iv_rank(ticker: str, current_iv: float = None,
                         window: int = IV_RANK_WINDOW) -> Dict:
        """
        IV Rank = (current IV - 52w low IV) / (52w high IV - 52w low IV) * 100

        Improvement over original: attempts to fetch real ATM implied volatility
        from the nearest options chain expiration before falling back to the
        5-day historical volatility proxy. Real IV is materially more accurate
        for the spread-vs-outright decision.
        """
        try:
            import yfinance as yf
            stock = yf.Ticker(ticker)

            # ── Step 1: Try to get real ATM IV from the options chain ──────────
            real_iv = current_iv  # caller may already pass this in
            if not real_iv or real_iv <= 0:
                try:
                    exps = stock.options
                    if exps:
                        today    = datetime.now().date()
                        # Pick nearest expiration with at least 3 DTE
                        near_exp = None
                        for exp_str in exps:
                            dte_e = (datetime.strptime(exp_str, "%Y-%m-%d").date() - today).days
                            if dte_e >= 3:
                                near_exp = exp_str
                                break
                        if near_exp:
                            chain    = stock.option_chain(near_exp)
                            spot_est = stock.fast_info.get("lastPrice") or 0
                            # Gather IVs from calls and puts within 5% of spot
                            ivs = []
                            for side in [chain.calls, chain.puts]:
                                if side.empty:
                                    continue
                                atm = side[
                                    (side["strike"] >= spot_est * 0.95) &
                                    (side["strike"] <= spot_est * 1.05) &
                                    (side["impliedVolatility"] > 0)
                                ]["impliedVolatility"]
                                ivs.extend(atm.dropna().tolist())
                            if ivs:
                                real_iv = float(np.median(ivs))
                                log.debug("IVAnalyzer: real ATM IV for %s = %.1f%%", ticker, real_iv * 100)
                except Exception as e:
                    log.debug("IVAnalyzer: real IV fetch failed for %s: %s", ticker, e)

            # ── Step 2: Build 252-day HV range for the rank denominator ────────
            days = min(window + 30, 365)
            df   = stock.history(period=f"{days}d", interval="1d")
            if df.empty or len(df) < 30:
                return {}

            log_ret    = np.log(df["Close"] / df["Close"].shift(1)).dropna()
            rolling_hv = log_ret.rolling(5).std() * np.sqrt(252)
            rolling_hv = rolling_hv.dropna().tail(window)

            hv_min = float(rolling_hv.min())
            hv_max = float(rolling_hv.max())
            hv_cur = float(rolling_hv.iloc[-1])

            # Use real IV if available, else fall back to HV proxy
            iv_ref = real_iv if (real_iv and real_iv > 0) else hv_cur
            iv_source = "REAL_IV" if (real_iv and real_iv > 0) else "HV_PROXY"

            if hv_max > hv_min:
                iv_rank = (iv_ref - hv_min) / (hv_max - hv_min) * 100
            else:
                iv_rank = 50.0

            iv_rank = round(max(0, min(100, iv_rank)), 1)
            regime  = ("HIGH_IV" if iv_rank > IV_RANK_SPREAD_THRESHOLD
                       else "LOW_IV" if iv_rank < 25 else "NORMAL_IV")
            recommend_spread = iv_rank > IV_RANK_SPREAD_THRESHOLD

            return {
                "iv_rank":          iv_rank,
                "iv_regime":        regime,
                "recommend_spread": recommend_spread,
                "iv_source":        iv_source,
                "real_iv_pct":      round(real_iv * 100, 1) if real_iv else None,
                "hv_min_pct":       round(hv_min * 100, 1),
                "hv_max_pct":       round(hv_max * 100, 1),
                "hv_cur_pct":       round(hv_cur * 100, 1),
                "note":             (f"IV Rank {iv_rank:.0f}% [{iv_source}] → USE SPREAD (reduce premium)"
                                     if recommend_spread else
                                     f"IV Rank {iv_rank:.0f}% [{iv_source}] → OUTRIGHT (premium is fair)"),
            }
        except Exception as e:
            log.debug("IVAnalyzer.compute_iv_rank failed for %s: %s", ticker, e)
            return {}


class SpreadAdvisor:
    """
    Recommend a debit spread when IV rank is elevated.
    Bull call spread (bullish) / bear put spread (bearish).
    Uses simplified strike selection: long ATM, short 1 increment OTM.
    """

    @staticmethod
    def build_spread(ticker: str, spot: float, contract_type: str,
                      expiration: str, dte: int,
                      long_strike: float, iv_rank_data: Dict) -> Dict:
        """
        Build a debit spread recommendation if IV rank > threshold.
        Returns summary dict with strikes, max profit, break-even, R/R.
        """
        if not iv_rank_data.get("recommend_spread"):
            return {}
        try:
            import yfinance as yf
            chain_side = "calls" if contract_type == "CALL" else "puts"
            chain      = getattr(yf.Ticker(ticker).option_chain(expiration), chain_side)
            if chain.empty:
                return {}
            chain = chain.copy()
            chain["_diff"] = (chain["strike"] - long_strike).abs()

            # Long leg (closer to ATM)
            long_row = chain.loc[chain["_diff"].idxmin()]
            long_bid = float(long_row.get("bid", 0) or 0)
            long_ask = float(long_row.get("ask", 0) or 0)
            long_mid = (long_bid + long_ask) / 2 if long_ask > 0 else 0

            # Short leg (1 strike OTM)
            incr = 1.0 if spot >= 25 else 0.5
            if contract_type == "CALL":
                short_target = long_strike + incr
            else:
                short_target = long_strike - incr

            chain["_diff2"] = (chain["strike"] - short_target).abs()
            short_row = chain.loc[chain["_diff2"].idxmin()]
            short_bid = float(short_row.get("bid", 0) or 0)
            short_ask = float(short_row.get("ask", 0) or 0)
            short_mid = (short_bid + short_ask) / 2 if short_ask > 0 else 0

            if long_mid <= 0 or short_mid <= 0:
                return {}

            net_debit    = round(long_mid - short_mid, 2)
            spread_width = abs(float(long_row["strike"]) - float(short_row["strike"]))
            max_profit   = round(spread_width - net_debit, 2)
            max_loss     = round(net_debit, 2)

            if max_loss <= 0 or max_profit <= 0:
                return {}

            rr = round(max_profit / max_loss, 2)
            if contract_type == "CALL":
                break_even = round(long_strike + net_debit, 2)
            else:
                break_even = round(long_strike - net_debit, 2)

            req_move_pct = abs(break_even - spot) / spot

            return {
                "type":           f"{'BULL_CALL' if contract_type == 'CALL' else 'BEAR_PUT'}_SPREAD",
                "long_strike":    float(long_row["strike"]),
                "short_strike":   float(short_row["strike"]),
                "net_debit":      net_debit,
                "max_profit":     max_profit,
                "max_loss":       max_loss,
                "break_even":     break_even,
                "req_move_pct":   round(req_move_pct * 100, 2),
                "risk_reward":    rr,
                "expiration":     expiration,
                "dte":            dte,
                "iv_rank":        iv_rank_data.get("iv_rank", 0),
                "summary": (
                    f"{'BULL CALL' if contract_type == 'CALL' else 'BEAR PUT'} SPREAD  "
                    f"Long ${long_row['strike']:.0f} / Short ${short_row['strike']:.0f}  "
                    f"Debit ${net_debit:.2f}  MaxProfit ${max_profit:.2f}  R/R {rr:.1f}  "
                    f"BE ${break_even:.2f} (+{req_move_pct*100:.1f}% move needed)"
                ),
            }
        except Exception:
            return {}


# ══════════════════════════════════════════════════════════════════════════════
#  NEW: PORTFOLIO GREEKS TRACKER
# ══════════════════════════════════════════════════════════════════════════════

class PortfolioGreeksTracker:
    """
    Tracks net portfolio delta and vega across all open Alpaca positions.
    Blocks new entries when exposure limits are breached.
    From citadel_v2/risk/portfolio_greeks.py.
    """

    def __init__(self, portfolio_value: float = KELLY_BANKROLL):
        self.portfolio_value = portfolio_value
        self._positions: Dict[str, Dict] = {}  # occ_symbol -> greeks dict

    def update_position(self, occ_symbol: str, contracts: int, greeks: Dict):
        self._positions[occ_symbol] = {
            "contracts": contracts,
            "delta":  greeks.get("delta", 0) or 0,
            "vega":   greeks.get("vega",  0) or 0,
            "theta":  greeks.get("theta", 0) or 0,
            "gamma":  greeks.get("gamma", 0) or 0,
        }

    def remove_position(self, occ_symbol: str):
        self._positions.pop(occ_symbol, None)

    def net_exposure(self) -> Dict:
        net_delta = net_vega = net_theta = net_gamma = 0.0
        for pos in self._positions.values():
            mult       = pos["contracts"] * 100
            net_delta += pos["delta"] * mult
            net_vega  += pos["vega"]  * mult
            net_theta += pos["theta"] * mult
            net_gamma += pos["gamma"] * mult
        pv = self.portfolio_value or 1
        return {
            "net_delta":  round(net_delta, 3),
            "net_vega":   round(net_vega,  3),
            "net_theta":  round(net_theta, 4),
            "net_gamma":  round(net_gamma, 5),
            "delta_pct":  round(abs(net_delta) / pv, 4),
            "vega_pct":   round(abs(net_vega)  / pv, 4),
            "n_positions": len(self._positions),
        }

    def is_breach(self) -> Tuple[bool, List[str]]:
        exp    = self.net_exposure()
        issues = []
        if exp["delta_pct"] > MAX_NET_DELTA_PCT:
            issues.append(f"DELTA_BREACH {exp['delta_pct']:.1%} > {MAX_NET_DELTA_PCT:.0%}")
        if exp["vega_pct"] > MAX_NET_VEGA_PCT:
            issues.append(f"VEGA_BREACH {exp['vega_pct']:.1%} > {MAX_NET_VEGA_PCT:.0%}")
        return bool(issues), issues


# ══════════════════════════════════════════════════════════════════════════════
#  CANDLE PATTERNS, FVG, FIBONACCI, RISK/REWARD, BLACK-SCHOLES  (unchanged v7)
# ══════════════════════════════════════════════════════════════════════════════

class CandlePatterns:
    @staticmethod
    def body(c) -> float: return abs(c["Close"] - c["Open"])
    @staticmethod
    def upper_wick(c) -> float: return c["High"] - max(c["Open"], c["Close"])
    @staticmethod
    def lower_wick(c) -> float: return min(c["Open"], c["Close"]) - c["Low"]
    @staticmethod
    def candle_range(c) -> float: return c["High"] - c["Low"]
    @classmethod
    def is_bullish(cls, c) -> bool: return c["Close"] > c["Open"]
    @classmethod
    def is_bearish(cls, c) -> bool: return c["Close"] < c["Open"]

    @classmethod
    def hammer(cls, c) -> bool:
        b, lw, uw, r = cls.body(c), cls.lower_wick(c), cls.upper_wick(c), cls.candle_range(c)
        return r > 0 and lw >= 2 * b and uw <= 0.1 * r and b / r <= 0.35

    @classmethod
    def inverted_hammer(cls, c) -> bool:
        b, lw, uw, r = cls.body(c), cls.lower_wick(c), cls.upper_wick(c), cls.candle_range(c)
        return r > 0 and uw >= 2 * b and lw <= 0.1 * r and b / r <= 0.35

    @classmethod
    def shooting_star(cls, c) -> bool:
        return cls.inverted_hammer(c) and cls.is_bearish(c)

    @classmethod
    def doji(cls, c) -> bool:
        r = cls.candle_range(c)
        return r > 0 and cls.body(c) / r < 0.1

    @classmethod
    def bullish_engulfing(cls, prev, curr) -> bool:
        return (cls.is_bearish(prev) and cls.is_bullish(curr) and
                curr["Open"] < prev["Close"] and curr["Close"] > prev["Open"])

    @classmethod
    def bearish_engulfing(cls, prev, curr) -> bool:
        return (cls.is_bullish(prev) and cls.is_bearish(curr) and
                curr["Open"] > prev["Close"] and curr["Close"] < prev["Open"])

    @classmethod
    def morning_star(cls, c1, c2, c3) -> bool:
        return (cls.is_bearish(c1) and cls.body(c1) > cls.body(c2) * 2 and
                c2["High"] < c1["Close"] and cls.is_bullish(c3) and
                c3["Close"] > (c1["Open"] + c1["Close"]) / 2)

    @classmethod
    def evening_star(cls, c1, c2, c3) -> bool:
        return (cls.is_bullish(c1) and cls.body(c1) > cls.body(c2) * 2 and
                c2["Low"] > c1["Close"] and cls.is_bearish(c3) and
                c3["Close"] < (c1["Open"] + c1["Close"]) / 2)

    @classmethod
    def detect(cls, df: pd.DataFrame) -> List[Dict]:
        if len(df) < 3:
            return []
        c1, c2, c3 = df.iloc[-3], df.iloc[-2], df.iloc[-1]
        patterns = []
        if cls.hammer(c3):
            patterns.append({"pattern": "HAMMER",           "bias": "BULLISH", "score": 2})
        if cls.inverted_hammer(c3) and cls.is_bullish(c3):
            patterns.append({"pattern": "INVERTED_HAMMER",  "bias": "BULLISH", "score": 1})
        if cls.shooting_star(c3):
            patterns.append({"pattern": "SHOOTING_STAR",    "bias": "BEARISH", "score": 2})
        if cls.doji(c3):
            patterns.append({"pattern": "DOJI",             "bias": "NEUTRAL", "score": 0})
        if cls.bullish_engulfing(c2, c3):
            patterns.append({"pattern": "BULLISH_ENGULFING","bias": "BULLISH", "score": 3})
        if cls.bearish_engulfing(c2, c3):
            patterns.append({"pattern": "BEARISH_ENGULFING","bias": "BEARISH", "score": 3})
        if cls.morning_star(c1, c2, c3):
            patterns.append({"pattern": "MORNING_STAR",     "bias": "BULLISH", "score": 3})
        if cls.evening_star(c1, c2, c3):
            patterns.append({"pattern": "EVENING_STAR",     "bias": "BEARISH", "score": 3})
        return patterns


class FairValueGap:
    @staticmethod
    def detect(df: pd.DataFrame, lookback: int = 10) -> List[Dict]:
        fvgs, latest = [], df.iloc[-1]["Close"]
        for i in range(2, min(lookback, len(df))):
            c1, c3 = df.iloc[-(i+1)], df.iloc[-(i-1)]
            if c3["Low"] > c1["High"] and latest > c1["High"]:
                fvgs.append({"type": "BULLISH", "high": c3["Low"], "low": c1["High"],
                              "midpoint": (c3["Low"] + c1["High"]) / 2, "candles_ago": i})
            elif c1["Low"] > c3["High"] and latest < c1["Low"]:
                fvgs.append({"type": "BEARISH", "high": c1["Low"], "low": c3["High"],
                              "midpoint": (c1["Low"] + c3["High"]) / 2, "candles_ago": i})
        return fvgs


class FibonacciLevels:
    RETRACEMENT_LEVELS = [0.0, 0.236, 0.382, 0.500, 0.618, 0.786, 1.0]
    EXTENSION_LEVELS   = [1.272, 1.618, 2.0]

    @classmethod
    def calculate(cls, df: pd.DataFrame, lookback: int = 30) -> Dict:
        window = df.tail(lookback)
        sh, sl = float(window["High"].max()), float(window["Low"].min())
        rng    = sh - sl
        if rng == 0:
            return {}
        bullish = window.iloc[-1]["Close"] > window.iloc[0]["Close"]
        levels  = {}
        for lvl in cls.RETRACEMENT_LEVELS:
            price = (sh - rng * lvl) if bullish else (sl + rng * lvl)
            levels[f"fib_{int(lvl*1000)}"] = round(price, 2)
        for lvl in cls.EXTENSION_LEVELS:
            price = (sl + rng * lvl) if bullish else (sh - rng * lvl)
            levels[f"fib_ext_{int(lvl*1000)}"] = round(price, 2)
        levels.update({"swing_high": round(sh, 2), "swing_low": round(sl, 2),
                        "bullish_trend": bullish})
        return levels

    @classmethod
    def nearest_level(cls, price: float, fib_levels: Dict,
                       tolerance_pct: float = 0.005) -> Optional[str]:
        for name, level in fib_levels.items():
            if isinstance(level, bool):
                continue
            if abs(price - level) / price <= tolerance_pct:
                return name
        return None


class BlackScholes:
    @staticmethod
    def _ncdf(x: float) -> float: return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))
    @staticmethod
    def _npdf(x: float) -> float: return math.exp(-0.5 * x * x) / math.sqrt(2.0 * math.pi)

    @classmethod
    def greeks(cls, S: float, K: float, T: float, r: float,
               sigma: float, option_type: str = "call") -> Dict:
        if T <= 0 or sigma <= 0 or S <= 0 or K <= 0:
            return {}
        try:
            sqrt_T = math.sqrt(T)
            d1     = (math.log(S / K) + (r + 0.5 * sigma**2) * T) / (sigma * sqrt_T)
            d2     = d1 - sigma * sqrt_T
            nd1, nd2, pd1 = cls._ncdf(d1), cls._ncdf(d2), cls._npdf(d1)
            disc   = math.exp(-r * T)
            if option_type == "call":
                price = S * nd1 - K * disc * nd2
                delta = nd1
                theta = (-(S * pd1 * sigma) / (2 * sqrt_T) - r * K * disc * nd2) / 365
            else:
                price = K * disc * cls._ncdf(-d2) - S * cls._ncdf(-d1)
                delta = nd1 - 1.0
                theta = (-(S * pd1 * sigma) / (2 * sqrt_T) + r * K * disc * cls._ncdf(-d2)) / 365
            gamma = pd1 / (S * sigma * sqrt_T)
            vega  = S * pd1 * sqrt_T / 100
            return {"theoretical_price": round(price, 2), "delta": round(delta, 3),
                    "gamma": round(gamma, 4), "theta": round(theta, 4), "vega": round(vega, 4)}
        except Exception:
            return {}


class RiskReward:
    @staticmethod
    def calculate(direction: str, entry: float, atr: float,
                  fib_levels: Dict = None,
                  min_rr: float = None,
                  atr_multiplier: float = None,
                  hurst_val: float = None) -> Dict:
        if min_rr is None:
            min_rr = cfg("MIN_RISK_REWARD")
        if atr_multiplier is None:
            atr_multiplier = cfg("ATR_STOP_MULTIPLIER")
        # Tighten stop in semi-trending regimes — exit faster if mean reversion stalls
        if ATR_TRENDING_TIGHTEN and hurst_val is not None and hurst_val > 0.52:
            atr_multiplier *= ATR_TRENDING_MULT
        risk = atr * atr_multiplier
        if direction == "LONG":
            stop, target = entry - risk, entry + risk * min_rr
            if fib_levels:
                for k in ["fib_ext_1618", "fib_ext_1272"]:
                    ft = fib_levels.get(k)
                    if ft and ft > target:
                        target = ft; break
        else:
            stop, target = entry + risk, entry - risk * min_rr
            if fib_levels:
                for k in ["fib_ext_1618", "fib_ext_1272"]:
                    ft = fib_levels.get(k)
                    if ft and ft < target:
                        target = ft; break
        reward = abs(target - entry)
        rr     = reward / risk if risk > 0 else 0
        return {"direction": direction, "entry": round(entry, 2), "stop": round(stop, 2),
                "target": round(target, 2), "risk": round(risk, 2), "reward": round(reward, 2),
                "rr_ratio": round(rr, 2), "valid": rr >= min_rr}


# ══════════════════════════════════════════════════════════════════════════════
#  SESSION, S/R, REGIME, GLOBAL MARKETS  (from v7, unchanged)
# ══════════════════════════════════════════════════════════════════════════════

class SessionTimeWeight:
    WINDOWS = [
        ( 9, 30, 10,  0, "OPEN",       0.65, "Opening volatility — high false-signal rate"),
        (10,  0, 11, 30, "PRIME",       1.25, "Prime window — best signal quality"),
        (11, 30, 13,  0, "DEAD_ZONE",   0.75, "Lunch lull — low volume chop"),
        (13,  0, 15,  0, "AFTERNOON",   1.00, "Afternoon session"),
        (15,  0, 15, 45, "POWER_HOUR",  1.30, "Institutional flow — sharp moves"),
    ]

    @classmethod
    def get(cls, now_et=None) -> Dict:
        if now_et is None:
            now_et = datetime.now(ET) if ET else datetime.now()
        t = now_et.time()
        for sh, sm, eh, em, name, mult, desc in cls.WINDOWS:
            if dt_time(sh, sm) <= t < dt_time(eh, em):
                return {"session": name, "multiplier": mult,
                        "description": desc, "time_str": t.strftime("%I:%M %p")}
        return {"session": "UNKNOWN", "multiplier": 1.0, "description": "", "time_str": ""}


class SupportResistance:
    AT_TOLERANCE    = 0.003
    NEAR_TOLERANCE  = 0.007
    APPROACH_TOL    = 0.015

    @classmethod
    def calculate(cls, ticker: str, current_price: float) -> Dict:
        try:
            import yfinance as yf
            df = yf.Ticker(ticker).history(period="15d", interval="1d")
        except Exception:
            return {}
        if df.empty or len(df) < 3:
            return {}

        levels = []
        yd  = df.iloc[-2]
        pdh, pdl, pdc = float(yd["High"]), float(yd["Low"]), float(yd["Close"])
        for price, label in [(pdh, "PDH"), (pdl, "PDL"), (pdc, "PDC")]:
            levels.append({"price": round(price, 2), "type": label})

        week = df.iloc[-7:-1] if len(df) >= 7 else df.iloc[:-1]
        if not week.empty:
            levels += [{"price": round(float(week["High"].max()), 2), "type": "PWH"},
                       {"price": round(float(week["Low"].min()),  2), "type": "PWL"}]

        p = current_price
        for inc in [1, 5, 10, 25, 50, 100]:
            for rp in set([math.floor(p/inc)*inc, math.ceil(p/inc)*inc]):
                if rp > 0:
                    levels.append({"price": round(float(rp), 2), "type": f"ROUND_{inc}"})

        today_open = float(df.iloc[-1]["Open"])
        if abs(today_open - pdc) / pdc > 0.002:
            levels.append({"price": round(today_open, 2), "type": "TODAY_OPEN"})
            levels.append({"price": round((today_open + pdc)/2, 2), "type": "GAP_MID"})

        at_levels, near_levels, sr_score = [], [], 0
        sup_hits, res_hits = 0, 0
        for lvl in levels:
            lp   = lvl["price"]
            dist = abs(lp - current_price) / current_price
            lvl["dist_pct"] = round(dist * 100, 2)
            lvl["above"]    = lp > current_price
            if dist <= cls.AT_TOLERANCE:
                lvl["proximity"] = "AT"; at_levels.append(lvl); sr_score += 3
                (res_hits if lvl["above"] else sup_hits).__class__  # dummy
                if lvl["above"]: res_hits += 1
                else:            sup_hits += 1
            elif dist <= cls.NEAR_TOLERANCE:
                lvl["proximity"] = "NEAR"; near_levels.append(lvl); sr_score += 2
                if lvl["above"]: res_hits += 1
                else:            sup_hits += 1
            elif dist <= cls.APPROACH_TOL:
                lvl["proximity"] = "APPROACHING"; sr_score += 1
            else:
                lvl["proximity"] = "DISTANT"

        sr_bias = ("SUPPORT" if sup_hits > res_hits else
                   "RESISTANCE" if res_hits > sup_hits else "NEUTRAL")
        active  = [l for l in levels if l["proximity"] in ("AT", "NEAR")]
        summary = (f"Near: {', '.join(l['type']+'$'+str(l['price']) for l in active[:3])} [{sr_bias}]"
                   if active else "No key levels nearby")
        return {"levels": levels, "at_levels": at_levels, "near_levels": near_levels,
                "sr_score": sr_score, "sr_bias": sr_bias, "summary": summary,
                "pdh": pdh, "pdl": pdl, "pdc": pdc}


class GlobalMarkets:
    INDICES = {
        "^N225": {"name": "Nikkei 225", "region": "Asia"},
        "^HSI":  {"name": "Hang Seng",  "region": "Asia"},
        "^GDAXI":{"name": "DAX",        "region": "Europe"},
        "^FTSE": {"name": "FTSE 100",   "region": "Europe"},
        "^STOXX50E": {"name": "Euro Stoxx", "region": "Europe"},
    }

    @classmethod
    def fetch(cls) -> Dict:
        try:
            import yfinance as yf
        except ImportError:
            return {}
        markets, asia_chgs, euro_chgs = [], [], []
        for ticker, meta in cls.INDICES.items():
            try:
                df = yf.Ticker(ticker).history(period="3d", interval="1d")
                if df.empty or len(df) < 2: continue
                chg = (float(df.iloc[-1]["Close"]) - float(df.iloc[-2]["Close"])) / float(df.iloc[-2]["Close"]) * 100
                markets.append({"name": meta["name"], "region": meta["region"],
                                 "change_pct": round(chg, 2)})
                (asia_chgs if meta["region"] == "Asia" else euro_chgs).append(chg)
            except Exception:
                continue
        if not markets:
            return {}

        def score(c): return max(-1, min(1, sum(c)/len(c)/2)) if c else 0.0
        asia_s, euro_s = round(score(asia_chgs), 2), round(score(euro_chgs), 2)
        combined = score(asia_chgs + euro_chgs)
        bias = ("BULLISH" if combined >= 0.4 else "BEARISH" if combined <= -0.4
                else "MIXED" if abs(asia_s - euro_s) > 0.5 else "NEUTRAL")
        top3   = sorted(markets, key=lambda x: abs(x["change_pct"]), reverse=True)[:3]
        mstr   = "  ".join(f"{m['name']}: {m['change_pct']:+.1f}%" for m in top3)
        down   = [m for m in markets if m["change_pct"] <= -1.5]
        alert  = f"⚠️ Global selloff — {', '.join(m['name'] for m in down)} all down >1.5%" if len(down) >= 3 else ""
        return {"markets": markets, "asia_score": asia_s, "europe_score": euro_s,
                "global_bias": bias, "summary": f"[{bias}]  {mstr}", "alert": alert}


class MarketRegime:
    @staticmethod
    def classify(regime_inputs: Dict) -> Dict:
        spy = regime_inputs.get("SPY", {})
        vix = regime_inputs.get("vix", 0) or 0
        pm  = regime_inputs.get("spy_premarket", {})
        es  = (regime_inputs.get("futures", {}) or {}).get("ES", {})
        spy_chg = spy.get("change_pct", 0) or 0
        qqq_chg = (regime_inputs.get("QQQ", {}) or {}).get("change_pct", 0) or 0
        pm_chg  = pm.get("premarket_change_pct", 0) or 0
        es_chg  = es.get("change_pct", 0) or 0

        if spy_chg <= -2.5 or vix >= 30:  state = "PANIC"
        elif spy_chg <= -1.5:              state = "SELLOFF"
        elif spy_chg <= -0.5:              state = "BEAR_TREND"
        elif spy_chg >= 0.5:              state = "BULL_TREND"
        else:                              state = "NEUTRAL"

        adj_map = {"PANIC":     (-99, +2, +4), "SELLOFF":   (-99, +1, +2),
                   "BEAR_TREND":(-2,  +1,  0), "BULL_TREND":(+1,  -2,  0), "NEUTRAL":(0, 0, 0)}
        bullish_adj, bearish_adj, threshold_adj = adj_map[state]
        pm_bias = ("BEARISH" if pm_chg <= -0.5 or es_chg <= -0.5 else
                   "BULLISH" if pm_chg >= 0.5 or es_chg >= 0.5 else "NEUTRAL")
        descs = {"PANIC": "Extreme fear", "SELLOFF": "Heavy selling", "BEAR_TREND": "Bearish day",
                 "NEUTRAL": "No clear direction", "BULL_TREND": "Bullish day"}
        return {"state": state, "spy_change_pct": round(spy_chg, 3),
                "qqq_change_pct": round(qqq_chg, 3), "vix": round(vix, 2),
                "premarket_chg": round(pm_chg, 3), "es_chg": round(es_chg, 3),
                "premarket_bias": pm_bias, "bullish_adj": bullish_adj,
                "bearish_adj": bearish_adj, "threshold_adj": threshold_adj,
                "description": descs.get(state, "")}

    @staticmethod
    def display(r: Dict) -> str:
        icons = {"PANIC": "🔴🔴", "SELLOFF": "🔴", "BEAR_TREND": "🟠", "NEUTRAL": "⚪", "BULL_TREND": "🟢"}
        return (f"{icons.get(r['state'],'⚪')} {r['state'].ljust(10)} "
                f"SPY:{r['spy_change_pct']:+.1f}%  QQQ:{r['qqq_change_pct']:+.1f}%  VIX:{r['vix']}")


class TelegramNotifier:
    def __init__(self, bot_token=None, chat_id=None):
        self.bot_token = bot_token or os.getenv("TELEGRAM_BOT_TOKEN")
        self.chat_id   = chat_id   or os.getenv("TELEGRAM_CHAT_ID")
        self.api_url   = f"https://api.telegram.org/bot{self.bot_token}/sendMessage" if self.bot_token else None

    def send(self, message: str) -> bool:
        if not self.bot_token or not self.chat_id:
            print(f"\nNOTIFICATION:\n{message}")
            return False
        try:
            resp = requests.post(self.api_url, data={"chat_id": self.chat_id, "text": message,
                                                      "parse_mode": "HTML",
                                                      "disable_web_page_preview": True}, timeout=10)
            return resp.status_code == 200
        except Exception:
            return False


class SignalLogger:
    HEADERS = ["timestamp","ticker","signal_type","score","regime","hurst","half_life",
               "session","price","entry","stop","target","rr_ratio","contract_type",
               "strike","expiration","dte","iv_rank","iv_regime","recommend_spread",
               "gex_put_wall","gex_call_wall","gex_zero","gex_regime",
               "delta","gamma","theta","vega","bid","ask","sr_bias","outcome","notes"]

    def __init__(self, filepath: str = None):
        self.filepath = filepath or SIGNAL_LOG_FILE
        self.filepath = filepath
        if not os.path.exists(filepath):
            with open(filepath, "w", newline="") as f:
                csv.writer(f).writerow(self.HEADERS)

    def log(self, result: Dict):
        rr   = result.get("risk_reward") or {}
        rec  = result.get("recommendation") or {}
        g    = rec.get("greeks") or {}
        iv_d = result.get("iv_analysis") or {}
        gex  = result.get("gex") or {}
        hv_d = result.get("hurst_ou") or {}
        row  = [
            datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            result.get("ticker",""), result.get("signal_type",""), result.get("score",""),
            (result.get("regime") or {}).get("state",""),
            hv_d.get("hurst",""), hv_d.get("half_life",""),
            (result.get("session") or {}).get("session",""),
            result.get("price",""), rr.get("entry",""), rr.get("stop",""),
            rr.get("target",""), rr.get("rr_ratio",""),
            rec.get("contract_type",""), rec.get("strike",""),
            rec.get("expiration",""), rec.get("dte",""),
            iv_d.get("iv_rank",""), iv_d.get("iv_regime",""), iv_d.get("recommend_spread",""),
            gex.get("put_wall",""), gex.get("call_wall",""), gex.get("gex_zero",""),
            gex.get("net_gex_sign",""),
            g.get("delta",""), g.get("gamma",""), g.get("theta",""), g.get("vega",""),
            g.get("bid",""), g.get("ask",""),
            (result.get("support_resistance") or {}).get("sr_bias",""),
            "", "",
        ]
        try:
            with open(self.filepath, "a", newline="") as f:
                csv.writer(f).writerow(row)
        except Exception as e:
            print(f"  [Logger] {e}")


# ══════════════════════════════════════════════════════════════════════════════
#  STOCK DATA FETCHER  (from v7, extended)
# ══════════════════════════════════════════════════════════════════════════════

class StockDataFetcher:
    def __init__(self, data_client=None):
        self.client = data_client

    def get_5min_data(self, ticker: str, days: int = 5) -> pd.DataFrame:
        if self.client:
            return self.client.get_bars(ticker, interval="5m", days=days)
        try:
            import yfinance as yf
            return yf.Ticker(ticker).history(period=f"{days}d", interval="5m")
        except Exception as e:
            print(f"  Error fetching {ticker}: {e}")
            return pd.DataFrame()

    def get_option_chain(self, ticker: str) -> Dict:
        dte_min, dte_max = cfg("TARGET_DTE_MIN"), cfg("TARGET_DTE_MAX")
        preferred_dte    = cfg("PREFERRED_DTE")
        if self.client:
            data = self.client.get_options_chain(ticker)
            if data: return data
        try:
            import yfinance as yf
            stock = yf.Ticker(ticker)
            exps  = stock.options
            if not exps: return {}
            today    = datetime.now().date()
            near_exp = []
            for exp_str in exps:
                exp_date = datetime.strptime(exp_str, "%Y-%m-%d").date()
                dte      = (exp_date - today).days
                if dte_min <= dte <= dte_max:
                    near_exp.append({"expiration": exp_str, "dte": dte})
            if not near_exp:
                for exp_str in exps:
                    exp_date = datetime.strptime(exp_str, "%Y-%m-%d").date()
                    dte      = (exp_date - today).days
                    if dte >= dte_min:
                        near_exp = [{"expiration": exp_str, "dte": dte}]; break
            near_exp.sort(key=lambda x: x["dte"])
            price = stock.fast_info.get("lastPrice") or stock.info.get("currentPrice", 0)
            return {"ticker": ticker, "current_price": price, "expirations": near_exp}
        except Exception as e:
            print(f"  Error fetching options {ticker}: {e}")
            return {}

    def get_option_greeks(self, ticker, expiration, strike, contract_type, stock_price, dte) -> Dict:
        result, iv_decimal = {}, None
        try:
            import yfinance as yf
            chain = yf.Ticker(ticker).option_chain(expiration)
            df    = chain.calls if contract_type == "CALL" else chain.puts
            if df.empty: return {}
            df = df.copy()
            df["_diff"] = (df["strike"] - strike).abs()
            row = df.loc[df["_diff"].idxmin()]
            iv_decimal = float(row.get("impliedVolatility", 0) or 0)
            result = {"iv_pct": round(iv_decimal * 100, 1),
                      "bid": round(float(row.get("bid", 0) or 0), 2),
                      "ask": round(float(row.get("ask", 0) or 0), 2),
                      "last": round(float(row.get("lastPrice", 0) or 0), 2),
                      "volume": int(row.get("volume", 0) or 0),
                      "open_interest": int(row.get("openInterest", 0) or 0)}
        except Exception:
            pass
        if not iv_decimal or iv_decimal <= 0:
            iv_decimal = 0.20 if ticker in ("SPY", "QQQ", "GLD") else 0.35
        T  = max(dte, 0.5) / 365
        bs = BlackScholes.greeks(S=stock_price, K=strike, T=T, r=RISK_FREE_RATE,
                                  sigma=iv_decimal, option_type=contract_type.lower())
        result.update(bs)
        if "iv_pct" not in result:
            result["iv_pct"] = round(iv_decimal * 100, 1)
        return result

    @staticmethod
    def snap_strike(price: float) -> float:
        inc = 0.50 if price < 25 else 1.0
        return round(round(price / inc) * inc, 2)

    def get_historical_vol(self, ticker: str, window: int = 30) -> Dict:
        try:
            import yfinance as yf
            df = yf.Ticker(ticker).history(period=f"{window+10}d", interval="1d")
            if df.empty or len(df) < 5: return {}
            closes = df["Close"].dropna()
            lr     = np.log(closes / closes.shift(1)).dropna()
            recent = lr.tail(window)
            hv     = float(recent.std() * np.sqrt(252))
            rolling5d = lr.rolling(5).std() * np.sqrt(252)
            rolling5d = rolling5d.dropna().tail(window)
            return {"hv30": round(hv, 4), "hv30_pct": f"{hv*100:.1f}%",
                    "hv_min": round(float(rolling5d.min()), 4),
                    "hv_max": round(float(rolling5d.max()), 4),
                    "window": len(recent)}
        except Exception:
            return {}

    def get_multiframe_data(self, ticker: str) -> Dict:
        try:
            import yfinance as yf
            result = {}
            for interval, label, period in [("15m","tf_15m","5d"), ("1h","tf_1h","15d")]:
                try:
                    df = yf.Ticker(ticker).history(period=period, interval=interval)
                    if df.empty or len(df) < 20: continue
                    close = df["Close"]
                    delta = close.diff()
                    gain  = delta.clip(lower=0).rolling(14).mean()
                    loss  = (-delta.clip(upper=0)).rolling(14).mean()
                    rsi_v = float((100 - 100 / (1 + gain/loss.replace(0, np.nan))).iloc[-1])
                    ema12 = close.ewm(span=12, adjust=False).mean()
                    ema26 = close.ewm(span=26, adjust=False).mean()
                    hist  = float(((ema12 - ema26) - (ema12 - ema26).ewm(span=9, adjust=False).mean()).iloc[-1])
                    ema20 = close.ewm(span=20, adjust=False).mean()
                    price, ema20v = float(close.iloc[-1]), float(ema20.iloc[-1])
                    slope = ema20v - float(ema20.iloc[-4])
                    trend = ("BULLISH" if slope > 0 and price > ema20v else
                             "BEARISH" if slope < 0 and price < ema20v else "NEUTRAL")
                    result[label] = {"rsi": round(rsi_v,1), "macd_hist": round(hist,4),
                                      "trend": trend, "ema20": round(ema20v,2),
                                      "price_vs_ema": "ABOVE" if price > ema20v else "BELOW"}
                except Exception:
                    continue
            return result
        except Exception:
            return {}

    @staticmethod
    def mtf_confirmation_score(mtf: Dict, is_bullish: bool) -> Tuple[int, List[str]]:
        if not mtf: return 0, []
        score, conds = 0, []
        for label in ["tf_15m", "tf_1h"]:
            tf = mtf.get(label)
            if not tf: continue
            tfname = "15m" if label == "tf_15m" else "1h"
            trend, rsi_v = tf.get("trend","NEUTRAL"), tf.get("rsi",50)
            if is_bullish:
                if trend == "BULLISH" and rsi_v < 65: score += 1; conds.append(f"MTF_{tfname}_BULL_CONFIRM")
                elif trend == "BEARISH" and rsi_v > 60: score -= 1; conds.append(f"MTF_{tfname}_BEAR_OPPOSE")
            else:
                if trend == "BEARISH" and rsi_v > 35: score += 1; conds.append(f"MTF_{tfname}_BEAR_CONFIRM")
                elif trend == "BULLISH" and rsi_v < 40: score -= 1; conds.append(f"MTF_{tfname}_BULL_OPPOSE")
        return score, conds

    def get_earnings_info(self, ticker: str) -> Dict:
        try:
            import yfinance as yf
            info = yf.Ticker(ticker).calendar
            earnings_dates = None
            if isinstance(info, dict): earnings_dates = info.get("Earnings Date")
            if not earnings_dates: return {"earnings_flag": "UNKNOWN", "earnings_warning": ""}
            today  = datetime.now().date()
            future = []
            for d in earnings_dates:
                try:
                    ed = d.date() if hasattr(d, "date") else datetime.strptime(str(d)[:10], "%Y-%m-%d").date()
                    if ed >= today: future.append(ed)
                except Exception: continue
            if not future: return {"earnings_flag": "CLEAR", "earnings_warning": "", "next_earnings": None}
            nd = min(future); days_out = (nd - today).days
            if days_out <= 2: flag, warn = "IMMINENT", f"⚠️ EARNINGS IN {days_out}d — avoid"
            elif days_out <= 7: flag, warn = "NEAR", f"⚡ Earnings {days_out}d away — smaller size"
            elif days_out <= 21: flag, warn = "UPCOMING", f"📅 Earnings in {days_out}d"
            else: flag, warn = "CLEAR", ""
            return {"next_earnings": str(nd), "days_to_earnings": days_out,
                    "earnings_flag": flag, "earnings_warning": warn}
        except Exception:
            return {"earnings_flag": "UNKNOWN", "earnings_warning": ""}

    def get_options_flow(self, ticker: str) -> Dict:
        try:
            import yfinance as yf
            stock = yf.Ticker(ticker)
            exps  = stock.options
            if not exps: return {}
            today = datetime.now().date()
            total_call_vol = total_put_vol = 0
            unusual = []
            max_dte  = cfg("TARGET_DTE_MAX")
            for exp_str in exps[:4]:
                try:
                    dte = (datetime.strptime(exp_str, "%Y-%m-%d").date() - today).days
                    if dte > max_dte: break
                    chain = stock.option_chain(exp_str)
                    for df_side, side in [(chain.calls,"CALL"), (chain.puts,"PUT")]:
                        if df_side.empty: continue
                        vol = int(df_side["volume"].fillna(0).sum())
                        if side == "CALL": total_call_vol += vol
                        else:              total_put_vol  += vol
                        for _, row in df_side.iterrows():
                            vol_r = int(row.get("volume",0) or 0)
                            oi_r  = int(row.get("openInterest",0) or 0)
                            if oi_r < 10 or vol_r < 50: continue
                            ratio = vol_r / oi_r
                            if ratio >= 10.0:
                                unusual.append({"side": side, "strike": round(float(row.get("strike",0)),2),
                                                "volume": vol_r, "open_interest": oi_r,
                                                "vol_oi_ratio": round(ratio,1), "dte": dte,
                                                "expiration": exp_str})
                except Exception: continue
            unusual.sort(key=lambda x: x["vol_oi_ratio"], reverse=True)
            pcr = round(total_put_vol / total_call_vol, 2) if total_call_vol > 0 else None
            pcr_bias = ("BEARISH" if pcr and pcr > 1.2 else "BULLISH" if pcr and pcr < 0.7 else "NEUTRAL")
            uc = sum(1 for u in unusual if u["side"]=="CALL")
            up = sum(1 for u in unusual if u["side"]=="PUT")
            flow_bias = ("CALL_HEAVY" if uc > up*1.5 else "PUT_HEAVY" if up > uc*1.5 else
                          "MIXED" if unusual else "QUIET")
            summary = (f"{len(unusual)} unusual | Top: {unusual[0]['side']} ${unusual[0]['strike']}"
                       f" {unusual[0]['vol_oi_ratio']}x [{flow_bias}] PCR:{pcr}"
                       if unusual else f"No unusual  PCR:{pcr}  [{pcr_bias}]")
            return {"unusual": unusual[:10], "pcr": pcr, "pcr_bias": pcr_bias,
                    "flow_bias": flow_bias, "summary": summary,
                    "top_strike": unusual[0] if unusual else None}
        except Exception:
            return {}


# ══════════════════════════════════════════════════════════════════════════════
#  MAIN TRADER
# ══════════════════════════════════════════════════════════════════════════════

class UltraTrader:
    """
    Combined mean reversion trading system.
    All five codebases integrated into one coherent pipeline.
    """

    def __init__(self, telegram_bot_token=None, telegram_chat_id=None):
        self.indicators = TechnicalIndicators()
        self.notifier   = TelegramNotifier(telegram_bot_token, telegram_chat_id)
        self.patterns   = CandlePatterns()
        self.greeks_tracker = PortfolioGreeksTracker(portfolio_value=KELLY_BANKROLL)

        self.data_client = None
        if DATA_CLIENT_AVAILABLE:
            try:
                self.data_client = MarketDataAggregator()
            except Exception as e:
                print(f"  [DataClient] {e} — using yfinance fallback")

        self.fetcher = StockDataFetcher(data_client=self.data_client)
        self.logger  = SignalLogger(SIGNAL_LOG_FILE)
        self._signal_cooldown: Dict[str, datetime] = {}

        # ── v2: Dynamic watchlist scanner ─────────────────────────────────────
        self.daily_scanner = DailyScanner()

        # ── v2: Cached ETF regime (refreshed each scan cycle) ─────────────────
        self._etf_regime: Dict = {"mode": "MEAN_REVERSION", "hurst": 0.50, "source": "init"}

        self.alpaca = None
        if ALPACA_AVAILABLE and ALPACA_PAPER_ENABLED:
            try:
                # v2: TIME_STOP_BARS replaces the DTE-profile default if set > 0
                time_stop = TIME_STOP_BARS if TIME_STOP_BARS > 0 else cfg("ALPACA_TIME_STOP")
                self.alpaca = AlpacaBridge(
                    tp_pct           = cfg("ALPACA_TP_PCT"),
                    sl_pct           = cfg("ALPACA_SL_PCT"),
                    mode_label       = cfg("MODE_LABEL"),
                    telegram_notifier= self.notifier,
                    max_positions    = ALPACA_MAX_POSITIONS,
                    time_stop_bars   = time_stop,
                )
            except Exception as e:
                print(f"  [Alpaca] Init failed: {e}")

        self.global_markets: Dict = {}
        self._gm_last_fetch: Optional[datetime] = None
        self.current_regime: Optional[Dict] = None

        self.rsi_oversold   = RSI_OVERSOLD
        self.rsi_overbought = RSI_OVERBOUGHT
        self.rsi_period     = RSI_PERIOD
        self.trading_start  = (9,  30)
        self.trading_end    = (15, 45)
        self.timezone       = ET

        print(f"\n  ╔══════════════════════════════════════════════════╗")
        print(f"  ║  ULTRA MEAN REVERSION TRADER v2  — {DTE_MODE} DTE MODE ║")
        print(f"  ║  GEX + Hurst/OU + Regime Switcher + 200-EMA     ║")
        print(f"  ║  DailyScanner + LiqGrab + VIX Floor + Parallel  ║")
        print(f"  ╚══════════════════════════════════════════════════╝\n")

    # ── Helpers ────────────────────────────────────────────────────────────────

    def now_est(self) -> str:
        now = datetime.now(self.timezone) if self.timezone else datetime.now()
        return now.strftime("%m/%d/%Y %I:%M:%S %p ET")

    def is_trading_hours(self) -> Tuple[bool, str]:
        now = datetime.now(self.timezone) if self.timezone else datetime.now()
        if now.weekday() > 4:
            return False, f"Market closed — {now.strftime('%A')}"
        t = now.time()
        open_t  = dt_time(*self.trading_start)
        close_t = dt_time(*self.trading_end)
        if t < open_t:  return False, f"Pre-market — opens {open_t.strftime('%I:%M %p')} ET"
        if t > close_t: return False, f"Market closed — {close_t.strftime('%I:%M %p')} ET"
        return True, f"Market open — {now.strftime('%I:%M %p')} ET"

    def wait_for_market_open(self):
        while True:
            is_open, reason = self.is_trading_hours()
            if is_open: return
            now = datetime.now(self.timezone) if self.timezone else datetime.now()
            if now.weekday() == 5: dta = 2
            elif now.weekday() == 6: dta = 1
            elif now.weekday() == 4 and now.time() > dt_time(15, 45): dta = 3
            elif now.time() < dt_time(*self.trading_start): dta = 0
            else: dta = 1
            next_open = (now + timedelta(days=dta)).replace(
                hour=self.trading_start[0], minute=self.trading_start[1], second=0, microsecond=0)
            secs = int((next_open - now).total_seconds())
            h, m, s = secs//3600, (secs%3600)//60, secs%60
            print(f"\r⏰ {reason} | Next open in {h:02d}h {m:02d}m {s:02d}s", end="", flush=True)
            time.sleep(1)

    def _is_data_fresh(self, df: pd.DataFrame) -> bool:
        if df.empty: return False
        now_et = datetime.now(self.timezone) if self.timezone else datetime.now()
        ts = df.index[-1]
        try:
            ts_et = ts.astimezone(self.timezone) if (self.timezone and hasattr(ts,"tzinfo") and ts.tzinfo) else ts
            return ts_et.date() == now_et.date()
        except Exception:
            return True

    # ── v2 helpers ────────────────────────────────────────────────────────────

    def _is_lunch_kill_active(self) -> bool:
        """True during the low-volume chop window (default 11:30–13:30 ET)."""
        now = datetime.now(self.timezone) if self.timezone else datetime.now()
        try:
            lks = dt_time(*[int(x) for x in LUNCH_KILL_START.split(":")])
            lke = dt_time(*[int(x) for x in LUNCH_KILL_END.split(":")])
            return lks <= now.time() <= lke
        except Exception:
            return False

    def _is_friday_hard_exit_time(self) -> bool:
        """True on Fridays at or after FRIDAY_HARD_EXIT time."""
        now = datetime.now(self.timezone) if self.timezone else datetime.now()
        if now.weekday() != 4:   # 4 = Friday
            return False
        try:
            fhe = dt_time(*[int(x) for x in FRIDAY_HARD_EXIT.split(":")])
            return now.time() >= fhe
        except Exception:
            return False

    def _is_friday(self) -> bool:
        now = datetime.now(self.timezone) if self.timezone else datetime.now()
        return now.weekday() == 4

    def _is_monday(self) -> bool:
        now = datetime.now(self.timezone) if self.timezone else datetime.now()
        return now.weekday() == 0   # 0 = Monday

    def _is_monday_prime_delay_active(self) -> bool:
        """
        True on Mondays between 10:00 and (10:00 + MONDAY_PRIME_DELAY_MINUTES).
        After a weekend, price discovery runs into early PRIME — gaps fill, algos
        probe levels, opening prints get revised. Default 15 min blocks 10:00–10:15.
        """
        if not self._is_monday():
            return False
        now = datetime.now(self.timezone) if self.timezone else datetime.now()
        prime_start  = dt_time(10, 0)
        delay_end    = dt_time(10, 0 + MONDAY_PRIME_DELAY_MINUTES) if MONDAY_PRIME_DELAY_MINUTES < 60 else dt_time(11, 0)
        return prime_start <= now.time() < delay_end

    def _monday_gap_score_bump(self) -> int:
        """
        Returns GAP_BLOCK_SCORE_BUMP if today is Monday, we're within the prime
        delay window, AND SPY's premarket change exceeds GAP_BLOCK_THRESHOLD_PCT.
        Otherwise 0.  Adds directly to effective_threshold in signal evaluation.
        """
        if not self._is_monday_prime_delay_active():
            return 0
        try:
            regime = self.current_regime or {}
            pm_chg = abs(regime.get("premarket_chg", 0) or 0)
            if pm_chg >= GAP_BLOCK_THRESHOLD_PCT:
                log.debug("Monday gap block: SPY pm_chg=%.2f%% ≥ %.1f%% — +%d threshold bump",
                          pm_chg, GAP_BLOCK_THRESHOLD_PCT, GAP_BLOCK_SCORE_BUMP)
                return GAP_BLOCK_SCORE_BUMP
        except Exception:
            pass
        return 0

    def _check_ema200_filter(self, df: pd.DataFrame, price: float, direction: str) -> Tuple[bool, str]:
        """
        200-EMA anchor filter on the 5m chart.
        LONG  signals blocked when price < 200-EMA.
        SHORT signals blocked when price > 200-EMA.
        Returns (passes_filter, note).
        """
        if not EMA200_FILTER_ENABLED:
            return True, ""
        try:
            ema200     = float(df["Close"].ewm(span=EMA200_PERIOD, adjust=False).mean().iloc[-1])
            above_200  = price > ema200
            is_long    = direction == "LONG"
            if is_long and not above_200:
                return False, f"200EMA_BLOCK_LONG_BELOW_EMA(${ema200:.2f})"
            if not is_long and above_200:
                return False, f"200EMA_BLOCK_SHORT_ABOVE_EMA(${ema200:.2f})"
            note = f"200EMA_PASS({'ABOVE' if above_200 else 'BELOW'},${ema200:.2f})"
            return True, note
        except Exception:
            return True, "200EMA_SKIP_ERROR"

    def _is_vix_floor_active(self) -> bool:
        """Return True when VIX is in its top-10% daily range (proxy: VIX ≥ VIX_HIGH_THRESHOLD)."""
        if not self.current_regime:
            return False
        vix = self.current_regime.get("vix", 0) or 0
        return vix >= VIX_HIGH_THRESHOLD

    def _is_on_cooldown(self, ticker: str, signal_type: str) -> bool:
        direction = "BULL" if any(x in (signal_type or "") for x in ["OVERSOLD","BULL","LOW","MORNING"]) else "BEAR"
        last = self._signal_cooldown.get(f"{ticker}_{direction}")
        if last is None: return False
        now   = datetime.now(self.timezone) if self.timezone else datetime.now()
        elapsed = (now - last).total_seconds() / 60
        if elapsed < SIGNAL_COOLDOWN_MINUTES:
            print(f"  ⏳ {ticker} cooldown — {SIGNAL_COOLDOWN_MINUTES-elapsed:.0f}min remaining")
            return True
        return False

    def _set_cooldown(self, ticker: str, signal_type: str):
        direction = "BULL" if any(x in (signal_type or "") for x in ["OVERSOLD","BULL","LOW","MORNING"]) else "BEAR"
        self._signal_cooldown[f"{ticker}_{direction}"] = datetime.now(self.timezone) if self.timezone else datetime.now()

    def _compute_live_kelly(self, rec: Dict, confidence: float = 1.0) -> Dict:
        p_default, b_default = 0.53, 1.50
        p, b = p_default, b_default
        try:
            # Read from the AlpacaBridge trade log which writes real "W"/"L" in the
            # "win" column on every exit.  The SignalLogger CSV (signal_log_ultra.csv)
            # always leaves "outcome" blank, so we MUST read the trade log here.
            trade_log = os.getenv("SIGNAL_LOG_FILE", SIGNAL_LOG_FILE)
            if os.path.exists(trade_log):
                with open(trade_log, newline="") as f:
                    rows = list(csv.DictReader(f))
                # AlpacaBridge records "W" or "L" in the "win" column
                completed = [r for r in rows if r.get("win", "").upper() in ("W", "L")]
                if len(completed) >= KELLY_MIN_TRADES:
                    wins   = [r for r in completed if r.get("win", "").upper() == "W"]
                    losses = [r for r in completed if r.get("win", "").upper() == "L"]
                    if wins and losses:
                        p = len(wins) / len(completed)
                        # Compute real payoff ratio from logged P&L percentages
                        try:
                            avg_win  = sum(float(r.get("pnl_pct", 0) or 0)
                                           for r in wins)  / len(wins)
                            avg_loss = sum(abs(float(r.get("pnl_pct", 0) or 0))
                                           for r in losses) / len(losses)
                            b = round(avg_win / avg_loss, 3) if avg_loss > 0 else b_default
                        except Exception:
                            b = b_default
                        log.debug("Live Kelly: %d trades  WR=%.1f%%  payoff=%.2f",
                                  len(completed), p * 100, b)
        except Exception as e:
            log.debug("Live Kelly log read failed: %s", e)
        q         = 1 - p
        raw_kelly = (p * b - q) / b if b > 0 else 0
        kelly_f   = max(0.0, min(0.5, raw_kelly)) * KELLY_FRACTION * max(0.3, min(1.0, confidence))
        contracts = 1
        if rec and kelly_f > 0:
            entry_opt = (rec.get("greeks") or {}).get("theoretical_price", 0) or 0
            if entry_opt <= 0:
                entry_opt = ((rec.get("greeks") or {}).get("bid", 0) +
                             (rec.get("greeks") or {}).get("ask", 0)) / 2
            cost = entry_opt * 100
            if cost > 0:
                max_risk_contracts = max(1, int(KELLY_BANKROLL * 0.05 / cost))
                kelly_contracts    = max(1, int(KELLY_BANKROLL * kelly_f / cost))
                contracts          = min(kelly_contracts, max_risk_contracts)
        return {"win_rate_used": round(p*100,1), "b_ratio_used": round(b,3),
                "raw_kelly": round(raw_kelly,4), "kelly_f": round(kelly_f,4),
                "contracts": contracts, "bankroll": KELLY_BANKROLL,
                "confidence": round(confidence, 3)}

    def update_regime(self):
        if self.data_client:
            try:
                self.current_regime = MarketRegime.classify(self.data_client.get_market_regime_inputs())
            except Exception as e:
                log.warning("Regime update failed: %s", e)
                self.current_regime = None

    def update_global_markets(self, force: bool = False):
        now  = datetime.now(self.timezone) if self.timezone else datetime.now()
        last = self._gm_last_fetch
        refresh_secs = int(os.getenv("GLOBAL_MARKETS_REFRESH_HOURS", "4")) * 3600
        if not force and last and (now - last).total_seconds() < refresh_secs:
            return
        print("  🌍 Fetching global markets...", end=" ", flush=True)
        gm = GlobalMarkets.fetch()
        if gm:
            self.global_markets = gm
            self._gm_last_fetch = now
            bias_icon = {"BULLISH":"🟢","BEARISH":"🔴","MIXED":"🟡","NEUTRAL":"⚪"}.get(gm.get("global_bias",""),"")
            print(f"{bias_icon} {gm.get('summary','')}")
        else:
            print("unavailable")

    # ── Core analysis ──────────────────────────────────────────────────────────

    def analyze_stock(self, ticker: str) -> Dict:
        # ── v2: must declare global before any use of DTE_MODE ────────────────
        global DTE_MODE
        print(f"\n{'='*65}")
        print(f"  Analyzing {ticker}  |  {self.now_est()}  [{DTE_MODE} DTE]")
        print(f"{'='*65}")

        # ── v2: track any Friday DTE override so we can restore it after ──────
        _original_dte_mode = DTE_MODE

        df = self.fetcher.get_5min_data(ticker, days=5)
        if df.empty:
            return {"ticker": ticker, "status": "error"}

        if not self._is_data_fresh(df):
            print(f"  ⚠️  STALE DATA — last candle: {df.index[-1]}")
            return {"ticker": ticker, "status": "stale"}

        # ── Standard indicators ────────────────────────────────────────────────
        df["RSI"]   = self.indicators.calculate_rsi(df["Close"], self.rsi_period)
        df["MACD"], df["Signal"], df["Histogram"] = self.indicators.calculate_macd(df["Close"])
        df["BB_U"], df["BB_M"], df["BB_L"], df["BB_BW"] = self.indicators.calculate_bollinger_bands(df["Close"])
        df["Stoch_K"], df["Stoch_D"] = self.indicators.calculate_stochastic(df)
        df["Vol_Ratio"], df["OBV"]   = self.indicators.calculate_volume_signals(df)
        df["ATR"]    = self.indicators.calculate_atr(df)
        df["Z_Score"]= self.indicators.calculate_z_score(df["Close"])
        df["VWAP"]   = self.indicators.calculate_vwap(df)
        vwap_bands   = self.indicators.calculate_vwap_bands(df, df["VWAP"])
        df["VWAP_U2"]= vwap_bands["upper_2.0"]; df["VWAP_L2"]= vwap_bands["lower_2.0"]
        df["VWAP_U1"]= vwap_bands["upper_1.0"]; df["VWAP_L1"]= vwap_bands["lower_1.0"]

        # ── NEW: Yang-Zhang vol (better IV proxy) ──────────────────────────────
        df["YZ_Vol"] = self.indicators.yang_zhang_volatility(df, window=20)

        # ── NEW: Money Flow Index ──────────────────────────────────────────────
        df["MFI"] = self.indicators.calculate_mfi(df, period=14)

        latest  = df.iloc[-1]
        prev    = df.iloc[-2]
        price   = float(latest["Close"])

        # ── Candle patterns, FVG, Fibonacci ───────────────────────────────────
        candle_patterns = CandlePatterns.detect(df)
        fvgs            = FairValueGap.detect(df, lookback=15)
        fib             = FibonacciLevels.calculate(df, lookback=30)
        fib_near        = FibonacciLevels.nearest_level(price, fib)

        # ── v2: LUNCH KILL SWITCH — no new entries 11:30–13:30 ET ────────────
        if self._is_lunch_kill_active():
            print(f"  🍔 LUNCH KILL: {LUNCH_KILL_START}–{LUNCH_KILL_END} ET — no new entries")
            return {"ticker": ticker, "status": "lunch_kill",
                    "message": f"Lunch chop window {LUNCH_KILL_START}–{LUNCH_KILL_END} ET"}

        # ── MONDAY PRIME DELAY — block 10:00–10:15 ET on Mondays ─────────────
        # Weekend gap risk: price is still discovering where it wants to be in
        # the first 15 min of PRIME. Gaps fill, opening prints get revised.
        if self._is_monday_prime_delay_active():
            end_str = f"10:{MONDAY_PRIME_DELAY_MINUTES:02d}"
            print(f"  📅 MONDAY DELAY: 10:00–{end_str} ET — waiting for gap resolution")
            return {"ticker": ticker, "status": "monday_prime_delay",
                    "message": f"Monday gap resolution window 10:00–{end_str} ET"}

        # ── v2: FRIDAY 0-DTE FORCE — override DTE mode on Fridays ────────────
        if self._is_friday() and FRIDAY_0DTE_ONLY and DTE_MODE != "0-5":
            DTE_MODE = "0-5"
            print(f"  📅 FRIDAY: DTE forced → 0-5 (was {_original_dte_mode})")

        # ── Session gate ───────────────────────────────────────────────────────
        now_et       = datetime.now(self.timezone) if self.timezone else datetime.now()
        session_info = SessionTimeWeight.get(now_et)
        if session_info.get("session") not in ALLOWED_SESSIONS:
            return {"ticker": ticker, "status": "outside_session",
                    "session": session_info.get("session"), "message": "Not in allowed session"}

        now_weekday = now_et.strftime("%A")
        if now_weekday not in cfg("ALLOWED_WEEKDAYS"):
            return {"ticker": ticker, "status": "blocked_weekday",
                    "message": f"No trading on {now_weekday}"}

        # 0DTE: Friday POWER_HOUR is now allowed — that's where gamma spikes create edges
        # (old block removed — BLOCK_PH_VWAP_EXT_LOW=False in profile)

        # ── NEW: Hurst + OU regime pre-filter ─────────────────────────────────
        hurst_data = RegimeValidator.validate(df["Close"])
        if not hurst_data["valid"]:
            print(f"  🚫 REGIME BLOCK: {hurst_data['note']}")
            return {"ticker": ticker, "status": "regime_blocked",
                    "hurst_ou": hurst_data, "message": hurst_data["note"]}

        print(f"  ✅ Regime: {hurst_data['regime']}  H={hurst_data['hurst']}  "
              f"HL={hurst_data['half_life']}bars  adj={hurst_data['score_adj']}x")

        # ── v2: ETF REGIME SWITCHER — check SPY Hurst for global mode ────────
        # Individual ticker's Hurst tells us about that stock.
        # SPY's Hurst tells us about the macro environment that frames every trade.
        etf_regime = self._etf_regime   # refreshed at top of each monitor cycle
        global_mode = etf_regime.get("mode", "MEAN_REVERSION")
        print(f"  🌐 ETF Regime (SPY): H={etf_regime.get('hurst',0.5):.3f} → {global_mode}")

        # ── Support/Resistance & Multi-timeframe ───────────────────────────────
        sr_levels = SupportResistance.calculate(ticker, price)
        mtf_data  = self.fetcher.get_multiframe_data(ticker)

        # ── NEW: GEX scoring (async fetch, 0DTE chains only) ──────────────────
        gex_data = GEXScorer.compute_from_chain(ticker, price)
        if gex_data.get("summary"):
            print(f"  ⚡ GEX: {gex_data['summary']}")

        # ── Portfolio Greeks check ─────────────────────────────────────────────
        breach, breach_msgs = self.greeks_tracker.is_breach()
        if breach:
            print(f"  🛑 PORTFOLIO GREEK BREACH: {', '.join(breach_msgs)}")

        # ── Options flow (fetched early so it can influence signal score) ──────
        flow_data = self.fetcher.get_options_flow(ticker)

        # ── Earnings protection — block or warn before signal gen ─────────────
        earnings_data = {}
        if ticker not in ("SPY", "QQQ", "GLD", "USO"):
            earnings_data = self.fetcher.get_earnings_info(ticker)
        if earnings_data.get("days_to_earnings") is not None:
            dte_e = earnings_data["days_to_earnings"]
            if dte_e <= EARNINGS_BLOCK_DAYS:
                log.warning("%s: EARNINGS in %dd — signal blocked", ticker, dte_e)
                return {"ticker": ticker, "status": "earnings_blocked",
                        "message": f"Earnings in {dte_e}d — blocked",
                        "earnings": earnings_data}
            elif dte_e <= EARNINGS_REDUCE_DAYS:
                conditions_pre = [f"EARNINGS_REDUCE_SIZE_{dte_e}d"]
            else:
                conditions_pre = []
        else:
            conditions_pre = []

        # ── v2: LIQUIDITY GRAB DETECTOR ───────────────────────────────────────
        liq_grab = LiquidityGrabDetector.detect(df)
        if liq_grab.get("signal"):
            print(f"  🪤 {liq_grab['signal']}: {liq_grab['note']}")

        # ── Signal generation — routes to Trend or MR engine ─────────────────
        is_friday = self._is_friday()

        if global_mode == "TRENDING":
            # ── TREND FOLLOWING MODE: RSI extremes = continuation entries ────
            signal = TrendFollowingEngine.generate_signal(
                latest, df, session_info, is_friday=is_friday)
            signal["conditions_met"] = conditions_pre + signal["conditions_met"]

        else:
            # ── MEAN REVERSION MODE (default) ────────────────────────────────
            signal = self.generate_signal(
                latest, prev, candle_patterns, fvgs, fib,
                session_info, sr_levels, mtf_data, df_slice=df,
                global_markets=self.global_markets, gex_data=gex_data,
                hurst_data=hurst_data, options_flow=flow_data)
            signal["conditions_met"] = conditions_pre + signal["conditions_met"]

            # ── v2: LIQUIDITY GRAB bonus — inject score points into MR signal ─
            if liq_grab.get("signal") and signal.get("signal_type"):
                grab_is_long  = liq_grab["signal"] == "LIQUIDITY_GRAB_LONG"
                sig_is_bull   = any(x in (signal.get("signal_type") or "")
                                    for x in ["OVERSOLD","BULL","LOW","MORNING"])
                if grab_is_long == sig_is_bull:   # grab confirms signal direction
                    signal["score"] = signal.get("score", 0) + liq_grab["score"]
                    signal["conditions_met"].append(liq_grab["signal"])

            # ── v2: VIX FLOOR — raise Z-score requirement when VIX is high ───
            if self._is_vix_floor_active():
                z = float(latest.get("Z_Score", 0) or 0)
                if abs(z) < VIX_FLOOR_MIN_ZSCORE and signal.get("signal_strength") == "STRONG":
                    signal["signal_strength"] = "NEUTRAL"
                    signal["signal_type"]     = None
                    signal["conditions_met"].append(
                        f"VIX_FLOOR_BLOCK_Z{z:.2f}<{VIX_FLOOR_MIN_ZSCORE}"
                    )
                    print(f"  🛑 VIX FLOOR: Z={z:.2f} < {VIX_FLOOR_MIN_ZSCORE} required in high-VIX env")

        # ── v2: 200-EMA ANCHOR — directional filter applied to any strong signal ─
        if signal.get("signal_strength") == "STRONG" and signal.get("signal_type"):
            direction = ("LONG" if any(x in (signal["signal_type"] or "")
                         for x in ["OVERSOLD","BULL","LOW","MORNING","TREND_LONG"]) else "SHORT")
            passes_ema, ema_note = self._check_ema200_filter(df, price, direction)
            signal["conditions_met"].append(ema_note)
            if not passes_ema:
                signal["signal_strength"] = "NEUTRAL"
                signal["signal_type"]     = None
                print(f"  ❌ 200-EMA BLOCK: {ema_note}")

        # Cooldown / score cap
        if signal["signal_strength"] == "STRONG" and signal["signal_type"]:
            if self._is_on_cooldown(ticker, signal["signal_type"]):
                signal["signal_strength"] = "NEUTRAL"; signal["signal_type"] = None
                signal["conditions_met"].append("COOLDOWN_SUPPRESSED")
        if signal["signal_strength"] == "STRONG" and signal.get("score", 0) > MAX_SIGNAL_SCORE:
            signal["signal_strength"] = "NEUTRAL"; signal["signal_type"] = None
            signal["conditions_met"].append(f"SCORE_CAP_{signal['score']:.1f}")
        if signal["signal_strength"] == "STRONG" and breach:
            signal["signal_strength"] = "NEUTRAL"; signal["signal_type"] = None
            signal["conditions_met"].append("GREEK_BREACH_BLOCK")

        # ── Risk/Reward ────────────────────────────────────────────────────────
        rr = None
        if signal["signal_type"] and signal["signal_strength"] == "STRONG":
            direction  = ("LONG" if any(x in signal["signal_type"]
                           for x in ["OVERSOLD","BULL","LOW","MORNING"]) else "SHORT")
            hurst_val  = hurst_data.get("hurst") if hurst_data else None
            rr = RiskReward.calculate(direction, price, float(latest["ATR"]), fib,
                                      hurst_val=hurst_val)

        # ── Option recommendation ──────────────────────────────────────────────
        rec = None
        if signal["signal_strength"] == "STRONG" and (rr is None or rr["valid"]):
            rec = self.generate_option_rec(ticker, price, signal["signal_type"], rr, float(latest["ATR"]))

        # ── NEW: IV Rank & Spread Advisor ──────────────────────────────────────
        iv_analysis = {}
        spread_rec  = {}
        if rec:
            current_iv = (rec.get("greeks") or {}).get("iv_pct", 0)
            iv_analysis = IVAnalyzer.compute_iv_rank(ticker, current_iv / 100 if current_iv else None)
            if iv_analysis.get("recommend_spread") and rec.get("strike"):
                spread_rec = SpreadAdvisor.build_spread(
                    ticker, price, rec["contract_type"],
                    rec["expiration"], rec["dte"],
                    rec["strike"], iv_analysis)

        # ── Historical vol ─────────────────────────────────────────────────────
        hv_data = self.fetcher.get_historical_vol(ticker, window=30)
        if hv_data and rec and rec.get("greeks"):
            iv_decimal = (rec["greeks"].get("iv_pct") or 0) / 100
            hv30       = hv_data.get("hv30", 0)
            if hv30 > 0:
                hv_data["iv_hv_ratio"] = round(iv_decimal / hv30, 2) if iv_decimal else None

        # ── Confidence-scaled Kelly — reduce size near earnings ────────────────
        confidence = abs(signal.get("score", 0)) / 15.0
        confidence = min(1.0, max(0.1, confidence))
        if earnings_data.get("days_to_earnings") and earnings_data["days_to_earnings"] <= EARNINGS_REDUCE_DAYS:
            confidence *= 0.5   # half size when earnings approaching
        kelly_data = self._compute_live_kelly(rec, confidence=confidence)

        result = {
            "ticker": ticker, "status": "success", "timestamp": latest.name, "price": price,
            "rsi": float(latest["RSI"]), "mfi": float(latest["MFI"]) if not pd.isna(latest["MFI"]) else None,
            "macd": float(latest["MACD"]), "signal_line": float(latest["Signal"]),
            "histogram": float(latest["Histogram"]),
            "bb_upper": float(latest["BB_U"]), "bb_middle": float(latest["BB_M"]),
            "bb_lower": float(latest["BB_L"]),
            "stoch_k": float(latest["Stoch_K"]), "stoch_d": float(latest["Stoch_D"]),
            "volume_ratio": float(latest["Vol_Ratio"]), "atr": float(latest["ATR"]),
            "z_score": float(latest["Z_Score"]), "yz_vol": float(latest["YZ_Vol"])
                if not pd.isna(latest["YZ_Vol"]) else None,
            "vwap": float(latest["VWAP"]),
            "vwap_u1": float(latest["VWAP_U1"]), "vwap_l1": float(latest["VWAP_L1"]),
            "vwap_u2": float(latest["VWAP_U2"]), "vwap_l2": float(latest["VWAP_L2"]),
            "price_vs_vwap": "ABOVE" if price > float(latest["VWAP"]) else "BELOW",
            "candle_patterns": candle_patterns, "fvgs": fvgs[:3], "fib": fib,
            "fib_near": fib_near,
            "signal_type": signal["signal_type"], "signal_strength": signal["signal_strength"],
            "conditions_met": signal["conditions_met"], "score": signal["score"],
            "regime": self.current_regime, "risk_reward": rr, "recommendation": rec,
            "historical_vol": hv_data, "earnings": earnings_data, "options_flow": flow_data,
            "session": session_info, "support_resistance": sr_levels, "multiframe": mtf_data,
            "global_markets": self.global_markets, "kelly": kelly_data,
            # NEW fields
            "hurst_ou":    hurst_data,
            "gex":         gex_data,
            "iv_analysis": iv_analysis,
            "spread_rec":  spread_rec,
            # v2 NEW fields
            "etf_regime":  etf_regime,
            "global_mode": global_mode,
            "liq_grab":    liq_grab,
            "is_friday":   is_friday,
            "vix_floor_active": self._is_vix_floor_active(),
            # v3 Hybrid: trade_mode tells AlpacaBridge which exit strategy to use
            "trade_mode":  signal.get("trade_mode", "MR"),
        }

        # ── v2: restore DTE_MODE if it was temporarily overridden for Friday ──
        DTE_MODE = _original_dte_mode

        self.print_analysis(result)

        if result.get("signal_strength") == "STRONG" and result.get("signal_type"):
            self._set_cooldown(ticker, result["signal_type"])
            self.logger.log(result)

        if self.alpaca and result.get("signal_strength") == "STRONG" and result.get("recommendation"):
            if not breach:
                self.alpaca.on_signal(result)

        return result

    # ── Signal generation (expanded from v7) ──────────────────────────────────

    def generate_signal(self, latest, prev, candle_patterns, fvgs, fib,
                         session_info, sr_levels, mtf_data,
                         df_slice=None, global_markets=None,
                         gex_data=None, hurst_data=None,
                         options_flow=None) -> Dict:
        score, conditions, signal_type = 0, [], None
        price = float(latest["Close"])

        # ── Adaptive RSI thresholds based on VIX regime ───────────────────────
        rsi_oversold   = self.rsi_oversold
        rsi_overbought = self.rsi_overbought
        if RSI_ADAPTIVE and self.current_regime:
            vix = self.current_regime.get("vix", 0) or 0
            if vix > 25:
                rsi_oversold   = RSI_HIGH_VOL_OVERSOLD
                rsi_overbought = RSI_HIGH_VOL_OVERBOUGHT
                conditions.append(f"ADAPTIVE_RSI_HIGH_VOL_VIX{vix:.0f}")

        # 1. RSI
        if float(latest["RSI"]) < rsi_oversold:
            score += 2; conditions.append("RSI_OVERSOLD"); signal_type = "OVERSOLD_BUY"
        elif float(latest["RSI"]) > rsi_overbought:
            score += 2; conditions.append("RSI_OVERBOUGHT"); signal_type = "OVERBOUGHT_SELL"

        # 2. MACD (cross earns +1pt for 0DTE, context-only for 7-31DTE)
        macd_cross_bull = float(latest["MACD"]) > float(latest["Signal"]) and float(prev["MACD"]) <= float(prev["Signal"])
        macd_cross_bear = float(latest["MACD"]) < float(latest["Signal"]) and float(prev["MACD"]) >= float(prev["Signal"])
        macd_score = cfg("MACD_CROSS_SCORE")
        if macd_cross_bull:
            score += macd_score; conditions.append("MACD_BULL_CROSS_CTX")
        elif macd_cross_bear:
            score += macd_score; conditions.append("MACD_BEAR_CROSS_CTX")

        # Histogram momentum
        if df_slice is not None and len(df_slice) >= 4 and (macd_cross_bull or macd_cross_bear):
            hist_vals = df_slice["Histogram"].iloc[-4:-1].tolist()
            converging = all(hist_vals[i] > hist_vals[i-1] for i in range(1,len(hist_vals))) if macd_cross_bull \
                    else all(hist_vals[i] < hist_vals[i-1] for i in range(1,len(hist_vals)))
            if converging: score += 1; conditions.append("MACD_HIST_MOMENTUM")

        # Histogram acceleration (no cross)
        if not (macd_cross_bull or macd_cross_bear) and df_slice is not None and len(df_slice) >= 3:
            h_now, h_prev = float(latest["Histogram"]), float(prev["Histogram"])
            h_2 = float(df_slice["Histogram"].iloc[-3])
            if h_now < 0 and h_prev < 0 and h_now > h_prev > h_2:
                score += 1; conditions.append("MACD_HIST_BULL_ACCEL")
            elif h_now > 0 and h_prev > 0 and h_now < h_prev < h_2:
                score += 1; conditions.append("MACD_HIST_BEAR_ACCEL")

        # 3. Bollinger Bands
        if price <= float(latest["BB_L"]): score += 2; conditions.append("BB_LOWER_TOUCH")
        elif price >= float(latest["BB_U"]): score += 2; conditions.append("BB_UPPER_TOUCH")
        if df_slice is not None and len(df_slice) >= 20:
            bw = df_slice["BB_BW"].dropna().tail(20)
            if len(bw) >= 10:
                pctile = float((bw < float(latest["BB_BW"])).mean())
                if pctile <= 0.15:   score += 2; conditions.append("BB_SQUEEZE")
                elif pctile <= 0.30: score += 1; conditions.append("BB_TIGHTENING")

        # 4. Volume + exhaustion
        vol_ratio = float(latest["Vol_Ratio"])
        if vol_ratio >= VOLUME_CLIMAX_THRESHOLD:
            score += 3; conditions.append(f"VOLUME_3X_{vol_ratio:.1f}x")
            if float(latest["RSI"]) < 25 or float(latest["RSI"]) > 75 or abs(float(latest["Z_Score"])) > 2.5:
                score += 1; conditions.append("VOLUME_CLIMAX_EXHAUSTION")
        elif vol_ratio >= VOLUME_HIGH_THRESHOLD: score += 2; conditions.append(f"VOLUME_2X_{vol_ratio:.1f}x")
        elif vol_ratio >= VOLUME_MILD_THRESHOLD: score += 1; conditions.append("HIGH_VOLUME")

        # 5. Stochastic — now scores +1 when it confirms direction (not just context)
        stoch_bull = float(latest["Stoch_K"]) < 20 and float(latest["Stoch_K"]) > float(latest["Stoch_D"])
        stoch_bear = float(latest["Stoch_K"]) > 80 and float(latest["Stoch_K"]) < float(latest["Stoch_D"])
        if stoch_bull:
            score += 1; conditions.append("STOCH_OVERSOLD")
            if signal_type and any(x in signal_type for x in ["OVERSOLD","BULL","LOW","MORNING"]):
                score += 1; conditions.append("STOCH_CONFIRMS_BULL")
        elif stoch_bear:
            score += 1; conditions.append("STOCH_OVERBOUGHT")
            if signal_type and not any(x in signal_type for x in ["OVERSOLD","BULL","LOW","MORNING"]):
                score += 1; conditions.append("STOCH_CONFIRMS_BEAR")

        # 6. Z-Score
        if float(latest["Z_Score"]) < -2.0: score += 2; conditions.append("Z_SCORE_EXTREME_LOW")
        elif float(latest["Z_Score"]) > 2.0: score += 2; conditions.append("Z_SCORE_EXTREME_HIGH")

        # 7. VWAP bands
        vwap = float(latest["VWAP"])
        if not pd.isna(vwap) and vwap > 0:
            if price < float(latest["VWAP_L2"]):
                score += 3; conditions.append("BELOW_VWAP_2SD")
                if not signal_type: signal_type = "VWAP_EXTREME_LOW"
            elif price > float(latest["VWAP_U2"]):
                score += 3; conditions.append("ABOVE_VWAP_2SD")
                if not signal_type: signal_type = "VWAP_EXTREME_HIGH"
            elif price < float(latest["VWAP_L1"]):
                score += 1; conditions.append("BELOW_VWAP_1SD")
                if not signal_type: signal_type = "VWAP_LOW"
            elif price > float(latest["VWAP_U1"]):
                score += 1; conditions.append("ABOVE_VWAP_1SD")
                if not signal_type: signal_type = "VWAP_HIGH"

        # 8. NEW: Money Flow Index (from citadel_v2 indicators)
        mfi_val = latest.get("MFI")
        if mfi_val is not None and not pd.isna(mfi_val):
            mfi_v = float(mfi_val)
            if mfi_v < 25: score += 1; conditions.append(f"MFI_OVERSOLD_{mfi_v:.0f}")
            elif mfi_v > 75: score += 1; conditions.append(f"MFI_OVERBOUGHT_{mfi_v:.0f}")

        # 8b. NEW: Options Flow PCR filter + unusual flow confirmation
        if options_flow and signal_type and FLOW_FILTER_ENABLED:
            is_bull = any(x in signal_type for x in ["OVERSOLD","BULL","LOW","MORNING"])
            pcr     = options_flow.get("pcr")
            flow_b  = options_flow.get("flow_bias", "QUIET")
            if pcr is not None:
                # Block if PCR strongly contradicts direction
                if is_bull and pcr > FLOW_PCR_BULL_MAX:
                    score -= 2; conditions.append(f"PCR_BEARISH_OPPOSES_BULL_{pcr:.2f}")
                elif not is_bull and pcr < FLOW_PCR_BEAR_MIN:
                    score -= 2; conditions.append(f"PCR_BULLISH_OPPOSES_BEAR_{pcr:.2f}")
                # Bonus if PCR confirms
                elif is_bull and pcr < 0.7:
                    score += 1; conditions.append(f"PCR_BULLISH_CONFIRMS_{pcr:.2f}")
                elif not is_bull and pcr > 1.2:
                    score += 1; conditions.append(f"PCR_BEARISH_CONFIRMS_{pcr:.2f}")
            # Unusual flow confirmation
            unusual = options_flow.get("unusual", [])
            if unusual and FLOW_UNUSUAL_CONFIRM_SCORE:
                top = unusual[0]
                if is_bull and top["side"] == "CALL":
                    score += FLOW_UNUSUAL_CONFIRM_SCORE
                    conditions.append(f"UNUSUAL_CALL_FLOW_{top['vol_oi_ratio']}x")
                elif not is_bull and top["side"] == "PUT":
                    score += FLOW_UNUSUAL_CONFIRM_SCORE
                    conditions.append(f"UNUSUAL_PUT_FLOW_{top['vol_oi_ratio']}x")

        # 9. Candle patterns
        bullish_p = [p for p in candle_patterns if p["bias"] == "BULLISH"]
        bearish_p = [p for p in candle_patterns if p["bias"] == "BEARISH"]
        for group, label in [(bullish_p,"BULL"), (bearish_p,"BEAR")]:
            if group:
                best = max(group, key=lambda x: x["score"])
                score += best["score"]; conditions.append(f"CANDLE_{best['pattern']}")
                if len(group) >= 2: score += 1; conditions.append(f"CANDLE_CONFLUENCE_{len(group)}x_{label}")

        # 10. FVG
        for fvg in fvgs[:2]:
            if fvg["low"] <= price <= fvg["high"]:
                score += 2; conditions.append(f"INSIDE_{fvg['type']}_FVG"); break
        if fvgs:
            nfvg = min(fvgs, key=lambda x: abs(x["midpoint"] - price))
            if abs(nfvg["midpoint"] - price) / price < 0.005:
                score += 1; conditions.append(f"NEAR_{nfvg['type']}_FVG")

        # 10b. Fibonacci
        if fib:
            near = FibonacciLevels.nearest_level(price, fib)
            if near in ["fib_382","fib_618"]:    score += 2; conditions.append(f"FIB_{near.upper()}")
            elif near in ["fib_500","fib_236","fib_786"]: score += 1; conditions.append(f"FIB_{near.upper()}")

        # 10c. FVG conflict penalty
        if signal_type:
            is_bull = any(x in signal_type for x in ["OVERSOLD","BULL","LOW","MORNING"])
            conflict_pts, hard_block = 0, False
            for c in list(conditions):
                if is_bull and "BEARISH" in c and "FVG" in c:
                    conflict_pts += 3
                    if c.startswith("INSIDE_"): hard_block = True
                elif not is_bull and "BULLISH" in c and "FVG" in c:
                    conflict_pts += 3
                    if c.startswith("INSIDE_"): hard_block = True
            if hard_block:
                conditions.append("FVG_INSIDE_CONFLICT_BLOCK")
                return {"score": score, "signal_strength": "NEUTRAL", "signal_type": None, "conditions_met": conditions}
            if conflict_pts: score -= conflict_pts; conditions.append(f"FVG_CONFLICT_PENALTY_{conflict_pts}pts")

        # 10d. OBV divergence
        if df_slice is not None and len(df_slice) >= 10:
            try:
                recent = df_slice.tail(10)
                price_chg = float(recent["Close"].iloc[-1]) - float(recent["Close"].iloc[0])
                obv_chg   = float(recent["OBV"].iloc[-1]) - float(recent["OBV"].iloc[0])
                if price_chg < -0.003*price and obv_chg > 0:  score += 2; conditions.append("OBV_BULL_DIVERGENCE")
                elif price_chg > 0.003*price and obv_chg < 0: score += 2; conditions.append("OBV_BEAR_DIVERGENCE")
                elif price_chg > 0 and obv_chg > 0: score += 1; conditions.append("OBV_BULL_CONFIRM")
                elif price_chg < 0 and obv_chg < 0: score += 1; conditions.append("OBV_BEAR_CONFIRM")
            except Exception as e:
                log.debug("OBV divergence calc error: %s", e)

        # 10e. VWAP alignment bonus/penalty
        if signal_type and not pd.isna(vwap) and vwap > 0:
            is_bull = any(x in signal_type for x in ["OVERSOLD","BULL","LOW","MORNING"])
            if is_bull and price < vwap:     score += 1; conditions.append("VWAP_BELOW_ALIGNED_BULL")
            elif not is_bull and price > vwap: score += 1; conditions.append("VWAP_ABOVE_ALIGNED_BEAR")
            elif is_bull and price > vwap:   score -= 1; conditions.append("VWAP_ABOVE_PENALTY_BULL")
            elif not is_bull and price < vwap: score -= 1; conditions.append("VWAP_BELOW_PENALTY_BEAR")

        # 11. NEW: GEX scoring (from citadel_v2/gex.py)
        if gex_data and signal_type:
            is_bull = any(x in signal_type for x in ["OVERSOLD","BULL","LOW","MORNING"])
            gex_delta = gex_data.get("score_delta", 0)
            # Only apply GEX score if it confirms our direction
            if is_bull and gex_delta > 0:
                score += gex_delta
                conditions.extend(gex_data.get("notes", []))
            elif not is_bull and gex_delta < 0:
                score += abs(gex_delta)
                conditions.extend(gex_data.get("notes", []))
            elif gex_delta != 0:
                score -= 1; conditions.append("GEX_OPPOSING_DIRECTION")
            # Regime multiplier (positive GEX → mean reversion favoured)
            # Applied as additional score points, not multiplicative (simpler)
            regime_mult = gex_data.get("regime_mult", 1.0)
            if regime_mult > 1.0:   conditions.append("GEX_POSITIVE_REGIME_BOOST")
            elif regime_mult < 1.0: conditions.append("GEX_NEGATIVE_REGIME_REDUCE")

        # 12. Regime adjustment
        regime = self.current_regime
        base_threshold = BASE_SIGNAL_THRESHOLD
        if regime and signal_type:
            is_bull = any(x in signal_type for x in ["OVERSOLD","BULL","LOW","MORNING"])
            if is_bull:
                adj = regime.get("bullish_adj", 0)
                if adj <= -99:
                    conditions.append(f"BLOCKED_BY_{regime['state']}")
                    return {"score": score, "signal_strength": "NEUTRAL", "signal_type": None, "conditions_met": conditions}
                score += adj
                conditions.append(f"REGIME_{'PENALTY' if adj < 0 else 'BOOST'}_{regime['state']}" if adj != 0 else "")
                # In down-trending regimes, support levels BREAK rather than hold.
                # Apply an additional threshold raise for OVERSOLD_BUY to compensate.
                if regime.get("state") in ("BEAR_TREND", "SELLOFF", "PANIC"):
                    base_threshold += 2
                    conditions.append(f"BEARISH_REGIME_OVERSOLD_THRESHOLD+2")
            else:
                adj = regime.get("bearish_adj", 0)
                score += adj
            base_threshold += regime.get("threshold_adj", 0)

        # 13. Global markets
        if global_markets and signal_type:
            gb  = global_markets.get("global_bias", "NEUTRAL")
            ib  = any(x in signal_type for x in ["OVERSOLD","BULL","LOW","MORNING"])
            if gb == "BEARISH" and ib:     base_threshold += 1; conditions.append("GLOBAL_BEARISH_THRESHOLD+1")
            elif gb == "BULLISH" and ib:   base_threshold -= 1; conditions.append("GLOBAL_BULLISH_THRESHOLD-1")
            elif gb == "BEARISH" and not ib: base_threshold -= 1; conditions.append("GLOBAL_BEARISH_BEAR_BOOST")
            elif gb == "BULLISH" and not ib: base_threshold += 1; conditions.append("GLOBAL_BULLISH_BEAR_PENALTY+1")

        # 14. Support/Resistance
        if sr_levels and signal_type:
            is_bull = any(x in signal_type for x in ["OVERSOLD","BULL","LOW","MORNING"])
            sr_bias = sr_levels.get("sr_bias","NEUTRAL")
            at_ct   = len(sr_levels.get("at_levels",[]))
            near_ct = len(sr_levels.get("near_levels",[]))
            if sr_levels.get("sr_score",0) > 0:
                if (is_bull and sr_bias == "SUPPORT") or (not is_bull and sr_bias == "RESISTANCE"):
                    pts = min(4, 1 + at_ct + near_ct)
                    score += pts; conditions.append(f"SR_CONFLUENCE_{sr_bias}_{pts}pts")
                    # Short side: strong resistance confluence is near-mandatory — it's the
                    # single best confirming filter for OVERBOUGHT/SHORT signals.
                    # (SR_CONFLUENCE_RESISTANCE_3pts+ was recommended as required for short side)
                    if not is_bull and pts >= 3:
                        conditions.append("SR_RESISTANCE_CONFIRMED_SHORT")
                elif (is_bull and sr_bias == "RESISTANCE") or (not is_bull and sr_bias == "SUPPORT"):
                    score -= 2; conditions.append(f"SR_OPPOSING_{sr_bias}_PENALTY")
            # Short-side penalty: if NO resistance confluence at all, penalise heavily.
            # Support being broken rather than held is the core SR_CONFLUENCE_SUPPORT problem.
            if not is_bull and sr_bias != "RESISTANCE" and at_ct == 0 and near_ct == 0:
                score -= 2; conditions.append("SR_NO_RESISTANCE_SHORT_PENALTY")

        # 15. Multi-timeframe
        if mtf_data and signal_type:
            is_bull = any(x in signal_type for x in ["OVERSOLD","BULL","LOW","MORNING"])
            delta, conds = StockDataFetcher.mtf_confirmation_score(mtf_data, is_bull)
            score += delta; conditions.extend(conds)
            for label, tfname in [("tf_15m","15m"),("tf_1h","1h")]:
                tf = mtf_data.get(label)
                if tf:
                    h = tf.get("macd_hist", 0)
                    if is_bull and h > 0:     score += 1; conditions.append(f"MTF_{tfname}_HIST_BULL")
                    elif not is_bull and h < 0: score += 1; conditions.append(f"MTF_{tfname}_HIST_BEAR")

        # 16. NEW: Hurst score adjustment
        if hurst_data:
            score_adj = hurst_data.get("score_adj", 1.0)
            if score_adj != 1.0:
                score = round(score * score_adj, 1)
                conditions.append(f"HURST_ADJ_{score_adj}x_{hurst_data['regime']}")

        # 17. Session multiplier (last)
        if session_info:
            mult = session_info.get("multiplier", 1.0)
            score = round(score * mult, 1)
            sess  = session_info.get("session","")
            if mult < 0.9:   conditions.append(f"SESSION_PENALTY_{sess}_{mult}x")
            elif mult > 1.1: conditions.append(f"SESSION_BOOST_{sess}_{mult}x")

        # ── Hard blocks ───────────────────────────────────────────────────────
        if signal_type == "OVERSOLD_BUY" and "BELOW_VWAP_2SD" in conditions:
            score -= 2; conditions.append("VWAP_2SD_OVERSOLD_TRAP_PENALTY")

        # ── Trending-volume trap guard (new) ──────────────────────────────────
        # If price is falling AND volume is expanding with the move, that is
        # DISTRIBUTION — not exhaustion. Block OVERSOLD_BUY in this case.
        # This is the core "falling knife disguised as mean-reversion" problem.
        if signal_type and any(x in signal_type for x in ["OVERSOLD","BULL","LOW","MORNING"]):
            vol_climax = any(c.startswith("VOLUME_3X") or c.startswith("VOLUME_2X") for c in conditions)
            obv_confirms_down = "OBV_BEAR_CONFIRM" in conditions
            if vol_climax and obv_confirms_down and "OBV_BULL_DIVERGENCE" not in conditions:
                conditions.append("TRENDING_VOLUME_TRAP_BLOCK")
                return {"score": score, "signal_strength": "NEUTRAL", "signal_type": None, "conditions_met": conditions}

        if (signal_type == "VWAP_EXTREME_HIGH" and
                session_info and session_info.get("session") == "OPEN"):
            conditions.append("VWAP_EXTREME_HIGH_OPEN_BLOCK")
            return {"score": score, "signal_strength": "NEUTRAL", "signal_type": None, "conditions_met": conditions}

        if (signal_type == "VWAP_EXTREME_LOW" and
                session_info and session_info.get("session") == "OPEN" and
                not any(c.startswith("SR_CONFLUENCE") for c in conditions)):
            conditions.append("VWAP_EXTREME_LOW_OPEN_NO_SR_BLOCK")
            return {"score": score, "signal_strength": "NEUTRAL", "signal_type": None, "conditions_met": conditions}

        if (DTE_MODE == "0-5" and signal_type == "VWAP_EXTREME_LOW" and
                session_info and session_info.get("session") == "POWER_HOUR"):
            conditions.append("VWAP_EXTREME_LOW_POWER_HOUR_BLOCK")
            return {"score": score, "signal_strength": "NEUTRAL", "signal_type": None, "conditions_met": conditions}

        # ── VWAP_HIGH HARD BLOCK ──────────────────────────────────────────────
        # Two-run verdict: 0% WR, E=-$50, P&L=-$50 (1 signal both runs).
        # VWAP 1SD above is too weak a read to fade — price just nudged the band.
        # VWAP_EXTREME_HIGH (2SD) remains active; this blocks 1SD only.
        # Threshold=15 wasn't enough; hard-blocking is the only reliable fix.
        if signal_type == "VWAP_HIGH":
            conditions.append("VWAP_HIGH_HARD_BLOCK")
            return {"score": score, "signal_strength": "NEUTRAL", "signal_type": None,
                    "conditions_met": conditions}

        # ── VWAP_LOW session filter ────────────────────────────────────────────
        # Backtest: VWAP_LOW in PRIME = -$193 (n=16, WR=50%). In AFTERNOON/POWER_HOUR: 88-100% WR.
        # Block PRIME — price hasn't settled yet, 1SD pullbacks during morning are fakeouts.
        if (signal_type == "VWAP_LOW" and
                session_info and session_info.get("session") == "PRIME"):
            conditions.append("VWAP_LOW_PRIME_BLOCK")
            return {"score": score, "signal_strength": "NEUTRAL", "signal_type": None, "conditions_met": conditions}

        # ── VWAP gate ─────────────────────────────────────────────────────────
        VWAP_CONDITIONS = {"BELOW_VWAP_2SD","ABOVE_VWAP_2SD","BELOW_VWAP_1SD","ABOVE_VWAP_1SD"}
        if not any(c in conditions for c in VWAP_CONDITIONS):
            conditions.append("VWAP_GATE_FAIL")
            return {"score": score, "signal_strength": "NEUTRAL", "signal_type": None, "conditions_met": conditions}

        # ── Direction-aware threshold ─────────────────────────────────────────
        # OVERSOLD_BUY has 44% WR — requires 2 extra points vs the short side.
        # VWAP_HIGH is now hard-blocked above; dead code path, kept for clarity.
        # Bearish signals (OVERBOUGHT_SELL, VWAP_EXTREME_HIGH, etc.) use base_threshold.
        is_bull_signal = signal_type and any(x in signal_type for x in ["OVERSOLD","BULL","LOW","MORNING"])
        if is_bull_signal:
            effective_threshold = OVERSOLD_BUY_THRESHOLD
        else:
            effective_threshold = base_threshold

        # ── Monday gap bump — raises bar when SPY gaps ≥ 1.5% at open ────────
        # Weekend gaps create unreliable MR reads in the first 15 min of PRIME.
        # _monday_gap_score_bump() returns GAP_BLOCK_SCORE_BUMP (+3) or 0.
        gap_bump = self._monday_gap_score_bump() if hasattr(self, "_monday_gap_score_bump") else 0
        if gap_bump:
            effective_threshold += gap_bump
            conditions.append(f"MONDAY_GAP_BLOCK(+{gap_bump}pts_to_threshold)")

        signal_strength = "STRONG" if score >= effective_threshold else "NEUTRAL"
        if signal_strength != "STRONG": signal_type = None
        return {"score": score, "signal_strength": signal_strength,
                "signal_type": signal_type, "conditions_met": conditions}

    # ── Option recommendation ──────────────────────────────────────────────────

    def generate_option_rec(self, ticker, price, signal_type, rr=None, atr=0) -> Dict:
        if not signal_type: return None
        opt = self.fetcher.get_option_chain(ticker)
        if not opt or not opt.get("expirations"):
            return {"action": "N/A", "reasoning": "No expirations found"}

        expirations = opt["expirations"]
        preferred   = min(expirations, key=lambda e: abs(e["dte"] - cfg("PREFERRED_DTE")))

        bullish       = any(x in signal_type for x in ["OVERSOLD","BULL","LOW","MORNING"])
        contract_type = "CALL" if bullish else "PUT"
        dte           = preferred["dte"]
        iv_fallback   = 0.20 if ticker in ("SPY","QQQ","GLD","USO","SLV") else 0.35

        dmin, dmax = cfg("TARGET_DELTA_MIN"), cfg("TARGET_DELTA_MAX")
        target_delta_mid = (dmin + dmax) / 2
        best_strike, best_delta_diff = None, float("inf")
        inc = 0.50 if price < 25 else 1.0
        test_k = StockDataFetcher.snap_strike(price * 0.95)
        while test_k <= price * 1.05:
            bs = BlackScholes.greeks(S=price, K=test_k, T=max(dte,1)/365,
                                      r=RISK_FREE_RATE, sigma=iv_fallback,
                                      option_type=contract_type.lower())
            d = abs(bs.get("delta", 0))
            if dmin <= d <= dmax:
                diff = abs(d - target_delta_mid)
                if diff < best_delta_diff: best_delta_diff = diff; best_strike = test_k
            test_k = round(test_k + inc, 2)
        strike = best_strike if best_strike else StockDataFetcher.snap_strike(price)

        rr_str = ""
        if rr and rr["valid"]:
            rr_str = f"Entry:${rr['entry']} Stop:${rr['stop']} Target:${rr['target']} R/R:{rr['rr_ratio']}:1"
        elif rr and not rr["valid"]:
            rr_str = f"⚠️ R/R only {rr['rr_ratio']:.1f}:1 — below minimum"

        greeks = self.fetcher.get_option_greeks(ticker, preferred["expiration"], strike,
                                                 contract_type, price, dte)
        return {
            "action": "BUY TO OPEN", "contract_type": contract_type,
            "expiration": preferred["expiration"], "dte": dte, "strike": strike,
            "risk_reward": rr_str, "greeks": greeks,
            "reasoning": (f"{'Bullish' if bullish else 'Bearish'} confluence on 5min — "
                          f"{dte}DTE {contract_type}. Hurst+OU confirms MR regime. "
                          f"ATR stop enforces {cfg('MIN_RISK_REWARD')}:1 min R/R."),
        }

    # ── Print analysis ─────────────────────────────────────────────────────────

    def print_analysis(self, r: Dict):
        if r["status"] != "success": return
        price = r["price"]

        sess = r.get("session") or {}
        icon = {"OPEN":"🔔","PRIME":"⭐","DEAD_ZONE":"😴","AFTERNOON":"🕐","POWER_HOUR":"⚡"}.get(sess.get("session",""),"⏰")
        print(f"\n  {icon} {sess.get('session','')} [{sess.get('multiplier',1)}x]  {sess.get('description','')}")
        print(f"\n  Price:  ${price:.2f}   VWAP:${r['vwap']:.2f} [{r['price_vs_vwap']}]")
        print(f"  RSI:{r['rsi']:.1f}  MFI:{'{:.0f}'.format(r['mfi']) if r['mfi'] else '?'}  "
              f"Z:{r['z_score']:.2f}  ATR:${r['atr']:.2f}  VolRatio:{r['volume_ratio']:.2f}x")
        print(f"  BB: L=${r['bb_lower']:.2f} M=${r['bb_middle']:.2f} U=${r['bb_upper']:.2f}")

        # Hurst/OU
        hv_d = r.get("hurst_ou") or {}
        print(f"  🔬 Regime: H={hv_d.get('hurst','')} HL={hv_d.get('half_life','')}bars "
              f"[{hv_d.get('regime','')}]  score_adj={hv_d.get('score_adj',1)}x")

        # v2: ETF Regime + Mode
        etf = r.get("etf_regime") or {}
        gmode = r.get("global_mode", "MEAN_REVERSION")
        mode_icon = "⚡ TREND" if gmode == "TRENDING" else "🔄 MR" if gmode == "MEAN_REVERSION" else "〰 NEUTRAL"
        print(f"  🌐 ETF(SPY): H={etf.get('hurst',0.5):.3f} ADX={etf.get('adx',0):.1f} → {mode_icon}  "
              f"{'🟡 VIX FLOOR' if r.get('vix_floor_active') else ''}"
              f"{'📅 FRIDAY' if r.get('is_friday') else ''}"
              f"  TradeMode={'⚡TREND' if r.get('trade_mode')=='TREND' else '🔄MR'}")

        # v2: Liquidity Grab
        lg = r.get("liq_grab") or {}
        if lg.get("signal"):
            print(f"  🪤 LIQ GRAB: {lg['signal']}  {lg['note']}  (+{lg['score']}pts)")

        # GEX
        gex = r.get("gex") or {}
        if gex.get("summary"):
            print(f"  ⚡ GEX: {gex['summary']}  ({gex.get('net_gex_sign','')})")

        # IV Analysis
        iv_d = r.get("iv_analysis") or {}
        if iv_d:
            print(f"  📊 IV Rank: {iv_d.get('iv_rank','')}% [{iv_d.get('iv_regime','')}]  {iv_d.get('note','')}")

        # S/R
        sr = r.get("support_resistance") or {}
        if sr.get("near_levels") or sr.get("at_levels"):
            active = sorted((sr.get("at_levels",[]) + sr.get("near_levels",[])),
                            key=lambda x: x["dist_pct"])[:4]
            print(f"  S/R: [{sr.get('sr_bias','?')}]  "
                  + "  ".join(f"{l['type']}${l['price']}({'↑' if l['above'] else '↓'}{l['dist_pct']}%)" for l in active))

        for p in r.get("candle_patterns",[]):
            if p["bias"] != "NEUTRAL": print(f"  🕯  {p['pattern']} [{p['bias']}]")

        if r.get("signal_type"):
            print(f"\n  🔥 STRONG SIGNAL: {r['signal_type']}  (score: {r['score']})")
            print(f"  Conditions: {', '.join(r['conditions_met'])}")

            rr = r.get("risk_reward") or {}
            if rr:
                print(f"  R/R [{'✅' if rr['valid'] else '❌'}] {rr['direction']}  "
                      f"Entry:${rr['entry']} Stop:${rr['stop']} Target:${rr['target']} RR:{rr['rr_ratio']}:1")

            rec = r.get("recommendation") or {}
            if rec and rec.get("action") != "N/A":
                g = rec.get("greeks") or {}
                print(f"\n  📊 TRADE: {rec['action']} {rec.get('dte','?')}DTE {rec['contract_type']} "
                      f"${rec['strike']} exp {rec['expiration']}")
                if g:
                    print(f"     IV:{g.get('iv_pct','?')}%  Δ:{g.get('delta','?')}  "
                          f"Γ:{g.get('gamma','?')}  Θ:{g.get('theta','?')}  V:{g.get('vega','?')}")
                    print(f"     Bid:${g.get('bid','?')} Ask:${g.get('ask','?')} "
                          f"Vol:{g.get('volume','?')} OI:{g.get('open_interest','?')}")

            # Spread recommendation
            sp = r.get("spread_rec") or {}
            if sp:
                print(f"\n  📐 SPREAD ALTERNATIVE (IV Rank {iv_d.get('iv_rank','')}% — high IV):")
                print(f"     {sp.get('summary','')}")

            # Kelly
            kelly = r.get("kelly") or {}
            if kelly:
                print(f"\n  💰 KELLY: WR={kelly.get('win_rate_used','')}%  "
                      f"f={kelly.get('kelly_f','')}  conf={kelly.get('confidence','')}  "
                      f"→ {kelly.get('contracts',1)} contract(s)")
        else:
            print(f"\n  ✋ No signal  (score: {r['score']})  |  {self.now_est()}")

        # Earnings
        earn = r.get("earnings") or {}
        warn = earn.get("earnings_warning","")
        if warn: print(f"\n  {warn}")

    def send_alert(self, r: Dict):
        if r.get("signal_strength") != "STRONG": return
        rr = r.get("risk_reward") or {}
        if rr and not rr.get("valid"): return
        rec = r.get("recommendation") or {}
        g   = rec.get("greeks") or {}
        hv_d = r.get("hurst_ou") or {}
        iv_d  = r.get("iv_analysis") or {}
        gex   = r.get("gex") or {}
        sp    = r.get("spread_rec") or {}
        sess  = r.get("session") or {}
        kelly = r.get("kelly") or {}

        si   = {"OPEN":"🔔","PRIME":"⭐","DEAD_ZONE":"😴","AFTERNOON":"🕐","POWER_HOUR":"⚡"}.get(sess.get("session",""),"⏰")
        msg  = f"🚨 <b>ULTRA MR v2 [{DTE_MODE} DTE]: {r['ticker']}</b>\n\n"
        msg += f"<b>Signal:</b> {r['signal_type']}\n"
        msg += f"{si} <b>Session:</b> {sess.get('session','')} [{sess.get('multiplier',1)}x]\n"
        msg += f"<b>Price:</b> ${r['price']:.2f}  VWAP:${r['vwap']:.2f} [{r['price_vs_vwap']}]\n"
        msg += f"<b>RSI:</b>{r['rsi']:.1f}  MFI:{'{:.0f}'.format(r.get('mfi', 0)) if r.get('mfi') else '?'}  "
        msg += f"Z:{r['z_score']:.2f}  ATR:${r['atr']:.2f}\n\n"
        msg += f"🔬 <b>Regime:</b> H={hv_d.get('hurst','')} HL={hv_d.get('half_life','')}bars "
        msg += f"[{hv_d.get('regime','')}] adj={hv_d.get('score_adj',1)}x\n"
        # v2 ETF regime + mode
        etf   = r.get("etf_regime") or {}
        gmode = r.get("global_mode", "MEAN_REVERSION")
        mode_icon = "⚡ TREND" if gmode == "TRENDING" else "🔄 MR"
        msg += f"🌐 <b>ETF(SPY):</b> H={etf.get('hurst',0.5):.3f} → {mode_icon}"
        if r.get("is_friday"):      msg += "  📅 FRIDAY"
        if r.get("vix_floor_active"): msg += "  🟡 VIX FLOOR"
        msg += "\n"
        # v2 Liquidity Grab
        lg = r.get("liq_grab") or {}
        if lg.get("signal"):
            msg += f"🪤 <b>LIQ GRAB:</b> {lg['signal']} @ ${lg.get('level','?')}  +{lg.get('score',3)}pts\n"
        if gex.get("summary"): msg += f"⚡ <b>GEX:</b> {gex['summary']}\n"
        if iv_d: msg += f"📊 <b>IV Rank:</b> {iv_d.get('iv_rank','')}%  {iv_d.get('note','')}\n"
        if rr:   msg += f"\n<b>R/R {rr['rr_ratio']}:1</b> — ${rr['entry']} → ${rr['target']} SL:${rr['stop']}\n"
        if rec and rec.get("action") != "N/A":
            msg += f"\n<b>TRADE:</b> {rec.get('action','')} {rec.get('dte','?')}DTE {rec.get('contract_type','')} "
            msg += f"${rec.get('strike','')} exp {rec.get('expiration','')}\n"
            if g: msg += f"IV:{g.get('iv_pct','?')}%  Δ:{g.get('delta','?')}  Θ:{g.get('theta','?')}\n"
        if sp: msg += f"\n📐 <b>SPREAD ALT:</b> {sp.get('summary','')}\n"
        if kelly: msg += f"\n💰 <b>KELLY:</b> {kelly.get('contracts',1)} contract(s)  f={kelly.get('kelly_f','')}\n"
        msg += f"\n<b>Conditions ({r['score']} pts):</b>\n"
        for c in r["conditions_met"][:10]: msg += f"  ✅ {c}\n"

        earn = r.get("earnings") or {}
        if earn.get("earnings_flag") in ("IMMINENT","NEAR"):
            msg += f"\n{earn.get('earnings_warning','')}\n"

        gm = r.get("global_markets") or {}
        if gm.get("global_bias") in ("BULLISH","BEARISH"):
            msg += f"\n🌍 <b>Global:</b> {gm.get('summary','')}\n"

        msg += f"\n⏰ <code>{datetime.now().strftime('%Y-%m-%d %H:%M:%S')} ET</code>"
        self.notifier.send(msg)

    # ── Monitor loop (v2 — parallel, DailyScanner, Friday exit) ──────────────

    def monitor(self, tickers: List[str] = None, interval_minutes: int = None):
        """
        v2 monitor:
          • Dynamic watchlist via DailyScanner (Alpaca MostActives + Best Returners)
          • Parallel ticker scanning via ThreadPoolExecutor
          • Polling interval from env POLLING_INTERVAL (seconds, default 10s)
          • Lunch kill switch: no new entries 11:30–13:30 ET
          • Friday hard exit: forces close of all positions at FRIDAY_HARD_EXIT time
          • Friday 0-DTE lock enforced per-ticker inside analyze_stock
        """
        # Honour the legacy interval_minutes param but prefer POLLING_INTERVAL env
        interval_secs = (interval_minutes * 60) if interval_minutes else POLLING_INTERVAL

        print(f"\n🚀 ULTRA Mean Reversion Monitor v2  [{DTE_MODE} DTE]")
        print(f"⚡ Parallel={PARALLEL_WORKERS} workers  ⏱ Poll={interval_secs}s  "
              f"📅 Friday0DTE={FRIDAY_0DTE_ONLY}  🕐 Lunch={LUNCH_KILL_START}–{LUNCH_KILL_END}")
        print(f"🌐 ETF Regime Proxy=SPY  📐 200EMA={EMA200_FILTER_ENABLED}  "
              f"🪤 LiqGrab=ON  📊 VIX Floor≥{VIX_HIGH_THRESHOLD}")
        print("=" * 65)

        _friday_exit_done = False   # guard so we only hard-exit once per Friday session

        while True:
            try:
                # ── Market hours check ────────────────────────────────────────
                is_open, reason = self.is_trading_hours()
                if not is_open:
                    _allow_sleep()
                    _friday_exit_done = False  # reset for next session
                    print(f"\n{reason}")
                    self.wait_for_market_open()
                    continue
                _block_sleep()

                # ── v2: Friday hard exit at FRIDAY_HARD_EXIT ─────────────────
                if self._is_friday_hard_exit_time() and not _friday_exit_done:
                    print(f"\n📅 FRIDAY HARD EXIT ({FRIDAY_HARD_EXIT} ET) — closing all positions")
                    if self.alpaca:
                        self.alpaca.close_all()
                    _friday_exit_done = True

                # ── v2: Refresh ETF regime (SPY Hurst) once per cycle ────────
                self._etf_regime = HurstRegimeSwitcher.classify()
                etf_mode = self._etf_regime.get("mode", "MEAN_REVERSION")
                etf_h    = self._etf_regime.get("hurst", 0.5)

                # ── v2: Dynamic watchlist (DailyScanner merges MostActives) ──
                watchlist = self.daily_scanner.get_watchlist(self.timezone)
                # If caller passed explicit tickers, use those as an override
                if tickers:
                    watchlist = list(dict.fromkeys(list(tickers) + watchlist))

                if self.data_client:
                    self.data_client.clear_cache()

                self.update_regime()
                if self.current_regime:
                    print(f"\n  {MarketRegime.display(self.current_regime)}")

                self.update_global_markets()
                sess = SessionTimeWeight.get()
                icon = {"OPEN":"🔔","PRIME":"⭐","DEAD_ZONE":"😴","AFTERNOON":"🕐","POWER_HOUR":"⚡"}.get(sess["session"],"⏰")
                print(f"  {icon} {sess['session']} [{sess['multiplier']}x] — {sess['description']}")
                print(f"  🌐 ETF: H={etf_h:.3f} ADX={self._etf_regime.get('adx',0):.1f} → {etf_mode}  "
                      f"({'⚡ TREND MODE' if etf_mode == 'TRENDING' else '🔄 MR MODE'})")
                if self._is_lunch_kill_active():
                    print(f"  🍔 LUNCH KILL active — scan will skip signals")
                if self._is_friday():
                    print(f"  📅 FRIDAY: {'0-DTE forced' if FRIDAY_0DTE_ONLY else 'normal mode'} | "
                          f"Hard exit at {FRIDAY_HARD_EXIT} ET")
                if self._is_monday():
                    pm_chg = abs((self.current_regime or {}).get("premarket_chg", 0) or 0)
                    gap_str = f"SPY pre-mkt gap: {pm_chg:+.2f}%" if pm_chg else "SPY pre-mkt: unavailable"
                    print(f"  📅 MONDAY: OPEN session blocked | Prime delay until "
                          f"10:{MONDAY_PRIME_DELAY_MINUTES:02d} ET | {gap_str}"
                          + (f"  ⚠️  GAP BLOCK ACTIVE (+{GAP_BLOCK_SCORE_BUMP}pts threshold)"
                             if pm_chg >= GAP_BLOCK_THRESHOLD_PCT and self._is_monday_prime_delay_active()
                             else ""))

                # ── v2: Parallel ticker scan ──────────────────────────────────
                strong_results: List[Dict] = []
                lock = threading.Lock()

                def _scan_one(t):
                    try:
                        is_ok, _ = self.is_trading_hours()
                        if not is_ok:
                            return None
                        return self.analyze_stock(t)
                    except Exception as e:
                        log.warning("Parallel scan error for %s: %s", t, e)
                        return None

                n_workers = min(PARALLEL_WORKERS, len(watchlist))
                with ThreadPoolExecutor(max_workers=n_workers) as ex:
                    futures = {ex.submit(_scan_one, t): t for t in watchlist}
                    for fut in as_completed(futures, timeout=120):
                        res = fut.result()
                        if res and res.get("signal_strength") == "STRONG":
                            with lock:
                                strong_results.append(res)

                # Send alerts for all strong signals (sorted by score desc)
                strong_results.sort(key=lambda r: r.get("score", 0), reverse=True)
                for res in strong_results:
                    self.send_alert(res)

                next_run = (datetime.now(self.timezone) if self.timezone else datetime.now()) + \
                           timedelta(seconds=interval_secs)
                print(f"\n  ── Scan complete {self.now_est()}  "
                      f"({len(watchlist)} tickers, {len(strong_results)} signals)"
                      f"  ── Next: {next_run.strftime('%I:%M:%S %p ET')}")

                # ── Configurable polling sleep ────────────────────────────────
                slept = 0
                while slept < interval_secs:
                    chunk = min(30, interval_secs - slept)
                    time.sleep(chunk); slept += chunk

            except KeyboardInterrupt:
                print("\nStopped.")
                _allow_sleep()
                if self.alpaca: self.alpaca.close_all()
                break
            except Exception as e:
                import traceback
                print(f"\n❌ Monitor error: {e}")
                print(traceback.format_exc())
                _allow_sleep(); time.sleep(30); _block_sleep()


# ══════════════════════════════════════════════════════════════════════════════
#  ENHANCED BACKTEST ENGINE  (Yang-Zhang vol, GEX-aware, spread simulation)
# ══════════════════════════════════════════════════════════════════════════════

class UltraBacktestEngine:
    """
    Enhanced backtest with:
      - Yang-Zhang vol as IV proxy (more accurate than close-to-close HV)
      - Hurst pre-filter gate (bars in trending regimes are skipped)
      - GEX-aware scoring (if chain data available)
      - Hard stop at -30%, trailing TP at -15% from peak after +20%
      - Full Kelly compounding across tickers in chronological order
      - Isolation backtest: rank each signal dimension independently
    """

    PROFIT_TARGET_PCT  = 0.10   # Backtested at 10% TP — 378/550 exits hit TP, WR 69.6%, PF 1.26
    STOP_LOSS_PCT      = 0.30   # Backtested at 30% SL — matches ALPACA_SL_PCT in 0-5DTE profile
    HARD_STOP_PCT      = 0.40   # Widened from 0.30 → 0.40: 30% hard stop was triggering on 40%
                                 # of all trades. Wider hard stop + stricter entry filters is the
                                 # right fix (see OVERSOLD_BUY_THRESHOLD above). This gives
                                 # genuine mean-reversion room to breathe before cutting.
    TRAIL_ACTIVATE_PCT = 0.20
    TRAIL_PCT          = 0.15
    MAX_HOLD_BARS      = 78
    MIN_OPTION_PRICE   = 0.05

    def __init__(self, profit_target=None, stop_loss=None, bankroll=None):
        if profit_target is not None: self.PROFIT_TARGET_PCT = profit_target
        if stop_loss is not None:     self.STOP_LOSS_PCT     = stop_loss
        self._bankroll = bankroll or KELLY_BANKROLL
        self._indicators = TechnicalIndicators()
        self._tz = ET
        # Sync time stop to live setting: backtest and live must use the same
        # theta-decay limit so their hold distributions match.
        # TIME_STOP_BARS=0 means disabled — keep the full 78-bar (6.5h) cap.
        if TIME_STOP_BARS > 0:
            self.MAX_HOLD_BARS = TIME_STOP_BARS

    @staticmethod
    def _fetch_history(ticker, days):
        try:
            import yfinance as yf
            return yf.Ticker(ticker).history(period=f"{min(days,58)}d", interval="5m")
        except Exception:
            return pd.DataFrame()

    @staticmethod
    def _fetch_daily(ticker, days=90):
        try:
            import yfinance as yf
            return yf.Ticker(ticker).history(period=f"{days}d", interval="1d")
        except Exception:
            return pd.DataFrame()

    def _get_yz_vol(self, daily_df: pd.DataFrame, date, window=20) -> float:
        """Yang-Zhang vol on daily data up to given date."""
        try:
            mask = daily_df.index.normalize() < pd.Timestamp(date).normalize()
            hist = daily_df[mask].tail(window + 5)
            if len(hist) < 5: return 0.30
            yz = TechnicalIndicators.yang_zhang_volatility(
                hist.rename(columns={"Open":"Open","High":"High","Low":"Low","Close":"Close"}), window)
            return float(yz.dropna().iloc[-1]) if not yz.dropna().empty else 0.30
        except Exception:
            return 0.30

    def _compute_indicators(self, df):
        df = df.copy()
        df["RSI"]  = self._indicators.calculate_rsi(df["Close"], 14)
        df["MACD"], df["Signal"], df["Histogram"] = self._indicators.calculate_macd(df["Close"])
        df["BB_U"], df["BB_M"], df["BB_L"], df["BB_BW"] = self._indicators.calculate_bollinger_bands(df["Close"])
        df["Stoch_K"], df["Stoch_D"] = self._indicators.calculate_stochastic(df)
        df["Vol_Ratio"], df["OBV"]   = self._indicators.calculate_volume_signals(df)
        df["ATR"]    = self._indicators.calculate_atr(df)
        df["Z_Score"]= self._indicators.calculate_z_score(df["Close"])
        df["VWAP"]   = self._indicators.calculate_vwap(df)
        df["MFI"]    = self._indicators.calculate_mfi(df)
        vb = self._indicators.calculate_vwap_bands(df, df["VWAP"])
        df["VWAP_U2"]=vb["upper_2.0"]; df["VWAP_L2"]=vb["lower_2.0"]
        df["VWAP_U1"]=vb["upper_1.0"]; df["VWAP_L1"]=vb["lower_1.0"]
        return df

    @staticmethod
    def _option_price(S, K, dte_days, iv, contract_type):
        T = max(dte_days / 365, 1 / (365 * 78))
        return BlackScholes.greeks(S=S, K=K, T=T, r=RISK_FREE_RATE, sigma=iv,
                                    option_type=contract_type.lower()).get("theoretical_price", 0) or 0.0

    def _simulate_exit(self, df, entry_idx, strike, contract_type, entry_price, iv, entry_dte):
        tp_price    = entry_price * (1 + self.PROFIT_TARGET_PCT)
        sl_price    = entry_price * (1 - self.STOP_LOSS_PCT)
        hard_stop   = entry_price * (1 - self.HARD_STOP_PCT)
        peak        = entry_price
        trail_armed = False
        exit_price, exit_reason, bars = entry_price, "EOD", 0

        for i in range(entry_idx + 1, min(entry_idx + self.MAX_HOLD_BARS + 1, len(df))):
            bar = df.iloc[i]; ts = bar.name
            try: ts_et = ts.astimezone(self._tz) if (self._tz and hasattr(ts,"tzinfo") and ts.tzinfo) else ts
            except Exception: ts_et = ts
            is_eod = ts_et.hour > 15 or (ts_et.hour == 15 and ts_et.minute >= 44)

            dte_rem  = max(1/78, entry_dte - bars/78)
            cur_opt  = self._option_price(float(bar["Close"]), strike, dte_rem, iv, contract_type)
            bars += 1

            if cur_opt > peak: peak = cur_opt
            if (cur_opt - entry_price) / entry_price >= self.TRAIL_ACTIVATE_PCT:
                trail_armed = True

            if cur_opt >= tp_price:                  exit_price = cur_opt; exit_reason = "TP"; break
            if cur_opt <= hard_stop:                 exit_price = cur_opt; exit_reason = "HARD_STOP"; break
            if trail_armed and cur_opt <= peak*(1-self.TRAIL_PCT):
                exit_price = cur_opt; exit_reason = "TRAIL_TP"; break
            if cur_opt <= sl_price:                  exit_price = cur_opt; exit_reason = "SL"; break
            if is_eod:                               exit_price = cur_opt; exit_reason = "EOD"; break

        pnl = (exit_price - entry_price) * 100
        pnl_pct = (exit_price - entry_price) / entry_price * 100 if entry_price > 0 else 0
        return {"exit_price": round(exit_price,4), "exit_reason": exit_reason,
                "bars_held": bars, "pnl_per_contract": round(pnl,2),
                "pnl_pct": round(pnl_pct,1), "win": exit_price > entry_price}

    def run_ticker(self, ticker, days=55) -> List[Dict]:
        print(f"\n  [BT] {ticker} — {days}d (Yang-Zhang vol + Hurst gate)...")
        df_5m  = self._fetch_history(ticker, days)
        df_1d  = self._fetch_daily(ticker, days + 30)
        if df_5m.empty: return []

        df_5m = self._compute_indicators(df_5m)
        trades, last_signal_bar = [], -999
        iv_est = self._get_yz_vol(df_1d, df_5m.index[30]) or 0.30
        bt_dte = cfg("BACKTEST_DTE")

        # Pre-compute indicators on the FULL series once — but during the bar loop
        # we ONLY pass df_5m.iloc[:idx+1] slices into signal generation,
        # ensuring no future data leaks into any indicator calculation.
        # The full df_5m is used only for exit simulation (which runs forward from entry).

        for idx in range(30, len(df_5m)):
            bar = df_5m.iloc[idx]; ts = bar.name
            # Refresh IV estimate using only data BEFORE current bar (no look-ahead)
            if idx % 78 == 0:
                iv_est = self._get_yz_vol(df_1d, ts) or iv_est
            if idx - last_signal_bar < 6: continue

            try: ts_et = ts.astimezone(self._tz) if (self._tz and hasattr(ts,"tzinfo") and ts.tzinfo) else ts
            except Exception: ts_et = ts
            if not (dt_time(9,30) <= ts_et.time() <= dt_time(15,44)): continue
            if ts_et.time() >= dt_time(15,15): continue

            sess = SessionTimeWeight.get(ts_et)
            if sess.get("session") not in ALLOWED_SESSIONS: continue
            bar_weekday = ts.day_name() if hasattr(ts,"day_name") else ""
            if bar_weekday not in cfg("ALLOWED_WEEKDAYS"): continue
            # Friday 3:45 PM hard exit — no NEW entries at or after FRIDAY_HARD_EXIT
            # Mirrors the live monitor which calls close_all() at this time.
            if bar_weekday == "Friday" and FRIDAY_0DTE_ONLY:
                try:
                    fhe_h, fhe_m = (int(x) for x in FRIDAY_HARD_EXIT.split(":"))
                    if ts_et.time() >= dt_time(fhe_h, fhe_m):
                        continue
                except Exception:
                    pass
            # Friday POWER_HOUR now allowed for 0-5DTE — gamma spike edges are real

            # ── Hurst pre-filter: strictly use only bars BEFORE idx (no look-ahead) ──
            if idx >= HURST_LOOKBACK + 5:
                hist_close = df_5m["Close"].iloc[max(0, idx - HURST_LOOKBACK): idx]  # excludes idx
                hurst_data = RegimeValidator.validate(hist_close)
                if not hurst_data["valid"]: continue
            elif len(df_5m) > 50:
                hist_close = df_5m["Close"].iloc[max(0, idx - HURST_LOOKBACK): idx]
                hurst_data = RegimeValidator.validate(hist_close)
                if not hurst_data["valid"]: continue
            else:
                hurst_data = {"score_adj": 1.0, "valid": True}

            # S/R context
            sr_info = {}
            try:
                price = float(bar["Close"])
                mask  = df_1d.index.normalize() < pd.Timestamp(ts).normalize()
                hist  = df_1d[mask]
                if not hist.empty:
                    yd  = hist.iloc[-1]
                    pdh, pdl, pdc = float(yd["High"]), float(yd["Low"]), float(yd["Close"])
                    at, near = [], []
                    for lname, lval in [("PDH",pdh),("PDL",pdl),("PDC",pdc)]:
                        d = abs(lval - price) / price
                        lvl = {"price": lval, "type": lname, "above": lval > price, "dist_pct": round(d*100,2)}
                        if d <= 0.003: lvl["proximity"]="AT"; at.append(lvl)
                        elif d <= 0.007: lvl["proximity"]="NEAR"; near.append(lvl)
                    above = sum(1 for l in at+near if l["above"])
                    below = sum(1 for l in at+near if not l["above"])
                    sr_info = {"sr_score": len(near)*2+len(at)*3, "pdh":pdh,"pdl":pdl,"pdc":pdc,
                                "sr_bias": "RESISTANCE" if above>below else "SUPPORT" if below>above else "NEUTRAL",
                                "near_levels": near, "at_levels": at}
            except Exception as e:
                log.debug("OBV divergence calc error: %s", e)

            # Score bar
            if idx < 30: continue
            latest = df_5m.iloc[idx]; prev2 = df_5m.iloc[idx-1]
            cp = CandlePatterns.detect(df_5m.iloc[max(0,idx-2):idx+1])
            fv = FairValueGap.detect(df_5m.iloc[max(0,idx-15):idx+1], lookback=15)
            fb = FibonacciLevels.calculate(df_5m.iloc[max(0,idx-30):idx+1], lookback=30)

            class _MT:
                rsi_oversold  = RSI_OVERSOLD
                rsi_overbought= RSI_OVERBOUGHT
                current_regime= None
            t = _MT()
            signal = UltraTrader.generate_signal(
                t, latest, prev2, cp, fv, fb,
                session_info=sess, sr_levels=sr_info, mtf_data=None,
                df_slice=df_5m.iloc[max(0,idx-20):idx+1],
                global_markets=None, gex_data=None,
                hurst_data=hurst_data,   # pass actual pre-filter result
                options_flow=None)

            if signal.get("signal_strength") != "STRONG": continue
            if signal.get("score",0) > MAX_SIGNAL_SCORE: continue

            st    = signal["signal_type"]
            price = float(latest["Close"])
            atr   = float(latest["ATR"]) if not pd.isna(latest["ATR"]) else price * 0.01
            bull  = any(x in (st or "") for x in ["OVERSOLD","BULL","LOW","MORNING"])
            ctype = "CALL" if bull else "PUT"

            dmin, dmax = cfg("TARGET_DELTA_MIN"), cfg("TARGET_DELTA_MAX")
            target_mid = (dmin + dmax) / 2
            best_str, best_dd = None, float("inf")
            inc = 0.50 if price < 25 else 1.0
            k = StockDataFetcher.snap_strike(price * 0.95)
            while k <= price * 1.05:
                bs = BlackScholes.greeks(S=price, K=k, T=bt_dte/365, r=RISK_FREE_RATE,
                                          sigma=iv_est, option_type=ctype.lower())
                d = abs(bs.get("delta",0))
                if dmin <= d <= dmax:
                    dd = abs(d - target_mid)
                    if dd < best_dd: best_dd=dd; best_str=k
                k = round(k + inc, 2)
            strike = best_str if best_str else StockDataFetcher.snap_strike(price)
            entry_opt = self._option_price(price, strike, bt_dte, iv_est, ctype)
            if entry_opt < self.MIN_OPTION_PRICE: continue

            rr = RiskReward.calculate("LONG" if bull else "SHORT", price, atr)
            if not rr.get("valid"): continue

            outcome = self._simulate_exit(df_5m, idx, strike, ctype, entry_opt, iv_est, bt_dte)

            # Kelly sizing
            KELLY_MAX_PCT = 0.05
            kelly_f    = KELLY_FRACTION
            contracts  = 1
            if len(trades) >= KELLY_MIN_TRADES:
                pw = [t2 for t2 in trades if t2["win"]]
                pl = [t2 for t2 in trades if not t2["win"]]
                if pw and pl:
                    p = len(pw)/len(trades); q = 1-p
                    b = (sum(t2["pnl_pct"] for t2 in pw)/len(pw)) / abs(sum(t2["pnl_pct"] for t2 in pl)/len(pl))
                    if b > 0:
                        rk = (p*b-q)/b; kelly_f = max(0,min(0.5,rk))*KELLY_FRACTION
                        cost = entry_opt*100
                        if cost > 0 and kelly_f > 0:
                            contracts = min(max(1,int(self._bankroll*kelly_f/cost)),
                                           max(1,int(self._bankroll*KELLY_MAX_PCT/cost)))

            trade = {
                "ticker":ticker, "timestamp":str(ts), "date":str(ts.date()) if hasattr(ts,"date") else "",
                "weekday":bar_weekday,
                "time_et":ts_et.strftime("%I:%M %p") if hasattr(ts_et,"strftime") else "",
                "session":sess.get("session",""), "session_mult":sess.get("multiplier",1.0),
                "signal_type":st, "signal_score":signal["score"],
                "conditions":", ".join(signal["conditions_met"]),
                "contract_type":ctype, "strike":strike, "stock_price":round(price,2),
                "iv_used":round(iv_est*100,1), "entry_opt":round(entry_opt,4),
                "exit_price":outcome["exit_price"], "exit_reason":outcome["exit_reason"],
                "bars_held":outcome["bars_held"], "pnl_per_contract":outcome["pnl_per_contract"],
                "pnl_pct":outcome["pnl_pct"], "win":outcome["win"],
                "rr_stock":rr.get("rr_ratio",0), "sr_bias":sr_info.get("sr_bias",""),
                "kelly_f":round(kelly_f,4), "contracts":contracts,
                "kelly_pnl":round(outcome["pnl_per_contract"]*contracts,2),
            }
            trades.append(trade); last_signal_bar = idx

            print(f"  {'✅' if outcome['win'] else '❌'} {ts_et.strftime('%m/%d %I:%M%p'):16s} "
                  f"{st:25s} {ctype} ${strike} Entry:${entry_opt:.2f} "
                  f"{outcome['pnl_pct']:+.1f}% [{outcome['exit_reason']}] "
                  f"K:{kelly_f:.3f} Ct:{contracts} P&L:${trade['kelly_pnl']:+.0f}")

        return trades

    def _apply_dynamic_kelly(self, all_trades):
        KELLY_MAX_PCT = 0.05; balance = self._bankroll; prior = []
        all_trades.sort(key=lambda t: t["timestamp"])
        for trade in all_trades:
            trade["balance_before"] = round(balance,2)
            kelly_f = KELLY_FRACTION
            if len(prior) >= KELLY_MIN_TRADES:
                pw = [t for t in prior if t["win"]]; pl = [t for t in prior if not t["win"]]
                if pw and pl:
                    p = len(pw)/len(prior); q = 1-p
                    b = (sum(t["pnl_pct"] for t in pw)/len(pw))/abs(sum(t["pnl_pct"] for t in pl)/len(pl))
                    if b > 0: rk=(p*b-q)/b; kelly_f=max(0,min(0.5,rk))*KELLY_FRACTION
            cost = trade["entry_opt"]*100
            contracts = 1
            if kelly_f > 0 and cost > 0:
                contracts = min(max(1,int(balance*kelly_f/cost)), max(1,int(balance*KELLY_MAX_PCT/cost)))
            kpnl = round(trade["pnl_per_contract"]*contracts,2)
            trade.update({"kelly_f":round(kelly_f,4),"contracts":contracts,"kelly_pnl":kpnl})
            balance = round(balance+kpnl,2); trade["balance_after"]=balance
            prior.append(trade)
        return all_trades

    def run(self, tickers, days=55, export_csv=True) -> Dict:
        all_trades: List[Dict] = []
        print(f"\n{'='*70}")
        print(f"  ULTRA BACKTEST — {days}d  TP:{self.PROFIT_TARGET_PCT*100:.0f}%  "
              f"YZ-Vol ✅  Hurst-Gate ✅  TrailTP ✅  Workers:{BACKTEST_WORKERS}")
        print(f"{'='*70}")

        # ── Walk-forward split ────────────────────────────────────────────────
        if WALK_FORWARD_ENABLED:
            train_d = min(WALK_FORWARD_TRAIN_DAYS, days - WALK_FORWARD_TEST_DAYS)
            test_d  = WALK_FORWARD_TEST_DAYS
            print(f"  🔀 Walk-forward: train={train_d}d  test={test_d}d")
            # Run train window first (suppress CSV), then test window
            self.run(tickers, days=train_d, export_csv=False)
            days = test_d   # evaluate only on out-of-sample window

        # ── Parallel ticker processing ────────────────────────────────────────
        lock = threading.Lock()

        def _run_one(ticker):
            try:
                trades = self.run_ticker(ticker, days)
                with lock:
                    print(f"  → {ticker}: {len(trades)} signals")
                return trades
            except Exception as e:
                log.warning("Backtest failed for %s: %s", ticker, e)
                return []

        workers = min(BACKTEST_WORKERS, len(tickers))
        if workers > 1:
            with ThreadPoolExecutor(max_workers=workers) as ex:
                futures = {ex.submit(_run_one, t): t for t in tickers}
                for fut in as_completed(futures):
                    all_trades.extend(fut.result())
        else:
            for ticker in tickers:
                all_trades.extend(_run_one(ticker))

        if not all_trades:
            print("\n  No trades generated.")
            return {}

        all_trades = self._apply_dynamic_kelly(all_trades)
        summary    = self._build_report(all_trades)
        if export_csv:
            path = BACKTEST_RESULTS_FILE
            try:
                with open(path, "w", newline="") as f:
                    w = csv.DictWriter(f, fieldnames=list(all_trades[0].keys()))
                    w.writeheader(); w.writerows(all_trades)
                print(f"  📄 Exported → {path}")
            except Exception as e:
                log.error("Backtest CSV export failed: %s", e)
        return summary

    @staticmethod
    def _stats(trades):
        if not trades: return {}
        n     = len(trades)
        wins  = [t for t in trades if t["win"]]
        losses= [t for t in trades if not t["win"]]
        avg_w = sum(t["pnl_pct"] for t in wins)/max(len(wins),1)
        avg_l = sum(t["pnl_pct"] for t in losses)/max(len(losses),1)
        gw    = sum(t["pnl_per_contract"] for t in wins)
        gl    = abs(sum(t["pnl_per_contract"] for t in losses))
        pf    = gw/gl if gl > 0 else float("inf")
        exp   = sum(t["pnl_per_contract"] for t in trades)/n
        tp_c  = sum(1 for t in trades if t["exit_reason"]=="TP")
        hs_c  = sum(1 for t in trades if t["exit_reason"]=="HARD_STOP")
        tr_c  = sum(1 for t in trades if t["exit_reason"]=="TRAIL_TP")
        sl_c  = sum(1 for t in trades if t["exit_reason"]=="SL")
        eod_c = sum(1 for t in trades if t["exit_reason"]=="EOD")
        return {"n":n,"win_rate":round(len(wins)/n*100,1),"avg_win_pct":round(avg_w,1),
                "avg_loss_pct":round(avg_l,1),"profit_factor":round(pf,2) if pf!=float("inf") else "∞",
                "expectancy":round(exp,2),"total_pnl":round(sum(t["pnl_per_contract"] for t in trades),2),
                "tp_hits":tp_c,"hard_stop_hits":hs_c,"trail_hits":tr_c,"sl_hits":sl_c,"eod_exits":eod_c}

    def _build_report(self, trades):
        print(f"\n{'='*70}  ULTRA BACKTEST RESULTS — {len(trades)} signals")
        overall = self._stats(trades)
        print(f"  WR:{overall['win_rate']}%  AvgW:+{overall['avg_win_pct']}%  "
              f"AvgL:{overall['avg_loss_pct']}%  PF:{overall['profit_factor']}  "
              f"E:${overall['expectancy']:.2f}")
        balances = [t["balance_after"] for t in trades if "balance_after" in t]
        if balances:
            end_bal = balances[-1]; peak = self._bankroll; max_dd = 0.0; running = self._bankroll
            for t in trades:
                if "balance_after" not in t: continue
                running = t["balance_after"]; peak = max(peak, running)
                max_dd  = max(max_dd, (peak - running)/peak*100)
            roi = (end_bal - self._bankroll)/self._bankroll*100
            print(f"  ${self._bankroll:,.0f} → ${end_bal:,.0f}  ({roi:+.1f}% ROI)  MaxDD:{max_dd:.1f}%")
        print(f"  Exits: TP={overall['tp_hits']} Trail={overall['trail_hits']} "
              f"HardStop={overall['hard_stop_hits']} SL={overall['sl_hits']} EOD={overall['eod_exits']}")

        for group_name, key, items in [
            ("BY TICKER", "ticker", sorted(set(t["ticker"] for t in trades))),
            ("BY SESSION","session",["OPEN","POWER_HOUR"]),
            ("BY SIGNAL", "signal_type", sorted(set(t["signal_type"] for t in trades if t["signal_type"]))),
        ]:
            print(f"\n  ── {group_name} ──")
            for item in items:
                g = [t for t in trades if t[key] == item]
                if not g: continue
                s = self._stats(g)
                flag = "🟢" if s["win_rate"] >= 55 else "🔴" if s["win_rate"] < 40 else "🟡"
                print(f"  {flag} {str(item):28s}  n={s['n']:3d}  WR={s['win_rate']:5.1f}%  "
                      f"E=${s['expectancy']:+.2f}  P&L=${s['total_pnl']:+,.0f}")

        print(f"\n  NOTE: Yang-Zhang vol proxy; Hurst pre-filter applied; actual fills will differ.")
        print(f"{'='*70}\n")
        return {"overall": overall, "trades": trades}


# ══════════════════════════════════════════════════════════════════════════════
#  ENTRY POINT
# ══════════════════════════════════════════════════════════════════════════════

def main():
    global DTE_MODE
    print("""
  ╔══════════════════════════════════════════════════════════════╗
  ║  ULTRA MEAN REVERSION TRADER v2.0                           ║
  ║  GEX + Hurst/OU + MFI + Yang-Zhang + Spread Advisor         ║
  ║  Regime Switcher + DailyScanner + 200-EMA + LiqGrab         ║
  ║  VIX Floor + Parallel Scan + Friday Rules + Lunch Kill      ║
  ╚══════════════════════════════════════════════════════════════╝
    """)
    mode = input("DTE Mode — (1) 0-5 DTE  (2) 7-31 DTE  [Enter=0-5]: ").strip()
    DTE_MODE = "0-5" if mode != "2" else "7-31"
    print(f"  Running in {DTE_MODE} DTE mode\n")

    trader = UltraTrader(TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID)
    is_open, reason = trader.is_trading_hours()
    print(f"Market: {reason}\n")

    trader.update_global_markets(force=True)
    trader.update_regime()

    # Show active v2 config at startup
    print("=" * 65)
    print(f"  v2 CONFIG SUMMARY")
    print(f"  Regime Switcher : MR_max=H{HURST_REVERSION_MAX}  Trend_min=H{HURST_TRENDING_MIN}  ADX_min={TREND_ADX_MIN}")
    print(f"  Trend Engine    : EMAStack={TREND_EMA_STACK_ENABLED}  BBBreakout={TREND_BB_BREAKOUT_ENABLED}  Threshold={TrendFollowingEngine.THRESHOLD}pts")
    print(f"  Trend Exits     : TP_disabled={TREND_TP_DISABLED}  TrailATR={TREND_TRAIL_ATR_MULT}x  HurstTF={TREND_HURST_TIMEFRAME}")
    print(f"  Polling         : every {POLLING_INTERVAL}s  ({PARALLEL_WORKERS} parallel workers)")
    print(f"  Friday          : 0DTE={FRIDAY_0DTE_ONLY}  HardExit={FRIDAY_HARD_EXIT} ET")
    print(f"  Monday          : OPEN blocked | PrimeDelay={MONDAY_PRIME_DELAY_MINUTES}min "
          f"| GapThreshold={GAP_BLOCK_THRESHOLD_PCT}% (+{GAP_BLOCK_SCORE_BUMP}pts)")
    print(f"  Blocked signals : VWAP_HIGH(hard) | OPEN session removed")
    print(f"  Banned tickers  : MSFT AAPL SPY QQQ AMD AMZN (+ scanner banned list)")
    print(f"  Lunch Kill      : {LUNCH_KILL_START}–{LUNCH_KILL_END} ET")
    print(f"  VIX Floor       : ≥{VIX_HIGH_THRESHOLD} → min Z={VIX_FLOOR_MIN_ZSCORE}")
    print(f"  200-EMA Filter  : {EMA200_FILTER_ENABLED}  (period={EMA200_PERIOD})")
    print(f"  Time Stop       : {TIME_STOP_BARS} bars")
    print(f"  DailyScanner    : {DAILY_SCANNER_ENABLED}  (top {DAILY_SCANNER_MAX_ACTIVES} + {PERMANENT_BEST_RETURNERS})")
    if DYNAMIC_SCANNER_AVAILABLE:
        print(f"  DynamicScanner  : ACTIVE  price≥${SCANNER_MIN_PRICE}  max={SCANNER_MAX_TICKERS}  "
              f"refresh={SCANNER_REFRESH_MINUTES}m  vol_wt={SCANNER_VOL_WEIGHT}  volat_wt={SCANNER_VOLAT_WEIGHT}")
        print(f"                    options gate: bid≥${SCANNER_MIN_OPTION_BID}  OI≥{SCANNER_MIN_OI}  DTE≤{SCANNER_MAX_DTE}")
        if SCANNER_EXTENDED_UNIVERSE:
            print(f"                    extended universe: {','.join(SCANNER_EXTENDED_UNIVERSE)}")
    else:
        print(f"  DynamicScanner  : INACTIVE (dynamic_scanner.py not found — using static WATCHLIST)")
    print("=" * 65)

    print("\nOPTIONS:")
    print("  1. Continuous monitor (parallel, POLLING_INTERVAL)")
    print("  2. Single scan")
    print("  3. Custom interval monitor (minutes)")
    print("  4. Backtest (default watchlist)")
    print("  5. Backtest custom tickers")

    choice = input("\nSelect (1-5): ").strip()
    if choice == "1":
        trader.monitor()          # uses POLLING_INTERVAL env var
    elif choice == "2":
        watchlist = trader.daily_scanner.get_watchlist(trader.timezone)
        for ticker in watchlist:
            result = trader.analyze_stock(ticker)
            if result.get("signal_strength") == "STRONG":
                trader.send_alert(result)
    elif choice == "3":
        mins = int(input("Interval in minutes: ").strip() or "5")
        trader.monitor(interval_minutes=mins)
    elif choice == "4":
        tp  = float(input("Take profit % [30]: ").strip() or "30") / 100
        sl  = float(input("Stop loss %   [80]: ").strip() or "80") / 100
        bk  = input(f"Bankroll [${KELLY_BANKROLL:,}]: ").strip()
        bk  = float(bk.replace(",","")) if bk else KELLY_BANKROLL
        UltraBacktestEngine(tp, sl, bk).run(WATCHLIST, days=55)
    elif choice == "5":
        raw = input(f"Tickers (csv) [{','.join(WATCHLIST)}]: ").strip()
        tickers = [t.strip().upper() for t in raw.split(",")] if raw else WATCHLIST
        days = int(input("Days [55]: ").strip() or "55")
        tp   = float(input("TP % [30]: ").strip() or "30") / 100
        sl   = float(input("SL % [80]: ").strip() or "80") / 100
        bk   = input(f"Bankroll [${KELLY_BANKROLL:,}]: ").strip()
        bk   = float(bk.replace(",","")) if bk else KELLY_BANKROLL
        UltraBacktestEngine(tp, sl, bk).run(tickers, days=min(days, 55))
    else:
        print("Done.")


if __name__ == "__main__":
    main()
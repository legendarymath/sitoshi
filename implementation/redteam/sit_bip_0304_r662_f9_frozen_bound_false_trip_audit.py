#!/usr/bin/env python3
"""Red-Team 0304-R662-F9: does R6.5.9-k's frozen B* fail the ledger on timing noise?

F8 (T2005) proposed R6.5.9-k for FE-1's port-trigger limit:
    B* = 97,137 ps (max of a 22-run R6.5.8 panel and the archived records)
    S_FROZEN = floor((251,210 - B* - 3,320)/2) = 75,376 ps
    any later run with U > B* fails the ledger until a committed re-freeze.

If U is exchangeable noise, the chance that at least one of r new runs beats the
maximum of n earlier runs is r/(n+r). The ledger runs R6.5.8 about 5 times per
verify, so with n ~ 40 recorded values about 11% of ledger reruns would fail
without any change to FE-1.

This audit:
  A. reads the closure ledger's published limit and checks whether it is frozen;
  B. reruns the unchanged R6.5.8 N times (default 18) and parses U = bind + excess;
  C. counts U > B* (R6.5.9-k trip) and U > B_ALLOW = ceil(1.5 B*) (R6.5.9-m trip);
  D. checks integer-picosecond Z3 lemmas for both limits and for the 1,602 WU price.

Proposed R6.5.9-m (0 consensus bytes): B_ALLOW = ceil(3*B*/2) = 145,706 ps, and
S_FROZEN = floor((251,210 - B_ALLOW - 3,320)/2) = 51,092 ps. A lower S only makes
trigger (ii) fire earlier, so the change errs toward repricing.

Exit 0 means the audit ran and its internal lemmas are consistent. The verdict
string carries the finding. Exit 1 means R6.5.8 could not be run or the lemmas
contradict their arithmetic.
"""
import hashlib
import json
import os
import re
import statistics
import subprocess
import sys
import time

from z3 import And, Int, Solver, sat, get_version_string

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
R658 = os.path.join(ROOT, "specs", "drafts", "sit_bip_0304_r6_5_8_reentrant_s1_decoder.py")
LEDGER = os.path.join(ROOT, "specs", "drafts", "sit_bip_0304_adoption_closure_ledger.py")

BUDGET = 251_210          # U_mix budget, ps
E = 3_320                 # worst cross-build excess, ps (T1993)
BSTAR_K = 97_137          # F8 R6.5.9-k frozen B* (R661 panel run 0)
S_K = (BUDGET - BSTAR_K - E) // 2            # 75,376
B_ALLOW_M = -(-3 * BSTAR_K // 2)             # ceil(1.5 B*) = 145,706
S_M = (BUDGET - B_ALLOW_M - E) // 2          # 51,092
LEDGER_RUNS_PER_VERIFY = 5                   # ledger v2: 1 R6.5.8 + 4 in F6

# Archived U records (ps). F7 (T2002) list, then the F8 runs that were printed.
ARCHIVED_F7 = [15570, 20800, 22300, 26200, 30900, 34800, 34800, 34975, 36600,
               36800, 37100, 44900, 55600, 58300, 66000, 67400, 69300, 92600]
ARCHIVED_F8_PRINTED = [97137, 34408, 35578, 18719, 22672, 37264, 27756, 27736,
                       21203, 22691, 36676, 35875, 17020, 28146, 13184]
F8_PANEL_N = 22

N_RUNS = int(os.environ.get("F9_RUNS", "18"))
T0 = time.time()


def log(msg):
    print(f"[rt-r662-f9 {time.time() - T0:7.2f}s] {msg}", file=sys.stderr, flush=True)


def sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


# ---------------------------------------------------------------- A static
def ledger_static():
    out = {"ledger_exists": os.path.exists(LEDGER)}
    if not out["ledger_exists"]:
        return out
    txt = open(LEDGER, encoding="utf-8").read()
    out["ledger_sha256"] = sha(LEDGER)
    m = re.search(r"^S_ACCEPT_PS\s*=\s*([\d_]+)", txt, re.M)
    out["published_s_accept_ps"] = int(m.group(1).replace("_", "")) if m else None
    m2 = re.search(r"^S_FROZEN(?:_PS)?\s*=\s*([\d_]+)", txt, re.M)
    out["s_frozen_ps"] = int(m2.group(1).replace("_", "")) if m2 else None
    m3 = re.search(r"^B_STAR(?:_PS)?\s*=\s*([\d_]+)", txt, re.M)
    out["b_star_ps"] = int(m3.group(1).replace("_", "")) if m3 else None
    m4 = re.search(r"^B_ALLOW(?:_PS)?\s*=\s*([\d_]+)", txt, re.M)
    out["b_allow_ps"] = int(m4.group(1).replace("_", "")) if m4 else None
    lim = out["s_frozen_ps"] if out["s_frozen_ps"] is not None else out["published_s_accept_ps"]
    out["effective_limit_ps"] = lim
    out["f7_closed_under_k"] = lim is not None and out["s_frozen_ps"] is not None and lim <= S_K
    out["f9_closed_under_m"] = (lim is not None and out["s_frozen_ps"] is not None and lim <= S_M
                                and out["b_allow_ps"] is not None
                                and out["b_allow_ps"] + E + 2 * lim <= BUDGET)
    return out


# ---------------------------------------------------------------- B live
RX = re.compile(r"fx bind ([\d.]+) \+ excess ([\d.]+) = ([\d.]+) ns")


def run_r658(i):
    t = time.time()
    try:
        p = subprocess.run([sys.executable, R658], cwd=ROOT, capture_output=True,
                           text=True, timeout=90)
    except subprocess.TimeoutExpired:
        return {"run": i, "rc": None, "error": "timeout"}
    text = p.stdout + "\n" + p.stderr
    pass_lines = [ln for ln in text.splitlines() if ln.startswith("PASS: R6.5.8")]
    rec = {"run": i, "rc": p.returncode, "secs": round(time.time() - t, 2),
           "keep": "KEEP_1602" in text}
    m = RX.search(pass_lines[-1] if pass_lines else text)
    if m:
        rec["bind_ps"] = round(float(m.group(1)) * 1000)
        rec["excess_ps"] = round(float(m.group(2)) * 1000)
        rec["u_ps"] = rec["bind_ps"] + rec["excess_ps"]
    else:
        rec["error"] = "no fx bind line"
        rec["tail"] = text[-400:]
    return rec


# ---------------------------------------------------------------- D z3
def overrun(bmax, smax):
    b, e, s = Int("b"), Int("e"), Int("s")
    sol = Solver()
    sol.add(And(b >= 0, b <= bmax, e >= 0, e <= E, s >= 0, s <= smax,
                b + e + 2 * s > BUDGET))
    return "sat" if sol.check() == sat else "unsat"


def main():
    if not os.path.exists(R658):
        print("FAIL: R6.5.8 draft missing", R658)
        return 1
    static = ledger_static()
    log(f"A static {static}")
    log(f"constants: B*_k {BSTAR_K} S_k {S_K} | B_ALLOW_m {B_ALLOW_M} S_m {S_M}")

    live = []
    for i in range(N_RUNS):
        rec = run_r658(i)
        live.append(rec)
        log(f"run {i}: {rec.get('u_ps')} ps rc {rec.get('rc')} keep {rec.get('keep')} {rec.get('error', '')}")
    good = [r for r in live if "u_ps" in r and r.get("rc") == 0]
    bad = len(live) - len(good)
    if len(good) < max(3, N_RUNS - 2):
        print(json.dumps({"status": "FAIL", "reason": "R6.5.8 runs failed", "live": live}, indent=1))
        print(f"FAIL: 0304-R662-F9 | only {len(good)}/{N_RUNS} R6.5.8 runs parsed")
        return 1

    u_live = [r["u_ps"] for r in good]
    u_prior = ARCHIVED_F7 + ARCHIVED_F8_PRINTED
    n_prior = len(ARCHIVED_F7) + F8_PANEL_N  # full F8 panel size, 7 runs unprinted
    r = LEDGER_RUNS_PER_VERIFY
    trip_k_live = [u for u in u_live if u > BSTAR_K]
    trip_m_live = [u for u in u_live if u > B_ALLOW_M]
    u_all = u_prior + u_live
    u_max_all = max(u_all)
    live_max = max(u_live)
    run0_rank = sorted(u_live, reverse=True).index(u_live[0]) + 1

    # distribution-free (exchangeable) trip rates
    p_trip_k_per_verify = r / (n_prior + r)
    p_trip_k_per_run = 1 / (n_prior + 1)
    # empirical trip fractions on all recorded values
    frac_over_k = sum(1 for u in u_all if u > BSTAR_K) / len(u_all)
    frac_over_m = sum(1 for u in u_all if u > B_ALLOW_M) / len(u_all)

    z = {
        "Z1_k_envelope_overruns": overrun(BSTAR_K, S_K),
        "Z2_k_plus_1_overruns_at_bstar": overrun(BSTAR_K, S_K + 1),
        "Z3_m_envelope_overruns": overrun(B_ALLOW_M, S_M),
        "Z4_m_plus_1_overruns_at_ballow": overrun(B_ALLOW_M, S_M + 1),
        "Z5_k_limit_at_live_max_overruns": overrun(live_max, S_K),
        "Z6_m_limit_at_all_max_overruns": overrun(u_max_all, S_M),
        "Z7_price_1602_at_all_max_overruns": overrun(u_max_all, 0),
    }
    log(f"D z3 {z}")
    consistent = (z["Z1_k_envelope_overruns"] == "unsat" and z["Z2_k_plus_1_overruns_at_bstar"] == "sat"
                  and z["Z3_m_envelope_overruns"] == "unsat" and z["Z4_m_plus_1_overruns_at_ballow"] == "sat")
    # arithmetic cross-check of lemma Z5/Z6/Z7 against closed form
    consistent &= (z["Z5_k_limit_at_live_max_overruns"] == "sat") == (live_max + E + 2 * S_K > BUDGET)
    consistent &= (z["Z6_m_limit_at_all_max_overruns"] == "sat") == (u_max_all + E + 2 * S_M > BUDGET)
    consistent &= (z["Z7_price_1602_at_all_max_overruns"] == "sat") == (u_max_all + E > BUDGET)

    price_holds = z["Z7_price_1602_at_all_max_overruns"] == "unsat"
    if not price_holds:
        verdict = "PRICE_1602_BROKEN_AT_OBSERVED_U"
    elif trip_m_live:
        verdict = "R659M_EXCEEDED_REFREEZE_REQUIRED"
    elif trip_k_live:
        verdict = "R659K_FALSE_TRIP_OBSERVED_ADOPT_R659M"
    else:
        verdict = "R659K_TRIP_RATE_DISTRIBUTION_FREE_ADOPT_R659M"

    report = {
        "audit": "0304-R662-F9",
        "status": "PASS" if consistent else "FAIL",
        "verdict": verdict,
        "constants": {"budget_ps": BUDGET, "excess_ps": E, "bstar_k_ps": BSTAR_K, "s_k_ps": S_K,
                      "b_allow_m_ps": B_ALLOW_M, "s_m_ps": S_M,
                      "ledger_r658_runs_per_verify": r},
        "ledger_static": static,
        "live": live,
        "live_failed_runs": bad,
        "u_live_ps": sorted(u_live),
        "u_live_stats": {"min": min(u_live), "median": statistics.median(u_live), "max": live_max,
                         "cv": round(statistics.pstdev(u_live) / statistics.mean(u_live), 3),
                         "run0_rank_desc": run0_rank, "max_over_bstar": round(live_max / BSTAR_K, 4)},
        "trips": {"live_over_bstar_k": trip_k_live, "live_over_ballow_m": trip_m_live,
                  "all_frac_over_bstar_k": round(frac_over_k, 4),
                  "all_frac_over_ballow_m": round(frac_over_m, 4),
                  "exchangeable_n_prior": n_prior,
                  "p_trip_k_per_run": round(p_trip_k_per_run, 4),
                  "p_trip_k_per_ledger_verify": round(p_trip_k_per_verify, 4)},
        "u_max_all_ps": u_max_all,
        "price_1602_holds": price_holds,
        "proposal": ("R6.5.9-m (0 consensus bytes): B_ALLOW = ceil(3*B*/2) = 145,706 ps frozen in source; "
                     "S_FROZEN = floor((251,210 - B_ALLOW - 3,320)/2) = 51,092 ps; reruns never recompute it; "
                     "a run fails the ledger only if U > B_ALLOW. Lower S makes trigger (ii) fire earlier, "
                     "so the change errs toward repricing."),
        "sources_sha256": {"r6_5_8": sha(R658)},
        "z3": z,
        "z3_version": get_version_string(),
        "runtime_s": round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1))
    print(f"{report['status']}: 0304-R662-F9 | live {len(u_live)}/{N_RUNS} U min {min(u_live)} med "
          f"{statistics.median(u_live)} max {live_max} ps | over B* {len(trip_k_live)} over B_ALLOW {len(trip_m_live)} | "
          f"p_trip_k/verify {p_trip_k_per_verify:.3f} | S_k {S_K} S_m {S_M} | price 1602 holds {price_holds} | "
          f"ledger limit {static.get('effective_limit_ps')} | {verdict} | {report['runtime_s']} s")
    return 0 if consistent else 1


if __name__ == "__main__":
    sys.exit(main())

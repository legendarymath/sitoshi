#!/usr/bin/env python3
"""Red-Team 0304-R663-F10: closure gate for FE-1's port trigger (F7 + F9).

This is the last Red-Team turn on trigger (ii) (directive 9 timebox: F6, F7, F8,
F9, F10). It proposes nothing new. It states, as executable checks, exactly
what the closure ledger must contain for Red-Team to withdraw its FE-1 veto:

  C1  S_FROZEN_PS literal in source, <= floor((251,210 - B_ALLOW_PS - 3,320)/2)
  C2  B_ALLOW_PS literal in source, >= ceil(1.5 * 97,137) = 145,706
  C3  no published limit above S_FROZEN_PS (S_ACCEPT_PS absent, an expression, or lower)
  C4  no live recomputation of the limit (no min(S_ACCEPT..) / min(S_FROZEN..))
  C5  S_FROZEN_PS assigned exactly once
  C6  the unchanged ledger exits 0 when rerun here
  C7  every live U (this gate's R6.5.8 runs and the ledger's B) <= B_ALLOW_PS

R6.5.9-m values: B_ALLOW 145,706 ps, S_FROZEN 51,092 ps, 0 consensus bytes.
Exit 0: the gate ran and its Z3 lemmas agree with closed-form arithmetic; the
verdict string says open or closed. Exit 1: R6.5.8 could not be run, or lemmas
disagree with arithmetic.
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

BUDGET = 251_210                              # U_mix budget, ps
E = 3_320                                     # worst cross-build excess, ps (T1993)
BSTAR = 97_137                                # worst recorded U (F8 panel run 0)
B_ALLOW_MIN = -(-3 * BSTAR // 2)              # 145,706
S_MAX_M = (BUDGET - B_ALLOW_MIN - E) // 2     # 51,092
LEGACY_S = 96_145                             # ledger v2 published limit
RECORDED_N = 18 + 22 + 18                     # F7 archive + F8 panel + F9 panel
N_RUNS = int(os.environ.get("F10_RUNS", "6"))
RUN_LEDGER = os.environ.get("F10_LEDGER", "1") == "1"
T0 = time.time()
RX = re.compile(r"fx bind ([\d.]+) \+ excess ([\d.]+) = ([\d.]+) ns")
TRIG = re.compile(r"trigger \(ii\): B (\d+).*?live s_max (\d+) \| published (\d+) \| effective (\d+)")


def log(msg):
    print(f"[rt-r663-f10 {time.time() - T0:7.2f}s] {msg}", file=sys.stderr, flush=True)


def sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def lit(txt, names):
    for n in names:
        m = re.search(r"^%s\s*=\s*([\d_]+)\s*(?:#.*)?$" % n, txt, re.M)
        if m:
            return int(m.group(1).replace("_", ""))
    return None


def ledger_static():
    txt = open(LEDGER, encoding="utf-8").read()
    s_frozen = lit(txt, ["S_FROZEN_PS", "S_FROZEN"])
    b_allow = lit(txt, ["B_ALLOW_PS", "B_ALLOW"])
    s_accept = lit(txt, ["S_ACCEPT_PS"])
    st = {"sha256": sha(LEDGER), "s_frozen_ps": s_frozen, "b_allow_ps": b_allow,
          "b_star_ps": lit(txt, ["B_STAR_PS", "B_STAR"]), "s_accept_literal_ps": s_accept,
          "recomputes_limit": bool(re.search(r"min\(\s*S_(?:ACCEPT|FROZEN)", txt)),
          "s_frozen_assignments": len(re.findall(r"^\s*S_FROZEN(?:_PS)?\s*=", txt, re.M))}
    c = {
        "C1_s_frozen_fits": s_frozen is not None and b_allow is not None
                            and s_frozen <= (BUDGET - b_allow - E) // 2,
        "C2_b_allow_headroom": b_allow is not None and b_allow >= B_ALLOW_MIN,
        "C3_no_higher_published_limit": s_frozen is not None and (s_accept is None or s_accept <= s_frozen),
        "C4_no_live_recompute": not st["recomputes_limit"],
        "C5_single_assignment": st["s_frozen_assignments"] == 1,
    }
    return st, c


def run_ledger():
    t = time.time()
    try:
        p = subprocess.run([sys.executable, LEDGER], cwd=ROOT, capture_output=True, text=True, timeout=150)
    except subprocess.TimeoutExpired:
        return {"rc": None, "error": "timeout"}
    text = p.stdout + "\n" + p.stderr
    lines = [ln for ln in text.splitlines() if ln.startswith(("PASS:", "FAIL:"))]
    rec = {"rc": p.returncode, "secs": round(time.time() - t, 2),
           "summary": lines[-1][:400] if lines else None}
    m = TRIG.search(text)
    if m:
        rec.update(b_ps=int(m.group(1)), live_smax_ps=int(m.group(2)),
                   published_ps=int(m.group(3)), effective_ps=int(m.group(4)))
    if p.returncode != 0:
        rec["tail"] = text[-600:]
    return rec


def run_r658(i):
    t = time.time()
    try:
        p = subprocess.run([sys.executable, R658], cwd=ROOT, capture_output=True, text=True, timeout=90)
    except subprocess.TimeoutExpired:
        return {"run": i, "rc": None, "error": "timeout"}
    text = p.stdout + "\n" + p.stderr
    pass_lines = [ln for ln in text.splitlines() if ln.startswith("PASS: R6.5.8")]
    rec = {"run": i, "rc": p.returncode, "secs": round(time.time() - t, 2), "keep": "KEEP_1602" in text}
    m = RX.search(pass_lines[-1] if pass_lines else text)
    if m:
        rec["bind_ps"] = round(float(m.group(1)) * 1000)
        rec["excess_ps"] = round(float(m.group(2)) * 1000)
        rec["u_ps"] = rec["bind_ps"] + rec["excess_ps"]
    else:
        rec["error"] = "no fx bind line"
    return rec


def overrun(bmax, smax):
    b, e, s = Int("b"), Int("e"), Int("s")
    sol = Solver()
    sol.add(And(b >= 0, b <= bmax, e >= 0, e <= E, s >= 0, s <= smax, b + e + 2 * s > BUDGET))
    return "sat" if sol.check() == sat else "unsat"


def closed(bmax, smax):
    return "sat" if bmax + E + 2 * smax > BUDGET else "unsat"


def main():
    for p in (R658, LEDGER):
        if not os.path.exists(p):
            print("FAIL: 0304-R663-F10 | missing", p)
            return 1
    st, c = ledger_static()
    log(f"A static {st}")
    led = run_ledger() if RUN_LEDGER else {"skipped": True}
    log(f"B ledger rerun rc {led.get('rc')} B {led.get('b_ps')} published {led.get('published_ps')} effective {led.get('effective_ps')}")

    live = []
    for i in range(N_RUNS):
        r = run_r658(i)
        live.append(r)
        log(f"C R6.5.8 run {i}: U {r.get('u_ps')} ps rc {r.get('rc')} keep {r.get('keep')} {r.get('error', '')}")
    good = [r for r in live if "u_ps" in r and r.get("rc") == 0]
    if len(good) < max(2, N_RUNS - 1):
        print(json.dumps({"status": "FAIL", "live": live}, indent=1))
        print(f"FAIL: 0304-R663-F10 | only {len(good)}/{N_RUNS} R6.5.8 runs parsed")
        return 1
    u_live = [r["u_ps"] for r in good]
    u_obs = u_live + ([led["b_ps"]] if led.get("b_ps") else [])
    u_max = max(u_obs + [BSTAR])
    b_allow_eff = st["b_allow_ps"] if c["C2_b_allow_headroom"] else B_ALLOW_MIN
    c["C6_ledger_rerun_exits_0"] = led.get("rc") == 0
    c["C7_live_u_within_b_allow"] = max(u_obs) <= b_allow_eff

    pairs = {"Z1_m_envelope_overruns": (B_ALLOW_MIN, S_MAX_M),
             "Z2_m_plus_1_overruns": (B_ALLOW_MIN, S_MAX_M + 1),
             "Z3_legacy_96145_overruns_in_m_envelope": (B_ALLOW_MIN, LEGACY_S),
             "Z4_price_1602_at_observed_max": (u_max, 0),
             "Z5_m_limit_at_observed_max": (u_max, S_MAX_M)}
    if st["s_frozen_ps"] is not None and st["b_allow_ps"] is not None:
        pairs["Z6_ledger_frozen_envelope_overruns"] = (st["b_allow_ps"], st["s_frozen_ps"])
    z = {k: overrun(*v) for k, v in pairs.items()}
    log(f"D z3 {z}")
    consistent = all(z[k] == closed(*v) for k, v in pairs.items())
    consistent &= (z["Z1_m_envelope_overruns"] == "unsat" and z["Z2_m_plus_1_overruns"] == "sat"
                   and z["Z3_legacy_96145_overruns_in_m_envelope"] == "sat")

    price_holds = z["Z4_price_1602_at_observed_max"] == "unsat"
    failed = [k for k, v in c.items() if not v]
    if not price_holds:
        verdict = "PRICE_1602_BROKEN_AT_OBSERVED_U"
    elif max(u_obs) > B_ALLOW_MIN:
        verdict = "B_ALLOW_EXCEEDED_REFREEZE_REQUIRED"
    elif not failed:
        verdict = "F7_F9_CLOSED_REDTEAM_RELEASES_FE1"
    else:
        verdict = "F7_OPEN_AWAITING_R659M_PATCH"

    n_all = RECORDED_N + len(u_live)
    report = {
        "audit": "0304-R663-F10",
        "status": "PASS" if consistent else "FAIL",
        "verdict": verdict,
        "checks": c,
        "failed_checks": failed,
        "required_patch": ["B_STAR_PS = 97137", "B_ALLOW_PS = 145706", "S_FROZEN_PS = 51092",
                           "S_ACCEPT_PS removed or set to S_FROZEN_PS",
                           "delete min(S_ACCEPT_PS, live s_max); a run fails only if live U > B_ALLOW_PS"],
        "constants": {"budget_ps": BUDGET, "excess_ps": E, "bstar_ps": BSTAR,
                      "b_allow_min_ps": B_ALLOW_MIN, "s_max_m_ps": S_MAX_M, "legacy_s_ps": LEGACY_S},
        "ledger_static": st,
        "ledger_rerun": led,
        "live": live,
        "u_live_stats": {"n": len(u_live), "min": min(u_live), "median": statistics.median(u_live),
                         "max": max(u_live), "max_over_b_allow": round(max(u_obs) / B_ALLOW_MIN, 4)},
        "exceedance": {"recorded_runs": n_all, "over_bstar": sum(1 for u in u_live if u > BSTAR),
                       "rule_of_three_p_upper_95": round(3 / n_all, 4)},
        "price_1602_holds": price_holds,
        "sources_sha256": {"r6_5_8": sha(R658), "ledger": st["sha256"]},
        "z3": z,
        "z3_version": get_version_string(),
        "timebox": "F10 is the final Red-Team turn on trigger (ii); further work moves to v0.8+ frontier lanes.",
        "runtime_s": round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1))
    print(f"{report['status']}: 0304-R663-F10 | checks {len(c) - len(failed)}/{len(c)} | failed {failed} | "
          f"ledger rc {led.get('rc')} | live U max {max(u_live)} ps (B_ALLOW {B_ALLOW_MIN}) | "
          f"price 1602 holds {price_holds} | {verdict} | {report['runtime_s']} s")
    return 0 if consistent else 1


if __name__ == "__main__":
    sys.exit(main())

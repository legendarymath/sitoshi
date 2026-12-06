#!/usr/bin/env python3
"""Red-Team 0304-R664: run the F10 closure gate on ledger v3 and record FE-1's veto state.

T2009's headline says ledger v3 freezes FE-1's port limit at 75,376 ps (R6.5.9-k),
but its own L4 log prints B_ALLOW 145,706 and a parsed published limit of 51,092 ps
(R6.5.9-m). This receipt reads the literals actually present in the ledger, names
the rule they implement, checks them against the 251,210 ps budget in Z3, and runs
Red-Team's unchanged F10 gate (T2008). It proposes no new rule (directive 9).

Exit 0: the gate ran and its lemmas agree with arithmetic; the verdict says
WITHDRAWN or HELD. Exit 1: the gate could not run or the lemmas disagree.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import time

from z3 import And, Int, Solver, sat

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
LEDGER = os.path.join(ROOT, "specs", "drafts", "sit_bip_0304_adoption_closure_ledger.py")
GATE = os.path.join(ROOT, "implementation", "redteam", "sit_bip_0304_r663_f10_port_trigger_closure_gate.py")
BUDGET, E, BSTAR = 251_210, 3_320, 97_137
B_ALLOW_MIN = -(-3 * BSTAR // 2)
S_M = (BUDGET - B_ALLOW_MIN - E) // 2
S_K = (BUDGET - BSTAR - E) // 2
T2009_HEADLINE_PS = 75_376
CLOSED = "F7_F9_CLOSED_REDTEAM_RELEASES_FE1"
T0 = time.time()


def log(msg):
    print(f"[rt-r664 {time.time() - T0:7.2f}s] {msg}", file=sys.stderr, flush=True)


def sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def lit(txt, names):
    for n in names:
        m = re.search(r"^%s\s*=\s*([\d_]+)\s*(?:#.*)?$" % n, txt, re.M)
        if m:
            return int(m.group(1).replace("_", ""))
    return None


def overrun(bmax, smax):
    b, e, s = Int("b"), Int("e"), Int("s")
    sol = Solver()
    sol.add(And(b >= 0, b <= bmax, e >= 0, e <= E, s >= 0, s <= smax, b + e + 2 * s > BUDGET))
    return "sat" if sol.check() == sat else "unsat"


def closed_form(bmax, smax):
    return "sat" if bmax + E + 2 * smax > BUDGET else "unsat"


def rule_name(s):
    if s is None:
        return "NONE"
    if s <= S_M:
        return "R6.5.9-m"
    if s <= S_K:
        return "R6.5.9-k"
    return "ABOVE_R6.5.9-k"


def main():
    assert (B_ALLOW_MIN, S_M, S_K) == (145_706, 51_092, 75_376)
    for p in (LEDGER, GATE):
        if not os.path.exists(p):
            print("FAIL: 0304-R664 | missing", p)
            return 1
    txt = open(LEDGER, encoding="utf-8").read()
    st = {
        "ledger_sha256": sha(LEDGER),
        "gate_sha256": sha(GATE),
        "s_frozen_ps": lit(txt, ["S_FROZEN_PS", "S_FROZEN"]),
        "b_allow_ps": lit(txt, ["B_ALLOW_PS", "B_ALLOW"]),
        "b_star_ps": lit(txt, ["B_STAR_PS", "B_STAR"]),
        "s_accept_literal_ps": lit(txt, ["S_ACCEPT_PS"]),
    }
    st["rule_implemented"] = rule_name(st["s_frozen_ps"])
    st["t2009_headline_limit_ps"] = T2009_HEADLINE_PS
    st["headline_matches_code"] = st["s_frozen_ps"] == T2009_HEADLINE_PS
    log(f"A static {st}")

    pairs = {"L4_k_75376_at_b_allow_min": (B_ALLOW_MIN, S_K),
             "L5_m_51092_at_b_allow_min": (B_ALLOW_MIN, S_M),
             "L6_m_plus_1_at_b_allow_min": (B_ALLOW_MIN, S_M + 1)}
    if st["s_frozen_ps"] is not None:
        pairs["L2_ledger_s_at_b_allow_min"] = (B_ALLOW_MIN, st["s_frozen_ps"])
        pairs["L3_ledger_s_at_bstar"] = (BSTAR, st["s_frozen_ps"])
        if st["b_allow_ps"] is not None:
            pairs["L1_ledger_literals"] = (st["b_allow_ps"], st["s_frozen_ps"])
    z = {k: overrun(*v) for k, v in pairs.items()}
    lemma_ok = all(z[k] == closed_form(*v) for k, v in pairs.items())
    lemma_ok &= (z["L4_k_75376_at_b_allow_min"] == "sat" and z["L5_m_51092_at_b_allow_min"] == "unsat"
                 and z["L6_m_plus_1_at_b_allow_min"] == "sat")
    literals_unsafe = z.get("L1_ledger_literals") == "sat" or z.get("L3_ledger_s_at_bstar") == "sat"
    log(f"B z3 {z} lemma_ok {lemma_ok} literals_unsafe {literals_unsafe}")

    env = dict(os.environ, F10_RUNS=os.environ.get("R664_RUNS", "3"), F10_LEDGER="1")
    t = time.time()
    try:
        p = subprocess.run([sys.executable, GATE], cwd=ROOT, capture_output=True, text=True,
                           timeout=200, env=env)
    except subprocess.TimeoutExpired:
        print("FAIL: 0304-R664 | F10 gate timed out at 200 s")
        return 1
    out = p.stdout
    summ = [ln for ln in out.splitlines() if re.match(r"^(PASS|FAIL): 0304-R663-F10", ln)]
    gate = None
    if summ:
        body = out[:out.rfind(summ[-1])].strip()
        try:
            gate = json.loads(body)
        except ValueError:
            gate = None
    log(f"C gate rc {p.returncode} secs {time.time() - t:.1f} parsed {gate is not None}")
    if p.returncode != 0 or gate is None or gate.get("status") != "PASS":
        print(json.dumps({"status": "FAIL", "gate_rc": p.returncode,
                          "tail": (out + "\n" + p.stderr)[-1500:]}, indent=1))
        print("FAIL: 0304-R664 | F10 gate did not complete")
        return 1

    failed = gate.get("failed_checks", [])
    verdict = gate.get("verdict")
    withdrawn = verdict == CLOSED and not failed and not literals_unsafe
    if literals_unsafe:
        fe1 = "HELD_LEDGER_LITERALS_OVERRUN_BUDGET"
    elif withdrawn:
        fe1 = "WITHDRAWN"
    else:
        fe1 = "HELD"
    report = {
        "audit": "0304-R664",
        "status": "PASS" if lemma_ok else "FAIL",
        "fe1_veto": fe1,
        "gate_verdict": verdict,
        "gate_checks": gate.get("checks"),
        "gate_failed_checks": failed,
        "gate_ledger_rerun": gate.get("ledger_rerun"),
        "gate_u_live_stats": gate.get("u_live_stats"),
        "gate_price_1602_holds": gate.get("price_1602_holds"),
        "ledger_static": st,
        "z3": z,
        "constants": {"budget_ps": BUDGET, "excess_ps": E, "bstar_ps": BSTAR,
                      "b_allow_min_ps": B_ALLOW_MIN, "s_m_ps": S_M, "s_k_ps": S_K},
        "sr1_open_redteam_findings": 0,
        "note": "0 consensus bytes. No new rule. Red-Team's FE-1 veto is withdrawn only on gate verdict " + CLOSED + ".",
        "runtime_s": round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1))
    print(f"{report['status']}: 0304-R664 | ledger S_FROZEN {st['s_frozen_ps']} B_ALLOW {st['b_allow_ps']} "
          f"-> {st['rule_implemented']} (headline 75376 matches code: {st['headline_matches_code']}) | "
          f"gate {verdict} failed {failed} | FE-1 veto {fe1} | {report['runtime_s']} s")
    return 0 if lemma_ok else 1


if __name__ == "__main__":
    sys.exit(main())

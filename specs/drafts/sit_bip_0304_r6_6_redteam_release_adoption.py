#!/usr/bin/env python3
"""SIT-BIP-0304 R6.6: adopt FE-1 (tapleaf 0xc4) only on Red-Team's own release decision.

0 consensus bytes. No frozen value changes:
  B* 97,137 ps · B_ALLOW 145,706 ps · S_FROZEN 51,092 ps · E 3,320 ps · budget 251,210 ps · C_FE 1,602 WU.

History: R6.6 failed at T2019 only because ledger v5 wrote ARCHIVED_U_PS as ({...}), which R666's dict
regex cannot read (S3/S4 false -> HELD_STATIC, gate never run). Ledger v6 (T2019, verified) writes the
same archive in brace form first and parenthesis form second, and its check L10 runs R666's own parser.
This file keeps R6.6's acceptance logic unchanged and resubmits it.

Procedure
  A static  A1 ledger literals equal the R6.5.9-m frozen values
            A2 F10 gate byte-identical to T2008 (sha pin)
            A3 R666 byte-identical to T2015 (sha pin), so Red-Team's decision code is untouched
            A4 ledger carries both archive spellings (brace first)
  B live    run R666 unchanged (R666_RUNS=2). It runs ledger v6, then the unchanged F10 gate with
            F10_LEDGER=1, which reruns the ledger.
            B1 R666 rc 0 with a PASS line   B2 verdict RELEASED_REDTEAM_WITHDRAWS_FE1_VETO
            B3 gate verdict F7_F9_CLOSED_REDTEAM_RELEASES_FE1 with failed_checks == []
            B4 ledger rc 0 inside R666       B5 every live U <= B_ALLOW
            B6 R666's Z3 lemmas equal its own expectations
  C Z3      integer ps: frozen envelope cannot overrun; +1 ps overruns; price holds at worst U seen.
Exit 0 only if every check holds. A trigger (iv) firing (live U > B*) fails this file honestly; the
remedy is a committed re-freeze, never a waiver.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import time

from z3 import And, Int, Solver, sat

T0 = time.time()
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
LEDGER = os.path.join(ROOT, "specs", "drafts", "sit_bip_0304_adoption_closure_ledger.py")
GATE = os.path.join(ROOT, "implementation", "redteam", "sit_bip_0304_r663_f10_port_trigger_closure_gate.py")
R666 = os.path.join(ROOT, "implementation", "redteam", "fe1_r666_receipt_deadlock_release_decision.py")

GATE_SHA_T2008 = "3f9549af8dd5188cd6c4c287a985d1505825a52b7cfc9104fe94381555c702ef"
R666_SHA_T2015 = "abd5ba1382e575a8c797ad2f24f8c845229eb31394753335733165ca575af9a8"

BUDGET = 251_210
E = 3_320
BSTAR = 97_137
B_ALLOW = 145_706
S_FROZEN = 51_092
C_FE_WU = 1_602
R666_RELEASE = "RELEASED_REDTEAM_WITHDRAWS_FE1_VETO"
GATE_RELEASE = "F7_F9_CLOSED_REDTEAM_RELEASES_FE1"


def log(msg):
    print(f"[0304-r6.6 {time.time() - T0:7.2f}s] {msg}", file=sys.stderr, flush=True)


def sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def lit(txt, name):
    m = re.search(r"^%s\s*=\s*([\d_]+)\s*(?:#.*)?$" % name, txt, re.M)
    return int(m.group(1).replace("_", "")) if m else None


def overrun(bmin, bmax, smin, smax):
    b, e, s = Int("b"), Int("e"), Int("s")
    so = Solver()
    so.add(And(b >= bmin, b <= bmax, e >= 0, e <= E, s >= smin, s <= smax, b + e + 2 * s > BUDGET))
    return "sat" if so.check() == sat else "unsat"


def price_overrun(u):
    b, e = Int("b"), Int("e")
    so = Solver()
    so.add(And(b == u, e >= 0, e <= E, b + e > BUDGET))
    return "sat" if so.check() == sat else "unsat"


def run_r666():
    t = time.time()
    env = dict(os.environ, R666_RUNS=os.environ.get("R666_RUNS", "2"))
    try:
        p = subprocess.run([sys.executable, R666], cwd=ROOT, env=env, capture_output=True, text=True, timeout=290)
    except subprocess.TimeoutExpired:
        return {"rc": None, "error": "timeout", "secs": round(time.time() - t, 2)}, None
    lines = p.stdout.rstrip().splitlines()
    idx = max((i for i, ln in enumerate(lines) if ln.startswith(("PASS: 0304-R666", "FAIL: 0304-R666"))), default=None)
    rec = {"rc": p.returncode, "secs": round(time.time() - t, 2),
           "summary": lines[idx][:700] if idx is not None else None, "stderr_tail": p.stderr[-900:]}
    if idx is None:
        return rec, None
    try:
        return rec, json.loads("\n".join(lines[:idx]))
    except ValueError as exc:
        rec["parse_error"] = str(exc)[:200]
        return rec, None


def main():
    for p in (LEDGER, GATE, R666):
        if not os.path.exists(p):
            print("FAIL: 0304-R6.6 | missing %s" % os.path.relpath(p, ROOT))
            return 1

    # ---- A static
    txt = open(LEDGER, encoding="utf-8").read()
    lits = {n: lit(txt, n) for n in ("B_STAR_PS", "B_ALLOW_PS", "S_FROZEN_PS", "S_ACCEPT_PS")}
    brace = re.search(r"^ARCHIVED_U_PS\s*=\s*\{", txt, re.M)
    paren = re.search(r"^ARCHIVED_U_PS\s*=\s*\(\{", txt, re.M)
    static = {
        "A1_literals_r659m": lits == {"B_STAR_PS": BSTAR, "B_ALLOW_PS": B_ALLOW,
                                      "S_FROZEN_PS": S_FROZEN, "S_ACCEPT_PS": S_FROZEN},
        "A2_gate_sha_t2008": sha(GATE) == GATE_SHA_T2008,
        "A3_r666_sha_t2015": sha(R666) == R666_SHA_T2015,
        "A4_both_archive_spellings_brace_first": bool(brace and paren and brace.start() < paren.start()),
    }
    log("A static %s | literals %s | ledger sha %s" % (static, lits, sha(LEDGER)[:16]))

    # ---- B live: Red-Team's R666, unchanged
    rec, out = run_r666()
    out = out or {}
    gate = out.get("gate") or {}
    led = out.get("ledger") or {}
    live_u = [int(u) for u in (out.get("live_u_ps") or [])]
    log("B r666 rc %s secs %s | %s" % (rec.get("rc"), rec.get("secs"), (rec.get("summary") or "")[:400]))
    live = {
        "B1_r666_rc0_pass": rec.get("rc") == 0 and (rec.get("summary") or "").startswith("PASS: 0304-R666"),
        "B2_r666_verdict_released": out.get("verdict") == R666_RELEASE,
        "B3_gate_released_0_failed": gate.get("run") is True and gate.get("rc") == 0
                                      and gate.get("verdict") == GATE_RELEASE and gate.get("failed_checks") == [],
        "B4_ledger_rc0": led.get("rc") == 0,
        "B5_live_u_within_b_allow": bool(live_u) and max(live_u) <= B_ALLOW,
        "B6_r666_lemmas_as_expected": bool(out.get("z3")) and out.get("z3") == out.get("z3_expected"),
    }
    log("B checks %s | live U %s" % (live, live_u))

    # ---- C Z3 (integer picoseconds)
    u_max = max(live_u + [BSTAR])
    z = {
        "Z1_frozen_envelope_overruns": overrun(0, B_ALLOW, 0, S_FROZEN),
        "Z2_frozen_plus_1_overruns": overrun(B_ALLOW, B_ALLOW, S_FROZEN + 1, S_FROZEN + 1),
        "Z3_price_1602_at_u_max": price_overrun(u_max),
        "Z4_frozen_limit_at_u_max": overrun(u_max, u_max, S_FROZEN, S_FROZEN),
    }
    z_exp = {"Z1_frozen_envelope_overruns": "unsat", "Z2_frozen_plus_1_overruns": "sat",
             "Z3_price_1602_at_u_max": "unsat", "Z4_frozen_limit_at_u_max": "unsat"}
    log("C z3 %s | u_max %d" % (z, u_max))

    checks = dict(static, **live)
    checks["C_z3_as_expected"] = z == z_exp
    failed = [k for k, v in checks.items() if not v]
    adopted = not failed
    res = {
        "rule": "SIT-BIP-0304 R6.6", "consensus_bytes": 0,
        "frozen": {"b_star_ps": BSTAR, "b_allow_ps": B_ALLOW, "s_frozen_ps": S_FROZEN, "e_ps": E,
                   "budget_ps": BUDGET, "c_fe_wu": C_FE_WU, "tapleaf": "0xc4"},
        "checks": checks, "failed": failed,
        "r666": {"rc": rec.get("rc"), "secs": rec.get("secs"), "verdict": out.get("verdict"),
                 "static": out.get("static"), "summary": rec.get("summary"),
                 "stderr_tail": None if adopted else rec.get("stderr_tail")},
        "gate": gate, "ledger": {"rc": led.get("rc"), "fails": led.get("fails"), "summary": led.get("summary")},
        "live_u_ps": live_u, "u_max_ps": u_max, "z3": z, "z3_expected": z_exp,
        "verdict": "ADOPT_FE1_REDTEAM_RELEASED" if adopted else "NOT_ADOPTED",
        "runtime_s": round(time.time() - T0, 2),
    }
    print(json.dumps(res, indent=1, default=str))
    if not adopted:
        print("FAIL: 0304-R6.6 | failed %s | r666 %s | gate %s %s | live U max %s" % (
            failed, out.get("verdict"), gate.get("verdict"), gate.get("failed_checks"),
            max(live_u) if live_u else None))
        return 1
    print("PASS: 0304-R6.6 | %d/%d checks | R666 %s | gate %s failed [] | ledger rc 0 | live U max %d ps <= B_ALLOW %d | "
          "S_FROZEN %d ps, C_FE %d WU | ADOPT_FE1_REDTEAM_RELEASED | %.1f s" % (
              len(checks), len(checks), R666_RELEASE, GATE_RELEASE, max(live_u), B_ALLOW, S_FROZEN, C_FE_WU,
              time.time() - T0))
    return 0


if __name__ == "__main__":
    sys.exit(main())

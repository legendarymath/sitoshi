#!/usr/bin/env python3
"""Red-Team 0304-R665: run the unchanged F10 gate (T2008) on FE-1 closure ledger v4 (T2012).

No new rule, 0 consensus bytes (directive 9: F6-F10 timebox already spent).

Red-Team withdraws its FE-1 veto only if ALL of the following hold:
  R1  gate file is byte-identical to T2008 (sha 3f9549af...)
  R2  ledger sha differs from the stale v2 sha c5b73095... (v4 actually landed)
  R3  ledger literals: B_STAR_PS == 97137, B_ALLOW_PS == 145706, S_FROZEN_PS == 51092
  R4  no S_*_PS literal in the ledger exceeds S_FROZEN_PS; archived U max <= B_STAR_PS
  R5  gate verdict F7_F9_CLOSED_REDTEAM_RELEASES_FE1 with 0 failed checks
  R6  Z3: (B_ALLOW, E, S_FROZEN) envelope cannot overrun 251,210 ps; price 1,602 holds
      at max(archived U, gate live U)
Exit 0: receipt ran and Z3 agrees with closed-form arithmetic (verdict RELEASED or HELD).
Exit 1: gate missing, could not run, or its output could not be parsed.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import time

from z3 import And, Int, Solver, sat, get_version_string

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
LEDGER = os.path.join(ROOT, "specs", "drafts", "sit_bip_0304_adoption_closure_ledger.py")
GATE = os.path.join(ROOT, "implementation", "redteam", "sit_bip_0304_r663_f10_port_trigger_closure_gate.py")

GATE_SHA_T2008 = "3f9549af8dd5188cd6c4c287a985d1505825a52b7cfc9104fe94381555c702ef"
LEDGER_SHA_V2 = "c5b73095c81012e83c45de2bf0d171d602184ff8968600975676653f52f71983"
BUDGET = 251_210
E = 3_320
BSTAR = 97_137
B_ALLOW_REQ = -(-3 * BSTAR // 2)            # 145,706
S_REQ = (BUDGET - B_ALLOW_REQ - E) // 2     # 51,092
GATE_RUNS = os.environ.get("R665_RUNS", "3")
T0 = time.time()


def log(msg):
    print(f"[rt-r665 {time.time() - T0:7.2f}s] {msg}", file=sys.stderr, flush=True)


def sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def lit(txt, name):
    m = re.search(r"^%s\s*=\s*([\d_]+)\s*(?:#.*)?$" % name, txt, re.M)
    return int(m.group(1).replace("_", "")) if m else None


def archive(txt):
    m = re.search(r"^ARCHIVED_U_PS\s*=\s*[\[\(](.*?)[\]\)]", txt, re.M | re.S)
    if not m:
        return None
    body = re.sub(r"#[^\n]*", "", m.group(1))
    return [int(x.replace("_", "")) for x in re.findall(r"\b\d[\d_]*\b", body)]


def s_literals(txt):
    out = {}
    for name, val in re.findall(r"^(S_[A-Z0-9_]*_PS)\s*=\s*([\d_]+)\s*(?:#.*)?$", txt, re.M):
        out[name] = int(val.replace("_", ""))
    return out


def overrun(bmax, smax):
    b, e, s = Int("b"), Int("e"), Int("s")
    sol = Solver()
    sol.add(And(b >= 0, b <= bmax, e >= 0, e <= E, s >= 0, s <= smax, b + e + 2 * s > BUDGET))
    return "sat" if sol.check() == sat else "unsat"


def closed(bmax, smax):
    return "sat" if bmax + E + 2 * smax > BUDGET else "unsat"


def run_gate():
    env = dict(os.environ, F10_RUNS=GATE_RUNS, F10_LEDGER="1")
    t = time.time()
    try:
        p = subprocess.run([sys.executable, GATE], cwd=ROOT, env=env, capture_output=True,
                           text=True, timeout=225)
    except subprocess.TimeoutExpired:
        return {"rc": None, "error": "timeout"}, None
    lines = p.stdout.rstrip().splitlines()
    idx = max((i for i, ln in enumerate(lines) if ln.startswith(("PASS:", "FAIL:"))), default=None)
    rec = {"rc": p.returncode, "secs": round(time.time() - t, 2),
           "summary": lines[idx][:500] if idx is not None else None,
           "stderr_tail": p.stderr[-900:]}
    if idx is None:
        return rec, None
    try:
        report = json.loads("\n".join(lines[:idx]))
    except ValueError as exc:
        rec["parse_error"] = str(exc)[:200]
        return rec, None
    return rec, report


def main():
    for p in (LEDGER, GATE):
        if not os.path.exists(p):
            print("FAIL: 0304-R665 | missing", p)
            return 1
    txt = open(LEDGER, encoding="utf-8").read()
    st = {
        "ledger_sha256": sha(LEDGER),
        "gate_sha256": sha(GATE),
        "b_star_ps": lit(txt, "B_STAR_PS"),
        "b_allow_ps": lit(txt, "B_ALLOW_PS"),
        "s_frozen_ps": lit(txt, "S_FROZEN_PS"),
        "s_accept_ps": lit(txt, "S_ACCEPT_PS"),
        "s_literals": s_literals(txt),
    }
    arch = archive(txt)
    st["archive_n"] = len(arch) if arch else 0
    st["archive_max_ps"] = max(arch) if arch else None
    log(f"A static {st}")

    r = {
        "R1_gate_unchanged_since_t2008": st["gate_sha256"] == GATE_SHA_T2008,
        "R2_ledger_changed_from_v2": st["ledger_sha256"] != LEDGER_SHA_V2,
        "R3_literals_are_r659m": (st["b_star_ps"], st["b_allow_ps"], st["s_frozen_ps"]) == (BSTAR, B_ALLOW_REQ, S_REQ),
        "R4a_no_s_literal_above_frozen": st["s_frozen_ps"] is not None
            and all(v <= st["s_frozen_ps"] for v in st["s_literals"].values()),
        "R4b_archive_within_bstar": st["archive_max_ps"] is not None and st["archive_max_ps"] <= BSTAR,
    }

    led_gate, rep = run_gate()
    log(f"B gate rc {led_gate.get('rc')} secs {led_gate.get('secs')} summary {led_gate.get('summary')}")
    if rep is None or "verdict" not in rep:
        print(json.dumps({"audit": "0304-R665", "status": "FAIL", "static": st, "gate": led_gate}, indent=1))
        print(f"FAIL: 0304-R665 | gate output unparsed | rc {led_gate.get('rc')} | {led_gate.get('error', '')}")
        return 1
    gate_verdict = rep["verdict"]
    gate_failed = rep.get("failed_checks", [])
    r["R5_gate_closed"] = gate_verdict == "F7_F9_CLOSED_REDTEAM_RELEASES_FE1" and not gate_failed

    live_u = [x["u_ps"] for x in rep.get("live", []) if "u_ps" in x]
    led_b = rep.get("ledger_rerun", {}).get("b_ps")
    u_seen = live_u + ([led_b] if led_b else []) + (arch or [])
    u_max = max(u_seen + [BSTAR])
    b_allow = st["b_allow_ps"] if st["b_allow_ps"] is not None else B_ALLOW_REQ
    s_frz = st["s_frozen_ps"] if st["s_frozen_ps"] is not None else S_REQ + 1
    pairs = {
        "Z1_ledger_envelope_overruns": (b_allow, s_frz),
        "Z2_ledger_s_plus_1_overruns": (b_allow, s_frz + 1),
        "Z3_price_1602_at_u_max": (u_max, 0),
        "Z4_ledger_s_at_u_max": (u_max, s_frz),
        "Z5_r659k_75376_at_b_allow_req": (B_ALLOW_REQ, 75_376),
    }
    z = {k: overrun(*v) for k, v in pairs.items()}
    consistent = all(z[k] == closed(*v) for k, v in pairs.items()) and z["Z5_r659k_75376_at_b_allow_req"] == "sat"
    r["R6_z3_envelope_and_price"] = (z["Z1_ledger_envelope_overruns"] == "unsat"
                                     and z["Z3_price_1602_at_u_max"] == "unsat"
                                     and z["Z4_ledger_s_at_u_max"] == "unsat")
    log(f"C z3 {z} | u_max {u_max}")

    held = [k for k, v in r.items() if not v]
    verdict = "RELEASED_REDTEAM_WITHDRAWS_FE1_VETO" if not held else "HELD"
    report = {
        "audit": "0304-R665",
        "status": "PASS" if consistent else "FAIL",
        "verdict": verdict,
        "held_on": held,
        "checks": r,
        "static": st,
        "gate": {"run": led_gate, "verdict": gate_verdict, "failed_checks": gate_failed,
                 "checks": rep.get("checks"), "u_live": live_u, "ledger_b_ps": led_b,
                 "ledger_rerun": {k: v for k, v in rep.get("ledger_rerun", {}).items() if k != "tail"},
                 "ledger_tail": rep.get("ledger_rerun", {}).get("tail")},
        "u_max_ps": u_max,
        "constants": {"budget_ps": BUDGET, "excess_ps": E, "bstar_ps": BSTAR,
                      "b_allow_req_ps": B_ALLOW_REQ, "s_req_ps": S_REQ},
        "z3": z,
        "z3_version": get_version_string(),
        "note": "0 consensus bytes. No new rule. FE-1 veto withdrawn only on RELEASED_REDTEAM_WITHDRAWS_FE1_VETO.",
        "runtime_s": round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1))
    print(f"{report['status']}: 0304-R665 | ledger sha {st['ledger_sha256'][:12]} changed {r['R2_ledger_changed_from_v2']} | "
          f"B* {st['b_star_ps']} B_ALLOW {st['b_allow_ps']} S_FROZEN {st['s_frozen_ps']} | gate {gate_verdict} failed {gate_failed} | "
          f"u_max {u_max} | {verdict} held_on {held} | {report['runtime_s']} s")
    return 0 if consistent else 1


if __name__ == "__main__":
    sys.exit(main())

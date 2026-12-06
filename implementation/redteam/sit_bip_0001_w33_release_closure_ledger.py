#!/usr/bin/env python3
"""Red-Team W33 release-closure ledger for SIT-BIP-0001 v0.9.

Usage: python3 sit_bip_0001_w33_release_closure_ledger.py <w33f1_stdout_file>

The file must contain the stdout of an unmodified rerun of
implementation/redteam/sit_bip_0001_w33_f1_parallel_replay_floor_audit.py
(Turn 1907). This ledger does not time anything itself. It checks that the
rerun still closes W33-F1 at the W3.3 SLH-DSA floor of 7,859 WU and
rechecks the block-capacity and margin arithmetic with Z3 and exact rationals.
Exit 0 only if every check holds.
"""
import json
import os
import sys
from fractions import Fraction

import z3

BLOCK_WU = 4_000_000
C_SLH_W33 = 7_859          # 3-byte length prefix + 7,856-byte signature, WU
C_SLH_OLD = 6_721
SLH_SIG_BYTES = 7_856
KAPPA = Fraction(855125, 1_000_000)   # W3.3 rho(7,859); L_crit = 1/KAPPA
MIN_LAYOUTS = 13
EXPECTED_Z3 = {
    "creq_and_above_fail": "unsat",
    "creq_minus_1_passes": "unsat",
    "fails_at_7859": "unsat",
    "fails_at_6721": "sat",
}

fails = []


def check(cond, msg):
    if not cond:
        fails.append(msg)


def load_report(path):
    text = open(path, "r", encoding="utf-8", errors="replace").read()
    dec = json.JSONDecoder()
    best = None
    idx = 0
    # Collect every top-level JSON object that starts at column 0 and keep
    # the last one carrying the audit's status/verdict keys.
    while True:
        pos = text.find("{", idx)
        if pos < 0:
            break
        if pos == 0 or text[pos - 1] == "\n":
            try:
                obj, end = dec.raw_decode(text, pos)
                if isinstance(obj, dict) and "status" in obj and "verdict" in obj:
                    best = obj
                idx = end
                continue
            except json.JSONDecodeError:
                pass
        idx = pos + 1
    return best


def layout_rows(obj, out):
    if isinstance(obj, dict):
        if "passes_at_7859" in obj and "U_metric_at_7859" in obj:
            out.append(obj)
        for v in obj.values():
            layout_rows(v, out)
    elif isinstance(obj, list):
        for v in obj:
            layout_rows(v, out)
    return out


def main():
    if len(sys.argv) != 2:
        print("usage: ledger <w33f1_stdout_file>")
        return 2
    rep = load_report(sys.argv[1])
    if rep is None:
        print(json.dumps({"status": "FAIL", "fails": ["no W33-F1 JSON report found"]}))
        return 1

    # 1. Audit-level verdict
    check(rep.get("status") == "PASS", "audit status != PASS")
    check(rep.get("host_passes_at_7859") is True, "host_passes_at_7859 not true")
    check(rep.get("fails") == [], "audit reported fails")
    check(rep.get("remaining_release_blockers") == [], "remaining_release_blockers not empty")
    check(rep.get("z3") == EXPECTED_Z3, f"z3 verdicts differ: {rep.get('z3')}")
    c_req = rep.get("C_req_WU")
    check(isinstance(c_req, int) and C_SLH_OLD < c_req <= C_SLH_W33,
          f"C_req_WU {c_req} not in (6721, 7859]")

    # 2. Every layout passes at 7,859 and its metric is <= 1
    rows = layout_rows(rep, [])
    check(len(rows) >= MIN_LAYOUTS, f"only {len(rows)} layout rows (< {MIN_LAYOUTS})")
    worst_metric = 0.0
    worst_cneed = 0
    for r in rows:
        check(r["passes_at_7859"] is True, "a layout fails at 7859")
        check(r["U_metric_at_7859"] <= 1.0, f"metric {r['U_metric_at_7859']} > 1")
        worst_metric = max(worst_metric, r["U_metric_at_7859"])
        worst_cneed = max(worst_cneed, int(r.get("C_needed_WU", 0)))
    check(worst_cneed <= C_SLH_W33, f"layout needs {worst_cneed} WU > 7859")
    if isinstance(c_req, int):
        check(worst_cneed <= c_req, f"layout C_needed {worst_cneed} > audit C_req {c_req}")

    # 3. U_L worst vs L_crit with exact rationals
    u_worst = Fraction(str(rep.get("U_L_worst", 99)))
    l_crit = 1 / KAPPA
    check(u_worst <= l_crit, f"U_L_worst {float(u_worst)} > L_crit {float(l_crit)}")
    margin = l_crit / u_worst if u_worst > 0 else Fraction(0)
    check(margin > 1, "no margin to L_crit")

    # 4. Z3: block capacity at 7,859 WU is exactly 508 checks
    n = z3.Int("n")
    s = z3.Solver()
    s.add(n >= 0, n * C_SLH_W33 <= BLOCK_WU, n > 508)
    cap_over = str(s.check())
    s2 = z3.Solver()
    s2.add(n == 508, n * C_SLH_W33 <= BLOCK_WU)
    cap_508 = str(s2.check())
    check(cap_over == "unsat", "Z3: more than 508 SLH checks fit")
    check(cap_508 == "sat", "Z3: 508 SLH checks do not fit")
    check(509 * C_SLH_W33 - BLOCK_WU == 231, "509-check overshoot != 231 WU")
    check(C_SLH_W33 == 3 + SLH_SIG_BYTES, "7859 != 3 + 7856")

    # 5. Rule text committed and source pins present
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    w33 = os.path.join(root, "specs", "drafts", "sit_bip_0001_w3_3_slh_signature_field_floor.py")
    f1 = os.path.join(root, "implementation", "redteam", "sit_bip_0001_w33_f1_parallel_replay_floor_audit.py")
    check(os.path.isfile(w33), "W3.3 rule draft missing")
    check(os.path.isfile(f1), "W33-F1 audit file missing")
    if os.path.isfile(w33):
        src = open(w33, encoding="utf-8", errors="replace").read()
        check("7859" in src or "7_859" in src or "7,859" in src, "W3.3 draft lacks 7859")

    out = {
        "ledger": "Red-Team W33 release closure",
        "layouts_checked": len(rows),
        "worst_layout": rep.get("worst_layout"),
        "U_L_worst": float(u_worst),
        "worst_metric_at_7859": worst_metric,
        "C_req_WU": c_req,
        "worst_layout_C_needed_WU": worst_cneed,
        "L_crit": float(l_crit),
        "margin_to_L_crit": float(margin),
        "z3_capacity": {"more_than_508": cap_over, "exactly_508": cap_508},
        "overshoot_509_WU": 509 * C_SLH_W33 - BLOCK_WU,
        "scope": "Checks the output of one rerun on the Sitoshi server host. Cross-CPU replay is the separate T-W33F1-XCPU bounty and does not block release. FE-1 and SR-1H are not in v0.9.",
        "fails": fails,
        "status": "PASS" if not fails else "FAIL",
        "vote": "APPROVE" if not fails else "VETO",
    }
    print(json.dumps(out, indent=1))
    print(("PASS" if not fails else "FAIL") +
          f": W33 closure | {len(rows)} layouts | worst metric {worst_metric:.5f} | C_req {c_req} | margin {float(margin):.4f}")
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main())

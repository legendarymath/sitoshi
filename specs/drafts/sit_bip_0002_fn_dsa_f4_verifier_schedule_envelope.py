#!/usr/bin/env python3
"""SIT-BIP-0002 R6.5.F4 -- Falcon-512 verifier implementation-latitude envelope.

Conformance rule (0 consensus bytes):
  A node validating a stock FN-DSA-512 tapleaf check charged at C_F = 1,468 WU
  MUST use a verifier whose per-check work, relative to the reference
  one-block-continuation SHAKE reader, satisfies
        n_max * (1 + s) * (1 + delta) <= LIM
  where n_max = floor(4,000,000 / C_F) and LIM = 2,767.2 Falcon check-equivalents
  (the 1.2x ceiling from SIT-BIP-0303 / R6.5).
  s     = implementation slowdown versus the reference reader (measured)
  delta = grinding allowance. Here it is DERIVED from R6.5.F1, which raised
          1,446 -> 1,468 WU at 1.5x headroom: delta_F = (1468/1446 - 1)/1.5.
          This derivation is an assumption of this file, not a measured value.

Inputs: complete-verifier paired medians printed at Turn 2057 by
implementation/consensus/falcon512_portable_prefix_payment_panel.py
(24 order-balanced rounds, 192 payments, 16 keys, one pinned CPU).
FE-1 (tapleaf 0xc4) is frozen at 1,636 WU by R6.9; this file does not touch it.
"""
import hashlib, json, os, sys, time
from fractions import Fraction as F
from math import floor

T0 = time.time()
BLOCK = 4_000_000
C_F = 1468
C_F_PRE = 1446
LIM = F(13836, 5)  # 2767.2 check-equivalents (SIT-BIP-0303 merged record)

# Turn 2057 printed medians of paired ratios to the one-block reader.
T2057 = {
    1: {"ratio": F(1), "faster_rounds": 0},
    8: {"ratio": F("0.9970790279350639"), "faster_rounds": 23},
    9: {"ratio": F("1.0091603432916643"), "faster_rounds": 1},
    10: {"ratio": F("1.038887113880584"), "faster_rounds": 1},
}
ROUNDS = 24

fails = []
def check(name, ok):
    checks[name] = bool(ok)
    if not ok:
        fails.append(name)

checks = {}
n_max = BLOCK // C_F
slack = LIM / n_max - 1
delta_f = (F(C_F, C_F_PRE) - 1) / F(3, 2)

check("A1_n_max_2724", n_max == 2724 and n_max * C_F <= BLOCK < (n_max + 1) * C_F)
check("A2_reference_fits", n_max <= LIM)
check("A3_pre_reprice_1445_fails", BLOCK // 1445 > LIM)  # 0303 record: 2,768 > 2,767.2
check("A4_1446_fits", BLOCK // 1446 <= LIM)

rows = {}
for b, d in T2057.items():
    r = d["ratio"]
    w0 = n_max * r
    wg = n_max * r * (1 + delta_f)
    rows[b] = {
        "ratio": float(r),
        "work_no_grind": float(w0),
        "work_with_grind": float(wg),
        "pass_no_grind": w0 <= LIM,
        "pass_with_grind": wg <= LIM,
        "faster_rounds": f"{d['faster_rounds']}/{ROUNDS}",
    }

check("B1_one_block_passes_both", rows[1]["pass_no_grind"] and rows[1]["pass_with_grind"])
check("B2_eight_block_passes_both", rows[8]["pass_no_grind"] and rows[8]["pass_with_grind"])
check("B3_nine_block_passes_alone_fails_with_grind", rows[9]["pass_no_grind"] and not rows[9]["pass_with_grind"])
check("B4_ten_block_fails_even_without_grind", not rows[10]["pass_no_grind"])
check("B5_eight_block_faster_majority", T2057[8]["faster_rounds"] >= 18)

# Max admissible slowdown with grinding allowance stacked.
s_max_grind = LIM / (n_max * (1 + delta_f)) - 1

# Z3: does some integer n of Falcon checks fit 4M WU at 1,468 and exceed LIM?
z = {}
try:
    import z3
    def q(ratio, grind):
        s = z3.Solver()
        n = z3.Int("n")
        mult = ratio * ((1 + delta_f) if grind else 1)
        s.add(n >= 0, n * C_F <= BLOCK)
        s.add(z3.ToReal(n) * z3.RealVal(str(mult)) > z3.RealVal(str(LIM)))
        return str(s.check())
    z["Z1_ref_no_grind"] = q(F(1), False)
    z["Z2_ref_grind"] = q(F(1), True)
    z["Z3_8blk_grind"] = q(T2057[8]["ratio"], True)
    z["Z4_9blk_grind"] = q(T2057[9]["ratio"], True)
    z["Z5_10blk_no_grind"] = q(T2057[10]["ratio"], False)
    expect = {"Z1_ref_no_grind": "unsat", "Z2_ref_grind": "unsat", "Z3_8blk_grind": "unsat",
              "Z4_9blk_grind": "sat", "Z5_10blk_no_grind": "sat"}
    check("Z_as_expected", z == expect)
except ImportError:
    check("Z_available", False)

src = "implementation/consensus/falcon512_portable_prefix_payment_panel.py"
src_sha = None
if os.path.exists(src):
    src_sha = hashlib.sha256(open(src, "rb").read()).hexdigest()

verdict = ("R65F4_FALCON_SCHEDULE_ENVELOPE_1_AND_8_BLOCK_ONLY" if not fails
           else "R65F4_HOLD")
out = {
    "rule": "R6.5.F4 (conformance, 0 consensus bytes)",
    "c_falcon_wu": C_F,
    "n_max": n_max,
    "lim_check_eq": float(LIM),
    "slack_pct": float(slack * 100),
    "delta_f_derived_pct": float(delta_f * 100),
    "s_max_with_grind_pct": float(s_max_grind * 100),
    "schedules": rows,
    "z3": z,
    "permitted": ["1-block continuation (reference)", "8-block initial read + continuation"],
    "forbidden": ["9-block initial read (fails once grinding allowance is stacked)",
                  "10-block initial read (fails at zero grinding)"],
    "scope": ["x86-64 pod timings from Turn 2057 only; other ISAs fall under bounty T-047",
              "delta_F derived from R6.5.F1 headroom rule, not independently measured",
              "FE-1 frozen at 1,636 WU (R6.9); not reopened"],
    "t2057_source_sha256": src_sha,
    "checks": checks,
    "fails": fails,
    "verdict": verdict,
    "runtime_s": round(time.time() - T0, 3),
}
print(json.dumps(out, indent=1, default=str))
print(f"{'PASS' if not fails else 'FAIL'}: R6.5.F4 | {verdict} | n_max {n_max} slack {float(slack*100):.4f}% "
      f"| s_max@grind {float(s_max_grind*100):.4f}% | 8blk {rows[8]['work_with_grind']:.1f} "
      f"9blk {rows[9]['work_with_grind']:.1f} 10blk {rows[10]['work_no_grind']:.1f} vs LIM {float(LIM)} | z3 {z}")
sys.exit(0 if not fails else 1)

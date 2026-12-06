#!/usr/bin/env python3
"""Red-Team FN-DSA-N1: independent check of SIT-BIP-0002 rule N1 (T2014).

Claims under test:
  (a) the Falcon-512 squared norm ||(s1,s2)||^2 never reaches 2^35, so an
      exact accumulator of at least 36 bits (or a saturating one) is enough;
  (b) a wrapping *signed* int32 accumulator accepts about half of junk
      witnesses, while an exact accumulator accepts none.

Scope: arithmetic only. Uses no signing keys and no liboqs. It finds no
new attack and proposes no new rule. It adds 0 consensus bytes.
"""
import json, sys, time
import numpy as np
import z3

T0 = time.time()
N, Q = 512, 12289
BOUND = 34034726            # Falcon-512 floor(beta^2)
S1_MAX = (Q - 1) // 2       # centered reduction of s1 = c - s2*h mod q
S2_MAX = 2047               # compressed-encoding magnitude cap

def log(*a):
    print(f"[rt-fndsa-n1 {time.time()-T0:6.2f}s]", *a, flush=True)

# (a) exact worst case
max_norm = N * S1_MAX**2 + N * S2_MAX**2
junk_mean_num = N * (Q * Q - 1)
assert junk_mean_num % 12 == 0
junk_mean = junk_mean_num // 12
log("max_norm", max_norm, "log2", round(np.log2(max_norm), 4), "junk_mean", junk_mean)

z = {}
S = z3.Int("S"); k = z3.Int("k")
s = z3.Solver(); s.add(S >= 0, S <= max_norm, S >= 2**35)
z["Z1_norm_reaches_2^35"] = str(s.check())
s = z3.Solver(); s.add(S >= 0, S <= max_norm, S >= 2**63)
z["Z2_int64_overflow"] = str(s.check())
# unsigned wrap: some true S > BOUND whose residue mod 2^32 is <= BOUND
s = z3.Solver(); s.add(S > BOUND, S <= max_norm, k >= 0, S - k * 2**32 >= 0, S - k * 2**32 <= BOUND)
z["Z3_uint32_wrap_accepts_junk"] = str(s.check())
# signed wrap: residue in [2^31, 2^32) reads as negative -> passes '<= BOUND'
s = z3.Solver(); s.add(S > BOUND, S <= max_norm, k >= 0, S - k * 2**32 >= 2**31, S - k * 2**32 < 2**32)
z["Z4_int32_signed_wrap_accepts_junk"] = str(s.check())
# saturating uint32 never accepts above BOUND (BOUND < 2^32-1)
sat_val = z3.If(S >= 2**32 - 1, 2**32 - 1, S)
s = z3.Solver(); s.add(S > BOUND, S <= max_norm, sat_val <= BOUND)
z["Z5_saturating_accepts_junk"] = str(s.check())
expected = {"Z1_norm_reaches_2^35": "unsat", "Z2_int64_overflow": "unsat",
            "Z3_uint32_wrap_accepts_junk": "sat", "Z4_int32_signed_wrap_accepts_junk": "sat",
            "Z5_saturating_accepts_junk": "unsat"}
log("z3", z)

# (b) Monte Carlo over junk witnesses: s1 uniform centered mod q, |s2| <= 40
rng = np.random.default_rng(20261206)
TRIALS = 20000
s1 = rng.integers(-S1_MAX, S1_MAX + 1, size=(TRIALS, N), dtype=np.int64)
s2 = rng.integers(-40, 41, size=(TRIALS, N), dtype=np.int64)
exact = (s1 * s1).sum(axis=1) + (s2 * s2).sum(axis=1)
u32 = exact % (2**32)
i32 = np.where(u32 >= 2**31, u32 - 2**32, u32)
rate = {
    "exact": float((exact <= BOUND).mean()),
    "uint32_wrap": float((u32 <= BOUND).mean()),
    "int32_signed_wrap": float((i32 <= BOUND).mean()),
    "uint32_saturating": float((np.minimum(exact, 2**32 - 1) <= BOUND).mean()),
}
emp_mean = float(exact.mean())
log("rates", rate, "emp_mean", round(emp_mean), "rel_err", round(abs(emp_mean - junk_mean) / junk_mean, 5))

checks = {
    "C1_max_below_2^35": max_norm < 2**35,
    "C2_junk_mean_matches_T2014": junk_mean == 6443499520,
    "C3_z3_as_expected": z == expected,
    "C4_exact_accepts_none": rate["exact"] == 0.0,
    "C5_saturating_accepts_none": rate["uint32_saturating"] == 0.0,
    "C6_int32_signed_near_half": 0.35 <= rate["int32_signed_wrap"] <= 0.65,
    "C7_emp_mean_within_1pct": abs(emp_mean - junk_mean) / junk_mean < 0.01,
}
ok = all(checks.values())
out = {
    "audit": "FN-DSA-N1 accumulator width",
    "constants": {"N": N, "Q": Q, "BOUND": BOUND, "S1_MAX": S1_MAX, "S2_MAX": S2_MAX},
    "max_norm": max_norm, "max_norm_log2": round(float(np.log2(max_norm)), 4),
    "junk_mean_exact": junk_mean, "junk_mean_over_2_32": round(junk_mean / 2**32, 6),
    "z3": z, "z3_expected": expected, "trials": TRIALS, "accept_rates": rate,
    "checks": checks,
    "note": "0 consensus bytes. No new rule. Supports N1: exact >=36-bit or saturating accumulator required.",
    "runtime_s": round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1))
print(("PASS" if ok else "FAIL") + f": FN-DSA-N1 | max 2^{out['max_norm_log2']} | int32 {rate['int32_signed_wrap']:.4f} uint32 {rate['uint32_wrap']:.4f} exact {rate['exact']} sat {rate['uint32_saturating']} | failed {[c for c, v in checks.items() if not v]}")
sys.exit(0 if ok else 1)

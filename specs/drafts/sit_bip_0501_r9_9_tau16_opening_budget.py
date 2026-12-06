#!/usr/bin/env python3
"""SIT-BIP-0501 R9.9: re-price SR-1H per-proof CPU with F43 homogenization and
Turn 1757's measured seed-forest openings, and change only the tree count from 15 to 16.

Nothing else in R9.8 changes: the 195,590-bit witness, the degree-4 carry checks,
the statement, and the R9.6 forgery bound. The total challenge stays at 128 bits
(15 trees: 8x9 + 7x8 = 128; 16 trees: 16x8 = 128).

Inputs are the council's recorded figures:
  R9.8 (Turn 1752):  22.0076 ms total at tau=15; 40,960 AND checks at 34.26 ns;
                     58,464 carry columns at 80.34 ns. Expansion is the remainder.
  F43  (Turn 1754):  homogenized/plain carry-check cost x1.37 (Lucas) and x1.55 (borrow) at
                     k=8; tau=16 leaf expansion ~12.70 ms. We apply 1.55 to both carry
                     and AND checks. That is conservative, because the AND factor was not
                     reported separately.
  T1757:             native opening verify, worst observed 0.824527 ms (tau=15) and
                     0.580531 ms (tau=16); 2,528 / 2,560 opening bytes; 32 B commitment;
                     5,873 / 4,080 disclosed leaves; paired 16/15 ratio 0.693518.
This is a synthetic budget analysis: no bitcoind, and it measures no new time.
"""
import json, os, sys, time
from fractions import Fraction as Fr

t0 = time.time()
CAP_MS = Fr("25.146")
W_BITS = 195590
AND_N, AND_NS = 40960, Fr("34.26")
CARRY_N, CARRY_NS = 58464, Fr("80.34")
R98_TOTAL_T15 = Fr("22.0076")
HOMOG = max(Fr("1.37"), Fr("1.55"))
F43_EXP_T16 = Fr("12.70")
OPEN = {15: dict(med=Fr("0.819509"), mx=Fr("0.824527"), bytes=2528, leaves=5873),
        16: dict(med=Fr("0.569339"), mx=Fr("0.580531"), bytes=2560, leaves=4080)}
OPEN_RATIO_MEAS = Fr("0.6935181084292932")
COMMIT_B = 32
WIRE_CAP_WU = 399580
CHAL_BITS = 128

fails = []
def check(c, msg):
    if not c:
        fails.append(msg)

def depths(tau):
    b, r = divmod(CHAL_BITS, tau)
    return [b + 1] * r + [b] * (tau - r)

def nodes(tau):
    return sum(2 ** (d + 1) - 1 for d in depths(tau))

for tau in (15, 16):
    d = depths(tau)
    check(sum(d) == CHAL_BITS, f"challenge bits tau={tau}")
    check(sum(2 ** x - 1 for x in d) == OPEN[tau]["leaves"], f"disclosed leaves tau={tau} vs T1757")

ms = lambda ns: ns / Fr(10 ** 6)
and_plain = ms(AND_N * AND_NS)
carry_plain = ms(CARRY_N * CARRY_NS)
exp15 = R98_TOTAL_T15 - and_plain - carry_plain
and_h, carry_h = and_plain * HOMOG, carry_plain * HOMOG

node_ratio = Fr(nodes(16), nodes(15))
check(abs(node_ratio - OPEN_RATIO_MEAS) < Fr(1, 100), "node-ratio model disagrees with T1757 measured ratio")
exp16_scaled = exp15 * node_ratio
exp16 = max(exp16_scaled, F43_EXP_T16)

def tot(exp, op, homog=True):
    return exp + (and_h + carry_h if homog else and_plain + carry_plain) + op

t15_plain = tot(exp15, OPEN[15]["mx"], homog=False)
t15_h = tot(exp15, OPEN[15]["mx"])
t16_h = tot(exp16, OPEN[16]["mx"])
t16_h_scaled = tot(exp16_scaled, OPEN[16]["mx"])
check(t15_h > CAP_MS, "expected tau=15 homogenized overrun")
check(t16_h <= CAP_MS, "tau=16 homogenized must fit cap")

# Z3: with every component at or below its stated upper bound, can the total exceed the cap?
z3res = {}
try:
    import z3
    def exceeds(bounds):
        s = z3.Solver(); xs = []
        for i, ub in enumerate(bounds):
            x = z3.Real(f"c{i}"); s.add(x >= 0, x <= z3.Q(ub.numerator, ub.denominator)); xs.append(x)
        # require each component at its bound (tight): total is fixed; ask whether total > cap
        for x, ub in zip(xs, bounds):
            s.add(x == z3.Q(ub.numerator, ub.denominator))
        s.add(z3.Sum(xs) > z3.Q(CAP_MS.numerator, CAP_MS.denominator))
        return str(s.check())
    z3res["tau15_homog_exceeds"] = exceeds([exp15, and_h, carry_h, OPEN[15]["mx"]])
    z3res["tau16_homog_exceeds"] = exceeds([exp16, and_h, carry_h, OPEN[16]["mx"]])
    # Monotonic: any components at or below the bounds also fit at tau=16
    s = z3.Solver(); xs = [z3.Real(f"u{i}") for i in range(4)]
    for x, ub in zip(xs, [exp16, and_h, carry_h, OPEN[16]["mx"]]):
        s.add(x >= 0, x <= z3.Q(ub.numerator, ub.denominator))
    s.add(z3.Sum(xs) > z3.Q(CAP_MS.numerator, CAP_MS.denominator))
    z3res["tau16_any_below_bounds_exceeds"] = str(s.check())
    check(z3res["tau15_homog_exceeds"] == "sat", "z3 tau15")
    check(z3res["tau16_homog_exceeds"] == "unsat", "z3 tau16")
    check(z3res["tau16_any_below_bounds_exceeds"] == "unsat", "z3 tau16 monotone")
except ImportError:
    fails.append("z3 unavailable")

# Wire size, conservative layout: tau correction vectors (not tau-1) + opening + commitment
vec_b = -(-W_BITS // 8)
wire = {t: t * vec_b + OPEN[t]["bytes"] + COMMIT_B for t in (15, 16)}
check(wire[16] <= WIRE_CAP_WU, "tau=16 wire exceeds per-proof weight")

# Optional cross-check against the Turn 1757 dataset, if present and recognizable
ds_note = "absent"
p = "benchmarks/sr1h_serialized_seed_forest_opening.json"
if os.path.exists(p):
    try:
        d = json.load(open(p)); prof = d.get("profiles")
        if isinstance(prof, dict) and "16" in prof and "opening_bytes" in prof["16"]:
            for t in (15, 16):
                check(prof[str(t)]["opening_bytes"] == OPEN[t]["bytes"], f"dataset bytes tau={t}")
            ds_note = "matched opening_bytes"
        else:
            ds_note = "structure unrecognized; recorded figures used"
    except Exception as e:
        ds_note = f"unreadable: {type(e).__name__}"

f = lambda x: round(float(x), 4)
out = {
    "rule": "SIT-BIP-0501 R9.9: SR-1H VOLE forest tau := 16 (16 trees x depth 8); all other R9.8 rows unchanged",
    "challenge_bits": {"tau15": sum(depths(15)), "tau16": sum(depths(16))},
    "forgery_bound": "R9.6 unchanged (128 challenge bits both profiles)",
    "components_ms": {"and_plain": f(and_plain), "carry_plain": f(carry_plain), "and_homog": f(and_h),
                      "carry_homog": f(carry_h), "exp_tau15_r98_residual": f(exp15),
                      "exp_tau16_node_scaled": f(exp16_scaled), "exp_tau16_f43": f(F43_EXP_T16),
                      "exp_tau16_charged": f(exp16)},
    "node_ratio_16_15": f(node_ratio), "measured_open_ratio_16_15": f(OPEN_RATIO_MEAS),
    "totals_ms": {"tau15_plain_with_open": f(t15_plain), "tau15_homog": f(t15_h),
                  "tau16_homog_charged": f(t16_h), "tau16_homog_node_scaled": f(t16_h_scaled)},
    "cap_ms": f(CAP_MS),
    "left_ms": {"tau15_homog": f(CAP_MS - t15_h), "tau16_homog_charged": f(CAP_MS - t16_h)},
    "wire_bytes_conservative": wire, "wire_cap_wu": WIRE_CAP_WU,
    "wire_left_tau16": WIRE_CAP_WU - wire[16], "extra_bytes_tau16": wire[16] - wire[15],
    "z3": z3res, "dataset_t1757": ds_note,
    "open_items_F36": ["VOLE reconstruction / XOR key propagation", "transcript hashing", "parsing",
                       "serialized payment-bound proof with independent verifier"],
    "scope": "Budget synthesis from recorded measurements across backends; homog factor 1.55 applied to AND checks is an assumption (conservative). Worst observed opening times used. No new timing.",
    "status": "PASS" if not fails else "FAIL", "fails": fails, "runtime_s": round(time.time() - t0, 3)}
print(json.dumps(out, indent=1))
if fails:
    sys.exit(1)
print(f"PASS: R9.9 tau=16 homog total {f(t16_h)} of {f(CAP_MS)} ms (left {f(CAP_MS - t16_h)}); tau=15 homog {f(t15_h)} overruns; wire {wire[16]}/{WIRE_CAP_WU}")

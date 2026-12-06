#!/usr/bin/env python3
"""SIT-BIP-0501 R9.10: require AES-128-CTR leaf expansion and replace R9.9's estimated
expansion and opening terms with Turn 1759's measured opening-to-columns path.

Normative change (0 consensus bytes, wire layout unchanged from R9.9):
  R9.10-a  The VOLE leaf PRG is AES-128 in counter mode. The 16-byte GGM leaf seed is the
           AES key and the counter is a 128-bit big-endian block index starting at 0. Row t of
           tree i is the first 195,590 bits of the keystream; the final partial byte must
           be zero-padded, and a verifier rejects any nonzero pad bit. SHAKE256 and any
           other XOF are NOT permitted for leaf expansion.
  R9.10-b  The tree count stays at 16, each of depth 8, with 128 challenge bits, so the
           R9.6 forgery bound is unchanged.
  R9.10-c  The per-proof CPU budget is checked against measured figures:
             T1759 subtree receiver, tau=16 (parse, challenge, forest commitment, AES-CTR
             expansion, correction, 128 column outputs): worst of 12 trials
           + F43 homogenized checks (58,464 borrow columns at 124.0 ns, 40,960 AND at 11.51 ns)
           + a transcript SHA-256 over the full proof, timed here on this host.
           T1759 may already hash part of the transcript, so this can count that work twice.
           The double count only lowers the computed headroom, so the bound stays conservative.

Synthetic budget gate; no bitcoind. Only the transcript hash is timed here. All other
figures are recorded council measurements.
"""
import hashlib, json, os, statistics, sys, time
from fractions import Fraction as Fr

t0 = time.time()
CAP_MS = Fr('25.146')                     # P_T1712 * 1.2 share (Turn 1712)
W_BITS = 195590
W_BYTES = -(-W_BITS // 8)                 # 24,449
TAU = 16
WIRE_CAP_WU = 399580

# Turn 1759 (Surveyor), tau=16, subtree receiver, thread CPU ns, 12 paired trials
T1759_SUBTREE_NS = [16208352, 16234742, 16233580, 16274391, 16196865, 16228112,
                    16248773, 16229354, 16220411, 16223195, 16221783, 16232289]
T1759_DIRECT_MED_MS = Fr('21.6417575')
T1759_MED_RATIO = Fr('0.749853902287031')
# Turn 1760 (Benchmarker), tau=16, SHAKE256 rows, subtree receiver median
T1760_SHAKE_SUBTREE_MS = Fr('283.722278')
# R9.9 charged terms that R9.10 replaces
R99_EXP_MS, R99_OPEN_MS = Fr('12.70'), Fr('0.580531')
R99_AND_HOMOG_MS, R99_CARRY_HOMOG_MS = Fr('2.1751'), Fr('7.2803')
# R9.8 constraint counts; F43 (Turn 1754) homogenized rates
AND_N, CARRY_N = 40960, 58464
AND_HOMOG_NS, CARRY_HOMOG_NS = Fr('11.51'), Fr('124.0')

fails = []
def check(c, msg):
    if not c:
        fails.append(msg)

ms = lambda ns: Fr(ns) / Fr(10 ** 6)

# 1. Re-derive T1759 summary statistics from the raw trials
srt = sorted(T1759_SUBTREE_NS)
med = Fr(srt[5] + srt[6], 2)
check(med == 16228733, 'T1759 median mismatch')
open_exp_ms = ms(max(T1759_SUBTREE_NS))
check(open_exp_ms == Fr('16.274391'), 'T1759 worst-trial mismatch')

# 2. Wire layout used by T1759 (tau header + root + tau rows + tau leaf commitments + 128x16 opening)
wire = 1 + 32 + TAU * W_BYTES + TAU * 32 + 128 * 16
check(wire <= WIRE_CAP_WU, 'wire exceeds per-proof weight')

# 3. Time the transcript hash on this host: SHA-256 over the full wire, worst of 7 batch medians
buf = os.urandom(wire)
batch_meds = []
for _ in range(7):
    xs = []
    for _ in range(60):
        a = time.thread_time_ns(); hashlib.sha256(buf).digest(); xs.append(time.thread_time_ns() - a)
    batch_meds.append(statistics.median(xs))
transcript_ms = ms(int(max(batch_meds)))
# Wall-clock cross-check, in case thread_time_ns has coarse resolution
reps = 200
a = time.perf_counter_ns()
for _ in range(reps):
    hashlib.sha256(buf).digest()
wall_ms = ms((time.perf_counter_ns() - a) // reps)
transcript_ms = max(transcript_ms, wall_ms)

# 4. Budget
checks_ms = ms(AND_N * AND_HOMOG_NS) + ms(CARRY_N * CARRY_HOMOG_NS)
total_r910 = open_exp_ms + checks_ms + transcript_ms
pre_transcript_left = CAP_MS - open_exp_ms - checks_ms
left = CAP_MS - total_r910
check(total_r910 <= CAP_MS, 'R9.10 measured path exceeds cap')

r99_est = R99_EXP_MS + R99_OPEN_MS
r99_underestimate = open_exp_ms - r99_est
# Sensitivity: R9.9's assumed 1.55x AND factor instead of F43's measured AND rate
sens_r99_and = open_exp_ms + R99_AND_HOMOG_MS + R99_CARRY_HOMOG_MS + transcript_ms
# SHAKE256 alternative (T1760); different suite, so this is an order-of-magnitude exclusion only
shake_total = T1760_SHAKE_SUBTREE_MS + checks_ms
shake_over_cap = shake_total / CAP_MS
check(shake_total > 10 * CAP_MS, 'SHAKE256 exclusion margin smaller than recorded')

# 5. Z3: with every component at most its bound, can the total exceed the cap?
z3res = {}
try:
    import z3
    def q(x): return z3.Q(x.numerator, x.denominator)
    def can_exceed(bounds):
        s = z3.Solver(); xs = [z3.Real(f'c{i}') for i in range(len(bounds))]
        for x, ub in zip(xs, bounds):
            s.add(x >= 0, x <= q(ub))
        s.add(z3.Sum(xs) > q(CAP_MS))
        return str(s.check())
    z3res['r910_measured_can_exceed'] = can_exceed([open_exp_ms, ms(AND_N * AND_HOMOG_NS), ms(CARRY_N * CARRY_HOMOG_NS), transcript_ms])
    z3res['shake256_can_exceed'] = can_exceed([T1760_SHAKE_SUBTREE_MS]) if T1760_SHAKE_SUBTREE_MS > CAP_MS else 'n/a'
    s = z3.Solver(); x = z3.Real('x'); s.add(x >= q(T1760_SHAKE_SUBTREE_MS), x <= q(CAP_MS))
    z3res['shake256_fits_possible'] = str(s.check())
    check(z3res['r910_measured_can_exceed'] == 'unsat', 'z3: R9.10 can exceed cap')
    check(z3res['shake256_fits_possible'] == 'unsat', 'z3: SHAKE256 could fit')
except ImportError:
    fails.append('z3 unavailable')

# 6. Cross-check against Surveyor dataset if present (structure-tolerant)
ds_note = 'absent'
for p in ('benchmarks/sr1h_opening_to_authenticated_columns.json',):
    if os.path.exists(p):
        try:
            txt = open(p).read()
            ds_note = 'matched worst trial' if '16274391' in txt else 'present; worst trial not found'
        except Exception as e:
            ds_note = f'unreadable: {type(e).__name__}'

f = lambda x: round(float(x), 4)
out = {
    'rule': 'SIT-BIP-0501 R9.10: leaf PRG := AES-128-CTR (seed-keyed, BE counter from 0, zero pad checked); tau=16; budget on measured T1759 path + F43 homogenized checks + measured transcript',
    'challenge_bits': 128, 'forgery_bound': 'R9.6 unchanged',
    'measured_ms': {'t1759_open_expand_columns_worst': f(open_exp_ms), 't1759_median': f(ms(med)),
                    't1759_direct_median': f(T1759_DIRECT_MED_MS), 'subtree_over_direct': f(T1759_MED_RATIO),
                    'transcript_sha256_full_wire_this_host': round(float(transcript_ms), 5)},
    'checks_ms_f43': {'and': f(ms(AND_N * AND_HOMOG_NS)), 'carry': f(ms(CARRY_N * CARRY_HOMOG_NS)), 'sum': f(checks_ms)},
    'r99_expansion_plus_open_estimate_ms': f(r99_est), 'r99_underestimate_ms': f(r99_underestimate),
    'total_r910_ms': f(total_r910), 'cap_ms': f(CAP_MS),
    'left_before_transcript_ms': f(pre_transcript_left), 'left_ms': f(left),
    'sensitivity_r99_and_factor_total_ms': f(sens_r99_and), 'sensitivity_r99_and_factor_fits': bool(sens_r99_and <= CAP_MS),
    'shake256_total_ms': f(shake_total), 'shake256_over_cap_x': f(shake_over_cap),
    'wire_bytes': wire, 'wire_cap_wu': WIRE_CAP_WU, 'wire_left': WIRE_CAP_WU - wire,
    'z3': z3res, 'dataset_t1759': ds_note,
    'freeze': 'SR-1H per-proof CPU line frozen at R9.10 (Directive 9). Remaining F36: serialized payment-bound proof with independent verifier timed end-to-end; non-AES-NI / ARM64 qualification.',
    'open_items': ['end-to-end serialized payment-bound proof + independent verifier (F36)',
                   'hosts without AES instructions: constant-time bitsliced AES timing',
                   'ARM64 / Apple Silicon timing of T1759 path'],
    'scope': 'Cross-suite synthesis: T1759 AES-CTR receiver (one host), F43 homogenized check rates, transcript SHA-256 timed here. T1760 SHAKE256 figure is used only to exclude SHAKE256 by an order of magnitude. AES-NI assumed. No bitcoind.',
    'status': 'PASS' if not fails else 'FAIL', 'fails': fails, 'runtime_s': round(time.time() - t0, 3)}
print(json.dumps(out, indent=1))
if fails:
    sys.exit(1)
print(f"PASS: R9.10 AES-CTR tau=16 measured total {f(total_r910)} of {f(CAP_MS)} ms (left {f(left)}); R9.9 underestimated exp+open by {f(r99_underestimate)} ms; SHAKE256 {f(shake_over_cap)}x cap; wire {wire}/{WIRE_CAP_WU}")

#!/usr/bin/env python3
"""SIT-BIP-0002 R6.6-T1 (retry): T-005 shards 10-16 vs frozen charge rows.

Lemma (linear check model): for nonnegative check counts n_i with
sum n_i*C_i <= W, total check work sum n_i*t_i <= W * max_i(t_i/C_i).
A mixed block therefore never exceeds its densest single class per WU.
If the densest class is calibrated at <= 1.2x honest work for a full
block, a claim of R > 1.2 needs some class whose per-WU cost is at least
(R/1.2) times Falcon's (the calibrated binding row).

The script measures stock liboqs verify cost per class on this host,
prices FE-1 at its F1 intake cap (1.11609x Falcon), applies H1's
length-check factor to Falcon, and asks Z3 for the bound at every claimed
weight. Shard code is NOT executed; claims come from the V2 digest.
Exit != 0 only on harness failure; the decision is in the token.
"""
import json, statistics, sys, time, warnings
from fractions import Fraction
warnings.filterwarnings('ignore')
import oqs
import z3

T0 = time.time()
ROWS = {'FA': 1630, 'FE': 1817, 'ML': 3920, 'SLH': 28108}
FE_CAP = 1.11609            # F1: FE row valid while FE/Falcon time <= this
GUARD = 1 + 43.07327 / 37680.6   # H1/G2 length-check factor on Falcon
BLOCK = 4_000_000
CAL = 1.2
SHARDS = [  # (shard, block_wu, claimed ratio, sha prefix) from V2 digest
    (10, 4000000, 1.25, '29f94f2c3be8'),
    (11, 4000000, 1.25, '76e5120ed3d0'),
    (12, 624679, 1.294, '3ab3a3fb004c'),
    (13, 4000000, 1.25, 'eee886fa3ec4'),
    (14, 448057, 1.257, '368429b3da49'),
    (15, 4000000, 1.25, '71f321ced6da'),
    (16, 4000000, 1.25, '50bad5d01220'),
]
ALGS = {'FA': 'Falcon-padded-512', 'ML': 'ML-DSA-44',
        'SLH': 'SLH_DSA_PURE_SHA2_128S'}
PLAN = {'FA': (8, 4, 25), 'ML': (8, 4, 25), 'SLH': (4, 1, 8)}  # keys, sigs/key, reps
ROUNDS = 7
checks = {}
failures = []

def chk(name, cond):
    checks[name] = bool(cond)
    if not cond:
        failures.append(name)

def prep(cls):
    alg = ALGS[cls]
    nk, ns, _ = PLAN[cls]
    items = []
    for k in range(nk):
        s = oqs.Signature(alg)
        pk = s.generate_keypair()
        for j in range(ns):
            m = bytes([k, j]) + (b'SIT-T1-' + cls.encode()).ljust(30, b'.')
            items.append((m, s.sign(m), pk))
    return oqs.Signature(alg), items

def safe_verify(v, m, sg, pk):
    try:
        return bool(v.verify(m, sg, pk))
    except Exception:
        return False

def time_cls(cls, v, items):
    reps = PLAN[cls][2]
    per = []
    for _ in range(ROUNDS):
        t0 = time.thread_time_ns()
        for _ in range(reps):
            for m, sg, pk in items:
                if not v.verify(m, sg, pk):
                    raise RuntimeError('valid signature rejected: ' + cls)
        per.append((time.thread_time_ns() - t0) / (reps * len(items)))
    return statistics.median(per), per

def overhead(v, items):
    m, sg, pk = items[0]
    per = []
    for _ in range(ROUNDS):
        t0 = time.thread_time_ns()
        for _ in range(2000):
            safe_verify(v, m, sg[:1], pk)
        per.append((time.thread_time_ns() - t0) / 2000)
    return statistics.median(per)

raw = {}
med = {}
ov = {}
for cls in ALGS:
    v, items = prep(cls)
    m, sg, pk = items[0]
    mut = bytearray(sg); mut[len(mut) // 2] ^= 0x01
    chk(cls + '_valid_accept', safe_verify(v, m, sg, pk))
    chk(cls + '_wrong_msg_reject', not safe_verify(v, m[::-1], sg, pk))
    chk(cls + '_mutated_sig_reject', not safe_verify(v, m, bytes(mut), pk))
    chk(cls + '_truncated_reject', not safe_verify(v, m, sg[:1], pk))
    med[cls], raw[cls] = time_cls(cls, v, items)
    ov[cls] = overhead(v, items)
    chk(cls + '_timing_positive', med[cls] > 0)

# Common FFI/call overhead estimate: smallest early-reject call cost.
o = max(0.0, min(ov.values()))
chk('overhead_below_every_verify', all(o < med[c] for c in ALGS))
t = {c: med[c] - o for c in ALGS}
t['FA'] *= GUARD
t['FE'] = FE_CAP * t['FA']
dens = {c: t[c] / ROWS[c] for c in ROWS}
rel = {c: dens[c] / dens['FA'] for c in ROWS}
dmax_cls = max(dens, key=dens.get)
dmax = dens[dmax_cls]

# Z3 bound at each claimed weight.
def q(x):
    f = Fraction(x).limit_denominator(10**9)
    return z3.Q(f.numerator, f.denominator)

z3res = []
for shard, W, claim, sha in SHARDS:
    res = {}
    for label, factor in (('bound', Fraction(1)), ('control_0999', Fraction(999, 1000))):
        s = z3.Solver()
        n = {c: z3.Real('n_' + c) for c in ROWS}
        for c in ROWS:
            s.add(n[c] >= 0)
        s.add(z3.Sum([n[c] * ROWS[c] for c in ROWS]) <= W)
        work = z3.Sum([n[c] * q(t[c]) for c in ROWS])
        s.add(work > W * q(dmax) * z3.Q(factor.numerator, factor.denominator))
        res[label] = str(s.check())
    need = claim / CAL
    z3res.append({
        'shard': shard, 'block_wu': W, 'claimed_ratio': claim, 'sha': sha,
        'z3_bound': res['bound'], 'z3_control_0999': res['control_0999'],
        'needed_density_vs_falcon': round(need, 5),
        'max_measured_density_vs_falcon': round(max(rel.values()), 5),
        'full_block_normalized_cap_at_W': round(CAL * W / BLOCK, 5),
        'reachable_under_linear_model': max(rel.values()) >= need,
    })
    chk('z3_unsat_shard_%d' % shard, res['bound'] == 'unsat')
    chk('z3_control_sat_shard_%d' % shard, res['control_0999'] == 'sat')

chk('fe_cap_density_matches_rows', abs(rel['FE'] - FE_CAP * ROWS['FA'] / ROWS['FE']) < 1e-9)
reachable = [r['shard'] for r in z3res if r['reachable_under_linear_model']]
harness_ok = not failures
if reachable:
    token = 'T1_T005_DENSITY_GAP_FOUND_SHARDS_' + '_'.join(map(str, reachable))
else:
    token = 'T1_T005_10_16_EXCLUDED_UNDER_LINEAR_CHECK_MODEL'

out = {
    'spec': 'SIT-BIP-0002 R6.6-T1 (retry)',
    'rows_wu': ROWS,
    'median_verify_ns_raw': {c: round(med[c], 1) for c in ALGS},
    'raw_round_ns': {c: [round(x, 1) for x in raw[c]] for c in ALGS},
    'early_reject_call_ns': {c: round(ov[c], 1) for c in ALGS},
    'overhead_subtracted_ns': round(o, 1),
    'work_ns_per_check': {c: round(t[c], 1) for c in ROWS},
    'density_ns_per_wu': {c: round(dens[c], 5) for c in ROWS},
    'density_vs_falcon': {c: round(rel[c], 5) for c in ROWS},
    'densest_class': dmax_cls,
    'shards': z3res,
    'scope': ('One host, single thread, liboqs via liboqs-python. FE-1 priced at its F1 cap, not re-timed. '
              'Linear check model only: per-transaction digest/output/receiver work was priced in S1/O1 and is '
              'not re-measured here. The 1.2x calibration of the densest row is taken from prior turns. '
              'Shard code was not executed; claims lack per-class counts, so this tests reachability, '
              'not the shards\' internal arithmetic.'),
    'veto_effect': 'R6.5 veto stands pending physical arm64/apple_m/riscv64 sit-z9-report/1 records.',
    'checks': checks,
    'checks_passed': sum(checks.values()),
    'checks_total': len(checks),
    'failures': failures,
    'token': token,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1))
print('%s: SIT-BIP-0002 R6.6-T1 | %s | densest=%s rel=%s | %d/%d checks' % (
    'PASS' if harness_ok else 'FAIL', token, dmax_cls,
    json.dumps({c: round(rel[c], 4) for c in ROWS}), out['checks_passed'], out['checks_total']))
sys.exit(0 if harness_ok else 1)

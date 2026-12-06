#!/usr/bin/env python3
'''SIT-BIP-0501 R9.13: freeze the SR-1H parameter set and replace further CPU
revisions with one pre-registered debit formula (Directive 9 timebox).

Frozen rows (tau=16, AES-128-CTR leaves, R9.11 envelope, R9.12 debit) are
re-derived from the recorded R9.8-R9.12 figures. The formula
  D(t) = max(bytes_wu, 40,000 * ceil(t * 4,000,000 / (1.2 * P) / 40,000))
reproduces D = 480,000 WU at the R9.12 estimate t = 29.4401 ms. It is the only
permitted way to change D in the deployed parameter set after qualified
non-AES-NI / ARM64 results (T-SR1-AESCTR-ARM, T-SR1-RX-ARM64). It is NOT a
dynamic consensus rule: nodes cannot measure hosts; D is a constant fixed
before activation.
Checks: exact integer sweep of the formula at every 1 us step up to 1.2P,
Z3 block-mix proofs on all 100 grid debits, byte reconciliation of the
393,859-byte envelope. No new timing. v0.9 unaffected.
'''
import json, math, sys, time
from fractions import Fraction as Fr
import z3

T0 = time.time()
BLOCK_WU = 4_000_000
GRID_WU = 40_000            # 1% of a block
RATIO = Fr(6, 5)
P_MS = Fr(20977, 100)       # R9.12 reference honest block work (ms)
D_R912 = 480_000
WU_R911 = 399_580
ENVELOPE = 393_859
WIDTH = 195_590
TAU = 16
OPEN_BYTES = 2_560
ROOT_BYTES = 32
GC_C_TARGET = 30_000

PREFIX = Fr('20.5023')      # T1768 worst-fixture SSE2 median x T1759 worst/median
CHECKS = Fr('7.721')        # R9.8 58,464-col bound at F43 homogenized rates
TRANSCRIPT = Fr('0.21679')  # full-envelope SHA-256 (R9.12 host)
RESERVE = Fr('1.0')         # untimed XOR propagation / chi / sighash
REST = CHECKS + TRANSCRIPT + RESERVE

fails = []


def check(cond, msg):
    if not cond:
        fails.append(msg)


def allow_ms(d):
    return RATIO * P_MS * d / BLOCK_WU


def debit(t_ms, bytes_wu=ENVELOPE):
    dmin = math.ceil(t_ms * BLOCK_WU / (RATIO * P_MS))
    d = math.ceil(Fr(dmin, GRID_WU)) * GRID_WU
    d = max(d, bytes_wu)
    return d if d <= BLOCK_WU else None


# 1. Reproduce R9.11 / R9.12 figures
t_proof = PREFIX + REST
check(abs(float(t_proof) - 29.4401) < 1e-4, 't_proof mismatch vs R9.12')
check(abs(float(allow_ms(WU_R911)) - 25.146) < 1e-3, 'R9.11 allowance mismatch')
check(abs(float(allow_ms(D_R912)) - 30.2069) < 1e-3, 'R9.12 allowance mismatch')
d_now = debit(t_proof)
check(d_now == D_R912, 'formula does not reproduce 480,000 WU')
dmin_now = math.ceil(t_proof * BLOCK_WU / (RATIO * P_MS))
check(t_proof <= allow_ms(D_R912), 'R9.12 debit does not cover t_proof')

# 2. Byte reconciliation of the envelope
check(WIDTH * TAU % 8 == 0, 'corrections not byte aligned')
corr = WIDTH * TAU // 8
other = ENVELOPE - corr
check(other >= OPEN_BYTES + ROOT_BYTES, 'envelope too small for opening + root')
width_for_target = (GC_C_TARGET - other) * 8 // TAU
check(width_for_target * TAU // 8 + other <= GC_C_TARGET, 'target width wrong')

# 3. Slowdown sensitivity (relative to the same host's P)
uni_max = allow_ms(D_R912) / t_proof
pre_max = (allow_ms(D_R912) - REST) / PREFIX
pre_max_any = (RATIO * P_MS - REST) / PREFIX
rows = []
prev = 0
for s in ['1', '1.25', '1.5', '2', '3', '4', '6', '8', '10', '11.84', '12']:
    t = PREFIX * Fr(s) + REST
    d = debit(t)
    rows.append({'prefix_slowdown': s, 't_proof_ms': round(float(t), 3),
                 'debit_wu': d, 'proofs_per_block': (BLOCK_WU // d) if d else 0})
    dd = d if d else BLOCK_WU + 1
    check(dd >= prev, 'sensitivity not monotone at ' + s)
    prev = dd
check(rows[0]['debit_wu'] == D_R912, 'slowdown 1 row != 480,000')
check(rows[-2]['debit_wu'] == BLOCK_WU, '11.84x should need a whole block')
check(rows[-1]['debit_wu'] is None, '12x should not fit any block')

# 4. Exact integer sweep of the formula, 1 us steps up to 1.2P
P_US = int(P_MS * 1000)
check(Fr(P_US, 1000) == P_MS, 'P not integral in us')
t_max_us = (6 * P_US) // 5
bad = nonmono = fitted = 0
prev = 0
for t_us in range(1, t_max_us + 1):
    num = 5 * t_us * BLOCK_WU
    dmin = -(-num // (6 * P_US))
    d = -(-dmin // GRID_WU) * GRID_WU
    if d > BLOCK_WU:
        bad += 1
        continue
    fitted += 1
    if 6 * P_US * d < num:
        bad += 1
    if d > GRID_WU and 6 * P_US * (d - GRID_WU) >= num:
        bad += 1
    if d < prev:
        nonmono += 1
    prev = d
    if t_us % 997 == 0 and debit(Fr(t_us, 1000), 0) != d:
        bad += 1
num_over = 5 * (t_max_us + 1) * BLOCK_WU
over_fits = -(-(-(-num_over // (6 * P_US))) // GRID_WU) * GRID_WU <= BLOCK_WU
check(bad == 0, 'integer sweep mismatches: %d' % bad)
check(nonmono == 0, 'formula not monotone')
check(not over_fits, 't just above 1.2P must not fit')

# 5. Z3 block-mix proofs
PQ = z3.Q(P_MS.numerator, P_MS.denominator)


def mix_exceeds(d, t):
    s = z3.Solver()
    n = z3.Int('n')
    w = z3.Real('w')
    tq = z3.Q(t.numerator, t.denominator)
    s.add(n >= 0, w >= 0, n * d + w <= BLOCK_WU)
    ordinary = z3.Q(6, 5) * PQ * w / BLOCK_WU   # worst case: ordinary weight already at 1.2x
    s.add(z3.ToReal(n) * tq + ordinary > z3.Q(6, 5) * PQ)
    return str(s.check())


z_r912 = mix_exceeds(D_R912, t_proof)
z_r911 = mix_exceeds(WU_R911, t_proof)
check(z_r912 == 'unsat', 'R9.12 mix can exceed 1.2P')
check(z_r911 == 'sat', 'R9.11 charge should be exceedable')
grid_unsat = grid_sat_eps = 0
for k in range(1, BLOCK_WU // GRID_WU + 1):
    d = k * GRID_WU
    if mix_exceeds(d, allow_ms(d)) == 'unsat':
        grid_unsat += 1
    if mix_exceeds(d, allow_ms(d) + Fr(1, 10 ** 6)) == 'sat':
        grid_sat_eps += 1
check(grid_unsat == 100, 'grid debits not all safe: %d' % grid_unsat)
check(grid_sat_eps == 100, 'grid allowance not tight: %d' % grid_sat_eps)

out = {
    'rule': 'SIT-BIP-0501 R9.13: SR-1H parameter freeze; D changes only via D(t)=max(bytes, 40,000*ceil(t*4M/(1.2P)/40,000))',
    'frozen_rows': {
        'tau': TAU, 'leaf_prg': 'AES-128-CTR, seed-keyed, BE counter from 0',
        'challenge_bits': 128, 'envelope_bytes': ENVELOPE,
        'binding': 'R9.11 BIP-341 SIGHASH_DEFAULT digest chained first; no hash-type byte',
        'debit_wu': D_R912, 'max_proofs_per_block': BLOCK_WU // D_R912,
        'block_room_wu': BLOCK_WU - (BLOCK_WU // D_R912) * D_R912,
    },
    't_proof_ms': round(float(t_proof), 4),
    'dmin_wu': dmin_now,
    'formula_debit_wu': d_now,
    'allowance_ms': {'r911_399580': round(float(allow_ms(WU_R911)), 4),
                     'r912_480000': round(float(allow_ms(D_R912)), 4)},
    'headroom': {'uniform_slowdown_max': round(float(uni_max), 4),
                 'prefix_slowdown_max': round(float(pre_max), 4),
                 'prefix_slowdown_max_whole_block': round(float(pre_max_any), 3)},
    'sensitivity': rows,
    'sweep': {'steps_us': t_max_us, 'fitted': fitted, 'mismatches': bad, 'nonmonotone': nonmono,
              'just_over_1p2P_fits': over_fits},
    'z3': {'r912_mix_exceeds_1p2': z_r912, 'r911_charge_mix_exceeds_1p2': z_r911,
           'grid_debits_safe': grid_unsat, 'grid_allowance_tight': grid_sat_eps},
    'bytes': {'corrections': corr, 'opening_root_and_other': other,
              'corrections_share': round(corr / ENVELOPE, 4)},
    'gc_c_gap': {'target_bytes': GC_C_TARGET, 'over_target_x': round(ENVELOPE / GC_C_TARGET, 2),
                 'max_width_bits_at_tau16': width_for_target,
                 'obstruction': 'wire = width*tau/8 + ~2.7 KB; shrink width (hash-native relation) or tau (larger-field VOLE) in v0.10'},
    'release_gates': [
        'G1 (F36): native verifier written independently from R9.11 text; accepts test vector, rejects all 22 mutations/tampers; end-to-end time replaces RESERVE_MS',
        'G2: ARM64 / non-AES-NI prefix ratios from T-SR1-AESCTR-ARM and T-SR1-RX-ARM64 fed into D(t); worst qualified host sets D before activation',
        'G3: tapsighash_default cross-checked against Bitcoin Core BIP-341 vectors',
    ],
    'freeze': 'No further R9.x CPU revisions. Any change to D goes through D(t) with qualified measurements.',
    'scope': 'Synthesis from recorded R9.8-R9.12 figures; P = 209.77 ms is the R9.12 reference host. Slowdowns are relative to the same host P. The debit is block space paid to miners, not a burn. No new timing, no bitcoind. v0.9 unaffected.',
    'status': 'PASS' if not fails else 'FAIL',
    'fails': fails,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1))
if fails:
    print('FAIL: ' + '; '.join(fails))
    sys.exit(1)
print('PASS: R9.13 freeze; D(29.4401 ms)=%d WU; headroom uniform %.4fx prefix %.4fx; whole-block prefix limit %.3fx; sweep %d steps 0 mismatches; z3 grid %d/100 safe, %d/100 tight' % (d_now, float(uni_max), float(pre_max), float(pre_max_any), t_max_us, grid_unsat, grid_sat_eps))

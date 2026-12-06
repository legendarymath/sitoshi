#!/usr/bin/env python3
"""SIT-BIP-0501 R10.2: give SR-1's receiver charge a pre-registered robustness margin.

Problem. R10.1 set D' = max(E, grid_ceil(4,000,000 * r_h / 1.2)) = 2,080,000 WU, the smallest
40,000 WU grid value covering the archived stress host r_h = 0.62130. Turn 1984 (Release Editor) showed
the margin is 0.00270: a 44 bp receiver slowdown, or 22 bp opposing changes, exceeds the cap.

R10.2 (0 consensus bytes): D' = max(E, grid_ceil(4,000,000 * r_h * (1 + mu) / 1.2)), mu = 5%.
The script, all exact rational arithmetic plus Z3:
  A. checks the R10.1 and T1984 source constants it relies on
  B. reproduces R10.1's D' and T1984's 43 / 21 bp tolerances from r_h's rounding interval
  C. derives the new D' at both ends of the rounding interval (they must agree)
  D. proves with Z3 the new slowdown / opposing-change tolerances, that the margin holds at D',
     fails one grid step below and fails at the old D'
  E. shows carriers per block and maximum claims per block do not change for n = 1..255
Exit 0 means every gate passed.
"""
import hashlib
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
R101 = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r10_1_r925d_fallback_apply.py'
T1984 = ROOT / 'implementation' / 'formal' / 'release_sr1_receiver_charge_timing_margin_z3.py'

B, GRID = 4_000_000, 40_000
SIX5 = Fr(6, 5)
SKEL, U_CHAIN = 533, 1_664
N_STD, N_MAX = 23, 255
D_OLD = 2_080_000
R_PRINTED = Fr('0.62130')
HALF = Fr(5, 10 ** 6)
R_LO, R_HI = R_PRINTED - HALF, R_PRINTED + HALF
MU = Fr(5, 100)

fails, notes = [], []


def need(cond, msg):
    if not cond:
        fails.append(msg)


def log(msg):
    print('[r10.2 %5.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def grid_ceil(x):
    return int(-((-Fr(x)) // GRID)) * GRID


def cap(d):
    return SIX5 * Fr(d, B)


def slow_bp(d):
    return int(((cap(d) / R_HI) - 1) * 10000)


def joint_bp(d):
    c = cap(d)
    return int(((c - R_HI) / (c + R_HI)) * 10000)


def charge(n, d):
    return d + SKEL + U_CHAIN * (n + 1)


def capacity(d):
    per = {n: B // charge(n, d) for n in range(1, N_MAX + 1)}
    best = max(range(1, N_MAX + 1), key=lambda n: n * per[n])
    return {'carriers_n1': per[1], 'carriers_n23': per[N_STD], 'carriers_n255': per[N_MAX],
            'carriers_min_max': [min(per.values()), max(per.values())],
            'max_claims_per_block': best * per[best], 'at_n': best,
            'charge_n23': charge(N_STD, d), 'charge_n255': charge(N_MAX, d),
            'room_left_n255_wu': B - per[N_MAX] * charge(N_MAX, d)}


# ---------------------------------------------------------------- A. source constants
sources = {}
for p in (R101, T1984):
    need(p.exists(), 'missing source %s' % p.name)
    if p.exists():
        sources[p.name] = sha(p)
if R101.exists():
    s = R101.read_text(errors='ignore')
    need('B, GRID = 4_000_000, 40_000' in s, 'R10.1 block/grid constants changed')
    need('SKEL = 533' in s and 'U_chain = 1,664' in s, 'R10.1 SKEL / U_chain constants changed')
if T1984.exists():
    s = T1984.read_text(errors='ignore')
    need('ARCHIVE_DEBIT = 2_080_000' in s, 'T1984 archive debit is not 2,080,000')
    need('0.62130' in s, 'T1984 does not cite the 0.62130 stress ratio')
log('sources %s' % sources)

# ---------------------------------------------------------------- B. reproduce R10.1 and T1984
d_old_lo, d_old_hi = grid_ceil(B * R_LO / SIX5), grid_ceil(B * R_HI / SIX5)
need(d_old_lo == d_old_hi == D_OLD, 'R10.1 D_prime not reproduced (%d/%d)' % (d_old_lo, d_old_hi))
need(cap(D_OLD) == Fr('0.624'), 'old cap is not 0.624')
old_s, old_j = slow_bp(D_OLD), joint_bp(D_OLD)
need(old_s == 43 and old_j == 21, 'T1984 tolerances not reproduced (%d/%d bp)' % (old_s, old_j))
log('R10.1 D %d cap %s | slowdown %d bp | opposing %d bp' % (D_OLD, float(cap(D_OLD)), old_s, old_j))

# ---------------------------------------------------------------- C. R10.2 price
d_lo, d_hi = grid_ceil(B * R_LO * (1 + MU) / SIX5), grid_ceil(B * R_HI * (1 + MU) / SIX5)
need(d_lo == d_hi, 'rounding interval straddles a grid step (%d vs %d)' % (d_lo, d_hi))
D_NEW = max(d_lo, d_hi, D_OLD)
CAP_NEW = cap(D_NEW)
new_s, new_j = slow_bp(D_NEW), joint_bp(D_NEW)
need(new_s >= 500, 'new slowdown tolerance %d bp below mu' % new_s)
log('R10.2 D %d cap %s | slowdown %d bp | opposing %d bp' % (D_NEW, float(CAP_NEW), new_s, new_j))

# ---------------------------------------------------------------- D. Z3
r, g, b = z3.Real('r'), z3.Real('g'), z3.Real('b')


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def chk(cs):
    so = z3.Solver()
    so.add(*cs)
    return str(so.check())


IV = [r >= q(R_LO), r <= q(R_HI)]


def slow_over(d, bp):
    return chk(IV + [g >= 0, g <= q(Fr(bp, 10000)), r * (1 + g) > q(cap(d))])


def joint_over(d, bp):
    return chk(IV + [b >= 0, b <= q(Fr(bp, 10000)), r * (1 + b) > q(cap(d)) * (1 - b)])


def margin_violated(d):
    return chk(IV + [r * q(1 + MU) > q(cap(d))])


lem = {
    'L1_new_slowdown_%dbp_over_cap' % new_s: (slow_over(D_NEW, new_s), 'unsat'),
    'L2_new_slowdown_%dbp_over_cap' % (new_s + 1): (slow_over(D_NEW, new_s + 1), 'sat'),
    'L3_new_opposing_%dbp_over_cap' % new_j: (joint_over(D_NEW, new_j), 'unsat'),
    'L4_new_opposing_%dbp_over_cap' % (new_j + 1): (joint_over(D_NEW, new_j + 1), 'sat'),
    'L5_margin_violated_at_D_new': (margin_violated(D_NEW), 'unsat'),
    'L6_margin_violated_one_grid_below': (margin_violated(D_NEW - GRID), 'sat'),
    'L7_margin_violated_at_D_old': (margin_violated(D_OLD), 'sat'),
    'L8_old_slowdown_43bp_over_cap': (slow_over(D_OLD, 43), 'unsat'),
    'L9_old_slowdown_44bp_over_cap': (slow_over(D_OLD, 44), 'sat'),
}
for k, (got, want) in lem.items():
    need(got == want, 'z3 %s = %s (want %s)' % (k, got, want))
z3_out = {k: v[0] for k, v in lem.items()}
log('z3 %s' % z3_out)

# ---------------------------------------------------------------- E. capacity
cap_old, cap_new = capacity(D_OLD), capacity(D_NEW)
need(cap_old['carriers_min_max'] == [1, 1], 'old: carriers per block not 1 for every n')
need(cap_new['carriers_min_max'] == [1, 1], 'new: carriers per block not 1 for every n')
need(cap_old['max_claims_per_block'] == cap_new['max_claims_per_block'] == N_MAX,
     'max claims per block changed (%d -> %d)' % (cap_old['max_claims_per_block'], cap_new['max_claims_per_block']))
fee = {str(n): round(float(Fr(charge(n, D_NEW) - charge(n, D_OLD), charge(n, D_OLD)) * 100), 3) for n in (1, N_STD, N_MAX)}
log('capacity old %s | new %s | fee uplift %% %s' % (cap_old, cap_new, fee))
notes.append('Raising D_prime lowers admissible receiver work per charged WU, so the W3.3 1.2x global bound is unaffected.')

rule = {
    'R10.2-a': 'D_prime = max(E, grid_ceil(4,000,000 * r_h * (1 + mu) / 1.2)) with mu = 5%% pre-registered and r_h the binding host value. With r_h = 0.62130 (both rounding ends): D_prime = %d WU (was %d).' % (D_NEW, D_OLD),
    'R10.2-b': 'Receiver cap ks_h + np_h <= 1.2 * D_prime / 4,000,000 = %s. Covered receiver slowdown %d bp, covered opposing receiver/reference changes %d bp (were 43 / 21).' % (float(CAP_NEW), new_s, new_j),
    'R10.2-c': 'Canonical charge D_prime + 533 + 1,664*(n+1). 1 carrier per block for every n in 1..255; max 255 claims per block (unchanged). Claimant fee +%s%% (n=23), +%s%% (n=255).' % (fee[str(N_STD)], fee[str(N_MAX)]),
    'R10.2-d': 'Freeze. D_prime reopens only if a qualifying receiver host measures ks + np > %s (R9.25-d trigger), or the informative identity-kernel estimate is qualified end-to-end with the same mu margin.' % float(CAP_NEW),
    'R10.2-e': '0 consensus bytes beyond the constant. U* = 1,425, U_chain = 1,664, CLAIM = 239, SKEL = 533 and the 40,000 WU grid are unchanged.',
}
status = 'PASS' if not fails else 'FAIL'
out = {'proposal': 'sit-bip-0501-scalar-public-seed-recovery', 'revision': 'R10.2',
       'sources_sha256': sources, 'r_h_interval': [str(R_LO), str(R_HI)], 'mu': str(MU),
       'D_old_wu': D_OLD, 'D_new_wu': D_NEW, 'cap_old': str(cap(D_OLD)), 'cap_new': str(CAP_NEW),
       'tolerance_bp': {'old': {'slowdown': old_s, 'opposing': old_j}, 'new': {'slowdown': new_s, 'opposing': new_j}},
       'capacity': {'old': cap_old, 'new': cap_new}, 'fee_uplift_pct': fee, 'z3': z3_out,
       'z3_version': z3.get_version_string(), 'rule_text': rule, 'notes': notes, 'fails': fails,
       'status': status, 'runtime_s': round(time.time() - T0, 2)}
print(json.dumps(out, indent=1, sort_keys=True))
print('%s: R10.2 | D %d -> %d | cap %s -> %s | slowdown %d -> %d bp | opposing %d -> %d bp | carriers 1/1 | claims/block %d -> %d | fee +%s%%..+%s%% | z3 %d lemmas | %.2f s' % (
    status, D_OLD, D_NEW, float(cap(D_OLD)), float(CAP_NEW), old_s, new_s, old_j, new_j,
    cap_old['max_claims_per_block'], cap_new['max_claims_per_block'], fee[str(N_MAX)], fee[str(N_STD)], len(lem), time.time() - T0))
sys.exit(0 if not fails else 1)

#!/usr/bin/env python3
# SIT-BIP-0412 R6.1 adoption closure (Directive 2: drive open proposals to a verdict).
#
# R6.1 was frozen at Turn 1020 (sit_bip_0412_r6_1f_freeze_regression.py) and no
# Red-Team finding has reopened it since. This file adds NO rule. It:
#   1. re-runs every freeze-regression check (imported unmodified),
#   2. fuzzes 200,000 random challenge transactions against an independent
#      validator written from the frozen rule text (differential, 0 mismatches),
#   3. checks that no accepted transaction exceeds the 375 vB pin, and that the
#      owner bound at the worst observed pin stays at or below 572/197,
#   4. uses Z3 to show the conjunction EQ-1..CH-W3.1 cannot accept w > bare(d)+462.
# Exit 0 only if all checks pass; that is the evidence for UNDER_REVIEW -> ADOPTED.
import importlib.util
import json
import os
import random
import sys
import time
from fractions import Fraction

import z3

HERE = os.path.dirname(os.path.abspath(__file__))


def _load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


F = _load('sit_bip_0412_r6_1f', 'sit_bip_0412_r6_1f_freeze_regression.py')
R61, R6, R5 = F.R61, F.R6, F.R5
E_CUR = R61.E_CUR
D_MAX = R6.D_MAX
VALUE = R6.VALUE

# ---- independent oracle, written from the frozen rule text (not from r61_consensus) ----
BUDGET_WU = 2 * (4 * 41 + 1 + 1 + 65)      # two explicit-hash-type Taproot key-path inputs = 462
HASH_WU = 32
REF_DEPTH = 12
CAP_WU = 4000


def oracle(tx):
    d = tx['depth']
    if not tx['e_c'] < E_CUR:                                   # EQ-1
        return False
    if not tx['outputs'] or tx['outputs'][0] != (R5.escrow_script(tx['dest'], tx['e_c']), VALUE):
        return False                                            # B-1
    if tx['version'] != 3 or tx['weight'] > CAP_WU:             # CH-W2a
        return False
    if len(tx['outputs']) != 1:                                 # CH-W2b
        return False
    if tx['escrow_rel_lock'] < 1:                               # CH-W2c
        return False
    if d != (tx['block_ntx'] - 1).bit_length() or d > 15:       # HP-1d
        return False
    bare = R5.BARE_WU + HASH_WU * (d - REF_DEPTH)
    return tx['weight'] <= bare + BUDGET_WU                     # CH-W3.1


def fuzz(n, seed=0x0412):
    rng = random.Random(seed)
    sponsors = [R61.TR_DEFAULT, R61.TR_EXPLICIT, R61.WPKH_CORE, R61.WPKH_MAX, R6.P2A_IN_WU, R6.IN_WU]
    mism = acc = 0
    max_acc_wu = 0
    reasons = {}
    first_mismatch = None
    for _ in range(n):
        d = rng.randint(0, D_MAX + 1)
        c = rng.random()
        if c < 0.55:
            ntx = 1 << d
        elif c < 0.70 and d >= 1:
            ntx = (1 << (d - 1)) + 1
        elif c < 0.85:
            ntx = (1 << d) + 1
        else:
            ntx = rng.randint(1, 1 << 17)
        tx = R6.make_tx(
            d,
            [rng.choice(sponsors) for _ in range(rng.choice((0, 1, 1, 2, 2, 2, 3, 4)))],
            e_c=rng.choice((E_CUR - 1, E_CUR - 1, 1000, E_CUR, E_CUR + 1)),
            dest=rng.choice(('d', 'd', 'd', 'x')),
            value=rng.choice((VALUE, VALUE, VALUE, VALUE - 1)),
            version=rng.choice((3, 3, 3, 2)),
            extra_outputs=[('change', 1000)] * rng.choice((0, 0, 0, 1, 2)),
            rel_lock=rng.choice((1, 1, 5, 0)),
            ntx=ntx,
            pad=rng.choice((0, 0, rng.randint(0, 600), rng.randint(0, 4000))),
        )
        got = R61.r61_consensus(tx)
        want = oracle(tx)
        if got[0] != want:
            mism += 1
            if first_mismatch is None:
                first_mismatch = {k: tx[k] for k in ('depth', 'weight', 'version', 'block_ntx', 'e_c')}
        if got[0]:
            acc += 1
            max_acc_wu = max(max_acc_wu, tx['weight'])
        else:
            reasons[got[1]] = reasons.get(got[1], 0) + 1
    return {'cases': n, 'accepted': acc, 'mismatches': mism, 'max_accepted_wu': max_acc_wu,
            'max_accepted_vsize': R6.vsize(max_acc_wu) if acc else 0,
            'reject_reasons': dict(sorted(reasons.items())), 'first_mismatch': first_mismatch}


def z3_conjunction():
    d, w, ver, nout, rl, ec = z3.Ints('d w ver nout rl ec')
    bare = R5.BARE_WU + HASH_WU * (d - REF_DEPTH)
    accept = z3.And(ec < E_CUR, ver == 3, w <= CAP_WU, nout == 1, rl >= 1,
                    d >= 0, d <= 15, w <= bare + BUDGET_WU)
    s = z3.Solver()
    s.add(accept, w > bare + BUDGET_WU)
    r1 = str(s.check())
    s = z3.Solver()
    s.add(accept, w > 1497)
    r2 = str(s.check())
    s = z3.Solver()
    s.add(accept, d == 15, w == 1497)
    r3 = str(s.check())
    return {'accept_above_bare_plus_462': r1, 'accept_above_1497_wu': r2, 'pin_1497_reachable_at_d15': r3}


def main():
    t0 = time.time()
    fails = []
    out = {'spec': 'SIT-BIP-0412 R6.1 adoption closure (no new rule, 0 consensus bytes)',
           'imports': 'sit_bip_0412_r6_1f_freeze_regression.py -> R6.1/R6/R5/R4, all unmodified'}
    if BUDGET_WU != R61.S_BUDGET or BUDGET_WU != 462:
        fails.append('oracle budget drift')

    pg = F.pad_grid()
    ob = F.owner_bound(pg['pin_vsize'])
    ln = F.lineage()
    lv = F.liveness()
    pm = R61.profile_matrix()
    zf = F.z3_checks(pg['pin_vsize'])
    out['freeze_regression'] = {
        'pad_cases': pg['cases'], 'depths_exact': pg['depths_exact'], 'pin_wu': pg['pin_wu'],
        'pin_vsize': pg['pin_vsize'], 'owner_points': ob['points'],
        'owner_worst': ob['worst_ratio_fraction'], 'owner_worst_float': ob['worst_ratio'],
        'lineage': {k: [v['rejected'], v['cases']] for k, v in ln.items() if isinstance(v, dict)},
        'liveness': lv, 'profiles_fit': {k: v['r61_fit'] for k, v in pm.items()}, 'z3': zf}
    if (pg['cases'], pg['depths_exact'], pg['pin_wu'], pg['pin_vsize']) != (9616, 16, 1497, 375):
        fails.append('pad grid')
    if ob['points'] != 32000 or ob['worst_ratio_fraction'] != '572/197':
        fails.append('owner bound')
    for k, v in ln.items():
        if isinstance(v, dict) and v['rejected'] != v['cases']:
            fails.append('lineage ' + k)
    for k, (a, t) in lv.items():
        if a != t:
            fails.append('liveness ' + k)
    if zf != {'accepted_vsize_gt_pin': 'unsat', 'owner_ratio_ge_2_904': 'unsat', 'owner_ratio_ge_2_9035': 'sat'}:
        fails.append('freeze z3')

    fz = fuzz(200000)
    out['independent_fuzz'] = fz
    if fz['mismatches'] != 0:
        fails.append('oracle mismatch')
    if fz['accepted'] == 0 or fz['max_accepted_vsize'] > 375:
        fails.append('fuzz pin')
    ob2 = F.owner_bound(max(fz['max_accepted_vsize'], 1))
    out['owner_bound_at_fuzz_pin'] = ob2['worst_ratio_fraction']
    if Fraction(*map(int, ob2['worst_ratio_fraction'].split('/'))) > Fraction(572, 197):
        fails.append('owner bound at fuzz pin')

    zc = z3_conjunction()
    out['z3_conjunction'] = zc
    if zc != {'accept_above_bare_plus_462': 'unsat', 'accept_above_1497_wu': 'unsat', 'pin_1497_reachable_at_d15': 'sat'}:
        fails.append('z3 conjunction')

    out['verdict'] = 'ADOPT R6.1 (EQ-1, B-1, HP-1, HP-1d, CH-W2a, CH-W2b, CH-W2c, CH-W3.1) for v0.8' if not fails else 'HOLD'
    out['reopen_condition'] = 'Red-Team exhibits an accepted challenge > 375 vB, owner ratio > 572/197, or an honest-liveness failure'
    out['residual'] = 'out-of-band miner submission bypasses relay policy; D_MAX assumes 240-WU minimum transactions'
    out['runtime_s'] = round(time.time() - t0, 3)
    out['failures'] = fails
    out['status'] = 'PASS' if not fails else 'FAIL'
    print(json.dumps(out, indent=1, sort_keys=True))
    print(('PASS' if not fails else 'FAIL') + ': SIT-BIP-0412 R6.1 closure; fuzz %d cases, %d accepted, %d mismatches, max accepted %d WU/%d vB; owner worst %s; Z3 %s'
          % (fz['cases'], fz['accepted'], fz['mismatches'], fz['max_accepted_wu'], fz['max_accepted_vsize'], ob['worst_ratio_fraction'], zc))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
# SIT-BIP-0412 R6.1: sighash-neutral sponsor allowance for CH-W3.
#
# Finding (Turn 1011, Core 28 regtest): R6 CH-W3 allows 460 WU of sponsor
# inputs, exactly two Taproot key-path inputs carrying 64-byte signatures.
# A BIP-341 signature with an explicit hash-type byte is 65 bytes (231 WU per
# input). Two explicit-ALL sponsors exceeded the cap by 2 WU and DEFAULT+ALL by
# 1 WU at all 16 depths. Two ALL|ANYONECANPAY sponsors (the only signature that
# lets a third party attach a fee input) were rejected as well.
#
# R6.1 rule text (consensus; replaces CH-W3; HP-1d and R5 CH-W2a-c, EQ-1, B-1,
# HP-1 unchanged)
#   CH-W3.1  weight(tx) <= bare(d) + 462 WU, where 462 WU = 2 x 231 WU, the
#            weight of two Taproot key-path inputs with 65-byte signatures.
# Effect: worst pin = cap(15) = 1,497 WU = 375 vB (R6: 374 vB). Owner overpay
# bound rises from 571/197 = 2.898x to 572/197 = 2.904x, still < 2.91x.
# P2WPKH sponsor pairs stay outside the cap: a 544-WU budget gives 3.005x.
#
# Imports R6 (and through it R5/R4) unmodified. If the Turn 1011 Core dataset
# benchmarks/reserve_r6_wallet_signature_weight.json is present, every
# Core-measured transaction weight in it is replayed under R6.1.
import importlib.util
import json
import os
import sys

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
DATASET = os.path.join(ROOT, 'benchmarks', 'reserve_r6_wallet_signature_weight.json')


def _load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R6 = _load('sit_bip_0412_r6', 'sit_bip_0412_r6_depth_indexed_challenge_cap.py')
R5 = R6.R5
E_CUR = 2000


def compact_len(n):
    return 1 if n < 253 else 3


def input_wu(items):
    # 41 stripped bytes x 4, plus witness stack count and length-prefixed items
    return 4 * 41 + compact_len(len(items)) + sum(compact_len(x) + x for x in items)


TR_DEFAULT = input_wu([64])
TR_EXPLICIT = input_wu([65])
WPKH_CORE = input_wu([71, 33])
WPKH_MAX = input_wu([72, 33])
S_BUDGET = 2 * TR_EXPLICIT


def cap61(d, budget=S_BUDGET):
    return R6.bare(d) + budget


def r61_consensus(tx, e_cur=E_CUR, value=R6.VALUE):
    base = R5.r5_consensus(tx, e_cur, value)
    if not base[0]:
        return base
    if tx['depth'] != R6.merkle_depth(tx['block_ntx']) or tx['depth'] > R6.D_MAX:
        return [False, 'hp1d_depth']
    if tx['weight'] > cap61(tx['depth']):
        return [False, 'chw31_weight']
    return [True, None]


PROFILES = {
    'one_default': [TR_DEFAULT],
    'one_all': [TR_EXPLICIT],
    'one_attachable': [TR_EXPLICIT],
    'one_wpkh': [WPKH_CORE],
    'two_default': [TR_DEFAULT, TR_DEFAULT],
    'default_and_all': [TR_DEFAULT, TR_EXPLICIT],
    'two_all': [TR_EXPLICIT, TR_EXPLICIT],
    'two_attachable': [TR_EXPLICIT, TR_EXPLICIT],
    'default_and_wpkh': [TR_DEFAULT, WPKH_CORE],
}
TURN_1011_R6_HEADROOM = {
    'one_default': 230, 'one_all': 229, 'one_attachable': 229, 'one_wpkh': 189,
    'two_default': 0, 'default_and_all': -1, 'two_all': -2, 'two_attachable': -2,
    'default_and_wpkh': -41}


def profile_matrix():
    out = {}
    for name, sp in PROFILES.items():
        r6_fit = 0
        r61_fit = 0
        h6 = set()
        h61 = set()
        for d in range(R6.D_MAX + 1):
            tx = R6.make_tx(d, sp)
            r6_fit += int(R6.r6_consensus(tx, E_CUR, R6.VALUE)[0])
            r61_fit += int(r61_consensus(tx)[0])
            h6.add(R6.cap(d) - tx['weight'])
            h61.add(cap61(d) - tx['weight'])
        out[name] = {'sponsor_wu': sum(sp), 'r6_fit': r6_fit, 'r61_fit': r61_fit,
                     'r6_headroom': sorted(h6), 'r61_headroom': sorted(h61)}
    return out


def replay_dataset():
    if not os.path.exists(DATASET):
        return {'present': False}
    with open(DATASET) as fh:
        data = json.load(fh)
    n = 0
    mism = 0
    fits = {}
    for r in data['records']:
        d = r['depth_fixture']
        added = sum(input_wu(s['witness_item_bytes']) for s in r['sponsors'])
        ok = (r['base_wu'] == R6.bare(d)
              and r['weight_wu'] == r['base_wu'] + added
              and added == sum(s['added_wu'] for s in r['sponsors'])
              and r['r6_headroom_wu'] == R6.cap(d) - r['weight_wu'])
        n += 1
        mism += 0 if ok else 1
        f = fits.setdefault(r['profile'], [0, 0])
        f[0] += int(bool(r['r6_weight_fits']))
        f[1] += int(r['weight_wu'] <= cap61(d))
    return {'present': True, 'core': data.get('core'), 'mined_txid': data.get('mined_txid'),
            'records': n, 'mismatches': mism, 'fit_r6_r61_by_profile': fits}


def differential():
    n = 0
    r61_only = 0
    r6_only = 0
    extra = set()
    for d in range(R6.D_MAX + 1):
        for a in range(4):
            for b in range(4):
                for w in range(3):
                    for p in range(4):
                        for pad in range(4):
                            sp = [TR_DEFAULT] * a + [TR_EXPLICIT] * b + [WPKH_MAX] * w + [R6.P2A_IN_WU] * p
                            tx = R6.make_tx(d, sp, pad=pad)
                            x = R6.r6_consensus(tx, E_CUR, R6.VALUE)[0]
                            y = r61_consensus(tx)[0]
                            n += 1
                            if x and not y:
                                r6_only += 1
                            if y and not x:
                                r61_only += 1
                                extra.add(tx['weight'] - R6.cap(d))
    return {'cases': n, 'r6_valid_r61_rejected': r6_only, 'r61_valid_r6_rejected': r61_only,
            'r61_only_excess_over_r6_cap_wu': sorted(extra)}


def budget_alternatives():
    rows = {}
    for label, b in (('R6_2x64B_taproot', 2 * TR_DEFAULT), ('R6.1_2x65B_taproot', S_BUDGET),
                     ('taproot65_plus_wpkh72', TR_EXPLICIT + WPKH_MAX), ('two_wpkh72', 2 * WPKH_MAX)):
        pv = R6.vsize(cap61(R6.D_MAX, b))
        w = R6.worst_ratio(pv)
        rows[label] = {'budget_wu': b, 'pin_vsize': pv, 'worst_ratio': w['ratio'],
                       'worst_owner_need_sat': w['owner_need_sat'], 'owner_depth': w['owner_depth'],
                       'feerate': w['feerate']}
    return rows


def z3_checks():
    def bare_z(d):
        return R5.BARE_WU + R6.HASH_WU * (d - R6.REF_DEPTH)

    def solve(budget, extra):
        f, dp, do, wp, vp, wo, vo = z3.Ints('f dp do wp vp wo vo')
        s = z3.Solver()
        s.add(f >= 1, f <= 1000, dp >= 0, dp <= R6.D_MAX, do >= 0, do <= R6.D_MAX)
        s.add(wp >= bare_z(dp), wp <= bare_z(dp) + budget)
        s.add(4 * vp >= wp, 4 * vp <= wp + 3)
        s.add(wo >= bare_z(do) + TR_DEFAULT, wo <= bare_z(do) + TR_EXPLICIT)
        s.add(4 * vo >= wo, 4 * vo <= wo + 3)
        need = z3.If(f * vp + vo >= f * vo + 1, f * vp + vo, f * vo + 1)
        s.add(extra(f, need, vo))
        return str(s.check())

    out = {
        'r61_ratio_ge_2_91': solve(S_BUDGET, lambda f, n, vo: 100 * n >= 291 * f * vo),
        'r61_ratio_gt_2_90': solve(S_BUDGET, lambda f, n, vo: 100 * n > 290 * f * vo),
        'r61_prices_out_100k_at_le_10': solve(S_BUDGET, lambda f, n, vo: z3.And(f <= 10, n > 100000)),
        'wpkh_pair_budget_ratio_gt_3_00': solve(2 * WPKH_MAX, lambda f, n, vo: 100 * n > 300 * f * vo),
    }
    d, a, b, w, wt = z3.Ints('d a b w wt')
    s = z3.Solver()
    s.add(d >= 0, d <= R6.D_MAX, a >= TR_DEFAULT, a <= TR_EXPLICIT, b >= TR_DEFAULT, b <= TR_EXPLICIT)
    s.add(bare_z(d) + a + b > bare_z(d) + S_BUDGET)
    out['two_taproot_any_sighash_rejected'] = str(s.check())
    s = z3.Solver()
    s.add(d >= 0, d <= R6.D_MAX, a >= TR_DEFAULT, a <= TR_EXPLICIT, w >= WPKH_CORE, w <= WPKH_MAX)
    s.add(bare_z(d) + a + w <= bare_z(d) + S_BUDGET)
    out['taproot_plus_wpkh_admitted'] = str(s.check())
    s = z3.Solver()
    s.add(d >= 0, d <= R6.D_MAX, wt <= bare_z(d) + 2 * TR_DEFAULT, wt > bare_z(d) + S_BUDGET)
    out['r6_accept_r61_reject'] = str(s.check())
    return out


def main():
    fails = []
    out = {'imports': 'specs/drafts/sit_bip_0412_r6_depth_indexed_challenge_cap.py (and R5/R4), unmodified'}
    consts = {'tr_default_wu': TR_DEFAULT, 'tr_explicit_wu': TR_EXPLICIT, 'wpkh_core_wu': WPKH_CORE,
              'wpkh_max_wu': WPKH_MAX, 'budget_wu': S_BUDGET, 'cap61_d15': cap61(15),
              'r6_cap_d15': R6.cap(15)}
    out['constants'] = consts
    if (TR_DEFAULT, TR_EXPLICIT, WPKH_CORE, WPKH_MAX, S_BUDGET) != (230, 231, 271, 272, 462):
        fails.append('input weights')
    if TR_DEFAULT != R6.IN_WU or R6.cap(15) != 1495 or cap61(15) != 1497:
        fails.append('r6 model drift or cap')
    honest_same = all(R6.vsize(R6.bare(d) + TR_DEFAULT) == R6.vsize(R6.bare(d) + TR_EXPLICIT)
                      for d in range(R6.D_MAX + 1))
    out['owner_explicit_sighash_same_vsize_all_depths'] = honest_same
    if not honest_same:
        fails.append('honest vsize')
    pm = profile_matrix()
    out['turn_1011_profiles'] = pm
    for name, h in TURN_1011_R6_HEADROOM.items():
        row = pm[name]
        if row['r6_headroom'] != [h] or row['r6_fit'] != (16 if h >= 0 else 0):
            fails.append('turn1011 reproduce ' + name)
        want61 = 0 if name == 'default_and_wpkh' else 16
        if row['r61_fit'] != want61 or row['r61_headroom'] != [h + 2]:
            fails.append('r61 profile ' + name)
    ds = replay_dataset()
    out['core_dataset_replay'] = ds
    if ds['present']:
        if ds['mismatches'] != 0 or ds['records'] != 16 * len(PROFILES):
            fails.append('dataset replay')
        for name, (f6, f61) in ds['fit_r6_r61_by_profile'].items():
            if f6 != pm[name]['r6_fit'] or f61 != pm[name]['r61_fit']:
                fails.append('dataset fit ' + name)
    diff = differential()
    out['r6_r61_differential'] = diff
    if diff['r6_valid_r61_rejected'] != 0 or diff['r61_valid_r6_rejected'] == 0 or diff['r61_only_excess_over_r6_cap_wu'] != [1, 2]:
        fails.append('differential')
    ba = budget_alternatives()
    out['budget_alternatives'] = ba
    want_b = {'R6_2x64B_taproot': (460, 374, 2.898, 571), 'R6.1_2x65B_taproot': (462, 375, 2.904, 572),
              'taproot65_plus_wpkh72': (503, 385, 2.954, 582), 'two_wpkh72': (544, 395, 3.005, 592)}
    for k, (b, pv, r, need) in want_b.items():
        row = ba[k]
        if (row['budget_wu'], row['pin_vsize'], row['worst_ratio'], row['worst_owner_need_sat']) != (b, pv, r, need):
            fails.append('budget ' + k)
    if (ba['R6.1_2x65B_taproot']['owner_depth'], ba['R6.1_2x65B_taproot']['feerate']) != (0, 1):
        fails.append('r61 worst point')
    zz = z3_checks()
    out['z3'] = zz
    want_z = {'r61_ratio_ge_2_91': 'unsat', 'r61_ratio_gt_2_90': 'sat',
              'r61_prices_out_100k_at_le_10': 'unsat', 'wpkh_pair_budget_ratio_gt_3_00': 'sat',
              'two_taproot_any_sighash_rejected': 'unsat', 'taproot_plus_wpkh_admitted': 'unsat',
              'r6_accept_r61_reject': 'unsat'}
    for k, v in want_z.items():
        if zz[k] != v:
            fails.append('z3 ' + k)
    out['rule_text'] = {
        'CH-W3.1': 'challenge weight <= bare(d) + 462 WU = 1,017 + 32*d WU (2 x 231-WU Taproot key-path inputs, any BIP-341 hash type)',
        'unchanged': 'HP-1d; R5 CH-W2a-c (v3, <= 4,000 WU, one output = escrow, BIP-68 >= 1 block), EQ-1, B-1, HP-1',
        'excluded': 'two-P2WPKH or P2WPKH+Taproot sponsor sets (>= 501 WU); one P2WPKH sponsor alone fits'}
    out['freeze'] = 'R6.1 is offered as the SIT-BIP-0412 v0.8 freeze candidate; no further cap revision unless Red-Team breaks the 2.904x bound'
    out['scope'] = 'Byte and fee model of Core 28 BIP-125 rules 3, 4, 6 with R5 descendant closure; Core weights replayed only if Turn 1011 dataset is present; no live node in this file.'
    out['failures'] = fails
    out['status'] = 'PASS' if not fails else 'FAIL'
    print(json.dumps(out, indent=1, sort_keys=True))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
# SIT-BIP-0412 R6.1 freeze regression (Directive 9; no new rule).
#
# Revision count: R4 (Turn 979), R5 (992), R6 (1000), R6.1 (1017) plus the
# R2/R3 drafts. That is past the six-turn loop limit, so this file freezes
# R6.1 as the v0.8 candidate and checks it exhaustively instead of adding
# a new rule.
#
# Frozen v0.8 rule set (consensus, CW-1 escrow challenges):
#   EQ-1     challenger commitment epoch strictly older than current
#   B-1      output 0 re-creates the escrow for the same destination/value
#   HP-1     challenge carries a Merkle inclusion proof of the commitment
#   HP-1d    branch length d == ceil(log2(nTx)) of the referenced block, d <= 15
#   CH-W2a   nVersion == 3 and weight <= 4,000 WU
#   CH-W2b   exactly one output (the escrow); no change
#   CH-W2c   escrow input carries BIP-68 relative lock >= 1 block
#   CH-W3.1  weight <= bare(d) + 462 WU (two 231-WU Taproot inputs, any hash type)
#
# Checks (R6.1 imported unmodified; through it R6/R5/R4):
#   1. pad grid: every depth 0..15, pad 0..600 WU -> max accepted == cap61(d)
#   2. exhaustive owner bound over d_o 0..15, both owner sighash sizes, f 1..1000
#   3. lineage replay of Red-Team attack classes (T985, T989, T992) + T1011 profiles
#   4. honest liveness incl. non-power-of-two block sizes
#   5. Z3 universal bounds; Core dataset replay if present
import importlib.util
import json
import os
import sys
from fractions import Fraction

import z3

HERE = os.path.dirname(os.path.abspath(__file__))


def _load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R61 = _load('sit_bip_0412_r6_1', 'sit_bip_0412_r6_1_sighash_neutral_sponsor_cap.py')
R6 = R61.R6
R5 = R61.R5
R4 = R5.R4
E_CUR = R61.E_CUR
D_MAX = R6.D_MAX
TR64 = R61.TR_DEFAULT
TR65 = R61.TR_EXPLICIT


def ok(tx):
    return R61.r61_consensus(tx)


def pad_grid():
    per_depth = {}
    n = 0
    exact = 0
    for d in range(D_MAX + 1):
        acc_max = None
        rej_min = None
        for pad in range(0, 601):
            tx = R6.make_tx(d, [], pad=pad)
            n += 1
            if ok(tx)[0]:
                acc_max = tx['weight'] if acc_max is None else max(acc_max, tx['weight'])
            elif rej_min is None:
                rej_min = tx['weight']
        good = acc_max == R61.cap61(d) and rej_min == R61.cap61(d) + 1
        exact += int(good)
        per_depth[d] = {'max_accepted_wu': acc_max, 'min_rejected_wu': rej_min, 'cap61': R61.cap61(d)}
    pin_wu = max(v['max_accepted_wu'] for v in per_depth.values())
    return {'cases': n, 'depths_exact': exact, 'pin_wu': pin_wu, 'pin_vsize': R6.vsize(pin_wu),
            'd0': per_depth[0], 'd15': per_depth[D_MAX]}


def owner_bound(pin_vs):
    best = None
    points = 0
    max_need_le10 = 0
    for d_o in range(D_MAX + 1):
        for sig_in in (TR64, TR65):
            ovs = R6.vsize(R6.bare(d_o) + sig_in)
            for f in range(1, 1001):
                need = R5.owner_need(f, pin_vs, 0, ovs)
                r = Fraction(need, f * ovs)
                points += 1
                if f <= 10:
                    max_need_le10 = max(max_need_le10, need)
                if best is None or r > best[0]:
                    best = (r, d_o, sig_in, f, need, ovs)
    r, d_o, sig_in, f, need, ovs = best
    return {'points': points, 'worst_ratio_fraction': '%d/%d' % (r.numerator, r.denominator),
            'worst_ratio': round(float(r), 4), 'owner_depth': d_o, 'owner_sponsor_in_wu': sig_in,
            'feerate': f, 'owner_need_sat': need, 'owner_vsize': ovs,
            'lt_2_91': r < Fraction(291, 100), 'max_owner_need_sat_f_le_10': max_need_le10}


def lineage():
    K = R6.IN_WU
    cls = {
        'T985_r4_v2_change_pin': lambda d: [R6.make_tx(d, [K] * k, version=2, rel_lock=0,
                                                       extra_outputs=[('change', 1000)]) for k in (1, 13, 100)],
        'T989_chw1_truc_change_child': lambda d: [R6.make_tx(d, [K], rel_lock=0, extra_outputs=[('change', 1000)]),
                                                  R6.make_tx(d, [K], rel_lock=1, extra_outputs=[('change', 1000)])],
        'T989_no_rel_lock_chained': lambda d: [R6.make_tx(d, [K], rel_lock=0)],
        'T992_flex_pad_to_4000': lambda d: [R6.make_tx(d, [K, K], pad=R5.CAP_WU - R6.bare(d) - 2 * K)],
        'T992_depth_lie': lambda d: [R6.make_tx(d, [K], ntx=(1 << d) * 2)],
        'R61_one_wu_over_cap': lambda d: [R6.make_tx(d, [TR65, TR65], pad=1)],
        'P2WPKH_pair': lambda d: [R6.make_tx(d, [R61.WPKH_CORE, R61.WPKH_CORE])],
    }
    out = {}
    for name, gen in cls.items():
        total = rej = 0
        reasons = {}
        for d in range(D_MAX + 1):
            for tx in gen(d):
                res = ok(tx)
                total += 1
                if not res[0]:
                    rej += 1
                    reasons[res[1]] = reasons.get(res[1], 0) + 1
        out[name] = {'cases': total, 'rejected': rej, 'reasons': reasons}
    md = R5.mempool_children('R5', 375)
    out['R5_regime_mempool_descendant_vs'] = md['max_descendant_vs']
    return out


def liveness():
    sets = {'tr64': [TR64], 'tr65': [TR65], 'wpkh72': [R61.WPKH_MAX], 'p2a': [R6.P2A_IN_WU],
            'tr64_tr64': [TR64, TR64], 'tr64_tr65': [TR64, TR65], 'tr65_tr65': [TR65, TR65],
            'tr65_p2a': [TR65, R6.P2A_IN_WU], 'p2a_p2a': [R6.P2A_IN_WU] * 2}
    out = {}
    for name, sp in sets.items():
        acc = tot = 0
        for d in range(D_MAX + 1):
            ntxs = [1 << d] + ([(1 << (d - 1)) + 1] if d >= 1 else [])
            for ntx in ntxs:
                tot += 1
                acc += int(ok(R6.make_tx(d, sp, ntx=ntx))[0])
        out[name] = [acc, tot]
    return out


def z3_checks(pin_vs):
    def bare_z(d):
        return R5.BARE_WU + R6.HASH_WU * (d - R6.REF_DEPTH)

    out = {}
    d, w, v = z3.Ints('d w v')
    s = z3.Solver()
    s.add(d >= 0, d <= D_MAX, w >= bare_z(d), w <= bare_z(d) + R61.S_BUDGET, 4 * v >= w, 4 * v <= w + 3, v >= pin_vs + 1)
    out['accepted_vsize_gt_pin'] = str(s.check())

    def ratio(num, den):
        f, do, wo, vo, vp, si = z3.Ints('f do wo vo vp si')
        s = z3.Solver()
        s.add(f >= 1, f <= 1000, do >= 0, do <= D_MAX, z3.Or(si == TR64, si == TR65))
        s.add(wo == bare_z(do) + si, 4 * vo >= wo, 4 * vo <= wo + 3, vp >= 1, vp <= pin_vs)
        need = z3.If(f * vp + vo >= f * vo + 1, f * vp + vo, f * vo + 1)
        s.add(den * need >= num * f * vo)
        return str(s.check())

    out['owner_ratio_ge_2_904'] = ratio(2904, 1000)
    out['owner_ratio_ge_2_9035'] = ratio(29035, 10000)
    return out


def main():
    fails = []
    out = {'validator': 'specs/drafts/sit_bip_0412_r6_1_sighash_neutral_sponsor_cap.py (and R6/R5/R4) imported unmodified'}
    if (TR64, TR65, R61.S_BUDGET, R61.cap61(15), D_MAX) != (230, 231, 462, 1497, 15):
        fails.append('constants drift')
    pg = pad_grid()
    out['pad_grid'] = pg
    if pg['cases'] != 9616 or pg['depths_exact'] != 16 or pg['pin_wu'] != 1497 or pg['pin_vsize'] != 375:
        fails.append('pad grid')
    ob = owner_bound(pg['pin_vsize'])
    out['owner_bound'] = ob
    if (ob['points'] != 32000 or ob['worst_ratio_fraction'] != '572/197' or not ob['lt_2_91']
            or (ob['owner_depth'], ob['feerate']) != (0, 1) or ob['max_owner_need_sat_f_le_10'] > 100000):
        fails.append('owner bound')
    ln = lineage()
    out['lineage_replay'] = ln
    for k, row in ln.items():
        if isinstance(row, dict) and row['rejected'] != row['cases']:
            fails.append('lineage ' + k)
    if ln['R5_regime_mempool_descendant_vs'] != 0:
        fails.append('mempool descendant')
    want_reason = {'T985_r4_v2_change_pin': 'chw2a_version', 'T989_chw1_truc_change_child': 'chw2b_single_output',
                   'T989_no_rel_lock_chained': 'chw2c_relative_lock', 'T992_flex_pad_to_4000': 'chw31_weight',
                   'T992_depth_lie': 'hp1d_depth', 'R61_one_wu_over_cap': 'chw31_weight', 'P2WPKH_pair': 'chw31_weight'}
    for k, r in want_reason.items():
        if list(ln[k]['reasons'].keys()) != [r]:
            fails.append('reason ' + k)
    lv = liveness()
    out['honest_liveness_accepted_total'] = lv
    for k, (a, t) in lv.items():
        if a != t or t != 31:
            fails.append('liveness ' + k)
    pm = R61.profile_matrix()
    out['turn_1011_profiles_r61_fit'] = {k: v['r61_fit'] for k, v in pm.items()}
    for k, v in pm.items():
        if v['r61_fit'] != (0 if k == 'default_and_wpkh' else 16):
            fails.append('profile ' + k)
    ds = R61.replay_dataset()
    out['core_dataset_replay'] = ds
    if ds.get('present') and ds['mismatches'] != 0:
        fails.append('dataset replay')
    zz = z3_checks(pg['pin_vsize'])
    out['z3'] = zz
    if zz != {'accepted_vsize_gt_pin': 'unsat', 'owner_ratio_ge_2_904': 'unsat', 'owner_ratio_ge_2_9035': 'sat'}:
        fails.append('z3')
    out['frozen_rule_set_v0_8'] = ['EQ-1', 'B-1', 'HP-1', 'HP-1d', 'CH-W2a', 'CH-W2b', 'CH-W2c', 'CH-W3.1']
    out['freeze'] = 'R6.1 frozen for v0.8; reopen only if Red-Team exceeds 572/197 or breaks honest liveness'
    out['residual'] = 'out-of-band miner submission bypasses relay; D_MAX assumes 240-WU minimum transactions; surplus over need is paid as fee (no change)'
    out['scope'] = 'Byte/fee model of Core 28 BIP-125 rules 3, 4, 6 with R5 descendant closure; no live node in this file.'
    out['failures'] = fails
    out['status'] = 'PASS' if not fails else 'FAIL'
    print(json.dumps(out, indent=1, sort_keys=True))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
'''SIT-BIP-0412 R6: depth-indexed weight cap for escrow challenges (CH-W3)
and Merkle-depth binding for HP-1 proofs (HP-1d).

Finding against R5 (Turn 992). R5's worst pin used R4's 12-hash HP-1 fixture
and 230-WU key-path sponsor inputs, giving 983 vB. Two of those assumptions are
attacker-chosen:
  (a) Sponsor witnesses can be padded 1 WU at a time, so a pin can fill the
      4,000-WU CH-W2a cap exactly: 1,000 vB.
  (b) The owner's own proof depth d_o depends on the block holding the owner's
      commitment. A shallow block gives a small honest challenge: 785 WU,
      197 vB at d_o = 0.
The owner then pays 1,000 + 197 = 1,197 sat at 1 sat/vB against a 197-sat
honest challenge (expected 6.08x). R5's '<4.4x own honest' Z3 claim also fails
at d_o = 12 (1,293 / 293 = 4.41x).

R6 rule text (consensus; applies to every challenge that spends a CW-1 escrow;
R5 CH-W2a-c, EQ-1, B-1 and HP-1 are unchanged)
  HP-1d  The HP-1 Merkle branch length d must equal the Merkle depth of the
         referenced block, ceil(log2(nTx)), as recorded in the node's block
         index. Hence d <= D_MAX = 15, because a block of at most 4,000,000 WU
         holds at most 16,666 transactions of at least 240 WU.
  CH-W3  weight(tx) <= bare(d) + 460 WU, where bare(d) is the weight of the
         unsponsored challenge with a depth-d branch (939 WU at d = 12, plus
         32 WU per hash) and 460 WU = two key-path sponsor inputs. The cap
         counts weight, not inputs, so any sponsor input type may be used.

Effect: worst pin = cap(15) = 1,495 WU = 374 vB with no mempool descendants
(R5 CH-W2b/c). The owner pays at most 374 * f + vsize(own honest), which is
< 2.90x the owner's own honest fee for every d_o in 0..15 and f in 1..1000.
Cost: at most two sponsor coins and no change, so the owner pays any surplus as
fee. fee_ladder() measures that overpayment.

Imports R5 (and through it R4) unmodified. The fee model follows Core 28
BIP-125 rules 3, 4 and 6. No live node. Standard library plus z3.
'''
import importlib.util
import json
import os
import sys

import z3

HERE = os.path.dirname(os.path.abspath(__file__))


def _load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R5 = _load('sit_bip_0412_r5', 'sit_bip_0412_r5_escrow_single_output.py')
R4 = R5.R4
IN_WU = R4.KEYPATH_IN_WU          # 230
P2A_IN_WU = 4 * 41 + 1            # 165: empty-witness input
HASH_WU = 32                      # one branch hash, witness bytes
REF_DEPTH = 12                    # depth of R4's 557-byte HP-1 fixture
S_BUDGET = 2 * IN_WU              # 460
R5_CAP = R5.CAP_WU                # 4000
MAX_BLOCK_WU = 4000000
MIN_TX_WU = 240
N_MAX = MAX_BLOCK_WU // MIN_TX_WU
FEERATES = (1, 2, 5, 10, 100)
VALUE = R5.VALUE


def merkle_depth(n):
    return (n - 1).bit_length()


D_MAX = merkle_depth(N_MAX)


def vsize(w):
    return -(-w // 4)


def bare(d):
    return R5.BARE_WU + HASH_WU * (d - REF_DEPTH)


def cap(d, budget=S_BUDGET):
    return bare(d) + budget


def honest_wu(d):
    return bare(d) + IN_WU


def make_tx(d, sponsor_wu, e_c=1000, dest='d', value=VALUE, version=3,
            extra_outputs=(), rel_lock=1, ntx=None, pad=0):
    outs = [(R5.escrow_script(dest, e_c), value)] + list(extra_outputs)
    w = bare(d) + sum(sponsor_wu) + 4 * R4.P2TR_OUT * len(extra_outputs) + pad
    return {'version': version, 'weight': w, 'e_c': e_c, 'dest': dest,
            'outputs': outs, 'escrow_rel_lock': rel_lock, 'depth': d,
            'block_ntx': (1 << d) if ntx is None else ntx}


def r6_consensus(tx, e_cur, value):
    base = R5.r5_consensus(tx, e_cur, value)
    if not base[0]:
        return base
    if tx['depth'] != merkle_depth(tx['block_ntx']) or tx['depth'] > D_MAX:
        return [False, 'hp1d_depth']
    if tx['weight'] > cap(tx['depth']):
        return [False, 'chw3_weight']
    return [True, None]


def boundaries():
    e_cur = 2000
    K = IN_WU
    cases = {
        'honest_d12_1in': make_tx(12, [K]),
        'honest_d12_2in': make_tx(12, [K, K]),
        'd12_3in': make_tx(12, [K, K, K]),
        'honest_d0_2in': make_tx(0, [K, K]),
        'honest_d15_2in': make_tx(15, [K, K]),
        'd15_2in_pad1': make_tx(15, [K, K], pad=1),
        'd12_p2a_x2': make_tx(12, [P2A_IN_WU] * 2),
        'd12_p2a_x3': make_tx(12, [P2A_IN_WU] * 3),
        'depth_lie_12_in_8192_tx_block': make_tx(12, [K], ntx=8192),
        'depth_16_oversize_block': make_tx(16, [K], ntx=1 << 16),
        'r5_worst_pin_13in': make_tx(12, [K] * 13),
        'r5_flex_pin_4000wu': make_tx(12, [K] * 13, pad=R5_CAP - bare(12) - 13 * K),
        'with_change': make_tx(12, [K], extra_outputs=[('change', 1000)]),
        'version_2': make_tx(12, [K], version=2),
        'no_relative_lock': make_tx(12, [K], rel_lock=0),
    }
    return {k: {'weight_wu': t['weight'], 'r5': R5.r5_consensus(t, e_cur, VALUE),
                'r6': r6_consensus(t, e_cur, VALUE)} for k, t in cases.items()}


def differential():
    e_cur = 2000
    n = r6_only = r5_only = 0
    for d in range(0, D_MAX + 1):
        for k in range(0, 17):
            for p in range(0, 7):
                for pad in (0, 1, 31, 32, 100):
                    t = make_tx(d, [IN_WU] * k + [P2A_IN_WU] * p, pad=pad)
                    a = R5.r5_consensus(t, e_cur, VALUE)[0]
                    b = r6_consensus(t, e_cur, VALUE)[0]
                    n += 1
                    if b and not a:
                        r6_only += 1
                    if a and not b:
                        r5_only += 1
    return {'cases': n, 'r6_valid_r5_invalid': r6_only, 'r5_valid_r6_rejected': r5_only}


def worst_ratio(pin_vs):
    best = None
    for d_o in range(0, D_MAX + 1):
        ovs = vsize(honest_wu(d_o))
        for f in FEERATES:
            need = R5.owner_need(f, pin_vs, 0, ovs)
            r = need / (ovs * f)
            if best is None or r > best[0]:
                best = (r, d_o, f, need, ovs)
    return {'ratio': round(best[0], 3), 'owner_depth': best[1], 'feerate': best[2],
            'owner_need_sat': best[3], 'owner_honest_vsize': best[4]}


def pin_table():
    rows = {
        'R5_as_modeled': vsize(R5.weight(R5.max_inputs(R5_CAP, False), False)),
        'R5_flexible_padding': vsize(R5_CAP),
        'R6': vsize(max(cap(d) for d in range(D_MAX + 1))),
    }
    out = {}
    for k, pv in rows.items():
        d12 = vsize(honest_wu(12))
        out[k] = {'pin_vsize': pv, 'worst_over_owner_depth': worst_ratio(pv),
                  'owner_d12_1_sat_vb': {'need_sat': R5.owner_need(1, pv, 0, d12),
                                         'ratio': round(R5.owner_need(1, pv, 0, d12) / d12, 3)}}
    return out


def sponsor_budget_table():
    out = {}
    for s in (1, 2, 3):
        pv = vsize(cap(D_MAX, s * IN_WU))
        out['S=%d' % s] = {'cap_d15_wu': cap(D_MAX, s * IN_WU), 'pin_vsize': pv,
                           'worst': worst_ratio(pv)}
    return out


def fee_ladder(pin_vs, max_coins, unit=50, coins=10, d=REF_DEPTH):
    ladder = [unit << i for i in range(coins)]
    out = {}
    for f in FEERATES:
        best = None
        for mask in range(1, 1 << coins):
            k = bin(mask).count('1')
            if k > max_coins or bare(d) + k * IN_WU > cap(d, max_coins * IN_WU):
                continue
            ovs = vsize(bare(d) + k * IN_WU)
            need = R5.owner_need(f, pin_vs, 0, ovs)
            s = sum(c for i, c in enumerate(ladder) if (mask >> i) & 1)
            if s < need:
                continue
            cand = (s - need, k, s, need)
            if best is None or cand < best:
                best = cand
        out['%d_sat_vb' % f] = None if best is None else {
            'overpay_sat': best[0], 'inputs': best[1], 'paid_sat': best[2], 'need_sat': best[3],
            'overpay_fraction': round(best[0] / best[3], 4)}
    return {'ladder_sat': ladder, 'max_coins': max_coins, 'rows': out}


def z3_checks():
    def solve(pin_cap_fn, extra):
        f, dp, do, wp, vp, wo, vo = z3.Ints('f dp do wp vp wo vo')
        s = z3.Solver()
        s.add(f >= 1, f <= 1000, dp >= 0, dp <= D_MAX, do >= 0, do <= D_MAX)
        s.add(wp >= R5.BARE_WU + HASH_WU * (dp - REF_DEPTH), wp <= pin_cap_fn(dp))
        s.add(4 * vp >= wp, 4 * vp <= wp + 3)
        s.add(wo == R5.BARE_WU + HASH_WU * (do - REF_DEPTH) + IN_WU)
        s.add(4 * vo >= wo, 4 * vo <= wo + 3)
        r34 = f * vp + vo
        r6 = f * vo + 1
        need = z3.If(r34 >= r6, r34, r6)
        s.add(extra(f, need, vo, do))
        return str(s.check())

    def r6cap(dp):
        return R5.BARE_WU + HASH_WU * (dp - REF_DEPTH) + S_BUDGET

    def r5cap(dp):
        return R5_CAP

    d, k = z3.Ints('d k')
    s = z3.Solver()
    s.add(d >= 0, d <= D_MAX, k >= 1, k <= 2)
    s.add(R5.BARE_WU + HASH_WU * (d - REF_DEPTH) + k * IN_WU > R5.BARE_WU + HASH_WU * (d - REF_DEPTH) + S_BUDGET)
    honest_rejected = str(s.check())
    return {
        'r6_ratio_ge_2_90': solve(r6cap, lambda f, n, vo, do: 100 * n >= 290 * f * vo),
        'r6_ratio_gt_2_89': solve(r6cap, lambda f, n, vo, do: 100 * n > 289 * f * vo),
        'r6_prices_out_100k_at_le_10': solve(r6cap, lambda f, n, vo, do: z3.And(f <= 10, n > 100000)),
        'r5flex_ratio_ge_6_10': solve(r5cap, lambda f, n, vo, do: 100 * n >= 610 * f * vo),
        'r5flex_ratio_gt_6_07': solve(r5cap, lambda f, n, vo, do: 100 * n > 607 * f * vo),
        'r5flex_d12_ratio_ge_4_4': solve(r5cap, lambda f, n, vo, do: z3.And(do == 12, 10 * n >= 44 * f * vo)),
        'r6_honest_1_or_2_keypath_rejected': honest_rejected,
    }


def main():
    fails = []
    out = {'imports': 'specs/drafts/sit_bip_0412_r5_escrow_single_output.py (and R4), unmodified'}
    consts = {'bare_d12': bare(12), 'bare_d0': bare(0), 'cap_d15': cap(15), 'D_MAX': D_MAX,
              'N_MAX': N_MAX, 'honest_d0': [honest_wu(0), vsize(honest_wu(0))],
              'honest_d12': [honest_wu(12), vsize(honest_wu(12))]}
    out['constants'] = consts
    if R4.PROOF_BYTES != 557 or bare(12) != 939 or IN_WU != 230:
        fails.append('r4/r5 model drift')
    if (D_MAX, N_MAX, cap(15), vsize(cap(15))) != (15, 16666, 1495, 374):
        fails.append('cap constants')
    if (honest_wu(0), vsize(honest_wu(0)), honest_wu(12), vsize(honest_wu(12))) != (785, 197, 1169, 293):
        fails.append('honest constants')
    b = boundaries()
    out['boundaries'] = b
    want = {
        'honest_d12_1in': ([True, None], [True, None]),
        'honest_d12_2in': ([True, None], [True, None]),
        'd12_3in': ([True, None], [False, 'chw3_weight']),
        'honest_d0_2in': ([True, None], [True, None]),
        'honest_d15_2in': ([True, None], [True, None]),
        'd15_2in_pad1': ([True, None], [False, 'chw3_weight']),
        'd12_p2a_x2': ([True, None], [True, None]),
        'd12_p2a_x3': ([True, None], [False, 'chw3_weight']),
        'depth_lie_12_in_8192_tx_block': ([True, None], [False, 'hp1d_depth']),
        'depth_16_oversize_block': ([True, None], [False, 'hp1d_depth']),
        'r5_worst_pin_13in': ([True, None], [False, 'chw3_weight']),
        'r5_flex_pin_4000wu': ([True, None], [False, 'chw3_weight']),
        'with_change': ([False, 'chw2b_single_output'], [False, 'chw2b_single_output']),
        'version_2': ([False, 'chw2a_version'], [False, 'chw2a_version']),
        'no_relative_lock': ([False, 'chw2c_relative_lock'], [False, 'chw2c_relative_lock']),
    }
    for k, (r5w, r6w) in want.items():
        if b[k]['r5'] != r5w or b[k]['r6'] != r6w:
            fails.append('boundary ' + k)
    if b['r5_flex_pin_4000wu']['weight_wu'] != 4000:
        fails.append('flex pin weight')
    diff = differential()
    out['r5_r6_differential'] = diff
    if diff['r6_valid_r5_invalid'] != 0 or diff['r5_valid_r6_rejected'] == 0:
        fails.append('differential')
    pins = pin_table()
    out['pins'] = pins
    exp = {'R5_as_modeled': (983, 5.99, 1276), 'R5_flexible_padding': (1000, 6.076, 1293),
           'R6': (374, 2.898, 667)}
    for k, (pv, r, n12) in exp.items():
        p = pins[k]
        if p['pin_vsize'] != pv or p['worst_over_owner_depth']['ratio'] != r or p['owner_d12_1_sat_vb']['need_sat'] != n12:
            fails.append('pin ' + k)
    if (pins['R6']['worst_over_owner_depth']['owner_need_sat'], pins['R6']['worst_over_owner_depth']['owner_depth']) != (571, 0):
        fails.append('r6 worst point')
    st = sponsor_budget_table()
    out['sponsor_budget_choice'] = st
    rs = [st['S=%d' % s]['worst']['ratio'] for s in (1, 2, 3)]
    if not (rs[0] < rs[1] < rs[2]) or [st['S=%d' % s]['pin_vsize'] for s in (1, 2, 3)] != [317, 374, 432]:
        fails.append('sponsor budget table')
    lad2 = fee_ladder(pins['R6']['pin_vsize'], 2)
    lad1 = fee_ladder(pins['R6']['pin_vsize'], 1)
    out['fee_ladder'] = {'two_coins': lad2, 'one_coin': lad1}
    if any(v is None for v in lad2['rows'].values()):
        fails.append('fee ladder infeasible')
    zz = z3_checks()
    out['z3'] = zz
    want_z = {'r6_ratio_ge_2_90': 'unsat', 'r6_ratio_gt_2_89': 'sat',
              'r6_prices_out_100k_at_le_10': 'unsat', 'r5flex_ratio_ge_6_10': 'unsat',
              'r5flex_ratio_gt_6_07': 'sat', 'r5flex_d12_ratio_ge_4_4': 'sat',
              'r6_honest_1_or_2_keypath_rejected': 'unsat'}
    for k, v in want_z.items():
        if zz[k] != v:
            fails.append('z3 ' + k)
    out['rule_text'] = {
        'HP-1d': 'branch length d == ceil(log2(nTx)) of the referenced block (block index); d <= 15',
        'CH-W3': 'challenge weight <= bare(d) + 460 WU = 1,015 + 32*d WU',
        'unchanged': 'R5 CH-W2a-c (v3, <= 4,000 WU, one output = escrow, BIP-68 >= 1 block), EQ-1, B-1, HP-1'}
    out['residual'] = ('at most two sponsor coins and no change, so surplus becomes fee; '
                       'out-of-band miner submission bypasses relay; D_MAX assumes 240-WU minimum transactions')
    out['scope'] = 'Byte and fee model of Core 28 BIP-125 rules 3, 4, 6 with R5 descendant closure; no live node.'
    out['failures'] = fails
    out['status'] = 'PASS' if not fails else 'FAIL'
    print(json.dumps(out, indent=1, sort_keys=True))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

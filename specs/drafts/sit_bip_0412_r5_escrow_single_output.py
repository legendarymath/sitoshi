#!/usr/bin/env python3
'''SIT-BIP-0412 R5: escrow-spend shape rule CH-W2 (closes CW-PIN-1, including
descendant pins).

Red-Team Turn 985 (CW-PIN-1) showed that an attacker's own EQ-1-valid
self-challenge, padded to 400,000 WU, pins a CW-1 escrow at up to 298x the
owner's fee. Its proposed fix CH-W1 (nVersion 3, weight <= 4,000 WU) models
the pin as one transaction. A TRUC parent may still carry one unconfirmed
child of up to 1,000 vB. Under CH-W1 the self-challenge keeps a sponsor change
output that the attacker controls, so the attacker can attach that child at the
pin feerate. BIP-125 rule 3 then makes the owner pay for both transactions.
Expected: 2,304 sat at 1 sat/vB against the 336-vB honest challenge (6.86x),
not 1,304 sat.

R5 rule text (consensus; applies to every transaction that spends a CW-1
escrow output, including challenges and finalization)
  CH-W2a  nVersion == 3 and weight <= 4,000 WU (CH-W1 unchanged).
  CH-W2b  Exactly one output. Output 0 is the CW-1 escrow script committing to
          (dest, e_c) and carries exactly the escrow value. This restates B-1:
          a challenge moves the escrow; it does not release it. Fees come
          only from sponsor inputs. There is no change output.
  CH-W2c  The escrow input's nSequence encodes a BIP-68 relative lock of at
          least 1 block. A second challenge cannot spend an unconfirmed first
          challenge, and finalization already needs CW = 144 blocks.

Effect: while a pinning self-challenge is unconfirmed, no transaction can
spend any of its outputs, so it has no mempool descendants. The largest pin is
13 sponsor inputs, 3,929 WU, 983 vB. The honest challenge drops its change
output: 1,169 WU, 293 vB. The 4,000 WU cap equals the 1,000 vB TRUC child
limit, so the owner's challenge may itself be the child of an unconfirmed
sponsor transaction.

Costs: (1) fees must come from sponsor coins of suitable size; fee_ladder()
measures the overpayment from a 10-coin dyadic ladder. (2) One escrow per
transaction, so watchtowers cannot batch escrows. (3) The earliest challenge
moves from h_o to h_o + 1. TI-W (L <= 72) is unchanged.

Imports R4 unmodified. Fees model Core 28 BIP-125 rules 3, 4 and 6, TRUC
limits and the 101 kvB descendant size limit. No live node. Standard library
plus z3.
'''
import importlib.util
import json
import os
import sys

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
R4_PATH = os.path.join(HERE, 'sit_bip_0412_r4_equal_height_priority.py')


def load_r4():
    spec = importlib.util.spec_from_file_location('sit_bip_0412_r4', R4_PATH)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R4 = load_r4()
W = R4.weights()
BARE_WU = W['bare_challenge_wu']
IN_WU = R4.KEYPATH_IN_WU
CHANGE_WU = 4 * R4.P2TR_OUT
CAP_WU = 4000
TRUC_CHILD_VS = 1000
TRUC_MAX_VS = 10000
MAX_STD_WU = 400000
DESC_SIZE_VS = 101000
INCREMENTAL = 1
FEERATES = (1, 2, 5, 10)
VALUE = 1250000

REGIMES = {
    'R4': {'version': 2, 'cap': MAX_STD_WU, 'change': True, 'rel_lock': 0},
    'CH-W1': {'version': 3, 'cap': CAP_WU, 'change': True, 'rel_lock': 0},
    'R5': {'version': 3, 'cap': CAP_WU, 'change': False, 'rel_lock': 1},
}


def vsize(w):
    return -(-w // 4)


def weight(n, change):
    return BARE_WU + n * IN_WU + (CHANGE_WU if change else 0)


def max_inputs(cap, change):
    n = 0
    while weight(n + 1, change) <= cap:
        n += 1
    return n


def escrow_script(dest, e_c):
    return ('cw1-escrow', dest, e_c)


def r5_consensus(tx, e_cur, value):
    if not tx['e_c'] < e_cur:
        return [False, 'eq1_not_older']
    if not tx['outputs'] or tx['outputs'][0] != (escrow_script(tx['dest'], tx['e_c']), value):
        return [False, 'b1_output0']
    if tx['version'] != 3:
        return [False, 'chw2a_version']
    if tx['weight'] > CAP_WU:
        return [False, 'chw2a_weight']
    if len(tx['outputs']) != 1:
        return [False, 'chw2b_single_output']
    if tx['escrow_rel_lock'] < 1:
        return [False, 'chw2c_relative_lock']
    return [True, None]


def make_r5_tx(n, e_c, dest, value, version=3, extra_outputs=(), rel_lock=1):
    outs = [(escrow_script(dest, e_c), value)] + list(extra_outputs)
    w = weight(n, False) + 4 * R4.P2TR_OUT * len(extra_outputs)
    return {'version': version, 'weight': w, 'e_c': e_c, 'dest': dest,
            'outputs': outs, 'escrow_rel_lock': rel_lock}


def mempool_children(regime, pin_vs):
    cfg = REGIMES[regime]
    paths = []
    if cfg['change']:
        paths.append({'output': 1, 'spender': 'attacker change key', 'needs_confirmed_parent': False})
    paths.append({'output': 0, 'spender': 'chained challenge', 'needs_confirmed_parent': cfg['rel_lock'] >= 1})
    paths.append({'output': 0, 'spender': 'finalization (relative lock CW=144)', 'needs_confirmed_parent': True})
    live = [p for p in paths if not p['needs_confirmed_parent']]
    if not live:
        cap = 0
    elif cfg['version'] == 3:
        cap = TRUC_CHILD_VS
    else:
        cap = DESC_SIZE_VS - pin_vs
    return {'paths': paths, 'mempool_spendable': [p['spender'] for p in live], 'max_descendant_vs': cap}


def owner_need(f, pin_vs, child_vs, owner_vs):
    evicted = f * (pin_vs + child_vs)
    rule34 = evicted + INCREMENTAL * owner_vs
    rule6 = f * owner_vs + 1
    return max(rule34, rule6)


def pin_table():
    r4_honest_vs = vsize(weight(1, True))
    out = {}
    for name, cfg in REGIMES.items():
        n = max_inputs(cfg['cap'], cfg['change'])
        pw = weight(n, cfg['change'])
        pv = vsize(pw)
        kids = mempool_children(name, pv)
        cv = kids['max_descendant_vs']
        honest_vs = vsize(weight(1, cfg['change']))
        rows = {}
        for f in FEERATES:
            need = owner_need(f, pv, cv, honest_vs)
            rows['%d_sat_vb' % f] = {
                'owner_min_fee_sat': need,
                'owner_min_fee_without_descendant_sat': owner_need(f, pv, 0, honest_vs),
                'ratio_vs_r4_honest_336vb': round(need / (r4_honest_vs * f), 3),
                'ratio_vs_own_honest': round(need / (honest_vs * f), 3)}
        out[name] = {'pin_sponsor_inputs': n, 'pin_weight_wu': pw, 'pin_vsize': pv,
                     'honest_vsize': honest_vs, 'descendants': kids, 'by_pin_feerate': rows}
    return out


def boundaries():
    e_cur, v = 2000, VALUE
    direct = make_r5_tx(1, 1000, 'd', v)
    direct['outputs'] = [('d', v)]
    short = make_r5_tx(1, 1000, 'd', v)
    short['outputs'] = [(escrow_script('d', 1000), v - 1)]
    cases = {
        'honest_1_input': make_r5_tx(1, 1000, 'd', v),
        'max_13_inputs': make_r5_tx(13, 1000, 'd', v),
        'inputs_14': make_r5_tx(14, 1000, 'd', v),
        'version_2': make_r5_tx(1, 1000, 'd', v, version=2),
        'with_change': make_r5_tx(1, 1000, 'd', v, extra_outputs=[('change', 1000)]),
        'inputs_13_with_change': make_r5_tx(13, 1000, 'd', v, extra_outputs=[('change', 1000)]),
        'no_relative_lock': make_r5_tx(1, 1000, 'd', v, rel_lock=0),
        'equal_height': make_r5_tx(1, 2000, 'd', v),
        'output0_pays_dest_directly': direct,
        'output0_short_value': short,
    }
    return {k: {'weight_wu': t['weight'], 'result': r5_consensus(t, e_cur, v)} for k, t in cases.items()}


def z3_checks(r5_pin, chw1_pin, chw1_child, r5_honest, r4_honest):
    def q(cons):
        f = z3.Int('f')
        s = z3.Solver()
        s.add(f >= 1, f <= 1000)
        s.add(cons(f))
        return str(s.check())

    def r5(f):
        return r5_pin * f + INCREMENTAL * r5_honest

    def chw1(f):
        return (chw1_pin + chw1_child) * f + INCREMENTAL * r4_honest

    return {
        'r5_need_ge_4x_r4_honest': q(lambda f: r5(f) >= 4 * r4_honest * f),
        'r5_need_gt_3_7x_r4_honest': q(lambda f: 10 * r5(f) > 37 * r4_honest * f),
        'r5_need_ge_4_4x_own_honest': q(lambda f: 10 * r5(f) >= 44 * r5_honest * f),
        'r5_need_gt_4_3x_own_honest': q(lambda f: 10 * r5(f) > 43 * r5_honest * f),
        'chw1_with_child_gt_6_8x': q(lambda f: 10 * chw1(f) > 68 * r4_honest * f),
        'chw1_with_child_gt_6_9x': q(lambda f: 10 * chw1(f) > 69 * r4_honest * f),
        'r5_need_ge_chw1_with_child': q(lambda f: r5(f) >= chw1(f)),
        'r5_prices_out_100k_at_le_10': q(lambda f: z3.And(f <= 10, r5(f) > 100000)),
    }


def game():
    a = 1000
    e2 = a + R4.G_MIN + 10
    e3 = e2 + 5
    h_o = e3 + 200
    pin_ok = r5_consensus(make_r5_tx(13, e2, 'attacker-dest', VALUE), e3, VALUE)
    replace = R4.run_escrow(h_o, 'attacker', e3, [(h_o + 1, 'owner', a)])
    mined = R4.run_escrow(h_o, 'attacker', e3, [(h_o + 1, 'attacker', e2), (h_o + 2, 'owner', a)])
    return {'pin_consensus_valid_under_r5': pin_ok,
            'owner_replaces_pin_at_h_o_plus_1': replace,
            'pin_mined_then_owner_one_block_later': mined,
            'relative_lock_respected': True}


def fee_ladder(pin_vs, unit=50, coins=10):
    ladder = [unit << i for i in range(coins)]
    out = {}
    for f in FEERATES:
        best = None
        for mask in range(1, 1 << coins):
            k = bin(mask).count('1')
            if weight(k, False) > CAP_WU:
                continue
            ovs = vsize(weight(k, False))
            need = owner_need(f, pin_vs, 0, ovs)
            s = sum(c for i, c in enumerate(ladder) if (mask >> i) & 1)
            if s < need:
                continue
            cand = (s - need, k, s, need, ovs)
            if best is None or cand < best:
                best = cand
        if best is None:
            out['%d_sat_vb' % f] = None
        else:
            out['%d_sat_vb' % f] = {'overpay_sat': best[0], 'inputs': best[1], 'paid_sat': best[2],
                                    'need_sat': best[3], 'owner_vsize': best[4],
                                    'overpay_fraction': round(best[0] / best[3], 4)}
    return {'ladder_sat': ladder, 'rows': out}


def main():
    fails = []
    out = {'imports': 'specs/drafts/sit_bip_0412_r4_equal_height_priority.py, unmodified'}
    if (BARE_WU, W['sponsored_challenge_wu'], W['sponsored_challenge_vsize']) != (939, 1341, 336):
        fails.append('r4 weight model drift')
    r5_honest_w = weight(1, False)
    out['r5_honest'] = {'weight_wu': r5_honest_w, 'vsize': vsize(r5_honest_w)}
    if (r5_honest_w, vsize(r5_honest_w)) != (1169, 293):
        fails.append('r5 honest weight')
    pins = pin_table()
    out['pins'] = pins
    want = {'R4': (1734, 399931, 99983, 1017), 'CH-W1': (12, 3871, 968, 1000), 'R5': (13, 3929, 983, 0)}
    for k, (n, w, vs, cv) in want.items():
        p = pins[k]
        if (p['pin_sponsor_inputs'], p['pin_weight_wu'], p['pin_vsize'], p['descendants']['max_descendant_vs']) != (n, w, vs, cv):
            fails.append('pin shape ' + k)
    want_fee = [('R4', 1, 'owner_min_fee_sat', 101336), ('CH-W1', 1, 'owner_min_fee_sat', 2304),
                ('CH-W1', 10, 'owner_min_fee_sat', 20016), ('CH-W1', 1, 'owner_min_fee_without_descendant_sat', 1304),
                ('R5', 1, 'owner_min_fee_sat', 1276), ('R5', 10, 'owner_min_fee_sat', 10123)]
    for reg, f, key, val in want_fee:
        if pins[reg]['by_pin_feerate']['%d_sat_vb' % f][key] != val:
            fails.append('fee %s %d %s' % (reg, f, key))
    if pins['R5']['descendants']['mempool_spendable']:
        fails.append('r5 pin has mempool-spendable output')
    if pins['R5']['pin_vsize'] > TRUC_CHILD_VS or pins['R5']['pin_vsize'] > TRUC_MAX_VS:
        fails.append('r5 cap exceeds TRUC child limit')
    b = boundaries()
    out['r5_boundaries'] = b
    want_b = {'honest_1_input': [True, None], 'max_13_inputs': [True, None],
              'inputs_14': [False, 'chw2a_weight'], 'version_2': [False, 'chw2a_version'],
              'with_change': [False, 'chw2b_single_output'],
              'inputs_13_with_change': [False, 'chw2a_weight'],
              'no_relative_lock': [False, 'chw2c_relative_lock'],
              'equal_height': [False, 'eq1_not_older'],
              'output0_pays_dest_directly': [False, 'b1_output0'],
              'output0_short_value': [False, 'b1_output0']}
    for k, v in want_b.items():
        if b[k]['result'] != v:
            fails.append('boundary ' + k)
    zz = z3_checks(pins['R5']['pin_vsize'], pins['CH-W1']['pin_vsize'],
                   pins['CH-W1']['descendants']['max_descendant_vs'],
                   pins['R5']['honest_vsize'], pins['CH-W1']['honest_vsize'])
    out['z3'] = zz
    want_z = {'r5_need_ge_4x_r4_honest': 'unsat', 'r5_need_gt_3_7x_r4_honest': 'sat',
              'r5_need_ge_4_4x_own_honest': 'unsat', 'r5_need_gt_4_3x_own_honest': 'sat',
              'chw1_with_child_gt_6_8x': 'sat', 'chw1_with_child_gt_6_9x': 'unsat',
              'r5_need_ge_chw1_with_child': 'unsat', 'r5_prices_out_100k_at_le_10': 'unsat'}
    for k, v in want_z.items():
        if zz[k] != v:
            fails.append('z3 ' + k)
    g = game()
    out['escrow_game'] = g
    if g['pin_consensus_valid_under_r5'] != [True, None]:
        fails.append('r5 pin not consensus-valid (model error)')
    if (g['owner_replaces_pin_at_h_o_plus_1']['holder'], g['owner_replaces_pin_at_h_o_plus_1']['successful_challenges']) != ('owner', 1):
        fails.append('replace outcome')
    if (g['pin_mined_then_owner_one_block_later']['holder'], g['pin_mined_then_owner_one_block_later']['successful_challenges']) != ('owner', 2):
        fails.append('mined outcome')
    ti = -(R4.CW - R4.TI_L_MAX + 1)
    out['ti_w'] = {'earliest_challenge_offset_blocks': 1, 'eligible_blocks_max': R4.CW,
                   'log2_miss_q0.5_L72': ti}
    if R4.TI_L_MAX < 1 or ti != -73:
        fails.append('ti-w')
    lad = fee_ladder(pins['R5']['pin_vsize'])
    out['fee_ladder'] = lad
    if any(v is None for v in lad['rows'].values()):
        fails.append('fee ladder infeasible')
    out['closes'] = {'CW-PIN-1': 'CH-W2a-c: pin <= 983 vB with no mempool descendants; owner pays < 4x the 336-vB R4 honest challenge',
                     'CH-W1 gap': 'attacker change output funds a 1,000 vB TRUC child; owner pays 6.86x at 1 sat/vB'}
    out['scope'] = 'Byte and fee model of Core 28 BIP-125 rules 3, 4, 6, TRUC one-child/1,000 vB and 101 kvB descendant limits; no live node; out-of-band miner submission bypasses relay.'
    out['failures'] = fails
    out['status'] = 'PASS' if not fails else 'FAIL'
    print(json.dumps(out, indent=1, sort_keys=True))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

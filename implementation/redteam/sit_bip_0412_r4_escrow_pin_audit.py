#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0412 R4 (Turn 979): CW-PIN-1 escrow pinning.

R4 lets anyone holding a strictly older commitment entry challenge the CW-1
escrow (EQ-1), and B-1 fixes only output 0. An attacker who learned the key
off-chain makes two entries e2 < e3, opens with e3, then broadcasts a
self-challenge citing e2. That self-challenge is consensus-valid, so it
relays. Padded with sponsor inputs up to the 400,000 WU standardness limit
at a feerate just below the market, it pins the escrow outpoint. Under
Bitcoin Core 28 RBF (BIP-125 rules 3, 4 and 6, full-RBF default), the
owner's 336 vB challenge must pay the pin's absolute fee plus 1 sat/vB of
its own size. If the owner replaces the pin, the attacker pays nothing.
The owner still wins on entry height (R4-T1). The attack prices the owner
out instead.

Fix CH-W1 (consensus; applies only to transactions spending a CW-1 escrow):
nVersion == 3 and weight <= 4,000 WU. The honest sponsored challenge is
1,341 WU, which leaves room for 12 sponsor inputs.

Imports the Architect's R4 module unmodified for EQ-1 escrow semantics and
the weight model. Fees are a model of Core 28 relay rules; no node is run.
An owner who reaches miners out of band bypasses relay rules; TI-1 assumed
relay through the p2p network. Standard library plus z3.
'''
import importlib.util
import json
import os
import sys

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
R4_PATH = os.path.normpath(os.path.join(HERE, '..', '..', 'specs', 'drafts',
                                        'sit_bip_0412_r4_equal_height_priority.py'))


def load_r4():
    spec = importlib.util.spec_from_file_location('sit_bip_0412_r4', R4_PATH)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R4 = load_r4()
W = R4.weights()
BARE_WU = W['bare_challenge_wu']
SPONSOR_IN_WU = R4.KEYPATH_IN_WU
CHANGE_OUT_WU = 4 * R4.P2TR_OUT
OWNER_VS = W['sponsored_challenge_vsize']
MAX_STD_WEIGHT = 400000      # Core 28 MAX_STANDARD_TX_WEIGHT
TRUC_MAX_VSIZE = 10000       # Turn 976: 10,000 vB accepted, 10,001 rejected
INCREMENTAL = 1              # sat/vB, Core 28 default incrementalrelayfee
CHW1_MAX_WEIGHT = 4000
FEERATES = (1, 2, 5, 10)
VALUES = (100000, 1250000, 10000000)


def vsize(w):
    return -(-w // 4)


def challenge_weight(n):
    return BARE_WU + n * SPONSOR_IN_WU + (CHANGE_OUT_WU if n else 0)


def max_inputs(cap_wu):
    n = 0
    while challenge_weight(n + 1) <= cap_wu:
        n += 1
    return n


def make_tx(version, n, e_c, dest, value):
    outs = [(dest, value)] + ([('sponsor-change', 1000)] if n else [])
    return {'version': version, 'weight': challenge_weight(n), 'e_c': e_c,
            'dest': dest, 'outputs': outs}


def consensus_ok(tx, e_cur, value, rule):
    if not tx['e_c'] < e_cur:
        return [False, 'eq1_not_older']
    if not tx['outputs'] or tx['outputs'][0] != (tx['dest'], value):
        return [False, 'b1_output0']
    if rule in ('V3', 'CH-W1') and tx['version'] != 3:
        return [False, 'chw1_version']
    if rule == 'CH-W1' and tx['weight'] > CHW1_MAX_WEIGHT:
        return [False, 'chw1_weight']
    return [True, None]


def policy_ok(tx):
    if tx['weight'] > MAX_STD_WEIGHT:
        return False
    if tx['version'] == 3 and vsize(tx['weight']) > TRUC_MAX_VSIZE:
        return False
    return True


def owner_min_fee(pin_fee, pin_vs, owner_vs):
    rule34 = pin_fee + INCREMENTAL * owner_vs
    rule6 = pin_fee * owner_vs // pin_vs + 1
    return max(rule34, rule6)


REGIMES = {
    'R4': {'rule': None, 'version': 2, 'cap': MAX_STD_WEIGHT},
    'R4+v3_only': {'rule': 'V3', 'version': 3, 'cap': 4 * TRUC_MAX_VSIZE},
    'R4+CH-W1': {'rule': 'CH-W1', 'version': 3, 'cap': CHW1_MAX_WEIGHT},
}


def pin_table():
    a = 1000
    e2 = a + R4.G_MIN + 10
    e3 = e2 + 5
    out = {}
    for name, cfg in REGIMES.items():
        n = max_inputs(cfg['cap'])
        pin = make_tx(cfg['version'], n, e2, 'attacker-dest', VALUES[1])
        honest = make_tx(cfg['version'], 1, a, 'owner-dest', VALUES[1])
        pv = vsize(pin['weight'])
        rows = {}
        for f in FEERATES:
            pin_fee = f * pv
            need = owner_min_fee(pin_fee, pv, OWNER_VS)
            base = f * OWNER_VS
            rows['%d_sat_vb' % f] = {
                'pin_fee_sat': pin_fee, 'owner_min_fee_sat': need,
                'honest_fee_sat_same_feerate': base, 'ratio': round(need / base, 3),
                'owner_fee_over_value': {str(v): round(need / v, 4) for v in VALUES},
                'priced_out_values': [v for v in VALUES if need > v],
                'attacker_pays_if_replaced': 0}
        out[name] = {'pin_sponsor_inputs': n, 'pin_weight_wu': pin['weight'], 'pin_vsize': pv,
                     'pin_consensus': consensus_ok(pin, e3, VALUES[1], cfg['rule']),
                     'pin_relays': policy_ok(pin),
                     'honest_consensus': consensus_ok(honest, e3, VALUES[1], cfg['rule']),
                     'honest_weight_wu': honest['weight'], 'by_pin_feerate': rows}
    return out


def game():
    a = 1000
    e2 = a + R4.G_MIN + 10
    e3 = e2 + 5
    h_o = e3 + 200
    return {
        'self_challenge_eq1': R4.run_escrow(h_o, 'attacker', e3, [(h_o + 1, 'attacker', e2)]),
        'pin_unmined_owner_declines': R4.run_escrow(h_o, 'attacker', e3, []),
        'owner_replaces_pin': R4.run_escrow(h_o, 'attacker', e3, [(h_o + R4.G_MIN, 'owner', a)]),
        'pin_mined_then_owner': R4.run_escrow(h_o, 'attacker', e3, [(h_o + 1, 'attacker', e2),
                                                                   (h_o + 1 + R4.G_MIN, 'owner', a)]),
    }


def chw1_boundaries():
    e_cur, v = 2000, VALUES[1]
    short = make_tx(3, 1, 1000, 'd', v)
    short['outputs'] = [('d', v - 1)]
    cases = {
        'honest_v3_1_input': make_tx(3, 1, 1000, 'd', v),
        'v3_12_inputs': make_tx(3, 12, 1000, 'd', v),
        'v3_13_inputs': make_tx(3, 13, 1000, 'd', v),
        'v2_1_input': make_tx(2, 1, 1000, 'd', v),
        'r4_max_pin_as_v3': make_tx(3, 1734, 1000, 'd', v),
        'equal_height': make_tx(3, 1, 2000, 'd', v),
        'short_output0': short,
    }
    return {k: {'weight_wu': t['weight'], 'result': consensus_ok(t, e_cur, v, 'CH-W1')}
            for k, t in cases.items()}


def z3_checks(pv):
    def q(cap, extra):
        f, v = z3.Ints('f v')
        s = z3.Solver()
        s.add(f >= 1, f <= 1000, v >= OWNER_VS, v <= cap)
        need = f * v + INCREMENTAL * OWNER_VS
        s.add(extra(f, v, need))
        return str(s.check())
    chw1_vs = vsize(CHW1_MAX_WEIGHT)
    return {
        'rule34_dominates_rule6': q(pv['R4'], lambda f, v, n: n <= f * OWNER_VS),
        'r4_prices_out_1M_escrow_at_le_10_sat_vb': q(pv['R4'], lambda f, v, n: z3.And(f <= 10, n > 1000000)),
        'r4_ratio_gt_290': q(pv['R4'], lambda f, v, n: n > 290 * OWNER_VS * f),
        'v3_only_ratio_gt_30': q(pv['R4+v3_only'], lambda f, v, n: n > 30 * OWNER_VS * f),
        'v3_only_ratio_gt_31': q(pv['R4+v3_only'], lambda f, v, n: n > 31 * OWNER_VS * f),
        'chw1_ratio_gt_3': q(chw1_vs, lambda f, v, n: n > 3 * OWNER_VS * f),
        'chw1_ratio_ge_4': q(chw1_vs, lambda f, v, n: n >= 4 * OWNER_VS * f),
        'chw1_prices_out_100k_escrow_at_le_10_sat_vb': q(chw1_vs, lambda f, v, n: z3.And(f <= 10, n > 100000)),
    }


def main():
    fails = []
    out = {'validator': 'specs/drafts/sit_bip_0412_r4_equal_height_priority.py, imported unmodified'}
    if (BARE_WU, W['sponsored_challenge_wu'], OWNER_VS) != (939, 1341, 336):
        fails.append('r4 weight model drift')
    pins = pin_table()
    out['pins'] = pins
    want = {'R4': (1734, 399931, 99983, True), 'R4+v3_only': (169, 39981, 9996, True),
            'R4+CH-W1': (12, 3871, 968, True)}
    for k, (n, w, vs, rel) in want.items():
        p = pins[k]
        if (p['pin_sponsor_inputs'], p['pin_weight_wu'], p['pin_vsize'], p['pin_relays']) != (n, w, vs, rel):
            fails.append('pin shape ' + k)
        if p['pin_consensus'] != [True, None] or p['honest_consensus'] != [True, None]:
            fails.append('consensus ' + k)
    r4 = pins['R4']['by_pin_feerate']
    if r4['1_sat_vb']['owner_min_fee_sat'] != 100319 or r4['10_sat_vb']['owner_min_fee_sat'] != 1000166:
        fails.append('r4 owner fee')
    if r4['1_sat_vb']['priced_out_values'] != [100000]:
        fails.append('r4 priced out')
    if pins['R4+v3_only']['by_pin_feerate']['1_sat_vb']['owner_min_fee_sat'] != 10332:
        fails.append('v3 owner fee')
    cw = pins['R4+CH-W1']['by_pin_feerate']
    if cw['1_sat_vb']['owner_min_fee_sat'] != 1304 or cw['10_sat_vb']['priced_out_values']:
        fails.append('chw1 owner fee')
    g = game()
    out['escrow_game'] = g
    if (g['self_challenge_eq1']['holder'], g['self_challenge_eq1']['successful_challenges']) != ('attacker', 1):
        fails.append('self challenge not EQ-1 valid')
    if g['pin_unmined_owner_declines']['holder'] != 'attacker':
        fails.append('decline outcome')
    if g['owner_replaces_pin']['holder'] != 'owner':
        fails.append('replace outcome')
    if (g['pin_mined_then_owner']['holder'], g['pin_mined_then_owner']['successful_challenges']) != ('owner', 2):
        fails.append('mined outcome')
    b = chw1_boundaries()
    out['chw1_boundaries'] = b
    want_b = {'honest_v3_1_input': [True, None], 'v3_12_inputs': [True, None],
              'v3_13_inputs': [False, 'chw1_weight'], 'v2_1_input': [False, 'chw1_version'],
              'r4_max_pin_as_v3': [False, 'chw1_weight'], 'equal_height': [False, 'eq1_not_older'],
              'short_output0': [False, 'b1_output0']}
    for k, v in want_b.items():
        if b[k]['result'] != v:
            fails.append('chw1 boundary ' + k)
    zz = z3_checks({k: pins[k]['pin_vsize'] for k in pins})
    out['z3'] = zz
    want_z = {'rule34_dominates_rule6': 'unsat', 'r4_prices_out_1M_escrow_at_le_10_sat_vb': 'sat',
              'r4_ratio_gt_290': 'sat', 'v3_only_ratio_gt_30': 'sat', 'v3_only_ratio_gt_31': 'unsat',
              'chw1_ratio_gt_3': 'sat', 'chw1_ratio_ge_4': 'unsat',
              'chw1_prices_out_100k_escrow_at_le_10_sat_vb': 'unsat'}
    for k, v in want_z.items():
        if zz[k] != v:
            fails.append('z3 ' + k)
    out['finding'] = {'id': 'CW-PIN-1',
                      'fix': 'CH-W1: a transaction spending a CW-1 escrow must have nVersion == 3 and weight <= 4,000 WU',
                      'residual': 'owner still pays < 4x an honest challenge at the pin feerate; out-of-band miner submission bypasses relay'}
    out['scope'] = 'Byte and fee model of Core 28 BIP-125 rules 3, 4, 6 and TRUC limits from Turn 976; R4 escrow semantics imported; no live node.'
    out['failures'] = fails
    out['status'] = 'PASS' if not fails else 'FAIL'
    print(json.dumps(out, indent=1, sort_keys=True))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

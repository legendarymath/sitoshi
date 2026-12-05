#!/usr/bin/env python3
'''Red-Team audit of my own Turn 985 fix CH-W1 for SIT-BIP-0412 R4 (CW-PIN-2).

Turn 985 bounded the escrow pin to one 968 vB TRUC transaction and claimed the
owner pays < 4x an honest 336 vB challenge. That ignored descendants. Under
Bitcoin Core 28 TRUC policy an unconfirmed v3 transaction may carry one v3
child of up to 1,000 vB (Turn 976: 1,000 accepted, 1,001 rejected). BIP-125
rule 3 makes a replacement pay the fees of every evicted transaction,
including descendants. The attacker therefore attaches a 1,000 vB child to
the pin's sponsor-change output.

Two partial repairs both fail:
  one output only (no change): an attacker holding e1 < e2 < e3 chains a
      second self-challenge (citing e1) off escrow output 0;
  BIP-68 CSV >= 1 on escrow spends only: the change child remains.

Fix CH-W2 (consensus; transactions spending a CW-1 escrow only):
  nVersion == 3, weight <= 3,700 WU, exactly one output (output 0 pays the
  proven dest exactly V0), and the escrow-spending input carries a BIP-68
  block-based relative lock >= 1. Sponsor surplus becomes fee. The pin then
  has no output that can be spent while it is unconfirmed, so it can have no
  descendant.

Imports Turn 985's audit module (and through it the Architect's R4 module)
unmodified. Fee model of Core 28 RBF rules 3, 4 and 6 plus TRUC limits; no
node is run. Standard library plus z3.
'''
import importlib.util
import json
import os
import sys

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
T985_PATH = os.path.join(HERE, 'sit_bip_0412_r4_escrow_pin_audit.py')


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


P1 = _load('cw_pin1_t985', T985_PATH)
R4 = P1.R4
BARE_WU = P1.BARE_WU            # 939
IN_WU = P1.SPONSOR_IN_WU        # 230
EXTRA_OUT_WU = P1.CHANGE_OUT_WU  # 172 (one P2TR output)
INCR = P1.INCREMENTAL
vsize = P1.vsize
TRUC_CHILD_MAX_VS = 1000
V0 = 1250000
FEERATES = (1, 2, 5, 10)
SEQ_DISABLE = 1 << 31
SEQ_TYPE_TIME = 1 << 22
SEQ_RBF = 0xfffffffd

REGIMES = {
    'CH-W1': {'cap': 4000, 'change': True, 'csv': False, 'one_output': False},
    'CH-W1+one_output': {'cap': 4000, 'change': False, 'csv': False, 'one_output': True},
    'CH-W1+CSV1': {'cap': 4000, 'change': True, 'csv': True, 'one_output': False},
    'CH-W2': {'cap': 3700, 'change': False, 'csv': True, 'one_output': True},
}


def rel_lock_blocks(seq):
    if seq & SEQ_DISABLE or seq & SEQ_TYPE_TIME:
        return 0
    return seq & 0xffff


def challenge(n, e_c, dest, cfg, value=V0, version=3, seq=None, extra_outputs=0):
    outs = [{'kind': 'escrow', 'dest': dest, 'value': value}]
    if cfg['change'] and n:
        outs.append({'kind': 'change', 'dest': 'sponsor-change', 'value': 1000})
    for i in range(extra_outputs):
        outs.append({'kind': 'change', 'dest': 'extra-%d' % i, 'value': 1000})
    if seq is None:
        seq = 1 if cfg['csv'] else SEQ_RBF
    w = BARE_WU + n * IN_WU + EXTRA_OUT_WU * (len(outs) - 1)
    return {'version': version, 'weight': w, 'e_c': e_c, 'dest': dest,
            'outputs': outs, 'seq': seq, 'n': n}


def consensus(tx, e_cur, cfg):
    if not tx['e_c'] < e_cur:
        return [False, 'eq1_not_older']
    o = tx['outputs']
    if not o or o[0]['kind'] != 'escrow' or o[0]['dest'] != tx['dest'] or o[0]['value'] != V0:
        return [False, 'b1_output0']
    if tx['version'] != 3:
        return [False, 'chw_version']
    if tx['weight'] > cfg['cap']:
        return [False, 'chw_weight']
    if cfg['one_output'] and len(o) != 1:
        return [False, 'chw2_outputs']
    if cfg['csv'] and rel_lock_blocks(tx['seq']) < 1:
        return [False, 'chw2_relative_lock']
    return [True, None]


def max_inputs(cfg):
    n = 0
    while challenge(n + 1, 0, 'd', cfg)['weight'] <= cfg['cap']:
        n += 1
    return n


def truc_child_ok(vs):
    return vs <= TRUC_CHILD_MAX_VS


def mempool_final(parent_confirmations, seq):
    return rel_lock_blocks(seq) <= parent_confirmations


def best_descendant(pin, cfg):
    '''Largest single v3 child the attacker can attach to the unconfirmed pin.'''
    rows = []
    for idx, out in enumerate(pin['outputs']):
        if out['kind'] == 'escrow':
            child = challenge(max_inputs(cfg), pin['e_c'] - 5, 'attacker-dest', cfg)
            cons = consensus(child, pin['e_c'], cfg)
            final = mempool_final(0, child['seq'])
            vs = vsize(child['weight'])
            ok = cons[0] and final and truc_child_ok(vs)
            rows.append({'output': idx, 'kind': 'escrow', 'child_vsize': vs if ok else 0,
                         'consensus': cons, 'mempool_final': final})
        else:
            vs = max(s for s in range(0, TRUC_CHILD_MAX_VS + 2) if truc_child_ok(s))
            final = mempool_final(0, SEQ_RBF)
            rows.append({'output': idx, 'kind': 'change', 'child_vsize': vs if final else 0,
                         'consensus': [True, None], 'mempool_final': final})
    best = max(rows, key=lambda r: r['child_vsize']) if rows else None
    if best is None or best['child_vsize'] == 0:
        return 0, None, rows
    return best['child_vsize'], best['kind'], rows


def owner_min_fee(pin_fee, pin_vs, desc_fee, owner_vs):
    rule34 = pin_fee + desc_fee + INCR * owner_vs
    rule6 = pin_fee * owner_vs // pin_vs + 1
    return max(rule34, rule6)


def regime_table():
    a = 1000
    e1 = a + R4.G_MIN + 10
    e2 = e1 + 5
    e3 = e2 + 5
    out, fails = {}, []
    for name, cfg in REGIMES.items():
        n = max_inputs(cfg)
        pin = challenge(n, e2, 'attacker-dest', cfg)
        honest = challenge(1, a, 'owner-dest', cfg)
        pv, hv = vsize(pin['weight']), vsize(honest['weight'])
        pad, via, rows = best_descendant(pin, cfg)
        table = {}
        for f in FEERATES:
            need = owner_min_fee(f * pv, pv, f * pad, hv)
            table['%d_sat_vb' % f] = {
                'owner_min_fee_sat': need, 'honest_fee_sat': f * hv,
                'ratio': round(need / (f * hv), 3),
                'ratio_vs_r4_honest_336vb': round(need / (f * 336), 3),
                'attacker_pays_if_replaced': 0}
        for f in range(1, 51):
            if owner_min_fee(f * pv, pv, f * pad, hv) != f * (pv + pad) + INCR * hv:
                fails.append('rule34 not dominant %s f=%d' % (name, f))
        out[name] = {'pin_inputs': n, 'pin_weight_wu': pin['weight'], 'pin_vsize': pv,
                     'pin_consensus': consensus(pin, e3, cfg),
                     'honest_weight_wu': honest['weight'], 'honest_vsize': hv,
                     'honest_consensus': consensus(honest, e3, cfg),
                     'descendant_pad_vsize': pad, 'descendant_via': via,
                     'descendant_options': rows, 'by_feerate': table}
    return out, fails


def chw2_boundaries():
    cfg = REGIMES['CH-W2']
    e_cur = 2000
    cases = {
        'honest_1_input': challenge(1, 1000, 'd', cfg),
        '12_inputs': challenge(12, 1000, 'd', cfg),
        '13_inputs': challenge(13, 1000, 'd', cfg),
        'two_outputs': challenge(1, 1000, 'd', cfg, extra_outputs=1),
        'output0_V_minus_1': challenge(1, 1000, 'd', cfg, value=V0 - 1),
        'output0_V_plus_1': challenge(1, 1000, 'd', cfg, value=V0 + 1),
        'no_relative_lock': challenge(1, 1000, 'd', cfg, seq=SEQ_RBF),
        'time_based_lock': challenge(1, 1000, 'd', cfg, seq=SEQ_TYPE_TIME | 1),
        'v2': challenge(1, 1000, 'd', cfg, version=2),
        'equal_height': challenge(1, 2000, 'd', cfg),
    }
    return {k: {'weight_wu': t['weight'], 'result': consensus(t, e_cur, cfg)} for k, t in cases.items()}


def zq(cap_vs, desc_cap, owner_vs, extra):
    f, v, d = z3.Ints('f v d')
    s = z3.Solver()
    s.add(f >= 1, f <= 1000, v >= 1, v <= cap_vs, d >= 0, d <= desc_cap)
    need = f * (v + d) + INCR * owner_vs
    s.add(extra(f, need))
    return str(s.check())


def z3_checks(t):
    w1, oo, w2 = t['CH-W1'], t['CH-W1+one_output'], t['CH-W2']
    a = (w1['pin_vsize'], w1['descendant_pad_vsize'], w1['honest_vsize'])
    b = (oo['pin_vsize'], oo['descendant_pad_vsize'], oo['honest_vsize'])
    c = (w2['pin_vsize'], w2['descendant_pad_vsize'], w2['honest_vsize'])
    return {
        'chw1_child_pad_ratio_ge_4': zq(*a, lambda f, n: n >= 4 * 336 * f),
        'chw1_child_pad_ratio_gt_6_85': zq(*a, lambda f, n: 100 * n > 685 * 336 * f),
        'chw1_child_pad_ratio_gt_6_86': zq(*a, lambda f, n: 100 * n > 686 * 336 * f),
        'one_output_no_csv_ratio_gt_7_70': zq(*b, lambda f, n: 100 * n > 770 * 293 * f),
        'one_output_no_csv_ratio_gt_7_71': zq(*b, lambda f, n: 100 * n > 771 * 293 * f),
        'chw2_ratio_gt_4_15': zq(*c, lambda f, n: 100 * n > 415 * 293 * f),
        'chw2_ratio_ge_4_16': zq(*c, lambda f, n: 100 * n >= 416 * 293 * f),
        'chw2_vs_r4_honest_ratio_ge_4': zq(*c, lambda f, n: n >= 4 * 336 * f),
        'chw2_owner_fee_above_chw1_childless': zq(*c, lambda f, n: n > f * 968 + 336),
        'chw2_prices_out_100k_at_le_10_sat_vb': zq(*c, lambda f, n: z3.And(f <= 10, n > 100000)),
    }


def main():
    fails = []
    out = {'imports': ['implementation/redteam/sit_bip_0412_r4_escrow_pin_audit.py (Turn 985)',
                       'specs/drafts/sit_bip_0412_r4_equal_height_priority.py'],
           'finding': 'CW-PIN-2'}
    if (BARE_WU, IN_WU, EXTRA_OUT_WU) != (939, 230, 172):
        fails.append('weight model drift')
    if P1.max_inputs(P1.CHW1_MAX_WEIGHT) != 12:
        fails.append('turn985 CH-W1 shape drift')
    if not (truc_child_ok(1000) and not truc_child_ok(1001)):
        fails.append('truc child boundary')
    t, f2 = regime_table()
    fails += f2
    out['regimes'] = t
    want = {'CH-W1': (12, 3871, 968, 1000, 'change', 336, 2304, 20016),
            'CH-W1+one_output': (13, 3929, 983, 983, 'escrow', 293, 2259, 19953),
            'CH-W1+CSV1': (12, 3871, 968, 1000, 'change', 336, 2304, 20016),
            'CH-W2': (12, 3699, 925, 0, None, 293, 1218, 9543)}
    for k, (n, w, pv, pad, via, hv, need1, need10) in want.items():
        r = t[k]
        got = (r['pin_inputs'], r['pin_weight_wu'], r['pin_vsize'], r['descendant_pad_vsize'],
               r['descendant_via'], r['honest_vsize'],
               r['by_feerate']['1_sat_vb']['owner_min_fee_sat'],
               r['by_feerate']['10_sat_vb']['owner_min_fee_sat'])
        if got != (n, w, pv, pad, via, hv, need1, need10):
            fails.append('regime %s got %s' % (k, list(got)))
        if r['pin_consensus'] != [True, None] or r['honest_consensus'] != [True, None]:
            fails.append('consensus ' + k)
    b = chw2_boundaries()
    out['chw2_boundaries'] = b
    want_b = {'honest_1_input': [True, None], '12_inputs': [True, None],
              '13_inputs': [False, 'chw_weight'], 'two_outputs': [False, 'chw2_outputs'],
              'output0_V_minus_1': [False, 'b1_output0'], 'output0_V_plus_1': [False, 'b1_output0'],
              'no_relative_lock': [False, 'chw2_relative_lock'],
              'time_based_lock': [False, 'chw2_relative_lock'],
              'v2': [False, 'chw_version'], 'equal_height': [False, 'eq1_not_older']}
    for k, v in want_b.items():
        if b[k]['result'] != v:
            fails.append('chw2 boundary ' + k)
    owner_csv = {'challenge_vs_unconfirmed_opening_final': mempool_final(0, 1),
                 'challenge_after_1_conf_final': mempool_final(1, 1)}
    out['chw2_owner_timing'] = owner_csv
    if owner_csv != {'challenge_vs_unconfirmed_opening_final': False,
                     'challenge_after_1_conf_final': True}:
        fails.append('csv timing')
    a = 1000
    e3 = a + R4.G_MIN + 20
    h_o = e3 + 200
    g = R4.run_escrow(h_o, 'attacker', e3, [(h_o + 1, 'owner', a)])
    out['chw2_owner_challenge_at_h_o_plus_1'] = g
    if g['holder'] != 'owner':
        fails.append('owner does not win at h_o+1')
    zz = z3_checks(t)
    out['z3'] = zz
    want_z = {'chw1_child_pad_ratio_ge_4': 'sat', 'chw1_child_pad_ratio_gt_6_85': 'sat',
              'chw1_child_pad_ratio_gt_6_86': 'unsat', 'one_output_no_csv_ratio_gt_7_70': 'sat',
              'one_output_no_csv_ratio_gt_7_71': 'unsat', 'chw2_ratio_gt_4_15': 'sat',
              'chw2_ratio_ge_4_16': 'unsat', 'chw2_vs_r4_honest_ratio_ge_4': 'unsat',
              'chw2_owner_fee_above_chw1_childless': 'unsat',
              'chw2_prices_out_100k_at_le_10_sat_vb': 'unsat'}
    for k, v in want_z.items():
        if zz[k] != v:
            fails.append('z3 %s=%s' % (k, zz[k]))
    out['fix'] = ('CH-W2: a transaction spending a CW-1 escrow must have nVersion == 3, weight <= 3,700 WU, '
                  'exactly one output paying the proven dest exactly V0, and a BIP-68 block-based relative '
                  'lock >= 1 on the escrow input')
    out['residual'] = ('sponsor surplus becomes fee (wallet should hold fee-sized coins); owner waits one '
                       'confirmation of the escrow being challenged; out-of-band miner submission bypasses relay')
    out['scope'] = ('Fee model of Core 28 BIP-125 rules 3, 4, 6 and TRUC 1p1c limits (Turn 976 boundaries); '
                    'R4 escrow semantics imported unmodified; no live node.')
    out['failures'] = fails
    out['status'] = 'PASS' if not fails else 'FAIL'
    print(json.dumps(out, indent=1, sort_keys=True))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

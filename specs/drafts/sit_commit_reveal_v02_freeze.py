#!/usr/bin/env python3
"""Commit-reveal v0.2 canonical freeze (CR-F).

Consolidates CR-R2 (opaque 43-byte commitment, 144..2016 block window),
CR-R3 (committed keyless P2A reserve, R_min = Q + child_vb, TRUC opening) and
CR-R4 (exact-fee structural check, then submit with maxfeerate=0) into one
rule set. Every number cited in Turns 271/275/280/283/286 is recomputed here
with exact integer arithmetic. Any mismatch exits non-zero.

Frozen rules (v0.2):
  F1 Commitment: opaque 43-byte serialized output (CR-R2). An opening is valid
     only when the commitment has depth d with 144 <= d <= 2016.
  F2 Opening: nVersion=3 (TRUC), zero fee, carries one P2A reserve output whose
     value equals the committed reserve R.
  F3 Reserve: R >= R_min(V, phi) = ceil(2060*V / (144*(1-phi)*997940)) + 65.
  F4 Fee source: the keyless P2A reserve only. A first-use ML-DSA-44 fee input
     makes the child 1,059 vB (> 1,000 vB TRUC child cap, Turn 275).
  F5 Owner child: nVersion=3, exactly one input (the committed P2A outpoint,
     spent amount == R), exactly one zero-value OP_RETURN output with script
     length s in [5, 83]. vsize = 60 + s, so the canonical child is 65 vB.
  F6 Broadcast: only after F1..F5 pass, submit the package with maxfeerate=0.
     The RPC fee cap is a local guard, not relay policy (Turns 283, 286).
  F7 Reorg margin: wallets treat a reveal as final at depth 17 (Turn 253).
"""
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

import z3

HERE = Path(__file__).resolve().parent
PRIOR = [
    'sit_commit_reveal_r1o_opaque_maturity.py',
    'sit_commit_reveal_r2_canonical.py',
    'sit_commit_reveal_r3_fee_source.py',
    'sit_commit_reveal_r4_broadcast_rule.py',
]

PIN_PACKAGE_VB = 2060          # Turn 264 worst-case pinned package
BLOCK_NET_VB = 997940          # 1,000,000 vB minus the pinned package
WINDOW = 144                   # maturity window in blocks
OWNER_CHILD_VB = 65
MAX_POSITIVE_CAP = 99999999    # sat/kvB; Core refuses >= 1 BTC/kvB
MIN_TX_NONWITNESS = 65         # Core tx-size-small
MAX_DATACARRIER = 83           # default OP_RETURN script limit
TRUC_CHILD_VB = 1000
MATURE_MIN, MATURE_MAX = 144, 2016
COIN = 100000000


def require(cond, msg):
    if not cond:
        print('FAIL: ' + str(msg))
        sys.exit(1)


def cdiv(a, b):
    return -((-a) // b)


def q_reserve(v, phi):
    x = Fraction(PIN_PACKAGE_VB * v) / (WINDOW * (1 - phi) * BLOCK_NET_VB)
    return cdiv(x.numerator, x.denominator)


def r_min(v, phi, child_vb=OWNER_CHILD_VB):
    return q_reserve(v, phi) + child_vb


def child_vsize(script_len):
    # 4 version + 1 vin + 41 P2A input (empty scriptSig, no witness)
    # + 1 vout + 8 value + 1 script len + s + 4 locktime
    require(script_len <= 252, 'single-byte varint assumed')
    return 60 + script_len


def max_fee(cap_kvb, vsize):
    return cap_kvb * vsize // 1000


def v_max(fee_cap, child_vb, phi):
    q = fee_cap - child_vb
    y = Fraction(q) * WINDOW * (1 - phi) * BLOCK_NET_VB / PIN_PACKAGE_VB
    v = y.numerator // y.denominator
    require(r_min(v, phi, child_vb) <= fee_cap, 'v_max not covered')
    require(r_min(v + 1, phi, child_vb) > fee_cap, 'v_max not tight')
    return v


def op_return(s):
    if s - 2 <= 75:
        return bytes([0x6a, s - 2]) + bytes(s - 2)
    return bytes([0x6a, 0x4c, s - 3]) + bytes(s - 3)


OPEN_TXID = 'aa' * 32


def opening(R, committed=None, v=100 * COIN, phi='0.99', depth=500):
    return {'txid': OPEN_TXID, 'reserve_vout': 1, 'reserve_value': R,
            'committed_R': R if committed is None else committed,
            'coin_value': v, 'phi': phi, 'depth': depth}


def child(R, s=5, version=3, extra_in=False, kind='p2a', vout=1,
          out_value=0, script=None, extra_out=False, spent=None):
    ins = [{'kind': kind, 'prevout': (OPEN_TXID, vout),
            'spent_amount': R if spent is None else spent}]
    if extra_in:
        ins.append({'kind': 'p2wpkh', 'prevout': ('bb' * 32, 0),
                    'spent_amount': 5000})
    outs = [{'value': out_value, 'script': op_return(s) if script is None else script}]
    if extra_out:
        outs.append({'value': 1000, 'script': bytes([0x00, 0x14]) + bytes(20)})
    return {'version': version, 'inputs': ins, 'outputs': outs}


def check(op, ch):
    R = op['committed_R']
    if R < r_min(op['coin_value'], Fraction(op['phi'])):
        return 'reserve_below_rmin'
    if op['depth'] < MATURE_MIN:
        return 'commitment_immature'
    if op['depth'] > MATURE_MAX:
        return 'commitment_expired'
    if op['reserve_value'] != R:
        return 'reserve_not_committed'
    if ch['version'] != 3:
        return 'not_truc'
    if len(ch['inputs']) != 1:
        return 'extra_inputs'
    inp = ch['inputs'][0]
    if inp['kind'] != 'p2a' or inp['prevout'] != (op['txid'], op['reserve_vout']):
        return 'wrong_input'
    if inp['spent_amount'] != R:
        return 'fee_mismatch'
    if len(ch['outputs']) != 1:
        return 'extra_outputs'
    out = ch['outputs'][0]
    if not out['script'] or out['script'][0] != 0x6a:
        return 'not_op_return'
    if out['value'] != 0:
        return 'nonzero_op_return'
    s = len(out['script'])
    if child_vsize(s) < MIN_TX_NONWITNESS:
        return 'tx_size_small'
    if s > MAX_DATACARRIER:
        return 'datacarrier_exceeded'
    require(child_vsize(s) <= TRUC_CHILD_VB, 'truc child cap')
    require(inp['spent_amount'] - out['value'] == R, 'fee must equal R')
    return 'ok'


def broadcast_plan(op, ch):
    verdict = check(op, ch)
    if verdict != 'ok':
        return {'broadcast': False, 'verdict': verdict}
    vs = child_vsize(len(ch['outputs'][0]['script']))
    R = op['committed_R']
    return {'broadcast': True, 'verdict': 'ok', 'maxfeerate': 0, 'child_vb': vs,
            'fee_sat': R,
            'positive_cap_would_admit': R * 1000 <= MAX_POSITIVE_CAP * vs}


def vectors():
    R = r_min(100 * COIN, Fraction('0.99'))
    r1 = r_min(COIN, Fraction('0.99'))
    cases = [
        ('ok_canonical_100btc', opening(R), child(R), 'ok'),
        ('ok_83b_op_return', opening(R), child(R, s=83), 'ok'),
        ('ok_1btc_coin', opening(r1, v=COIN), child(r1), 'ok'),
        ('reserve_below_rmin', opening(R - 1), child(R - 1), 'reserve_below_rmin'),
        ('commitment_immature_143', opening(R, depth=143), child(R), 'commitment_immature'),
        ('commitment_expired_2017', opening(R, depth=2017), child(R), 'commitment_expired'),
        ('reserve_not_committed', dict(opening(R), reserve_value=R + 1), child(R), 'reserve_not_committed'),
        ('not_truc_v2', opening(R), child(R, version=2), 'not_truc'),
        ('extra_fee_input', opening(R), child(R, extra_in=True), 'extra_inputs'),
        ('wrong_outpoint', opening(R), child(R, vout=0), 'wrong_input'),
        ('spent_amount_short', opening(R), child(R, spent=R - 1), 'fee_mismatch'),
        ('change_output', opening(R), child(R, extra_out=True), 'extra_outputs'),
        ('p2wpkh_output', opening(R), child(R, script=bytes([0x00, 0x14]) + bytes(20)), 'not_op_return'),
        ('op_return_4b', opening(R), child(R, s=4), 'tx_size_small'),
        ('op_return_84b', opening(R), child(R, s=84), 'datacarrier_exceeded'),
    ]
    rows, plans = [], {}
    for name, op, ch, want in cases:
        got = check(op, ch)
        require(got == want, (name, got, want))
        plan = broadcast_plan(op, ch)
        require(plan['broadcast'] == (want == 'ok'), (name, 'plan'))
        rows.append({'name': name, 'expected': want, 'result': got})
        plans[name] = plan
    require(plans['ok_canonical_100btc']['positive_cap_would_admit'] is False,
            '100 BTC child must need maxfeerate=0')
    require(plans['ok_1btc_coin']['positive_cap_would_admit'] is True,
            '1 BTC child should pass a positive cap')
    require(plans['ok_canonical_100btc']['child_vb'] == 65, 'canonical 65 vB')
    return rows, plans


def z3_checks(R100, vmax143):
    out = {}
    s = z3.Int('s')
    sol = z3.Solver()
    sol.add(s >= 5, s <= MAX_DATACARRIER, z3.Or(60 + s < 65, 60 + s > 143))
    out['standard_child_range_negation'] = str(sol.check())
    sol = z3.Solver()
    sol.add(s >= 5, s <= MAX_DATACARRIER, R100 * 1000 <= MAX_POSITIVE_CAP * (60 + s))
    out['positive_cap_route_100btc'] = str(sol.check())
    num, den = PIN_PACKAGE_VB * 100, WINDOW * BLOCK_NET_VB   # phi = 0.99
    cap143 = max_fee(MAX_POSITIVE_CAP, 143)
    V, Q = z3.Ints('V Q')
    sol = z3.Solver()
    sol.add(V >= 1, V <= vmax143, Q * den >= num * V, (Q - 1) * den < num * V,
            Q + 143 > cap143)
    out['vmax143_uncovered_below'] = str(sol.check())
    sol = z3.Solver()
    sol.add(V == vmax143 + 1, Q * den >= num * V, (Q - 1) * den < num * V,
            Q + 143 > cap143)
    out['vmax143_plus_one_exceeds'] = str(sol.check())
    require(out == {'standard_child_range_negation': 'unsat',
                    'positive_cap_route_100btc': 'unsat',
                    'vmax143_uncovered_below': 'unsat',
                    'vmax143_plus_one_exceeds': 'sat'}, out)
    return out


def main():
    provenance = {}
    for name in PRIOR:
        p = HERE / name
        require(p.is_file(), 'missing prior draft ' + name)
        provenance[name] = hashlib.sha256(p.read_bytes()).hexdigest()

    phi = Fraction('0.99')
    R100 = r_min(100 * COIN, phi)
    require(R100 == 14335151, ('R_min 100 BTC', R100))
    require(child_vsize(5) == 65 and child_vsize(83) == 143, 'child vsize')
    require(child_vsize(4) < MIN_TX_NONWITNESS, 'tx-size-small boundary')

    cap65 = max_fee(MAX_POSITIVE_CAP, 65)
    cap143 = max_fee(MAX_POSITIVE_CAP, 143)
    require(cap65 == 6499999 and cap143 == 14299999, (cap65, cap143))
    vmax65 = v_max(cap65, 65, phi)
    vmax143 = v_max(cap143, 143, phi)
    require(vmax65 == 4534283279, ('T280 boundary', vmax65))
    require(round(vmax143 / COIN, 6) == 99.754241, ('T286 boundary', vmax143))
    require(R100 > cap143, '100 BTC must exceed every positive-cap route')

    sweep = []
    for ph in ('0.9', '0.95', '0.99', '0.999'):
        for v in (COIN, 10 * COIN, 100 * COIN, 1000 * COIN):
            r = r_min(v, Fraction(ph))
            sweep.append({'phi': ph, 'coin_btc': v // COIN, 'R_min_sat': r,
                          'reserve_pct': round(100 * r / v, 4),
                          'positive_cap_ok_143vb': r - 65 + 143 <= cap143})
    for a, b in zip(sweep, sweep[1:]):
        if a['phi'] == b['phi']:
            require(b['R_min_sat'] >= a['R_min_sat'], 'monotone in V')

    rows, plans = vectors()
    zres = z3_checks(R100, vmax143)
    report = {
        'rule_set': 'CR-F v0.2 (CR-R2 + CR-R3 + CR-R4)',
        'R_min_100btc_phi099_sat': R100,
        'positive_cap_max_fee_sat': {'65vb': cap65, '143vb': cap143},
        'positive_cap_coin_ceiling_sat': {'65vb': vmax65, '143vb': vmax143},
        'vectors': rows,
        'canonical_plan': plans['ok_canonical_100btc'],
        'sweep': sweep,
        'z3': zres,
        'z3_version': z3.get_version_string(),
        'provenance_sha256': provenance,
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS CR-F: R_min=%d; vmax65=%d sat; vmax143=%.6f BTC; vectors=%d; z3=%s'
          % (R100, vmax65, vmax143 / COIN, len(rows), list(zres.values())))


if __name__ == '__main__':
    main()

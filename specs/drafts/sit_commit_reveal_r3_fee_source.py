#!/usr/bin/env python3
'''SIT commit-reveal CR-R3 (re-land): committed keyless fee reserve and fee-source rules.

CR-R2 (specs/drafts/sit_commit_reveal_r2_canonical.py) is the consensus rule and is
unchanged. CR-R3 adds wallet/policy rules for the protected opening and its CPFP child.

Turn 270 reverted because it added the 65 vB owner child twice. Correct reserve:
  R_min = ceil(2060*V / (144*(1-phi)*997940)) + 65
which is 14,335,151 sat for V = 100 BTC at phi = 0.99 (Red-Team Turn 264).

Rules
  W1  Opening nVersion = 3 (TRUC). Any child is then capped at 1,000 vB, which fixes
      Red-Team's worst pinned package at 1,060 + 1,000 = 2,060 vB.
  W2  Committed outputs contain exactly one P2A anchor (scriptPubKey 51024e73).
  W3  Anchor value >= R_min(V, phi).
  W4  Child input 0 is the anchor; any other input must be PQ-locked. P2PK, P2PKH,
      P2WPKH, P2TR and unknown types are rejected.
  W5  Child has exactly one zero-value OP_RETURN output (reserve fully burned to fee).
  W6  Child non-witness size >= 65 B (Core tx-size-small) and vsize <= 1,000 (TRUC child).
'''
import hashlib
import json
import math
import sys
from fractions import Fraction

import z3

COIN = 100_000_000
MATURITY = 144
AVAIL_VB = 997_940          # 1,000,000 vB block minus the 2,060 vB pinned package
PIN_PKG_VB = 2_060          # 1,060 vB anchored opening + 1,000 vB TRUC thief child
OPEN_ANCHOR_VB = 1_060
TRUC_CHILD_MAX_VB = 1_000
OWNER_CHILD_VB = 65
P2A_SPK = bytes.fromhex('51024e73')
MIN_NONWITNESS = 65
TX_OVERHEAD_B = 10          # version 4 + vin count 1 + vout count 1 + locktime 4
SEGWIT_MARKER_WU = 2
ANCHOR_IN_B = 41
MLDSA44_DISCLOSURE_INPUT_WU = 3973   # Turn 265 native self-test per-input weight
SLH128S_WITNESS_B = 7893             # Turn 248 direct witness fixture
T259_EPS_PHI99 = 0.0008761038909025372
T264_RESERVE_100BTC = 14_335_151
LEGACY = {'p2pk', 'p2pkh', 'p2wpkh', 'p2tr'}
ALLOWED_EXTRA = {'pq_tapleaf'}
PHI99 = Fraction(99, 100)
BURN5 = bytes.fromhex('6a03000000')
BURN4 = bytes.fromhex('6a020000')
PQ_SPK = bytes.fromhex('5220') + bytes(32)


def r_min(v_sat, phi):
    return math.ceil(Fraction(PIN_PKG_VB * v_sat) / (MATURITY * (1 - phi) * AVAIL_VB)) + OWNER_CHILD_VB


def evict_cost(r_sat, phi):
    return MATURITY * (1 - phi) * AVAIL_VB * Fraction(r_sat - OWNER_CHILD_VB, PIN_PKG_VB)


def child_size(inputs, out_script_len):
    segwit = any(t != 'anchor_reserve' for t, _ in inputs)
    nonwit = TX_OVERHEAD_B + 8 + 1 + out_script_len
    wu = 4 * nonwit
    for t, w in inputs:
        nonwit += ANCHOR_IN_B
        if t == 'anchor_reserve':
            wu += 4 * ANCHOR_IN_B + (1 if segwit else 0)
        else:
            wu += w  # fixture weight already includes the 164 WU stripped input
    if segwit:
        wu += SEGWIT_MARKER_WU
    return nonwit, wu, -(-wu // 4)


FIXED_SEGWIT_CHILD_WU = 4 * (TX_OVERHEAD_B + 8 + 1 + len(BURN5)) + 4 * ANCHOR_IN_B + 1 + SEGWIT_MARKER_WU
MAX_PQ_INPUT_WU = 4 * TRUC_CHILD_MAX_VB - FIXED_SEGWIT_CHILD_WU


def validate(p):
    if p['version'] != 3:
        return 'opening_not_truc'
    anchors = [o for o in p['outputs'] if o[1] == P2A_SPK]
    if not anchors:
        return 'no_committed_anchor'
    if len(anchors) > 1:
        return 'multiple_anchors'
    if anchors[0][0] < r_min(p['V'], p['phi']):
        return 'reserve_below_rmin'
    ins = p['child_inputs']
    if not ins or ins[0][0] != 'anchor_reserve':
        return 'anchor_not_first_input'
    for t, _ in ins[1:]:
        if t in LEGACY:
            return 'legacy_fee_input'
        if t not in ALLOWED_EXTRA:
            return 'unknown_fee_input'
    outs = p['child_outputs']
    if len(outs) != 1 or outs[0][0] != 0 or outs[0][1][:1] != bytes.fromhex('6a'):
        return 'reserve_not_fully_burned'
    nonwit, wu, vsize = child_size(ins, len(outs[0][1]))
    if nonwit < MIN_NONWITNESS:
        return 'child_tx_size_small'
    if vsize > TRUC_CHILD_MAX_VB:
        return 'child_exceeds_truc'
    return 'ok'


def base_plan(**over):
    V = 100 * COIN
    R = r_min(V, PHI99)
    p = {
        'version': 3,
        'V': V,
        'phi': PHI99,
        'outputs': [(V - R - 20_000, PQ_SPK), (R, P2A_SPK)],
        'child_inputs': [('anchor_reserve', None)],
        'child_outputs': [(0, BURN5)],
    }
    p.update(over)
    return p


def vectors():
    V = 100 * COIN
    R = r_min(V, PHI99)
    pq = PQ_SPK
    a = ('anchor_reserve', None)
    slh_wu = 4 * ANCHOR_IN_B + SLH128S_WITNESS_B
    return [
        ('ok_reserve_at_rmin', base_plan(), 'ok'),
        ('reserve_rmin_minus_1', base_plan(outputs=[(1, pq), (R - 1, P2A_SPK)]), 'reserve_below_rmin'),
        ('reserve_99pct_rmin', base_plan(outputs=[(1, pq), (R * 99 // 100, P2A_SPK)]), 'reserve_below_rmin'),
        ('opening_v2', base_plan(version=2), 'opening_not_truc'),
        ('missing_anchor', base_plan(outputs=[(V, pq)]), 'no_committed_anchor'),
        ('wrong_anchor_spk', base_plan(outputs=[(1, pq), (R, bytes.fromhex('51024e74'))]), 'no_committed_anchor'),
        ('two_anchors', base_plan(outputs=[(1, pq), (R, P2A_SPK), (R, P2A_SPK)]), 'multiple_anchors'),
        ('fee_input_p2wpkh', base_plan(child_inputs=[a, ('p2wpkh', 272)]), 'legacy_fee_input'),
        ('fee_input_p2tr', base_plan(child_inputs=[a, ('p2tr', 230)]), 'legacy_fee_input'),
        ('fee_input_p2pkh', base_plan(child_inputs=[a, ('p2pkh', 592)]), 'legacy_fee_input'),
        ('fee_input_p2pk', base_plan(child_inputs=[a, ('p2pk', 456)]), 'legacy_fee_input'),
        ('fee_input_p2wsh_unknown', base_plan(child_inputs=[a, ('p2wsh', 400)]), 'unknown_fee_input'),
        ('anchor_not_first', base_plan(child_inputs=[('pq_tapleaf', 1000), a]), 'anchor_not_first_input'),
        ('child_with_change', base_plan(child_outputs=[(0, BURN5), (5000, pq)]), 'reserve_not_fully_burned'),
        ('child_op_return_4b', base_plan(child_outputs=[(0, BURN4)]), 'child_tx_size_small'),
        ('mldsa44_disclosure_fee_input', base_plan(child_inputs=[a, ('pq_tapleaf', MLDSA44_DISCLOSURE_INPUT_WU)]), 'child_exceeds_truc'),
        ('slh128s_fee_input', base_plan(child_inputs=[a, ('pq_tapleaf', slh_wu)]), 'child_exceeds_truc'),
        ('pq_input_at_max_wu_synthetic', base_plan(child_inputs=[a, ('pq_tapleaf', MAX_PQ_INPUT_WU)]), 'ok'),
        ('pq_input_max_plus_1_synthetic', base_plan(child_inputs=[a, ('pq_tapleaf', MAX_PQ_INPUT_WU + 1)]), 'child_exceeds_truc'),
        ('reserve_above_rmin', base_plan(outputs=[(1, pq), (R + 1, P2A_SPK)]), 'ok'),
    ]


def q(x):
    f = Fraction(x)
    return z3.Q(f.numerator, f.denominator)


def z3_checks(rm100):
    out = {}
    R, V, P = z3.Reals('R V phi')
    cost = MATURITY * (1 - P) * AVAIL_VB * (R - OWNER_CHILD_VB) / PIN_PKG_VB
    s = z3.Solver()
    s.add(V == q(100 * COIN), P == q(PHI99), R >= q(rm100), cost < V)
    out['evict_profit_R_ge_Rmin'] = str(s.check())
    s = z3.Solver()
    s.add(V == q(100 * COIN), P == q(PHI99), R == q(Fraction(rm100) * Fraction(99, 100)), cost < V)
    out['evict_profit_R_eq_099_Rmin'] = str(s.check())
    s = z3.Solver()
    s.add(V > 0, P >= 0, P < 1,
          (R - OWNER_CHILD_VB) * MATURITY * (1 - P) * AVAIL_VB >= PIN_PKG_VB * V,
          cost < V)
    out['general_rule_evict_profit'] = str(s.check())
    return out


def main():
    V100 = 100 * COIN
    rm100 = r_min(V100, PHI99)
    assert rm100 == T264_RESERVE_100BTC, rm100
    eps = rm100 / V100
    assert abs(eps - 1.4335e-3) < 5e-8, eps
    ratio = eps / T259_EPS_PHI99
    assert round(ratio, 3) == 1.636, ratio
    assert evict_cost(rm100, PHI99) >= V100
    assert evict_cost(rm100 - 1, PHI99) < V100

    sweep = []
    for phi in (Fraction(0), Fraction(1, 2), Fraction(9, 10), PHI99, Fraction(999, 1000)):
        for btc in (1, 10, 100, 1000):
            v = btc * COIN
            rm = r_min(v, phi)
            assert evict_cost(rm, phi) >= v
            assert evict_cost(rm - 1, phi) < v
            sweep.append({'phi': str(phi), 'btc': btc, 'r_min_sat': rm})

    keyless = child_size([('anchor_reserve', None)], len(BURN5))
    assert keyless == (65, 260, 65), keyless
    short = child_size([('anchor_reserve', None)], len(BURN4))
    assert short[0] == 64, short
    mld = child_size([('anchor_reserve', None), ('pq_tapleaf', MLDSA44_DISCLOSURE_INPUT_WU)], len(BURN5))
    assert mld[1] == 4236 and mld[2] == 1059, mld
    assert FIXED_SEGWIT_CHILD_WU == 263 and MAX_PQ_INPUT_WU == 3737

    results = []
    for name, plan, expected in vectors():
        got = validate(plan)
        assert got == expected, (name, got, expected)
        results.append({'name': name, 'expected': expected, 'result': got})
    assert len({r['name'] for r in results}) == len(results)

    zr = z3_checks(rm100)
    assert zr == {'evict_profit_R_ge_Rmin': 'unsat',
                  'evict_profit_R_eq_099_Rmin': 'sat',
                  'general_rule_evict_profit': 'unsat'}, zr

    pinned_floor = Fraction(rm100 - OWNER_CHILD_VB, PIN_PKG_VB)
    owner_pkg = Fraction(rm100, OPEN_ANCHOR_VB + OWNER_CHILD_VB)
    report = {
        'r_min_100btc_phi099_sat': rm100,
        'eps_phi099': eps,
        'ratio_vs_t259': round(ratio, 4),
        'pinned_floor_sat_vb': round(float(pinned_floor), 1),
        'owner_package_sat_vb_unpinned': round(float(owner_pkg), 1),
        'keyless_child': {'nonwitness_b': keyless[0], 'wu': keyless[1], 'vsize': keyless[2]},
        'mldsa44_fee_child': {'wu': mld[1], 'vsize': mld[2]},
        'max_pq_fee_input_wu': MAX_PQ_INPUT_WU,
        'sweep': sweep,
        'vectors': results,
        'z3': zr,
        'z3_version': z3.get_version_string(),
        'residual': 'TRUC pin regtest replay open (T-REDTEAM-CR-R1O-ANCHOR-PIN-01); exposed-key outputs unprotected by design',
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS CR-R3: R_min(100 BTC, phi=.99)=%d sat; vectors=%d; z3=%s; max PQ fee input=%d WU; ML-DSA-44 child=%d vB' % (
        rm100, len(results), [zr[k] for k in sorted(zr)], MAX_PQ_INPUT_WU, mld[2]))
    return 0


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
# Red-Team audit of commit-reveal CR-R1o (Architect, Turn 255).
# Attack: CR-R1o binds sha_outputs, so an opening's fee is fixed when the
# commitment confirms. Once the owner broadcasts the opening, pk is public.
# A thief commits at H+1; its opening is valid from H+145. If the owner's
# opening stays out of blocks H+1..H+144 (miner censorship, fee eviction,
# or natural congestion above the committed feerate) the thief can win.
# Turn 255's 1e-6 bound covers censoring hashrate only.
# Patch tested here (CR-R1o-A): the committed outputs must include a P2A
# anchor so the owner can CPFP-bump without changing sha_outputs.
# Scope: fee-market model with honest miners ordering by feerate; TRUC
# pinning of the anchor is NOT replayed here (regtest bounty dispatched).
import hashlib, json, sys
from fractions import Fraction
import z3

BLOCK_VB = 1_000_000
EVICT_BLOCKS = 144
DISCLOSE_WU = 3973            # Turn 58 ML-DSA-44 disclosure input
TX_OVERHEAD_WU = 4 * 10 + 2   # version, locktime, counts; segwit marker+flag
P2MR_OUT_WU = 43 * 4          # 43-byte destination output
P2A_OUT_WU = 13 * 4           # 8 value + 1 len + 4-byte OP_1 <4e73>
CHILD_VB = 200                # conservative anchor-spending child
SAT_PER_BTC = 100_000_000
MAX_SUPPLY_SAT = 21_000_000 * SAT_PER_BTC


def vsize(wu):
    return -(-wu // 4)


OPEN_WU = DISCLOSE_WU + TX_OVERHEAD_WU + P2MR_OUT_WU
OPEN_VB = vsize(OPEN_WU)
ANCHOR_OPEN_VB = vsize(OPEN_WU + P2A_OUT_WU)
PKG_VB = ANCHOR_OPEN_VB + CHILD_VB


def fixed_fee_evict_cost(f):
    # Upper bound with an otherwise empty mempool: the thief leaves fewer than
    # OPEN_VB free vbytes in each of 144 blocks, paying f+1 sat/vB.
    return EVICT_BLOCKS * (BLOCK_VB - OPEN_VB + 1) * (f + 1)


def patched_threshold(phi):
    # Smallest owner spend fraction eps = PKG_VB*F/V that makes eviction cost
    # exceed V when natural traffic at >= F already fills fraction phi.
    return Fraction(PKG_VB) / (EVICT_BLOCKS * (BLOCK_VB - PKG_VB + 1) * (1 - phi))


def z3_patched(eps_den, phi_bp):
    # Thief cost decreases in phi, so phi_bp is the worst case tested.
    F, V = z3.Ints('F V')
    s = z3.Solver()
    free = BLOCK_VB - PKG_VB + 1
    s.add(F >= 1, V >= 1, V <= MAX_SUPPLY_SAT)
    s.add(PKG_VB * F * eps_den >= V)
    s.add(EVICT_BLOCKS * free * (10000 - phi_bp) * F <= 10000 * V)
    return str(s.check())


def z3_unpatched(f):
    V = z3.Int('V')
    s = z3.Solver()
    s.add(V >= 1, V <= MAX_SUPPLY_SAT, fixed_fee_evict_cost(f) <= V)
    return str(s.check())


def z3_recommit():
    # pk exposed at H; thief can commit at H+1. Can a fresh owner commitment
    # (confirming at co >= H+1) mature strictly before the thief's?
    H, co = z3.Ints('H co')
    s = z3.Solver()
    s.add(H >= 0, co >= H + 1)
    s.add(co + EVICT_BLOCKS < H + 1 + EVICT_BLOCKS)
    return str(s.check())


def main():
    assert OPEN_WU == 4187 and OPEN_VB == 1047, (OPEN_WU, OPEN_VB)
    assert ANCHOR_OPEN_VB == 1060 and PKG_VB == 1260, (ANCHOR_OPEN_VB, PKG_VB)
    one_in_million = Fraction(1, 10 ** 6)
    assert Fraction(9085, 10000) ** 144 <= one_in_million, 'qmax 0.9085 fails'
    assert Fraction(9086, 10000) ** 144 > one_in_million, 'qmax not tight'

    table = []
    for f in (1, 2, 5, 10, 50, 200):
        c = fixed_fee_evict_cost(f)
        table.append({'feerate_sat_vb': f, 'owner_fee_sat': OPEN_VB * f,
                      'evict_cost_sat': c,
                      'evict_cost_btc': round(c / SAT_PER_BTC, 4)})
    assert fixed_fee_evict_cost(10) == 1_582_343_136

    v100 = 100 * SAT_PER_BTC
    f_up = next(f for f in range(1, 10 ** 6) if fixed_fee_evict_cost(f) > v100)

    thresholds = {}
    for p in ('0', '0.9', '0.99'):
        thresholds[p] = float(patched_threshold(Fraction(p)))
    assert patched_threshold(Fraction('0.99')) < Fraction(1, 1000)
    cost_ratio = Fraction(EVICT_BLOCKS * (BLOCK_VB - PKG_VB + 1), PKG_VB)

    z = {
        'patched_owner_0.1pct_phi_0.99': z3_patched(1000, 9900),
        'patched_owner_0.01pct_phi_0.99': z3_patched(10000, 9900),
        'unpatched_fixed_10satvb_profitable_value_exists': z3_unpatched(10),
        'recommit_matures_before_thief': z3_recommit(),
    }
    assert z['patched_owner_0.1pct_phi_0.99'] == 'unsat', z
    assert z['patched_owner_0.01pct_phi_0.99'] == 'sat', z
    assert z['unpatched_fixed_10satvb_profitable_value_exists'] == 'sat', z
    assert z['recommit_matures_before_thief'] == 'unsat', z

    src = hashlib.sha256(open(__file__, 'rb').read()).hexdigest()
    out = {
        'audit': 'redteam_commit_reveal_r1o_fee_eviction',
        'schema': 1,
        'weights': {'open_wu': OPEN_WU, 'open_vb': OPEN_VB,
                    'anchor_open_vb': ANCHOR_OPEN_VB, 'package_vb': PKG_VB},
        'evict_blocks': EVICT_BLOCKS,
        'turn255_qmax_at_144': '0.9085 reproduced (exact)',
        'unpatched_fixed_fee_evict_cost': table,
        'unpatched_upfront_feerate_for_100btc_empty_mempool': f_up,
        'unpatched_natural_congestion_above_f_cost_sat': 0,
        'patched_min_owner_fraction_by_phi': thresholds,
        'patched_thief_to_owner_cost_ratio_phi0': float(cost_ratio),
        'z3': z,
        'scope': 'Feerate-ordering miners; thief pays f+1 for all non-natural space; thief-mined blocks covered by Turn 255 censoring model; TRUC/P2A pinning and adding fee-only inputs not replayed.',
        'source_sha256': src,
        'z3_version': z3.get_version_string(),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS CR-R1o fee eviction: open=%d vB; fixed 10 sat/vB evict<=%.2f BTC; '
          'anchor eps*(phi=.99)=%.3e < 1e-3; z3 patched unsat/sat, unpatched sat, recommit unsat'
          % (OPEN_VB, fixed_fee_evict_cost(10) / SAT_PER_BTC,
             thresholds['0.99']))
    return 0


if __name__ == '__main__':
    sys.exit(main())

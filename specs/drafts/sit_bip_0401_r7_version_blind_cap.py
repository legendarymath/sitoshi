#!/usr/bin/env python3
'''SIT-BIP-0401 R7: count every tagged spend against the cap; never invalidate by version.

Turns 111 and 116 proposed a consensus rule requiring nVersion=4 on every spend of a
tagged coin. Turns 116 and 117 measured on Bitcoin Core 28 regtest that versions 1-3
are standard and that version 4 is rejected with reason 'version'. This file checks a
consequence that the Turn 116 Z3 query did not count. A v1-v3 spend of a tagged coin
remains standard on old nodes, so under the strict marker every such spend that an old
miner includes makes its block invalid. R7 keeps the 1 BTC net-flow cap independent of
version and uses version 4 only as a relay lane.
'''
import hashlib
import json
import sys

import z3

CAP_SAT = 100_000_000                   # R3/R5 block-wide net tagged outflow cap
BLOCK_WU = 4_000_000
HEADER_WU = 80 * 4
TX_CAPACITY_WU = BLOCK_WU - HEADER_WU   # conservative: ignores coinbase and tx-count varint
OLD_STANDARD_VERSIONS = (1, 2, 3)       # Turn 116/117 receipts on /Satoshi:28.0.0/
LANE_VERSION = 4
P2PK_FIXTURE_WU = 792                   # Turn 117 signed P2PK withdrawal
TURN117_FLOW_SAT = 25_000_000 + 10_000  # payment + fee; change assumed to return to the tagged script (R4 credit)
MAX_SUPPLY_SAT = 21_000_000 * 100_000_000

RULES = {
    'R7.1': 'Consensus: the R5 net tagged outflow cap (1 BTC per block, H2 reading, R4 in-transaction change credit) applies to every transaction that spends a tagged coin, whatever its nVersion. No transaction becomes invalid because of its version.',
    'R7.2': 'Policy: upgraded nodes treat nVersion=4 as standard only for transactions that spend at least one tagged coin. Upgraded wallets sign tagged spends whose net tagged outflow exceeds E at version 4. Old nodes reject version 4 (Turn 117), so these spends do not reach policy-following old miners.',
    'R7.3': 'Policy: a version 1-3 spend of a tagged coin is standard on upgraded nodes only if its net tagged outflow is at most E. Larger version 1-3 tagged spends, such as pre-signed transactions, remain consensus-valid. Upgraded nodes relay them only to peers that signal SIT-BIP-0401 enforcement (the R6.3 gate, narrowed to this class).',
    'R7.4': 'E = floor(CAP / floor((4,000,000 - 320) / 240)) = 6,000 sat, where 240 WU is the minimum weight of any consensus-valid transaction with one input and one output.',
    'R7.5': 'nVersion=4 is reserved: a node release that makes version 4 standard must also enforce SIT-BIP-0401.',
    'R6.1': 'Retained unchanged: allowance ranking from R6 (Turn 116 Z3 threshold of 12,083 sat at 2 sat/vB).',
}


def min_tx_weight(witness_item_bytes=None):
    stripped = 4 + 1 + (36 + 1 + 4) + 1 + (8 + 1) + 4
    if witness_item_bytes is None:
        return stripped, 0, stripped * 4
    witness = 2 + 1 + 1 + witness_item_bytes
    return stripped, witness, stripped * 4 + witness


def exempt_bound(min_wu):
    n = TX_CAPACITY_WU // min_wu
    return n, CAP_SAT // n


def z3_exempt_block(min_wu, e):
    out = {}
    for label, per_tx in (('at_E', e), ('at_E_plus_1', e + 1)):
        s = z3.Solver()
        n = z3.Int('n')
        s.add(n >= 0, n * min_wu <= TX_CAPACITY_WU, n * per_tx > CAP_SAT)
        out[label] = str(s.check())
    return out


def z3_dominance(k=6):
    ver = [z3.Int('v%d' % i) for i in range(k)]
    tag = [z3.Bool('t%d' % i) for i in range(k)]
    flow = [z3.Int('f%d' % i) for i in range(k)]
    base = []
    for i in range(k):
        base.append(z3.Or([ver[i] == v for v in OLD_STANDARD_VERSIONS]))
        base.append(flow[i] >= 0)
        base.append(flow[i] <= MAX_SUPPLY_SAT)
        base.append(z3.Implies(z3.Not(tag[i]), flow[i] == 0))
    total = z3.Sum(flow)
    inv_r7 = total > CAP_SAT
    inv_marker = z3.Or(inv_r7, z3.Or([z3.And(tag[i], ver[i] != LANE_VERSION) for i in range(k)]))

    def q(*extra):
        s = z3.Solver()
        s.add(base)
        s.add(*extra)
        return str(s.check())

    return {
        'old_block_invalid_r7_but_valid_marker': q(inv_r7, z3.Not(inv_marker)),
        'old_block_invalid_marker_with_zero_outflow': q(inv_marker, total == 0),
        'old_block_invalid_r7_at_or_below_cap': q(inv_r7, total <= CAP_SAT),
        'old_block_invalid_r7_at_cap_plus_1': q(inv_r7, total == CAP_SAT + 1),
    }


def old_block_verdicts(flows):
    total = sum(flows)
    return {
        'tagged_v2_spends': len(flows),
        'net_outflow_sat': total,
        'strict_marker_invalid': len(flows) > 0,
        'r7_invalid': total > CAP_SAT,
    }


def main():
    stripped, _, min_wu = min_tx_weight()
    _, _, tr_wu = min_tx_weight(64)
    n_any, e_any = exempt_bound(min_wu)
    n_tr, e_tr = exempt_bound(tr_wu)
    assert (stripped, min_wu) == (60, 240), (stripped, min_wu)
    assert tr_wu == 308, tr_wu
    assert (n_any, e_any) == (16_665, 6_000), (n_any, e_any)
    assert (n_tr, e_tr) == (12_985, 7_701), (n_tr, e_tr)

    z_ex = z3_exempt_block(min_wu, e_any)
    assert z_ex == {'at_E': 'unsat', 'at_E_plus_1': 'sat'}, z_ex
    z_dom = z3_dominance()
    assert z_dom == {
        'old_block_invalid_r7_but_valid_marker': 'unsat',
        'old_block_invalid_marker_with_zero_outflow': 'sat',
        'old_block_invalid_r7_at_or_below_cap': 'unsat',
        'old_block_invalid_r7_at_cap_plus_1': 'sat',
    }, z_dom

    fixtures = {str(k): old_block_verdicts([TURN117_FLOW_SAT] * k) for k in (1, 3, 4)}
    assert fixtures['1']['strict_marker_invalid'] and not fixtures['1']['r7_invalid']
    assert not fixtures['3']['r7_invalid'] and fixtures['4']['r7_invalid']

    exempt_feerate = round(e_any / (P2PK_FIXTURE_WU / 4), 2)
    assert exempt_feerate == 30.30, exempt_feerate

    report = {
        'rules': RULES,
        'min_tx': {'stripped_B': stripped, 'weight_WU': min_wu, 'taproot_keypath_weight_WU': tr_wu},
        'exemption': {
            'max_txs_per_block_any': n_any, 'E_sat': e_any,
            'max_txs_per_block_taproot_keypath': n_tr, 'E_taproot_only_sat': e_tr,
            'old_block_exempt_only_max_outflow_sat': n_any * e_any,
            'p2pk_198vB_selfspend_max_feerate_sat_per_vB': exempt_feerate,
            'z3': z_ex,
        },
        'dominance_z3_k6_old_miner_blocks': z_dom,
        'turn117_fixture_old_blocks': fixtures,
        'presigned': {
            'strict_marker': 'Turn 119: original child with replacement parent -> missing-inputs; Turn 120: retargeted saved signature fails, fresh signature required',
            'r7': 'original v1-v3 parent stays consensus-valid within the cap; 0 signatures replaced',
        },
        'attacker_floor': 'R7: an old-miner block is invalid only if net tagged outflow exceeds 100,000,000 sat; exempt traffic alone reaches at most 99,990,000. The strict marker needs one tagged spend of any value.',
        'residual': 'Direct injection of more than 1 BTC of key-held tagged outflow to old miners still yields invalid old blocks; as with any soft fork, safety rests on upgraded hashrate majority (Turn 116 mean old-node reorg 1/(1-2h)).',
        'scope': 'Consensus and policy arithmetic plus Z3; version policy from Turn 116/117 Core 28 receipts; no bitcoind patch.',
        'z3_version': z3.get_version_string(),
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0401 R7: version-blind cap dominates the strict nVersion=4 marker (Z3), E=6,000 sat exemption cannot overflow the cap (Z3), pre-signed spends stay valid')
    return 0


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
'''SIT-BIP-0401 R5: canonical rule text for the Hourglass tagged-coin cap.

R5 consolidates R1-R4 into one rule set and corrects one R4 claim.

Correction. R4 (Turn 96) said Red-Team V3 lets a 49 BTC float release 50 BTC
from a second tagged script. That counted only the stolen output. The parked
float becomes tagged under the R2 inheritance rule, so the tagged supply falls
by 1 BTC and the thief gains about 1 BTC of liquid coins. R4 itself accepts the
same swap when it is written as one transaction. V3 is sound on supply.

Why R5 still keeps the per-transaction floor. With the floor, each
transaction flow is a non-negative number fixed by its own inputs and outputs.
Block validity is then downward closed: dropping a transaction and its
descendants never makes a valid block invalid, and a transaction whose flow
exceeds the cap can be rejected from the mempool on its own. That is the shape
of the existing block sigop-cost limit, which block assembly in Bitcoin Core
already enforces beside weight. Under V3, negative flow from a parking
transaction can carry a draining one, so trimming a template can invalidate
it and no transaction can be judged alone.

Scope: Python consensus model with synthetic scripts. The classifier here
covers P2PK and bare multisig only; R1 remains the reference classifier. No
bitcoind patch. Z3 subset queries use arbitrary subsets; the float-swap
fixture supplies a topology-respecting V3 counterexample.
'''
import hashlib
import json
import random
import sys
import time

from z3 import And, Bool, If, Implies, Int, Or, Solver, Sum, get_version_string

COIN = 100_000_000
CAP = COIN
UNIT = COIN // 20
ACT = 100
BLOCKS_PER_YEAR = 52_560
P2PK_INPUT_WU = 4 * (36 + 1 + 1 + 72 + 4)

RULES = [
    'R0401-1 Scope: a witness program (version byte 0 or OP_1..OP_16 followed by one 2..40 byte push) is never tagged.',
    'R0401-2 Activation tag: a coin created below height ACT is tagged iff its scriptPubKey exposes a public key at rest (R1 classifier).',
    'R0401-3 Inheritance: an output of a transaction at height >= ACT is tagged iff its scriptPubKey is byte-identical to the scriptPubKey of a tagged input of the same transaction.',
    'R0401-4 Flow: flow(tx) = max(0, sum of tagged input values - sum of tagged output values).',
    'R0401-5 Block cap: the sum of flow(tx) over a block must not exceed 100,000,000 sat.',
    'R0401-6 Undo: block undo data records the tag bit of every spent coin.',
    'Policy: a transaction with flow above the cap is invalid in every block and is rejected from the mempool; block assembly treats flow as an additive resource beside weight and sigop cost.',
]

CHECKS = []
FAILURES = []


def check(name, cond, detail=None):
    CHECKS.append(name)
    if not cond:
        FAILURES.append({'check': name, 'detail': detail})


def key(i):
    return hashlib.sha256(b'sit-0401-r5-key-%d' % i).digest()


def p2pk(i):
    return bytes([0x21, 0x02]) + key(i) + bytes([0xAC])


def p2pk_u(i):
    return bytes([0x41, 0x04]) + key(i) + key(i + 1_000_000) + bytes([0xAC])


def bare_ms(m, idxs):
    body = b''.join(bytes([0x21, 0x02]) + key(i) for i in idxs)
    return bytes([0x50 + m]) + body + bytes([0x50 + len(idxs), 0xAE])


def p2tr(i):
    return bytes([0x51, 0x20]) + hashlib.sha256(b'tr%d' % i).digest()


def p2wpkh(i):
    return bytes([0x00, 0x14]) + hashlib.sha256(b'wpkh%d' % i).digest()[:20]


def p2pkh(i):
    return bytes([0x76, 0xA9, 0x14]) + hashlib.sha256(b'pkh%d' % i).digest()[:20] + bytes([0x88, 0xAC])


def is_witness_program(s):
    return 4 <= len(s) <= 42 and (s[0] == 0 or 0x51 <= s[0] <= 0x60) and 2 <= s[1] <= 40 and s[1] + 2 == len(s)


def parse_pushes(s):
    out = []
    i = 0
    while i < len(s):
        op = s[i]
        i += 1
        if 1 <= op <= 75:
            if i + op > len(s):
                return None
            out.append(('push', s[i:i + op]))
            i += op
        else:
            out.append(('op', op))
    return out


def is_pubkey(d):
    return (len(d) == 33 and d[0] in (2, 3)) or (len(d) == 65 and d[0] == 4)


def exposed_at_rest(s):
    if is_witness_program(s):
        return False
    p = parse_pushes(s)
    if not p:
        return False
    if len(p) == 2 and p[0][0] == 'push' and is_pubkey(p[0][1]) and p[1] == ('op', 0xAC):
        return True
    if len(p) >= 4 and p[-1] == ('op', 0xAE) and p[0][0] == 'op' and p[-2][0] == 'op':
        m, n = p[0][1] - 0x50, p[-2][1] - 0x50
        keys = p[1:-2]
        if 1 <= m <= n <= 16 and len(keys) == n and all(k[0] == 'push' and is_pubkey(k[1]) for k in keys):
            return True
    return False


def txid(tx):
    return hashlib.sha256(repr(tx).encode()).hexdigest()


def tx_terms(tx, view):
    ins = [view[o] for o in tx[0]]
    tagged_spks = {c[1] for c in ins if c[2]}
    tin = sum(c[0] for c in ins if c[2])
    tout = sum(v for v, s in tx[1] if s in tagged_spks)
    vin = sum(c[0] for c in ins)
    vout = sum(v for v, _ in tx[1])
    return tagged_spks, tin, tout, vin, vout


def apply_tx(view, tx, height):
    tagged_spks, tin, tout, _, _ = tx_terms(tx, view)
    for o in tx[0]:
        del view[o]
    t = txid(tx)
    for n, (v, s) in enumerate(tx[1]):
        tag = exposed_at_rest(s) if height < ACT else (s in tagged_spks)
        view[(t, n)] = (v, s, tag)
    return tin - tout


def connect(view, txs, height, mode):
    view = dict(view)
    total = 0
    for tx in txs:
        if len(set(tx[0])) != len(tx[0]) or any(o not in view for o in tx[0]):
            return None, 'missing-or-duplicate-input'
        _, _, _, vin, vout = tx_terms(tx, view)
        if vout > vin or any(v < 0 for v, _ in tx[1]):
            return None, 'value'
        raw = apply_tx(view, tx, height)
        total += max(0, raw) if mode == 'R5' else raw
    if total > CAP:
        return None, 'cap'
    return view, 'ok'


def genesis(coins):
    return {('g%d' % i, 0): (v, s, exposed_at_rest(s)) for i, (v, s) in enumerate(coins)}


def tagged_supply(view):
    return sum(c[0] for c in view.values() if c[2])


def test_classifier():
    cases = {
        'p2pk_compressed': (p2pk(1), True),
        'p2pk_uncompressed': (p2pk_u(1), True),
        'bare_1of2': (bare_ms(1, [1, 2]), True),
        'bare_2of3': (bare_ms(2, [1, 2, 3]), True),
        'p2tr': (p2tr(1), False),
        'p2wpkh': (p2wpkh(1), False),
        'p2pkh': (p2pkh(1), False),
    }
    out = {}
    for name, (s, expected) in cases.items():
        got = exposed_at_rest(s)
        out[name] = got
        check('classifier_' + name, got == expected, {'got': got})
    return out


def test_v1():
    view = genesis([(COIN, p2pk(200 + i)) for i in range(5)])
    txs = [((('g%d' % i, 0),), ((COIN - 1000, p2tr(i)),), i) for i in range(5)]
    one = connect(view, txs[:1], ACT, 'R5')[1]
    five = connect(view, txs, ACT, 'R5')[1]
    check('v1_single_script_1BTC_valid', one == 'ok', one)
    check('v1_five_scripts_rejected', five == 'cap', five)
    return {'one_script': one, 'five_scripts': five}


def test_v2():
    a = p2pk(300)
    view = genesis([(50 * COIN, a), (49 * COIN, p2wpkh(300))])
    tx1 = ((('g1', 0),), ((49 * COIN, a),), 1)
    t1 = txid(tx1)
    tx2_out = ((('g0', 0), (t1, 0)), ((50 * COIN, p2tr(300)), (49 * COIN - 1000, p2wpkh(301))), 2)
    tx2_back = ((('g0', 0), (t1, 0)), ((49 * COIN, a), (50 * COIN - 1000, p2tr(300))), 3)
    out_res = connect(view, [tx1, tx2_out], ACT, 'R5')[1]
    nv, back_res = connect(view, [tx1, tx2_back], ACT, 'R5')
    absorbed = nv is not None and nv[(txid(tx2_back), 0)][2]
    check('v2_float_moved_on_rejected', out_res == 'cap', out_res)
    check('v2_float_returned_valid', back_res == 'ok', back_res)
    check('v2_float_absorbed_into_tag', absorbed)
    return {'float_moved_on': out_res, 'float_returned': back_res, 'float_absorbed_into_tag': absorbed}


def test_float_swap():
    a, b, f = p2pk(400), p2pk(401), p2wpkh(400)
    thief = p2tr(400)
    view = genesis([(COIN, a), (50 * COIN, b), (49 * COIN, f)])
    park = ((('g0', 0), ('g2', 0)), ((50 * COIN, a),), 10)
    drain = ((('g1', 0),), ((50 * COIN - 1000, thief),), 11)
    single = ((('g0', 0), ('g2', 0), ('g1', 0)), ((50 * COIN, a), (50 * COIN - 1000, thief)), 12)
    before = tagged_supply(view)
    res = {}
    for label, txs in (('two_tx', [park, drain]), ('single_tx', [single])):
        for mode in ('R5', 'V3'):
            nv, why = connect(view, txs, ACT, mode)
            ent = {'result': why}
            if nv is not None:
                ent['tagged_supply_drop_sat'] = before - tagged_supply(nv)
                liquid = sum(c[0] for c in nv.values() if (not c[2]) and c[1] == thief)
                ent['thief_liquid_gain_sat'] = liquid - 49 * COIN
            res[label + '_' + mode] = ent
    check('swap_two_tx_R5_rejected', res['two_tx_R5']['result'] == 'cap')
    check('swap_two_tx_V3_valid', res['two_tx_V3']['result'] == 'ok')
    check('swap_single_tx_R5_valid', res['single_tx_R5']['result'] == 'ok')
    check('swap_single_tx_V3_valid', res['single_tx_V3']['result'] == 'ok')
    drops = {k: v.get('tagged_supply_drop_sat') for k, v in res.items() if v['result'] == 'ok'}
    check('swap_tagged_drop_is_1BTC_everywhere', all(d == COIN for d in drops.values()), drops)
    gains = {k: v.get('thief_liquid_gain_sat') for k, v in res.items() if v['result'] == 'ok'}
    check('swap_thief_liquid_gain_below_cap', all(g <= CAP for g in gains.values()), gains)
    alone = connect(view, [drain], ACT, 'V3')[1]
    check('v3_trim_parking_tx_invalidates_block', alone == 'cap', alone)
    r5_subsets = [connect(view, s, ACT, 'R5')[1] for s in ([park], [])]
    check('r5_subsets_of_swap_valid', all(r == 'ok' for r in r5_subsets), r5_subsets)
    res['v3_after_trimming_parking_tx'] = alone
    return res


def fuzz_block(rng, b):
    coins = [(rng.randint(1, 40) * UNIT, p2pk(1000 + i)) for i in range(5)]
    coins += [(rng.randint(1, 40) * UNIT, p2wpkh(1000 + i)) for i in range(3)]
    view = genesis(coins)
    cur = dict(view)
    txs = []
    for k in range(rng.randint(2, 6)):
        avail = list(cur.keys())
        ins = tuple(rng.sample(avail, min(len(avail), rng.randint(1, 3))))
        vin = sum(cur[o][0] for o in ins)
        fee = min(vin, rng.randint(0, 2000))
        rem = vin - fee
        nout = rng.randint(1, 3)
        cuts = sorted(rng.randint(0, rem) for _ in range(nout - 1))
        parts = [hi - lo for lo, hi in zip([0] + cuts, cuts + [rem])]
        spks = [cur[o][1] for o in ins]
        outs = []
        for p in parts:
            r = rng.random()
            if r < 0.55:
                s = rng.choice(spks)
            elif r < 0.65:
                s = p2pk(1000 + rng.randrange(5))
            else:
                s = p2tr(rng.randrange(1 << 30))
            outs.append((p, s))
        tx = (ins, tuple(outs), (b, k))
        apply_tx(cur, tx, ACT)
        txs.append(tx)
    return view, txs


def closure_remove(txs, j):
    removed = {txid(txs[j])}
    keep = []
    for k, tx in enumerate(txs):
        if k == j:
            continue
        if any(o[0] in removed for o in tx[0]):
            removed.add(txid(tx))
            continue
        keep.append(tx)
    return keep


def test_fuzz(n=12000):
    rng = random.Random(0x04010005)
    st = {'blocks': n, 'r5_valid': 0, 'v3_valid': 0, 'r5_blocks_with_closure_failure': 0,
          'v3_blocks_with_closure_failure': 0, 'r5_valid_but_v3_invalid': 0, 'tagged_drop_above_cap': 0}
    for b in range(n):
        view, txs = fuzz_block(rng, b)
        before = tagged_supply(view)
        ok = {}
        for mode in ('R5', 'V3'):
            nv, _ = connect(view, txs, ACT, mode)
            ok[mode] = nv is not None
            if nv is None:
                continue
            st[mode.lower() + '_valid'] += 1
            if before - tagged_supply(nv) > CAP:
                st['tagged_drop_above_cap'] += 1
            if any(connect(view, closure_remove(txs, j), ACT, mode)[0] is None for j in range(len(txs))):
                st[mode.lower() + '_blocks_with_closure_failure'] += 1
        if ok['R5'] and not ok['V3']:
            st['r5_valid_but_v3_invalid'] += 1
    check('fuzz_enough_r5_valid_blocks', st['r5_valid'] >= 200, st['r5_valid'])
    check('fuzz_r5_downward_closed', st['r5_blocks_with_closure_failure'] == 0, st)
    check('fuzz_r5_valid_implies_v3_valid', st['r5_valid_but_v3_invalid'] == 0, st)
    check('fuzz_tagged_drop_within_cap', st['tagged_drop_above_cap'] == 0, st)
    return st


def test_template(instances=200, n=14, cap_w=300):
    rng = random.Random(0x7E3)
    naive_invalid = 0
    ratios = []
    equal = 0
    for _ in range(instances):
        items = []
        for _i in range(n):
            w = rng.randint(5, 60)
            if rng.random() < 0.5:
                items.append((w * rng.randint(5, 50), w, rng.randint(2, 20) * UNIT))
            else:
                items.append((w * rng.randint(1, 20), w, 0))
        order = sorted(range(n), key=lambda i: (-items[i][0] / items[i][1], i))

        def greedy(flow_aware):
            tw = tf = tfee = 0
            for i in order:
                fee, w, f = items[i]
                if tw + w > cap_w:
                    continue
                if flow_aware and tf + f > CAP:
                    continue
                tw += w
                tf += f
                tfee += fee
            return tfee, tf

        _, naive_flow = greedy(False)
        aware_fee, aware_flow = greedy(True)
        if naive_flow > CAP:
            naive_invalid += 1
        check('template_flow_aware_valid', aware_flow <= CAP)
        size = 1 << n
        sw = [0] * size
        sf = [0] * size
        sfee = [0] * size
        best = 0
        for m in range(1, size):
            low = m & -m
            i = low.bit_length() - 1
            p = m ^ low
            sw[m] = sw[p] + items[i][1]
            sf[m] = sf[p] + items[i][2]
            sfee[m] = sfee[p] + items[i][0]
            if sw[m] <= cap_w and sf[m] <= CAP and sfee[m] > best:
                best = sfee[m]
        check('template_optimum_ge_greedy', best >= aware_fee)
        ratios.append(aware_fee / best)
        if aware_fee == best:
            equal += 1
    check('template_weight_only_greedy_sometimes_invalid', naive_invalid > 0, naive_invalid)
    return {'instances': instances, 'txs_per_instance': n, 'weight_capacity_units': cap_w,
            'weight_only_greedy_invalid_instances': naive_invalid,
            'flow_aware_fee_over_optimum_mean': round(sum(ratios) / len(ratios), 4),
            'flow_aware_fee_over_optimum_min': round(min(ratios), 4),
            'flow_aware_equals_optimum': equal}


def z3_queries():
    n = 4
    out = {}

    def mkvars(p):
        tin = [Int(f'{p}_tin{i}') for i in range(n)]
        tout = [Int(f'{p}_tout{i}') for i in range(n)]
        base = [And(x >= 0, x <= 100 * COIN) for x in tin + tout]
        return tin, tout, base

    def contrib(tin, tout, i, floored):
        d = tin[i] - tout[i]
        return If(d > 0, d, 0) if floored else d

    def total(tin, tout, sel, floored):
        return Sum([If(sel[i], contrib(tin, tout, i, floored), 0) for i in range(n)])

    for mode, fl in (('v3', False), ('r5', True)):
        tin, tout, base = mkvars(mode + 'd')
        inc = [Bool(f'{mode}d_inc{i}') for i in range(n)]
        s = Solver()
        s.add(base)
        s.add(total(tin, tout, inc, fl) <= CAP)
        s.add(total(tin, tout, inc, False) > CAP)
        out[mode + '_valid_and_tagged_supply_drop_above_cap'] = str(s.check())

        tin, tout, base = mkvars(mode + 'm')
        inc = [Bool(f'{mode}m_inc{i}') for i in range(n)]
        sub = [Bool(f'{mode}m_sub{i}') for i in range(n)]
        s = Solver()
        s.add(base)
        s.add(total(tin, tout, inc, fl) <= CAP)
        s.add([Implies(sub[i], inc[i]) for i in range(n)])
        s.add(total(tin, tout, sub, fl) > CAP)
        out[mode + '_valid_block_has_invalid_subset'] = str(s.check())

        tin, tout, base = mkvars(mode + 't')
        inc = [Bool(f'{mode}t_inc{i}') for i in range(n)]
        s = Solver()
        s.add(base)
        s.add(total(tin, tout, inc, fl) <= CAP)
        s.add(Or([And(inc[i], tin[i] - tout[i] > CAP) for i in range(n)]))
        out[mode + '_valid_block_contains_tx_flow_above_cap'] = str(s.check())

    expected = {
        'v3_valid_and_tagged_supply_drop_above_cap': 'unsat',
        'r5_valid_and_tagged_supply_drop_above_cap': 'unsat',
        'v3_valid_block_has_invalid_subset': 'sat',
        'r5_valid_block_has_invalid_subset': 'unsat',
        'v3_valid_block_contains_tx_flow_above_cap': 'sat',
        'r5_valid_block_contains_tx_flow_above_cap': 'unsat',
    }
    for k, v in expected.items():
        check('z3_' + k, out.get(k) == v, out.get(k))
    out['z3_version'] = get_version_string()
    return out


def main():
    t0 = time.time()
    check('p2pk_input_WU_matches_turn96', P2PK_INPUT_WU == 456, P2PK_INPUT_WU)
    report = {'proposal': 'sit-bip-0401-exposed-key-rate-limit', 'revision': 'R5', 'rules': RULES,
              'cap_sat': CAP, 'p2pk_input_WU': P2PK_INPUT_WU}
    report['classifier'] = test_classifier()
    report['v1_distinct_scripts'] = test_v1()
    report['v2_float_chain'] = test_v2()
    report['float_swap'] = test_float_swap()
    report['downward_closure_fuzz'] = test_fuzz()
    report['template_selection'] = test_template()
    report['honest_drain_schedule'] = {
        str(s): {'blocks': -(-s * COIN // CAP), 'years': round(-(-s * COIN // CAP) / BLOCKS_PER_YEAR, 2)}
        for s in (50, 1000, 100_000, 1_000_000)}
    report['z3'] = z3_queries()
    report['checks'] = len(CHECKS)
    report['failures'] = FAILURES
    report['elapsed_s'] = round(time.time() - t0, 2)
    report['scope'] = ('Python consensus model with synthetic scripts; P2PK and bare-multisig classifier only. '
                       'No bitcoind patch. Z3 subsets are arbitrary; the float-swap fixture is the topology-respecting V3 counterexample.')
    print(json.dumps(report, indent=1, sort_keys=True))
    if FAILURES:
        print('FAIL SIT-BIP-0401 R5: %d of %d checks failed' % (len(FAILURES), len(CHECKS)))
        sys.exit(1)
    print('PASS SIT-BIP-0401 R5: canonical rules, float swap drops 1 BTC under V3 and R5, R5 downward closed, flow-aware template valid, Z3')


if __name__ == '__main__':
    main()

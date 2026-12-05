#!/usr/bin/env python3
'''SIT-BIP-0401 R4: credit scope for the Hourglass withdrawal cap.

Rule text (fills the undefined credit clause in R2 and restates R3):
  T1 (tag inheritance, from R2): an output of transaction tx carries the hourglass
     tag iff its scriptPubKey is byte-identical to the scriptPubKey of at least one
     tagged input of the same tx. No other output is tagged after activation.
  T2 (credit scope): the only outputs credited against the cap are the outputs
     that T1 tags. Outputs of other transactions, in the same block or not, earn
     no credit.
  T3 (flow): flow(tx) = max(0, tagged input value - tagged output value).
  T4 (block cap): a block is invalid if the sum of flow(tx) exceeds CAP.

Red-Team Turn 93 readings, modeled for comparison:
  V1  per-script net decrease within each tx, capped per script per block.
  V2  per-script decrease credited by any block output paying that script.
  V3  one aggregate meter: sum tagged in - sum tagged out <= CAP, no per-tx floor.
R4 equals V3 plus a per-transaction zero floor. Without the floor, a thief who
controls tagged script A can co-spend an untagged float into A (T1 tags it),
creating negative flow that pays for draining tagged script B in the same block.
'''
import json
import random
import sys
import time

import z3

COIN = 100_000_000
CAP = COIN
CHECKS = []


def check(name, cond):
    CHECKS.append((name, bool(cond)))
    return bool(cond)


def p2pk_input_wu(sig_with_hashtype):
    # outpoint 36 + scriptSig CompactSize 1 + (push opcode 1 + sig) + nSequence 4, all non-witness
    return 4 * (36 + 1 + (1 + sig_with_hashtype) + 4)


def apply_tx(utxo, txid, inputs, outputs):
    ins = []
    for op in inputs:
        if op not in utxo:
            raise ValueError('missing input ' + repr(op))
        ins.append(utxo.pop(op))
    if sum(v for _, v in outputs) > sum(c[1] for c in ins):
        raise ValueError('outputs exceed inputs in ' + txid)
    tagged_scripts = {c[0] for c in ins if c[2]}
    outs = []
    for n, (spk, value) in enumerate(outputs):
        coin = (spk, value, spk in tagged_scripts)
        utxo[(txid, n)] = coin
        outs.append(coin)
    return (ins, outs)


def measure(recs):
    r4 = 0
    v3 = 0
    v1 = {}
    v2_in = {}
    v2_out = {}
    for ins, outs in recs:
        tin = sum(c[1] for c in ins if c[2])
        tout = sum(c[1] for c in outs if c[2])
        r4 += max(0, tin - tout)
        v3 += tin - tout
        per = {}
        for spk, value, tagged in ins:
            if tagged:
                per[spk] = per.get(spk, 0) + value
                v2_in[spk] = v2_in.get(spk, 0) + value
        for spk, value, _ in outs:
            v2_out[spk] = v2_out.get(spk, 0) + value
            if spk in per:
                per[spk] -= value
        for spk, d in per.items():
            v1[spk] = v1.get(spk, 0) + max(0, d)
    v2 = {s: v2_in[s] - v2_out.get(s, 0) for s in v2_in}
    return {
        'r4_flow_sat': r4,
        'r4_valid': r4 <= CAP,
        'v3_drop_sat': v3,
        'v3_valid': v3 <= CAP,
        'v1_max_sat': max(v1.values(), default=0),
        'v1_valid': all(x <= CAP for x in v1.values()),
        'v2_max_sat': max(v2.values(), default=0),
        'v2_valid': all(x <= CAP for x in v2.values()),
    }


def run_block(utxo, txs):
    return measure([apply_tx(utxo, tid, i, o) for tid, i, o in txs])


def s_parallel(n=8770):
    utxo = {('pre', i): ('P2PK' + str(i), COIN, True) for i in range(n)}
    txs = [('x' + str(i), [('pre', i)], [('THIEF', COIN)]) for i in range(n)]
    return run_block(utxo, txs)


def s_float_chain(k=3544):
    utxo = {('pre', i): ('S' + str(i), 50 * COIN, True) for i in range(k)}
    utxo[('float', 0)] = ('THIEF', 49 * COIN, False)
    txs = [('f', [('float', 0)], [('S0', 49 * COIN)])]
    prev = ('f', 0)
    for i in range(k):
        nxt = 'S' + str(i + 1) if i + 1 < k else 'THIEF'
        tid = 'c' + str(i)
        txs.append((tid, [('pre', i), prev], [('THIEF_OUT', 50 * COIN), (nxt, 49 * COIN)]))
        prev = (tid, 1)
    m = run_block(utxo, txs)
    m['victims'] = k
    m['released_BTC'] = 50 * k
    return m


def s_float_swap():
    utxo = {
        ('a', 0): ('A', COIN, True),
        ('b', 0): ('B', 50 * COIN, True),
        ('f', 0): ('THIEF', 49 * COIN, False),
    }
    txs = [
        ('t1', [('a', 0), ('f', 0)], [('A', 50 * COIN)]),
        ('t2', [('b', 0)], [('THIEF_OUT', 50 * COIN)]),
    ]
    m = run_block(utxo, txs)
    m['float_absorbed_into_tag'] = utxo[('t1', 0)][2]
    m['released_to_thief_BTC'] = utxo[('t2', 0)][1] // COIN
    return m


def s_pooling():
    utxo = {('a', 0): ('A', COIN, True), ('b', 0): ('B', 50 * COIN, True)}
    m = run_block(utxo, [('p', [('a', 0), ('b', 0)], [('A', 51 * COIN)])])
    m['output_tagged'] = utxo[('p', 0)][2]
    return m


def drain_blocks(values):
    utxo = {('w', i): ('W', v, True) for i, v in enumerate(values)}
    blocks = 0
    while True:
        ops = [op for op, c in utxo.items() if c[0] == 'W']
        if not ops:
            return blocks
        bal = sum(utxo[op][1] for op in ops)
        pay = min(CAP, bal)
        outs = [('PAYEE', pay)] + ([('W', bal - pay)] if bal > pay else [])
        m = run_block(utxo, [('d' + str(blocks), ops, outs)])
        if not (m['r4_valid'] and m['r4_flow_sat'] == pay):
            raise RuntimeError('honest drain block rejected')
        blocks += 1


def s_overpay():
    utxo = {('w', 0): ('W', 2 * COIN, True)}
    return run_block(utxo, [('o', [('w', 0)], [('PAYEE', COIN + 1), ('W', COIN - 1)])])


def fuzz(trials, seed=401):
    rng = random.Random(seed)
    scripts = ['S0', 'S1', 'S2', 'S3', 'U0', 'U1']
    bad = 0
    v3_only = 0
    r4_valid_blocks = 0
    for t in range(trials):
        utxo = {}
        for i in range(rng.randint(2, 6)):
            spk = rng.choice(scripts)
            tagged = spk.startswith('S') and rng.random() < 0.8
            utxo[('p', i)] = (spk, rng.randint(1, 300) * (COIN // 100), tagged)
        before = sum(c[1] for c in utxo.values() if c[2])
        recs = []
        for j in range(rng.randint(1, 4)):
            pool = list(utxo)
            ops = rng.sample(pool, rng.randint(1, min(3, len(pool))))
            total = sum(utxo[o][1] for o in ops)
            in_spk = [utxo[o][0] for o in ops]
            n_out = rng.randint(1, 3)
            cuts = sorted(rng.sample(range(1, total), n_out - 1)) if total > n_out else []
            bounds = [0] + cuts + [total]
            outs = [(rng.choice(scripts + in_spk), bounds[k + 1] - bounds[k]) for k in range(len(bounds) - 1)]
            recs.append(apply_tx(utxo, 'z' + str(t) + '_' + str(j), ops, outs))
        m = measure(recs)
        after = sum(c[1] for c in utxo.values() if c[2])
        if before - after != m['v3_drop_sat']:
            bad += 1
        if m['r4_flow_sat'] < max(0, m['v3_drop_sat']):
            bad += 1
        if m['r4_valid'] and not m['v3_valid']:
            bad += 1
        if m['r4_valid']:
            r4_valid_blocks += 1
        if m['v3_valid'] and not m['r4_valid']:
            v3_only += 1
    return {'blocks': trials, 'invariant_violations': bad, 'r4_valid_blocks': r4_valid_blocks, 'v3_valid_r4_invalid_blocks': v3_only}


def z3_queries():
    tin = [z3.Int('tin' + str(j)) for j in range(2)]
    tout = [z3.Int('tout' + str(j)) for j in range(2)]
    u = [z3.Int('u' + str(j)) for j in range(2)]
    base = []
    for j in range(2):
        base += [tin[j] >= 0, tout[j] >= 0, u[j] >= 0, tout[j] <= tin[j] + u[j]]
    flow = [z3.If(tin[j] - tout[j] > 0, tin[j] - tout[j], 0) for j in range(2)]
    r4_valid = flow[0] + flow[1] <= CAP
    drop = tin[0] + tin[1] - tout[0] - tout[1]
    v3_valid = drop <= CAP

    def q(*c):
        s = z3.Solver()
        s.add(*base)
        s.add(*c)
        return str(s.check())
    return {
        'r4_valid_and_tagged_supply_drop_above_cap': q(r4_valid, drop > CAP),
        'r4_valid_and_one_tx_releases_above_cap': q(r4_valid, z3.Or(tin[0] - tout[0] > CAP, tin[1] - tout[1] > CAP)),
        'r4_valid_and_v3_invalid': q(r4_valid, z3.Not(v3_valid)),
        'v3_valid_and_r4_invalid_float_swap': q(v3_valid, z3.Not(r4_valid)),
    }


def main():
    t0 = time.time()
    out = {}
    w72, w73 = p2pk_input_wu(72), p2pk_input_wu(73)
    check('P2PK input 456 WU with 72-byte sig+hashtype (Turn 85 figure)', w72 == 456)
    check('P2PK input 460 WU with 73-byte sig+hashtype', w73 == 460)
    out['p2pk_input_WU'] = {'sig72': w72, 'sig73': w73}

    m = s_parallel()
    check('V1 admits 8,770 distinct 1 BTC P2PK drains', m['v1_valid'])
    check('R4 rejects the parallel drain', (not m['r4_valid']) and m['r4_flow_sat'] == 8770 * COIN)
    out['turn85_parallel_p2pk'] = m

    m = s_float_chain()
    check('V2 admits the 3,544-victim float chain', m['v2_valid'] and m['v2_max_sat'] == COIN)
    check('R4 charges 50 BTC per victim and rejects', (not m['r4_valid']) and m['r4_flow_sat'] == 50 * 3544 * COIN)
    check('V3 also rejects the float chain', not m['v3_valid'])
    out['turn93_v2_float_chain'] = m

    m = s_float_swap()
    check('V3 admits float swap at exactly 1 BTC', m['v3_valid'] and m['v3_drop_sat'] == COIN)
    check('R4 rejects float swap (50 BTC flow)', (not m['r4_valid']) and m['r4_flow_sat'] == 50 * COIN)
    check('V1 and V2 reject float swap', (not m['v1_valid']) and (not m['v2_valid']))
    check('T1 tags the co-spent float', m['float_absorbed_into_tag'])
    out['v3_float_swap'] = m

    m = s_pooling()
    check('Same-tx cross-script pooling has zero flow and keeps the tag', m['r4_valid'] and m['r4_flow_sat'] == 0 and m['output_tagged'])
    out['same_tx_cross_script_pooling'] = m

    sched = {
        '50BTC': drain_blocks([50 * COIN]),
        '1+1BTC': drain_blocks([COIN, COIN]),
        '0.5+1.5BTC': drain_blocks([COIN // 2, 3 * COIN // 2]),
        'turn64_4999950000sat': drain_blocks([4_999_950_000]),
    }
    check('Wallet schedules equal ceil(balance/cap)', sched == {'50BTC': 50, '1+1BTC': 2, '0.5+1.5BTC': 2, 'turn64_4999950000sat': 50})
    out['wallet_blocks'] = sched
    m = s_overpay()
    check('Paying cap+1 sat from one tagged wallet is rejected', not m['r4_valid'])

    f = fuzz(20000)
    check('Fuzz: supply identity, r4 >= max(0,v3), r4-valid implies v3-valid', f['invariant_violations'] == 0)
    check('Fuzz: finds blocks V3 admits and R4 rejects', f['v3_valid_r4_invalid_blocks'] > 0)
    out['fuzz'] = f

    zq = z3_queries()
    expect = {
        'r4_valid_and_tagged_supply_drop_above_cap': 'unsat',
        'r4_valid_and_one_tx_releases_above_cap': 'unsat',
        'r4_valid_and_v3_invalid': 'unsat',
        'v3_valid_and_r4_invalid_float_swap': 'sat',
    }
    for k, v in expect.items():
        check('Z3 ' + k + ' == ' + v, zq[k] == v)
    out['z3'] = zq
    out['z3_version'] = z3.get_version_string()

    failures = [n for n, ok in CHECKS if not ok]
    out['checks'] = len(CHECKS)
    out['failures'] = failures
    out['elapsed_s'] = round(time.time() - t0, 2)
    out['scope'] = 'Python consensus model of R2 tag inheritance plus R4 credit scope. Synthetic scripts, no signatures, no bitcoind patch. Fee-free transactions. The hourglass bit still needs a UTXO-format change in Bitcoin Core.'
    print(json.dumps(out, indent=1, sort_keys=True))
    if failures:
        print('FAIL ' + '; '.join(failures))
        sys.exit(1)
    print('PASS SIT-BIP-0401 R4: same-tx credit scope, per-tx floor, V1/V2/V3 drains rejected, wallet schedules unchanged, fuzz, Z3')


if __name__ == '__main__':
    main()

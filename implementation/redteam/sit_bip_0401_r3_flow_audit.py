#!/usr/bin/env python3
# Red-Team audit of SIT-BIP-0401 R3 (Turn 92): does a block-wide, per-transaction
# floored net-flow cap close the Turn 93 credit-scope attacks?
# V1 = per-script credit inside each transaction, per-script cap (Turn 85 reading B)
# V2 = per-script credit from any block output, per-script cap (Turn 93 float attack)
# V3 = unfloored block meter: sum tagged in - sum tagged out <= cap (Turn 93 proposal)
# R3 = sum over txs of max(0, tagged in - value paid to scripts of tagged inputs) <= cap
# Tag rule (R2): an output is tagged iff its script equals the script of a tagged input
# of the same transaction.
import json
import random
import sys

import z3

COIN = 100_000_000
CAP = COIN
QUARTER = COIN // 4
MAX_BLOCK_WU = 4_000_000
CORE_RESERVED_WU = 4_000
TEMPLATE_WU = MAX_BLOCK_WU - CORE_RESERVED_WU
BLOCKS_PER_YEAR = 144 * 365
P2PK_SPK_B = 35
P2WPKH_SPK_B = 22
FLOAT = 49 * COIN
VICTIM = 50 * COIN
SUPPLY_PARAM_BTC = 1_720_000


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg)
        sys.exit(1)


def cs(n):
    return 1 if n < 0xfd else (3 if n <= 0xffff else 5)


def p2pk_input_wu(sig_with_hashtype_b=72):
    script_sig_b = 1 + sig_with_hashtype_b
    return 4 * (36 + cs(script_sig_b) + script_sig_b + 4)


def out_wu(spk_b):
    return 4 * (8 + cs(spk_b) + spk_b)


def tx_wu(n_p2pk_in, out_spks):
    base = 4 * (4 + cs(n_p2pk_in) + cs(len(out_spks)) + 4)
    return base + n_p2pk_in * p2pk_input_wu() + sum(out_wu(s) for s in out_spks)


def evaluate(utxo, block):
    view = dict(utxo)
    tagged_before = sum(c[1] for c in utxo.values() if c[2])
    r3_flow = 0
    v3_in = 0
    v3_out = 0
    v1_net = {}
    v2_in = {}
    v2_credit = {}
    tx_flows = []
    for txi, (ins, outs) in enumerate(block):
        coins = []
        for op in ins:
            require(op in view, f'missing input {op}')
            coins.append(view.pop(op))
        require(sum(v for _, v in outs) <= sum(c[1] for c in coins), 'outputs exceed inputs')
        s_in = {}
        for script, value, tagged in coins:
            if tagged:
                s_in[script] = s_in.get(script, 0) + value
        t_in = sum(s_in.values())
        credited = 0
        s_out = {}
        new = []
        for script, value in outs:
            tag = script in s_in
            new.append((script, value, tag))
            if tag:
                credited += value
                s_out[script] = s_out.get(script, 0) + value
            v2_credit[script] = v2_credit.get(script, 0) + value
        t_out = sum(c[1] for c in new if c[2])
        require(credited == t_out, 'R3 credit must equal R2-tagged output value')
        flow = max(0, t_in - credited)
        tx_flows.append(flow)
        r3_flow += flow
        v3_in += t_in
        v3_out += t_out
        for script, value in s_in.items():
            v1_net[script] = v1_net.get(script, 0) + value - s_out.get(script, 0)
            v2_in[script] = v2_in.get(script, 0) + value
        for k, c in enumerate(new):
            view[('b', txi, k)] = c
    tagged_after = sum(c[1] for c in view.values() if c[2])
    return {
        'drop': tagged_before - tagged_after,
        'r3_flow': r3_flow,
        'r3_ok': r3_flow <= CAP,
        'v3_net': v3_in - v3_out,
        'v3_ok': v3_in - v3_out <= CAP,
        'v1_ok': all(max(0, x) <= CAP for x in v1_net.values()),
        'v2_ok': all(max(0, v - v2_credit.get(s, 0)) <= CAP for s, v in v2_in.items()),
        'tx_flows': tx_flows,
    }


def scenario_parallel():
    n = TEMPLATE_WU // p2pk_input_wu()
    while tx_wu(n, [P2WPKH_SPK_B]) > TEMPLATE_WU:
        n -= 1
    utxo = {('v', i): (f'pk{i}', COIN, True) for i in range(n)}
    block = [(list(utxo.keys()), [('thief', n * COIN)])]
    return n, tx_wu(n, [P2WPKH_SPK_B]), evaluate(utxo, block)


def scenario_float_chain():
    tx0 = tx_wu(1, [P2PK_SPK_B])
    step = tx_wu(2, [P2PK_SPK_B, P2WPKH_SPK_B])
    n = (TEMPLATE_WU - tx0) // step
    utxo = {('f', 0): ('thief_float', FLOAT, False)}
    for k in range(n):
        utxo[('v', k)] = (f'v{k}', VICTIM, True)
    block = [([('f', 0)], [('v0', FLOAT)])]
    for k in range(n):
        nxt = f'v{k + 1}' if k + 1 < n else 'thief_end'
        block.append(([('v', k), ('b', k, 0)], [(nxt, FLOAT), ('thief', VICTIM)]))
    return n, tx0 + n * step, step, evaluate(utxo, block)


def scenario_small():
    out = {}
    utxo = {('v', 0): ('S', VICTIM, True)}
    block = [([('v', 0)], [('S', FLOAT), ('thief', COIN)]), ([('b', 0, 0)], [('thief', FLOAT)])]
    out['same_block_chain'] = evaluate(utxo, block)
    utxo = {('o', 0): ('S1', COIN, True), ('v', 0): ('S2', 11 * COIN, True), ('u', 0): ('funder', 10 * COIN, False)}
    two = [([('o', 0), ('u', 0)], [('S1', 11 * COIN)]), ([('v', 0)], [('thief', 11 * COIN)])]
    one = [([('o', 0), ('v', 0), ('u', 0)], [('S1', 11 * COIN), ('thief', 11 * COIN)])]
    out['payin_two_tx'] = evaluate(utxo, two)
    out['payin_one_tx'] = evaluate(utxo, one)
    return out


def fuzz(n_blocks=20000, seed=0x0401):
    rng = random.Random(seed)
    scripts = ['s0', 's1', 's2', 's3', 's4']
    st = {'blocks': 0, 'r3_valid': 0, 'r3_valid_drop_above_cap': 0, 'r3_valid_v3_invalid': 0,
          'v3_valid_r3_invalid': 0, 'v1_valid_drop_above_cap': 0, 'v2_valid_drop_above_cap': 0,
          'v3_net_ne_drop': 0}
    for _ in range(n_blocks):
        utxo = {}
        vals = {}
        for j in range(rng.randint(1, 6)):
            c = (rng.choice(scripts), rng.randint(1, 16) * QUARTER, rng.random() < 0.6)
            utxo[('u', j)] = c
            vals[('u', j)] = c[1]
        avail = list(utxo.keys())
        block = []
        for txi in range(rng.randint(1, 4)):
            if not avail:
                break
            ins = rng.sample(avail, rng.randint(1, min(3, len(avail))))
            for op in ins:
                avail.remove(op)
            total_q = sum(vals[op] for op in ins) // QUARTER
            fee_q = rng.randint(0, min(1, total_q))
            rem = total_q - fee_q
            m = rng.randint(1, 3)
            cuts = sorted(rng.randint(0, rem) for _ in range(m - 1))
            parts = [b - a for a, b in zip([0] + cuts, cuts + [rem])]
            outs = [(rng.choice(scripts + ['thief']), q * QUARTER) for q in parts]
            block.append((ins, outs))
            for k, (_, v) in enumerate(outs):
                op = ('b', txi, k)
                vals[op] = v
                avail.append(op)
        r = evaluate(utxo, block)
        st['blocks'] += 1
        over = r['drop'] > CAP
        if r['v3_net'] != r['drop']:
            st['v3_net_ne_drop'] += 1
        if r['r3_ok']:
            st['r3_valid'] += 1
            if over:
                st['r3_valid_drop_above_cap'] += 1
            if not r['v3_ok']:
                st['r3_valid_v3_invalid'] += 1
        elif r['v3_ok']:
            st['v3_valid_r3_invalid'] += 1
        if r['v1_ok'] and over:
            st['v1_valid_drop_above_cap'] += 1
        if r['v2_ok'] and over:
            st['v2_valid_drop_above_cap'] += 1
    return st


def z3_queries(n=4):
    def run(extra):
        s = z3.Solver()
        p = [z3.Int(f'p{i}') for i in range(n + 1)]
        a = [z3.Int(f'a{i}') for i in range(n)]
        b = [z3.Int(f'b{i}') for i in range(n)]
        u = [z3.Int(f'u{i}') for i in range(n)]
        s.add(p[0] >= 0)
        for i in range(n):
            s.add(a[i] >= 0, b[i] >= 0, u[i] >= 0, a[i] <= p[i], b[i] <= a[i] + u[i],
                  z3.Implies(b[i] > 0, a[i] > 0), p[i + 1] == p[i] - a[i] + b[i])
        f = [z3.If(a[i] > b[i], a[i] - b[i], 0) for i in range(n)]
        ctx = {'a': a, 'b': b, 'u': u, 'n': n,
               'r3': z3.Sum(f) <= CAP,
               'v3': z3.Sum([a[i] - b[i] for i in range(n)]) <= CAP,
               'drop': p[0] - p[n]}
        s.add(*extra(ctx))
        return str(s.check())

    def v2(c):
        cr = [z3.Int(f'c{i}') for i in range(c['n'])]
        cons = []
        for i in range(c['n']):
            d = c['a'][i] - c['b'][i] - cr[i]
            cons += [cr[i] >= 0, cr[i] <= FLOAT, z3.If(d > 0, d, 0) <= CAP]
        return cons + [c['drop'] > 100 * COIN]

    def swap(c):
        v = [z3.Int(f'v{i}') for i in range(c['n'])]
        o = [z3.Int(f'o{i}') for i in range(c['n'])]
        cons = [c['r3'], z3.Sum(v) >= VICTIM, z3.Sum(c['u']) <= FLOAT]
        for i in range(c['n']):
            cons += [v[i] >= 0, o[i] >= 0, c['a'][i] == v[i] + o[i]]
        return cons

    return {
        'r3_valid_drop_above_cap': run(lambda c: [c['r3'], c['drop'] > CAP]),
        'r3_valid_v3_invalid': run(lambda c: [c['r3'], z3.Not(c['v3'])]),
        'v3_valid_r3_invalid': run(lambda c: [c['v3'], z3.Not(c['r3'])]),
        'v2_external_credit_drop_above_100btc': run(v2),
        'r3_valid_50btc_victim_spend_with_49btc_capital': run(swap),
    }


def main():
    require(p2pk_input_wu() == 456, 'P2PK input weight must be 456 WU')
    require(out_wu(P2PK_SPK_B) == 176 and out_wu(P2WPKH_SPK_B) == 124, 'output weights')
    n1, wu1, r1 = scenario_parallel()
    require(n1 == 8762 and wu1 <= TEMPLATE_WU, 'parallel drain count')
    require(r1['v1_ok'] and r1['v2_ok'] and not r1['r3_ok'] and r1['drop'] == n1 * COIN, 'parallel verdicts')
    n2, wu2, step, r2 = scenario_float_chain()
    over2 = sum(1 for f in r2['tx_flows'] if f > CAP)
    require(n2 == 3191 and wu2 <= TEMPLATE_WU, 'float chain count')
    require(r2['v2_ok'] and not r2['v1_ok'] and not r2['r3_ok'], 'float chain verdicts')
    require(r2['drop'] == n2 * VICTIM and over2 == n2, 'float chain drop and per-tx flows')
    sm = scenario_small()
    sb = sm['same_block_chain']
    require(sb['r3_flow'] == 50 * COIN and not sb['r3_ok'] and not sb['v3_ok'], 'same-block chain')
    t2 = sm['payin_two_tx']
    t1 = sm['payin_one_tx']
    require(not t2['r3_ok'] and t2['v3_ok'] and t2['drop'] == COIN, 'two-tx pay-in')
    require(t1['r3_ok'] and t1['drop'] == COIN and t1['r3_flow'] == COIN, 'one-tx swap')
    fz = fuzz()
    require(fz['r3_valid_drop_above_cap'] == 0, 'fuzz: R3-valid block dropped tagged supply above cap')
    require(fz['r3_valid_v3_invalid'] == 0, 'fuzz: R3 not stronger than V3')
    require(fz['v3_net_ne_drop'] == 0, 'fuzz: V3 meter differs from supply drop')
    require(fz['v3_valid_r3_invalid'] > 0, 'fuzz: expected strictness witnesses')
    zq = z3_queries()
    expect = {'r3_valid_drop_above_cap': 'unsat', 'r3_valid_v3_invalid': 'unsat',
              'v3_valid_r3_invalid': 'sat', 'v2_external_credit_drop_above_100btc': 'sat',
              'r3_valid_50btc_victim_spend_with_49btc_capital': 'sat'}
    for k, v in expect.items():
        require(zq[k] == v, f'z3 {k}: got {zq[k]}, expected {v}')
    report = {
        'weights_WU': {'p2pk_input': p2pk_input_wu(), 'p2pk_output': out_wu(P2PK_SPK_B),
                       'p2wpkh_output': out_wu(P2WPKH_SPK_B), 'template_budget': TEMPLATE_WU,
                       'float_chain_step': step},
        'V1_parallel_1BTC_scripts': {'inputs': n1, 'tx_WU': wu1, 'drained_BTC': n1,
                                     'v1_valid': r1['v1_ok'], 'r3_valid': r1['r3_ok']},
        'V2_float_chain': {'victims': n2, 'block_WU': wu2, 'drained_BTC': n2 * VICTIM // COIN,
                           'v2_valid': r2['v2_ok'], 'r3_valid': r2['r3_ok'],
                           'txs_with_flow_above_cap': over2},
        'same_block_chain_r3_flow_BTC': sb['r3_flow'] / COIN,
        'payin_10_drain_11': {'two_tx_r3_valid': t2['r3_ok'], 'two_tx_v3_valid': t2['v3_ok'],
                              'one_tx_r3_valid': t1['r3_ok'], 'tagged_drop_BTC': t1['drop'] / COIN},
        'fuzz': fz,
        'z3': {'queries': zq, 'z3_version': z3.get_version_string()},
        'liveness': {'cap_BTC_per_block': CAP // COIN, 'tagged_supply_param_BTC': SUPPLY_PARAM_BTC,
                     'years_to_drain': round(SUPPLY_PARAM_BTC / BLOCKS_PER_YEAR, 2),
                     'note': 'supply is an input parameter, not a measurement'},
        'scope': 'Independent Python model of R2 tagging and R3 flow. Legacy P2PK weights with 72-byte DER+hashtype signatures and compressed keys. No bitcoind patch.',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0401 R3 audit: P2PK weight 456 WU, V1/V2 drains priced, R3 rejects both, R3 implies tagged drop <= cap (fuzz + Z3)')


if __name__ == '__main__':
    main()

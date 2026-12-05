#!/usr/bin/env python3
# SIT-BIP-0401 R3: one H2 reading. A block may move at most CAP satoshis of net value
# out of coins carrying the R2 hourglass bit, summed over every transaction in the block.
#
# Rule text (consensus, height >= ACT):
#   R3.1 tag(o) for an output created below ACT is the R2 at-rest exposure predicate
#        (non-witness scriptPubKey pushing a 33-byte 02/03 or 65-byte 04 key).
#        Witness programs, including P2TR, are never tagged.
#   R3.2 For a transaction t at height >= ACT, let S(t) be the scriptPubKeys of its tagged
#        inputs, T(t) their total value, and C(t) the total value of outputs of t whose
#        scriptPubKey is in S(t). Those outputs are tagged; no other output at or above ACT is.
#   R3.3 flow(t) = max(0, T(t) - C(t)). The zero floor stops untagged value paid into a
#        tagged script from creating headroom for another transaction.
#   R3.4 A block is invalid if the sum of flow(t) over its transactions exceeds CAP.
#   R3.5 No rule reads script execution, spend path or signature content.
import json, sys, time, random
from collections import namedtuple, deque
import z3

COIN = 100_000_000
CAP = COIN
ACT = 1000
MAX_BLOCK_WEIGHT = 4_000_000
P2PK_INPUT_WU = 456
P2TR_KEYPATH_INPUT_WU = 230
TURN85_P2PK_DRAIN_INPUTS = 8770
TURN85_P2TR_INPUTS = 17388

Coin = namedtuple('Coin', 'value spk height tagged')
CHECKS = []
_TXN = [0]


def check(name, cond, **detail):
    CHECKS.append(dict(name=name, ok=bool(cond), **detail))
    return bool(cond)


def new_txid():
    _TXN[0] += 1
    return 'tx%08d' % _TXN[0]


def p2pk(i):
    return bytes([0x21, 0x02]) + i.to_bytes(32, 'big') + bytes([0xac])


def bare_multisig(i):
    return bytes([0x51, 0x21, 0x03]) + i.to_bytes(32, 'big') + bytes([0x51, 0xae])


def p2tr(i):
    return bytes([0x51, 0x20]) + i.to_bytes(32, 'big')


def p2wpkh(i):
    return bytes([0x00, 0x14]) + i.to_bytes(20, 'big')


def is_witness_program(spk):
    if len(spk) < 4 or len(spk) > 42:
        return False
    if not (spk[0] == 0 or 0x51 <= spk[0] <= 0x60):
        return False
    return 2 <= spk[1] <= 40 and spk[1] + 2 == len(spk)


def pushes(spk):
    i, out = 0, []
    while i < len(spk):
        op = spk[i]
        i += 1
        if 1 <= op <= 75:
            n = op
        elif op == 76:
            if i + 1 > len(spk):
                break
            n = spk[i]
            i += 1
        elif op == 77:
            if i + 2 > len(spk):
                break
            n = int.from_bytes(spk[i:i + 2], 'little')
            i += 2
        elif op == 78:
            if i + 4 > len(spk):
                break
            n = int.from_bytes(spk[i:i + 4], 'little')
            i += 4
        else:
            continue
        if i + n > len(spk):
            break
        out.append(spk[i:i + n])
        i += n
    return out


def exposes_key_at_rest(spk):
    if is_witness_program(spk):
        return False
    return any((len(p) == 33 and p[0] in (2, 3)) or (len(p) == 65 and p[0] == 4) for p in pushes(spk))


def fund(utxo, spk, value, height):
    op = (new_txid(), 0)
    utxo[op] = Coin(value, spk, height, exposes_key_at_rest(spk) if height < ACT else False)
    return op


def apply_block(utxo, height, txs, rule='R3', clamp=True):
    u = dict(utxo)
    D = 0
    gross = 0
    per_script = {}
    tagged_inputs = 0
    for tx in txs:
        txid = tx.get('id') or new_txid()
        ins = []
        for o in tx['inputs']:
            if o not in u:
                return dict(ok=False, why='missing-input')
            ins.append(u.pop(o))
        if sum(v for v, _ in tx['outputs']) > sum(c.value for c in ins):
            return dict(ok=False, why='value-out-of-range')
        S = {c.spk for c in ins if c.tagged}
        T = sum(c.value for c in ins if c.tagged)
        C = sum(v for v, s in tx['outputs'] if s in S)
        D += max(0, T - C) if clamp else T - C
        gross += max(0, T - C)
        tagged_inputs += sum(1 for c in ins if c.tagged)
        for c in ins:
            if c.tagged:
                per_script[c.spk] = per_script.get(c.spk, 0) + c.value
        for n, (v, s) in enumerate(tx['outputs']):
            if s in S:
                per_script[s] = per_script.get(s, 0) - v
            tag = (s in S) if height >= ACT else exposes_key_at_rest(s)
            u[(txid, n)] = Coin(v, s, height, tag)
        tx['txid'] = txid
    worst_script = max([max(0, x) for x in per_script.values()] or [0])
    if rule == 'R3':
        ok = D <= CAP
    elif rule == 'per_script':
        ok = worst_script <= CAP
    elif rule == 'per_input':
        ok = tagged_inputs <= 1
    else:
        raise ValueError(rule)
    return dict(ok=ok, D=D, gross=gross, worst_script=worst_script, tagged_inputs=tagged_inputs, utxo=u)


def drain_block(n, mk, height_funded, value):
    u = {}
    ops = [fund(u, mk(i), value, height_funded) for i in range(n)]
    txs = [dict(inputs=[o], outputs=[(value, p2wpkh(1))]) for o in ops]
    return u, txs


def test_parallel_p2pk():
    n = TURN85_P2PK_DRAIN_INPUTS
    u, txs = drain_block(n, p2pk, ACT - 10, COIN)
    check('turn85 p2pk drain fits by weight', n * P2PK_INPUT_WU <= MAX_BLOCK_WEIGHT, wu=n * P2PK_INPUT_WU)
    ps = apply_block(u, ACT + 1, [dict(t) for t in txs], rule='per_script')
    r3 = apply_block(u, ACT + 1, [dict(t) for t in txs], rule='R3')
    one = apply_block(u, ACT + 1, [dict(txs[0])])
    two = apply_block(u, ACT + 1, [dict(txs[0]), dict(txs[1])])
    check('per-script reading admits the 8770 BTC block', ps['ok'] and ps['D'] == n * COIN)
    check('R3 rejects the 8770 BTC block', not r3['ok'] and r3['D'] == n * COIN)
    check('R3 admits one 1 BTC drain', one['ok'] and one['D'] == CAP)
    check('R3 rejects two 1 BTC drains', (not two['ok']) and two['D'] == 2 * CAP)
    return dict(inputs=n, block_WU=n * P2PK_INPUT_WU, per_script_valid=ps['ok'], per_script_flow_BTC=ps['D'] // COIN,
                r3_valid=r3['ok'], r3_max_flow_BTC=CAP // COIN)


def test_p2tr():
    n = TURN85_P2TR_INPUTS
    u, txs = drain_block(n, p2tr, ACT - 10, 50 * COIN)
    r3 = apply_block(u, ACT + 1, txs)
    check('p2tr coins untagged', not any(c.tagged for c in u.values()))
    check('R3 admits 17388 P2TR key-path spends', r3['ok'] and r3['D'] == 0)
    check('17388 P2TR inputs fit by weight', n * P2TR_KEYPATH_INPUT_WU <= MAX_BLOCK_WEIGHT)
    return dict(inputs=n, block_WU=n * P2TR_KEYPATH_INPUT_WU, r3_valid=r3['ok'], flow_sat=r3['D'])


def test_dust():
    u = {}
    legacy = fund(u, p2pk(77), 5 * COIN, ACT - 1)
    dust = [fund(u, bare_multisig(1000 + i), 546, ACT + 5) for i in range(200)]
    txs = [dict(inputs=[d], outputs=[(546, p2wpkh(2))]) for d in dust]
    txs.append(dict(inputs=[legacy], outputs=[(CAP - 1000, p2wpkh(3)), (4 * COIN, p2pk(77))]))
    r = apply_block(u, ACT + 10, txs)
    check('post-activation bare multisig untagged', not any(u[d].tagged for d in dust))
    check('legacy owner keeps full cap beside 200 dust spends', r['ok'] and r['D'] == CAP)
    return dict(dust_spends=200, legacy_flow_sat=r['D'], valid=r['ok'])


def test_change():
    u = {}
    spk = p2pk(50)
    op = fund(u, spk, 50 * COIN, ACT - 1)
    t1 = dict(inputs=[op], outputs=[(CAP - 1000, p2wpkh(4)), (49 * COIN, spk)])
    b1 = apply_block(u, ACT, [t1])
    check('block 1 withdrawal valid', b1['ok'] and b1['D'] == CAP)
    u1 = b1['utxo']
    change = (t1['txid'], 1)
    check('49 BTC change keeps tag', u1[change].tagged)
    full = apply_block(u1, ACT + 1, [dict(inputs=[change], outputs=[(49 * COIN, p2wpkh(5))])])
    capped = apply_block(u1, ACT + 1, [dict(inputs=[change], outputs=[(CAP - 1000, p2wpkh(5)), (48 * COIN, spk)])])
    check('block 2 full 49 BTC escape rejected', (not full['ok']) and full['D'] == 49 * COIN)
    check('block 2 capped withdrawal valid', capped['ok'] and capped['D'] == CAP)
    c1 = dict(id='chain1', inputs=[op], outputs=[(CAP - 1000, p2wpkh(4)), (49 * COIN, spk)])
    c2 = dict(id='chain2', inputs=[('chain1', 1)], outputs=[(49 * COIN, p2wpkh(6))])
    chained = apply_block(u, ACT, [c1, c2])
    check('same-block chained escape rejected', (not chained['ok']) and chained['D'] == 50 * COIN)
    return dict(height_only_leak_blocked=not full['ok'], chained_flow_sat=chained['D'], chained_valid=chained['ok'])


def test_negative_credit():
    u = {}
    a = fund(u, p2pk(60), COIN, ACT - 1)
    w = fund(u, p2wpkh(61), 10 * COIN, ACT + 3)
    b = fund(u, p2pk(62), 11 * COIN, ACT - 1)
    t1 = dict(inputs=[a, w], outputs=[(11 * COIN, p2pk(60))])
    t2 = dict(inputs=[b], outputs=[(11 * COIN, p2wpkh(63))])
    clamped = apply_block(u, ACT + 5, [dict(t1), dict(t2)])
    unclamped = apply_block(u, ACT + 5, [dict(t1), dict(t2)], clamp=False)
    check('zero-floored rule rejects 11 BTC drain behind a pay-in', (not clamped['ok']) and clamped['D'] == 11 * COIN)
    check('unfloored rule would admit it', unclamped['ok'] and unclamped['gross'] == 11 * COIN)
    return dict(floored_valid=clamped['ok'], unfloored_valid=unclamped['ok'], unfloored_gross_sat=unclamped['gross'])


def min_blocks_bfs(units, cap_units, rule):
    start = tuple(sorted(units))
    seen = {start: 0}
    q = deque([start])
    while q:
        s = q.popleft()
        d = seen[s]
        if not s:
            return d
        if rule == 'per_input':
            groups = [(i,) for i in range(len(s))]
        else:
            groups = [tuple(i for i in range(len(s)) if mask >> i & 1) for mask in range(1, 1 << len(s))]
        for g in groups:
            tot = sum(s[i] for i in g)
            rest = [s[i] for i in range(len(s)) if i not in g]
            for x in range(1, min(tot, cap_units) + 1):
                ns = tuple(sorted(rest + ([tot - x] if tot - x else [])))
                if ns not in seen:
                    seen[ns] = d + 1
                    q.append(ns)
    return None


def r3_schedule(values, fee=1000):
    u = {}
    ops = [fund(u, p2pk(2000 + i), v, ACT - 1) for i, v in enumerate(values)]
    back = u[ops[0]].spk
    h, blocks, dest = ACT, 0, 0
    while ops:
        S = sum(u[o].value for o in ops)
        out = min(S, CAP)
        outputs = [(out - fee, p2wpkh(8))]
        if S > out:
            outputs.append((S - out, back))
        tx = dict(inputs=list(ops), outputs=outputs)
        r = apply_block(u, h, [tx])
        if not r['ok']:
            return None
        u = r['utxo']
        dest += out - fee
        blocks += 1
        h += 1
        ops = [(tx['txid'], 1)] if S > out else []
    return blocks, dest


def test_wallets():
    rows = []
    for vals, units in (([COIN, COIN], (2, 2)), ([COIN // 2, 3 * COIN // 2], (1, 3)), ([50 * COIN], (100,))):
        pi = min_blocks_bfs(units, 2, 'per_input')
        r3 = min_blocks_bfs(units, 2, 'R3')
        sched = r3_schedule(vals)
        lower = -(-sum(vals) // CAP)
        rows.append(dict(utxos_sat=vals, per_input_blocks=pi, r3_blocks=r3,
                         r3_schedule_blocks=sched[0] if sched else None,
                         r3_destination_sat=sched[1] if sched else None, lower_bound_blocks=lower))
        check('R3 wallet %s meets ceil(balance/cap)' % vals, sched is not None and r3 == lower and sched[0] == lower)
    check('per-input reading reproduces Turn 81 (2,3,50)', [r['per_input_blocks'] for r in rows] == [2, 3, 50])
    check('R3 gives same-balance wallets equal blocks', rows[0]['r3_blocks'] == rows[1]['r3_blocks'] == 2)
    check('R3 reproduces Turn 64 destination', rows[2]['r3_destination_sat'] == 4_999_950_000)
    return rows


def test_greedy_miner():
    rng = random.Random(401)
    u = {}
    pool = []
    for i in range(300):
        tagged = rng.random() < 0.5
        spk = p2pk(50000 + i) if tagged else p2wpkh(50000 + i)
        v = rng.randint(100_000, 3 * COIN)
        op = fund(u, spk, v, ACT - 1)
        fee = rng.randint(200, 50_000)
        back = rng.randint(0, v - fee)
        outputs = [(v - fee - back, p2wpkh(9))]
        if back:
            outputs.append((back, spk))
        pool.append((fee, dict(inputs=[op], outputs=outputs), (v - back) if tagged else 0))
    pool.sort(key=lambda p: -p[0])
    D, chosen, skipped = 0, [], 0
    for fee, tx, flow in pool:
        if D + flow <= CAP:
            D += flow
            chosen.append(tx)
        else:
            skipped += 1
    r = apply_block(u, ACT + 1, chosen)
    check('greedy miner template valid', r['ok'] and r['D'] == D)
    return dict(candidates=300, included=len(chosen), skipped_for_cap=skipped, flow_sat=D)


def z3_queries():
    out = {}

    def pos(x):
        return z3.If(x > 0, x, 0)
    k = 6
    T = [z3.Int('T%d' % i) for i in range(k)]
    C = [z3.Int('C%d' % i) for i in range(k)]
    M0, M1 = z3.Int('M0'), z3.Int('M1')
    base = [x >= 0 for x in T + C] + [M0 >= z3.Sum(T), M1 == M0 - z3.Sum(T) + z3.Sum(C)]
    s = z3.Solver()
    s.add(base)
    s.add(z3.Sum([pos(T[i] - C[i]) for i in range(k)]) <= CAP)
    s.add(M0 - M1 > CAP)
    out['r3_tagged_mass_drop_above_cap'] = str(s.check())
    s = z3.Solver()
    s.add(base)
    s.add(z3.Sum([T[i] - C[i] for i in range(k)]) <= CAP)
    s.add(z3.Sum([pos(T[i] - C[i]) for i in range(k)]) > CAP)
    out['unfloored_gross_drain_above_cap'] = str(s.check())
    a, b = z3.Ints('na nb')
    s = z3.Solver()
    s.add(a >= 0, b >= 0, a <= CAP, b <= CAP, a + b > CAP)
    out['per_script_two_scripts_above_cap'] = str(s.check())
    for label, W in (('2BTC', 2 * COIN), ('50BTC', 50 * COIN)):
        need = -(-W // CAP)
        for kk in (need - 1, need):
            f = [z3.Int('f%d' % j) for j in range(kk)]
            s = z3.Solver()
            s.add([x >= 0 for x in f] + [x <= CAP for x in f])
            s.add(sum(f[1:], f[0]) == W)
            out['wallet_%s_drained_in_%d_blocks' % (label, kk)] = str(s.check())
    return out


def main():
    t0 = time.time()
    res = {}
    fc = dict(p2pk=exposes_key_at_rest(p2pk(1)), bare_multisig=exposes_key_at_rest(bare_multisig(1)),
              p2tr=exposes_key_at_rest(p2tr(1)), p2wpkh=exposes_key_at_rest(p2wpkh(1)))
    res['fixture_classifier'] = fc
    check('fixture classifier', fc == dict(p2pk=True, bare_multisig=True, p2tr=False, p2wpkh=False))
    res['turn85_parallel_p2pk'] = test_parallel_p2pk()
    res['turn85_p2tr_keypath'] = test_p2tr()
    res['turn80_post_activation_dust'] = test_dust()
    res['turn86_change_and_chain'] = test_change()
    res['negative_credit'] = test_negative_credit()
    res['turn81_wallets'] = test_wallets()
    res['greedy_miner'] = test_greedy_miner()
    res['z3'] = z3_queries()
    expected = {
        'r3_tagged_mass_drop_above_cap': 'unsat',
        'unfloored_gross_drain_above_cap': 'sat',
        'per_script_two_scripts_above_cap': 'sat',
        'wallet_2BTC_drained_in_1_blocks': 'unsat',
        'wallet_2BTC_drained_in_2_blocks': 'sat',
        'wallet_50BTC_drained_in_49_blocks': 'unsat',
        'wallet_50BTC_drained_in_50_blocks': 'sat',
    }
    for key, val in expected.items():
        check('z3 ' + key, res['z3'].get(key) == val, got=res['z3'].get(key))
    failures = [c for c in CHECKS if not c['ok']]
    res['checks'] = len(CHECKS)
    res['failures'] = failures
    res['z3_version'] = z3.get_version_string()
    res['elapsed_s'] = round(time.time() - t0, 2)
    res['scope'] = ('Python consensus model with synthetic scripts and the R2 at-rest classifier. No bitcoind patch. '
                    'Fees are part of flow. Taproot key-path theft is outside this BIP. '
                    'Owners and thieves of tagged coins compete for the cap by feerate.')
    print(json.dumps(res, indent=1, sort_keys=True))
    if failures:
        print('FAIL SIT-BIP-0401 R3: %d checks failed' % len(failures))
        sys.exit(1)
    print('PASS SIT-BIP-0401 R3: block-wide floored net-flow cap, per-script drain rejected, P2TR and dust untouched, change and chain leaks closed, wallets at ceil(balance/cap), greedy template valid, Z3')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''SIT-BIP-0401 revision 2: tag-scoped legacy withdrawal limit.

Answers Red-Team Turn 80. Consensus rules after activation height ACT:
  R1 exposure: a scriptPubKey is exposed iff it is NOT a witness program and
     some data push in it is a well-formed secp256k1 key encoding (33 B with
     prefix 02/03, or 65 B with prefix 04/06/07). Witness programs, including
     v1 P2TR, are never exposed under this BIP.
  R2 tag: each coin stores one hourglass bit, set at creation iff its
     scriptPubKey is exposed AND (it confirmed below ACT, OR its creating
     transaction spends a tagged coin with the byte-identical scriptPubKey).
  R3 cap: per block, the sum over transactions and tagged scriptPubKeys of
     max(0, tagged value spent - value paid to that byte-identical
     scriptPubKey in the same transaction) must be <= CAP (1 BTC).
  No rule reads script execution, signatures or OP_CHECKSIGPQ results.
  Deferred, not in this BIP: a Taproot key-path disable rule.
'''
import hashlib
import json
import random
import struct
import sys
import time

COIN = 100_000_000
CAP = COIN
ACT = 900_000
MAX_BLOCK_WEIGHT = 4_000_000
P2TR_KEYPATH_INPUT_WU = 230
OP_1, OP_2, OP_DROP = 0x51, 0x52, 0x75
OP_DUP, OP_HASH160, OP_EQUAL, OP_EQUALVERIFY = 0x76, 0xa9, 0x87, 0x88
OP_CHECKSIG, OP_CHECKMULTISIG = 0xac, 0xae

FAIL = []
CHECKS = {}


def expect(name, got, want):
    CHECKS[name] = got
    if got != want:
        FAIL.append(f'{name}: got {got!r}, want {want!r}')


def hb(tag, i=0):
    return hashlib.sha256(tag.encode() + i.to_bytes(8, 'little')).digest()


def key33(i):
    return bytes([2 + (hb('kp', i)[0] & 1)]) + hb('kx', i)


def key65(i, prefix=4):
    return bytes([prefix]) + hb('ux', i) + hb('uy', i)


def push(d):
    n = len(d)
    if n <= 0x4b:
        return bytes([n]) + d
    if n <= 0xff:
        return bytes([0x4c, n]) + d
    return bytes([0x4d]) + n.to_bytes(2, 'little') + d


def p2pk(k):
    return push(k) + bytes([OP_CHECKSIG])


def p2pkh(k):
    return bytes([OP_DUP, OP_HASH160, 20]) + hashlib.sha256(k).digest()[:20] + bytes([OP_EQUALVERIFY, OP_CHECKSIG])


def p2wpkh(k):
    return bytes([0, 20]) + hashlib.sha256(b'w' + k).digest()[:20]


def p2sh(i):
    return bytes([OP_HASH160, 20]) + hb('sh', i)[:20] + bytes([OP_EQUAL])


def p2tr(i):
    return bytes([OP_1, 32]) + hb('tr', i)


def multisig(m, keys):
    return bytes([0x50 + m]) + b''.join(push(k) for k in keys) + bytes([0x50 + len(keys), OP_CHECKMULTISIG])


def witness_program(spk):
    if not 4 <= len(spk) <= 42:
        return None
    v = spk[0]
    if v != 0 and not 0x51 <= v <= 0x60:
        return None
    if not 2 <= spk[1] <= 40 or spk[1] + 2 != len(spk):
        return None
    return (0 if v == 0 else v - 0x50, spk[2:])


def pushes_a(spk):
    out, i, n = [], 0, len(spk)
    while i < n:
        op = spk[i]
        i += 1
        if 1 <= op <= 0x4b:
            ln = op
        elif op == 0x4c:
            if i + 1 > n:
                break
            ln = spk[i]
            i += 1
        elif op == 0x4d:
            if i + 2 > n:
                break
            ln = int.from_bytes(spk[i:i + 2], 'little')
            i += 2
        elif op == 0x4e:
            if i + 4 > n:
                break
            ln = int.from_bytes(spk[i:i + 4], 'little')
            i += 4
        else:
            continue
        if i + ln > n:
            break
        out.append(bytes(spk[i:i + ln]))
        i += ln
    return out


HDR = {0x4c: ('<B', 1), 0x4d: ('<H', 2), 0x4e: ('<I', 4)}


def pushes_b(spk):
    b, res, pos = bytes(spk), [], 0
    while pos < len(b):
        op = b[pos]
        if op == 0 or op > 0x4e:
            pos += 1
            continue
        fmt, width = HDR.get(op, (None, 0))
        if pos + 1 + width > len(b):
            break
        ln = op if fmt is None else struct.unpack_from(fmt, b, pos + 1)[0]
        start = pos + 1 + width
        if start + ln > len(b):
            break
        res.append(b[start:start + ln])
        pos = start + ln
    return res


def well_formed_key(d):
    return (len(d) == 33 and d[0] in (2, 3)) or (len(d) == 65 and d[0] in (4, 6, 7))


def exposed(spk, parser=pushes_a):
    if witness_program(spk) is not None:
        return False
    return any(well_formed_key(p) for p in parser(spk))


def coin(spk, value, height, tagged_parent_spks=frozenset(), **extra):
    tag = exposed(spk) and (height < ACT or spk in tagged_parent_spks)
    c = {'spk': spk, 'value': value, 'height': height, 'tag': tag}
    c.update(extra)
    return c


def scope_r2(c):
    return c['tag']


def scope_height_only(c):
    return c['height'] < ACT and exposed(c['spk'])


def scope_turn75(c):
    wp = witness_program(c['spk'])
    if wp is not None:
        return wp[0] == 1 and len(wp[1]) == 32 and c.get('path') == 'key'
    return exposed(c['spk'])


def block_decrease(block, scope):
    total = 0
    for tx in block:
        spent = {}
        for c in tx['inputs']:
            if scope(c):
                spent[c['spk']] = spent.get(c['spk'], 0) + c['value']
        for spk, val in spent.items():
            back = sum(v for s, v in tx['outputs'] if s == spk)
            total += max(0, val - back)
    return total


def valid(block, scope=scope_r2):
    return block_decrease(block, scope) <= CAP


def spend_outputs(tx, height):
    parents = frozenset(c['spk'] for c in tx['inputs'] if c['tag'])
    return [coin(s, v, height, parents) for s, v in tx['outputs']]


def run_vectors():
    k, u = key33(1), key65(1)
    exp_forms = {
        'p2pk_compressed': p2pk(k),
        'p2pk_uncompressed': p2pk(u),
        'p2pk_hybrid_06': p2pk(key65(2, 6)),
        'bare_1of1_multisig': multisig(1, [k]),
        'bare_2of3_multisig': multisig(2, [key33(2), key33(3), key65(3)]),
        'pushdata1_p2pk': bytes([0x4c, 33]) + k + bytes([OP_CHECKSIG]),
        'pushdata2_p2pk': bytes([0x4d, 33, 0]) + k + bytes([OP_CHECKSIG]),
        'key_drop_true': push(k) + bytes([OP_DROP, OP_1]),
    }
    clean_forms = {
        'p2pkh': p2pkh(k),
        'p2wpkh': p2wpkh(k),
        'p2sh': p2sh(1),
        'p2tr': p2tr(1),
        'v2_program_33B_02_prefix': bytes([OP_2, 33]) + k,
        'non_key_33B_push_05': push(bytes([5]) + hb('nk')) + bytes([OP_DROP, OP_1]),
        'x_only_32B_push': push(hb('xo')) + bytes([OP_CHECKSIG]),
        'truncated_key_push': bytes([33]) + k[:20],
    }
    for name, spk in exp_forms.items():
        for pname, p in (('A', pushes_a), ('B', pushes_b)):
            expect(f'R1 exposed {name} parser {pname}', exposed(spk, p), True)
    for name, spk in clean_forms.items():
        for pname, p in (('A', pushes_a), ('B', pushes_b)):
            expect(f'R1 clean {name} parser {pname}', exposed(spk, p), False)
    return {'exposed_forms': len(exp_forms), 'clean_forms': len(clean_forms)}


def fixtures():
    r = {}
    thief = p2wpkh(key33(999))

    n = MAX_BLOCK_WEIGHT // P2TR_KEYPATH_INPUT_WU
    blk = [{'inputs': [coin(p2tr(i), 2 * COIN, ACT + 5, path='key')],
            'outputs': [(p2tr(10 ** 6 + i), 2 * COIN - 500)]} for i in range(n)]
    expect('F1 weight bound inputs', n, 17391)
    expect('F1 one more exceeds weight', (n + 1) * P2TR_KEYPATH_INPUT_WU > MAX_BLOCK_WEIGHT, True)
    expect('F1 R2 valid', valid(blk), True)
    expect('F1 Turn75 valid', valid(blk, scope_turn75), False)
    small = [{'inputs': [coin(p2tr(i), 60_000_000, ACT + 5, path='key')],
              'outputs': [(thief, 59_999_500)]} for i in range(2)]
    expect('F1 two 0.6 BTC key-path R2 valid', valid(small), True)
    expect('F1 two 0.6 BTC key-path Turn75 valid', valid(small, scope_turn75), False)
    r['F1_p2tr_keypath'] = {'inputs_by_weight': n, 'R2_decrease_sat': block_decrease(blk, scope_r2),
                            'turn75_decrease_sat': block_decrease(blk, scope_turn75)}

    owner = coin(p2pk(key33(20)), 10 * COIN, ACT - 5000)
    minted = coin(multisig(1, [key33(21)]), COIN, ACT + 10)
    blk2 = [{'inputs': [owner], 'outputs': [(p2tr(5000), COIN - 1000), (owner['spk'], 9 * COIN)]},
            {'inputs': [minted], 'outputs': [(multisig(1, [key33(22)]), COIN - 1000)]}]
    expect('F2 minted coin tagged', minted['tag'], False)
    expect('F2 R2 valid', valid(blk2), True)
    expect('F2 height-only valid', valid(blk2, scope_height_only), True)
    expect('F2 Turn75 valid', valid(blk2, scope_turn75), False)
    r['F2_fresh_bare_multisig'] = {'R2_decrease_sat': block_decrease(blk2, scope_r2),
                                   'turn75_decrease_sat': block_decrease(blk2, scope_turn75)}

    a = coin(p2pk(key33(30)), 3 * COIN, ACT - 1)
    b = coin(p2pk(key65(31)), 3 * COIN, ACT - 1)

    def wd(c, amt):
        return {'inputs': [c], 'outputs': [(thief, amt - 1000), (c['spk'], c['value'] - amt)]}
    expect('F3 two 0.6 BTC withdrawals invalid', valid([wd(a, 60_000_000), wd(b, 60_000_000)]), False)
    expect('F3 two 0.5 BTC withdrawals valid', valid([wd(a, 50_000_000), wd(b, 50_000_000)]), True)

    clean = coin(p2wpkh(key33(40)), 5 * COIN, ACT + 1)
    ex = coin(p2pk(key33(41)), 150_000_000, ACT - 10)
    launder = {'inputs': [clean, ex], 'outputs': [(thief, 650_000_000 - 2000)]}
    partial = {'inputs': [clean, ex], 'outputs': [(thief, 600_000_000 - 2000), (ex['spk'], 50_000_000)]}
    expect('F4 clean-input laundering invalid', valid([launder]), False)
    expect('F4 0.5 BTC returned to same script valid', valid([partial]), True)

    k5 = key33(50)
    ex5 = coin(p2pk(k5), 150_000_000, ACT - 10)
    for label, dest in (('p2pkh_same_key', p2pkh(k5)), ('bare_multisig_same_key', multisig(1, [k5])),
                        ('pushdata1_same_key', bytes([0x4c, 33]) + k5 + bytes([OP_CHECKSIG]))):
        tx = {'inputs': [ex5], 'outputs': [(thief, 100_000_000 - 1000), (dest, 50_000_000)]}
        expect(f'F5 change to {label} not credited', valid([tx]), False)

    expect('F6 tag at ACT-1', coin(p2pk(key33(60)), COIN, ACT - 1)['tag'], True)
    expect('F6 tag at ACT', coin(p2pk(key33(60)), COIN, ACT)['tag'], False)

    leaves = ['empty_sig', 'undefined_alg_nonempty_sig', 'undefined_alg_empty_sig', 'valid_mldsa44',
              'invalid_mldsa44', 'checksigpq_then_schnorr', 'schnorr_only', 'op_success_leaf']
    blk7 = [{'inputs': [coin(p2tr(700 + i), 2 * COIN, ACT - 50, path='script', leaf=name)],
             'outputs': [(thief, 2 * COIN - 1000)]} for i, name in enumerate(leaves)]
    dep = sum(1 for tx in blk7 if block_decrease([tx], scope_r2) != 0)
    expect('F7 leaves whose scope depends on execution', dep, 0)
    r['F7_v1_script_paths'] = {'leaves': len(leaves), 'decrease_sat': block_decrease(blk7, scope_r2),
                               'p2tr_keypath_theft_limited_by_this_bip': False}

    spk = p2pk(key33(64))
    cur = coin(spk, 50 * COIN, ACT - 100)
    height, blocks, received, over_rejected = ACT, 0, 0, 0
    while cur is not None:
        w = min(CAP, cur['value'])
        rest = cur['value'] - w
        outs = [(thief, w - 1000)] + ([(spk, rest)] if rest else [])
        tx = {'inputs': [cur], 'outputs': outs}
        if not valid([tx]):
            FAIL.append(f'F8 replay block {blocks} rejected')
            break
        if rest:
            over = {'inputs': [cur], 'outputs': [(thief, w - 999), (spk, rest - 1)]}
            over_rejected += not valid([over])
        height += 1
        nxt = [c for c in spend_outputs(tx, height) if c['spk'] == spk]
        cur = nxt[0] if nxt else None
        if cur is not None and not cur['tag']:
            FAIL.append('F8 change lost its tag')
            break
        blocks += 1
        received += w - 1000
    expect('F8 Turn64 blocks', blocks, 50)
    expect('F8 Turn64 received sat', received, 4_999_950_000)
    expect('F8 over-cap variants rejected', over_rejected, 49)

    c0 = coin(p2pk(key33(80)), 50 * COIN, ACT - 100)
    t1 = {'inputs': [c0], 'outputs': [(thief, COIN - 1000), (c0['spk'], 49 * COIN)]}
    expect('F8 leak block1 valid', valid([t1]), True)
    ch = spend_outputs(t1, ACT + 1)[1]
    t2 = {'inputs': [ch], 'outputs': [(thief, 49 * COIN - 1000)]}
    expect('F8 change tagged', ch['tag'], True)
    expect('F8 leak block2 height-only valid', valid([t2], scope_height_only), True)
    expect('F8 leak block2 R2 valid', valid([t2]), False)
    r['F8_turn64_replay'] = {'blocks': blocks, 'received_sat': received, 'over_cap_rejected': over_rejected,
                             'height_only_leak_sat': block_decrease([t2], scope_r2)
                             if valid([t2], scope_height_only) else 0}

    A = coin(p2pk(key33(90)), 2 * COIN, ACT - 1)
    cl = coin(p2wpkh(key33(91)), COIN, ACT + 3)
    blk9 = [{'inputs': [A], 'outputs': [(thief, 150_000_000 - 1000), (A['spk'], 50_000_000)]},
            {'inputs': [cl], 'outputs': [(A['spk'], 50_000_000), (thief, 49_999_000)]}]
    expect('F9 cross-tx pay-in does not offset', valid(blk9), False)
    return r


def fuzz(n=30000, seed=0x0401):
    rng = random.Random(seed)
    flagged = mismatches = truncated = 0
    for _ in range(n):
        parts = []
        for _ in range(rng.randint(0, 6)):
            r = rng.random()
            if r < 0.35:
                if rng.random() < 0.7:
                    if rng.random() < 0.5:
                        d = bytes([rng.choice([2, 3])]) + rng.randbytes(32)
                    else:
                        d = bytes([rng.choice([4, 6, 7])]) + rng.randbytes(64)
                else:
                    d = bytes([rng.choice([0, 1, 5, 8, 0xff])]) + rng.randbytes(rng.choice([31, 32, 64]))
                L = len(d)
                hdr = [bytes([L]), bytes([0x4c, L]), bytes([0x4d]) + L.to_bytes(2, 'little'),
                       bytes([0x4e]) + L.to_bytes(4, 'little')][rng.randrange(4)]
                parts.append(hdr + d)
            elif r < 0.6:
                parts.append(bytes([rng.randrange(0x4f, 0x100)]))
            else:
                parts.append(rng.randbytes(rng.randint(1, 8)))
        s = b''.join(parts)
        if s and rng.random() < 0.1:
            s = s[:rng.randrange(len(s))]
            truncated += 1
        if rng.random() < 0.05:
            s = bytes([rng.choice([0, 0x51, 0x52])]) + push(rng.randbytes(rng.choice([20, 32, 33])))
        ea, eb = exposed(s, pushes_a), exposed(s, pushes_b)
        if pushes_a(s) != pushes_b(s) or ea != eb:
            mismatches += 1
        flagged += ea
    expect('fuzz parser mismatches', mismatches, 0)
    expect('fuzz flagged some scripts', flagged > 0, True)
    return {'scripts': n, 'flagged_exposed': flagged, 'truncated': truncated, 'parser_mismatches': mismatches}


def z3_queries():
    import z3
    out = {'z3_version': z3.get_version_string()}
    k = 3
    x = [z3.Int(f'x{i}') for i in range(k)]
    rr = [z3.Int(f'r{i}') for i in range(k)]
    o = [z3.Int(f'o{i}') for i in range(k)]
    f = [z3.Int(f'f{i}') for i in range(k)]
    c = [z3.Int(f'c{i}') for i in range(k)]
    s = z3.Solver()
    for i in range(k):
        s.add(x[i] >= 0, rr[i] >= 0, o[i] >= 0, f[i] >= 0, c[i] >= 0, x[i] + c[i] == rr[i] + o[i] + f[i])
    s.add(z3.Sum([z3.If(x[i] > rr[i], x[i] - rr[i], 0) for i in range(k)]) <= CAP)
    s.add(z3.Sum([o[i] + f[i] - c[i] for i in range(k)]) > CAP)
    out['extraction_above_cap_in_valid_block'] = str(s.check())

    a, p = z3.Ints('a p')
    for clamped in (False, True):
        s = z3.Solver()
        s.add(a >= 0, p >= 0)
        dA, dB = a, -p
        net = (z3.If(dA > 0, dA, 0) + z3.If(dB > 0, dB, 0)) if clamped else dA + dB
        s.add(net <= CAP, a > CAP)
        out['gross_drain_above_cap_' + ('clamped' if clamped else 'unclamped')] = str(s.check())

    n, m = 4, 3
    v = [z3.Int(f'v{i}') for i in range(n)]
    t = [z3.Bool(f't{i}') for i in range(n)]
    ev = [z3.Int(f'ev{j}') for j in range(m)]
    ee = [z3.Bool(f'ee{j}') for j in range(m)]
    eh = [z3.Int(f'eh{j}') for j in range(m)]
    ep = [z3.Bool(f'ep{j}') for j in range(m)]
    s = z3.Solver()
    for var in v + ev:
        s.add(var >= 0)
    for j in range(m):
        s.add(eh[j] >= ACT, z3.Not(ep[j]))
    base = z3.Sum([z3.If(t[i], v[i], 0) for i in range(n)])
    etag = [z3.And(ee[j], z3.Or(eh[j] < ACT, ep[j])) for j in range(m)]
    plus = base + z3.Sum([z3.If(etag[j], ev[j], 0) for j in range(m)])
    s.add(z3.Xor(base <= CAP, plus <= CAP))
    out['fresh_post_activation_coins_change_validity'] = str(s.check())

    hh, e, par = z3.Int('h'), z3.Bool('e'), z3.Bool('par')
    tagf = z3.And(e, z3.Or(hh < ACT, par))
    s = z3.Solver()
    s.add(hh == ACT - 1, e, z3.Not(par), tagf)
    out['tag_at_ACT_minus_1_reachable'] = str(s.check())
    s = z3.Solver()
    s.add(hh >= ACT, z3.Not(par), tagf)
    out['tag_at_or_after_ACT_without_tagged_parent'] = str(s.check())
    return out


def main():
    t0 = time.time()
    res = {'rule': 'SIT-BIP-0401 R2 (R1 exposure, R2 hourglass bit, R3 block cap)',
           'cap_sat': CAP, 'activation_height_model': ACT}
    res['vectors'] = run_vectors()
    res['fixtures'] = fixtures()
    res['fuzz'] = fuzz()
    z = z3_queries()
    want = {'extraction_above_cap_in_valid_block': 'unsat',
            'gross_drain_above_cap_unclamped': 'sat',
            'gross_drain_above_cap_clamped': 'unsat',
            'fresh_post_activation_coins_change_validity': 'unsat',
            'tag_at_ACT_minus_1_reachable': 'sat',
            'tag_at_or_after_ACT_without_tagged_parent': 'unsat'}
    for kq, w in want.items():
        expect('Z3 ' + kq, z[kq], w)
    res['z3'] = z
    res['checks'] = len(CHECKS)
    res['failures'] = FAIL
    res['elapsed_s'] = round(time.time() - t0, 2)
    res['scope'] = ('Python consensus model with synthetic scripts. Keys are prefix-valid byte strings, not '
                    'curve-checked, matching R1. No bitcoind patch. The hourglass bit requires a UTXO-format '
                    'change in Bitcoin Core. Taproot key-path theft is not limited by this BIP.')
    print(json.dumps(res, indent=1))
    if FAIL:
        print('FAIL ' + str(len(FAIL)) + ' checks')
        sys.exit(1)
    print('PASS SIT-BIP-0401 R2: witness programs out of scope, tagged change stays capped, '
          'fresh coins cannot consume the cap, execution-independent scope, dual-parser fuzz, Z3')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''Red-Team AU-1 closure audit for SIT-BIP-0401 R25.2 + R25.2.1 (stdlib only).

The encoder/decoder below are written from the R25.2.1 spec text, not imported
from the Architect draft, so agreement is an independent reproduction.
  1. Literal vectors: Turn 933 bytes (64 B) and the Turn 936 published hex + digest.
  2. Differential: 10,000 random record sets encode identically under both codecs;
     20,000 mutated byte strings get the same verdict and the same decoded set.
  3. Canonicality: every accepted mutated string re-encodes to itself.
  4. AU-1 replay: an R25.1 node (coins hash only) accepts the 3 named forgeries and
     20,000 random forgeries; an R25.2 AU-1a node, checking
     SHA256d(coins_hash || TaggedHash(TAG, record_bytes)), must accept none of them
     and must still accept the honest snapshot.
  5. Teeth check: a mutant node that leaves D_S out of the hash accepts the D_S-reset forgery.
'''
import hashlib, importlib.util, json, os, random, sys

TAG = b'SIT-BIP-0401/R25.2/records'
MAX_MONEY = 2_100_000_000_000_000
COIN50 = 5_000_000_000
FAILS = []

T933_HEX = ('01000000' + bytes(range(32)).hex() + '0102000000000000' + '02000000'
            + '00f2052a01000000' + '00f2052a01000000')
T936_HEX = ('01000000174e3b12a2f2b86e7992a6b3600fb94762b386e1e7c46011136b0688a7347b2a'
            '0000000000000000' '02000000' '00f2052a01000000' '00f2052a01000000')
T936_COMMIT = 'b37ab7feecab49005d36bd35dfd90b6676ebc466424cd11030feedab7d4e1643'


def check(name, cond):
    if not cond:
        FAILS.append(name)


def sha256(b):
    return hashlib.sha256(b).digest()


def tagged(tag, msg):
    t = sha256(tag)
    return sha256(t + t + msg)


def canon(records):
    out = {}
    for h, (d, vals) in records.items():
        vals = tuple(sorted(vals))
        if d == 0 and not vals:
            continue
        out[h] = (d, vals)
    return out


def rt_encode(records):
    c = canon(records)
    parts = [len(c).to_bytes(4, 'little')]
    for h in sorted(c):
        d, vals = c[h]
        if len(h) != 32 or not 0 <= d <= MAX_MONEY or any(not 1 <= v <= MAX_MONEY for v in vals):
            raise ValueError('invalid record')
        parts.append(h)
        parts.append(d.to_bytes(8, 'little'))
        parts.append(len(vals).to_bytes(4, 'little'))
        parts.extend(v.to_bytes(8, 'little') for v in vals)
    return b''.join(parts)


class Bad(Exception):
    pass


def rt_decode(b):
    L = len(b)
    st = {'pos': 0}

    def u(n):
        p = st['pos']
        if p + n > L:
            raise Bad('short')
        st['pos'] = p + n
        return int.from_bytes(b[p:p + n], 'little')

    n = u(4)
    if 44 * n > L - st['pos']:
        raise Bad('N')
    out = {}
    prev = None
    for _ in range(n):
        p = st['pos']
        if p + 32 > L:
            raise Bad('short')
        h = bytes(b[p:p + 32])
        st['pos'] = p + 32
        if prev is not None and h <= prev:
            raise Bad('order')
        prev = h
        d = u(8)
        if d > MAX_MONEY:
            raise Bad('D_S')
        k = u(4)
        if 8 * k > L - st['pos']:
            raise Bad('k')
        vals = []
        for _ in range(k):
            v = u(8)
            if not 1 <= v <= MAX_MONEY:
                raise Bad('value')
            if vals and v < vals[-1]:
                raise Bad('value order')
            vals.append(v)
        if d == 0 and k == 0:
            raise Bad('empty')
        out[h] = (d, tuple(vals))
    if st['pos'] != L:
        raise Bad('trailing')
    return out


def snapshot_commit(coins_hash, record_bytes):
    return sha256(sha256(coins_hash + tagged(TAG, record_bytes)))


class Node:
    def __init__(self, rule, coins_hash, record_bytes):
        self.rule = rule
        self.coins = coins_hash
        self.full = snapshot_commit(coins_hash, record_bytes)

    def load(self, coins_hash, record_bytes):
        if coins_hash != self.coins:
            return False
        if self.rule == 'R25.1':
            return True
        try:
            rt_decode(record_bytes)
        except Bad:
            return False
        return snapshot_commit(coins_hash, record_bytes) == self.full


def load_arch():
    here = os.path.dirname(os.path.abspath(__file__))
    p = os.path.normpath(os.path.join(here, '..', '..', 'specs', 'drafts', 'sit_bip_0401_r25_2_1_record_encoding.py'))
    spec = importlib.util.spec_from_file_location('arch_r2521', p)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def rand_set(rng, max_scripts=6):
    pool = [1, 546, 25_000, 1_000_000, COIN50, MAX_MONEY]
    r = {}
    for _ in range(rng.randrange(0, max_scripts + 1)):
        h = rng.getrandbits(256).to_bytes(32, 'big')
        d = rng.choice([0, 0, 513, rng.randrange(1, MAX_MONEY + 1)])
        k = rng.randrange(0, 6)
        r[h] = (d, tuple(rng.choice(pool) if rng.random() < 0.6 else rng.randrange(1, MAX_MONEY + 1) for _ in range(k)))
    return r


def mutate(rng, b):
    m = bytearray(b)
    kind = rng.randrange(6)
    if kind == 0 and m:
        p = rng.randrange(len(m))
        m[p] ^= 1 << rng.randrange(8)
    elif kind == 1:
        m = m[:rng.randrange(len(m) + 1)]
    elif kind == 2:
        m += bytes(rng.randrange(256) for _ in range(rng.randrange(1, 17)))
    elif kind == 3 and m:
        p = rng.randrange(len(m))
        m[p] = rng.randrange(256)
    elif kind == 4 and len(m) >= 4:
        m[0:4] = rng.randrange(0, 8).to_bytes(4, 'little')
    elif len(m) > 20:
        i = rng.randrange(4, len(m) - 8)
        j = rng.randrange(4, len(m) - 8)
        a = bytes(m[i:i + 8])
        c = bytes(m[j:j + 8])
        m[i:i + 8] = c
        m[j:j + 8] = a
    return bytes(m)


def forge(rng, rec):
    r = {h: (d, list(v)) for h, (d, v) in rec.items()}
    for _ in range(rng.randrange(1, 4)):
        op = rng.randrange(6)
        keys = sorted(r)
        if op == 4 or not keys:
            r[rng.getrandbits(256).to_bytes(32, 'big')] = (rng.randrange(0, 1000), [COIN50])
            continue
        h = rng.choice(keys)
        d, v = r[h]
        if op == 0:
            nd = rng.randrange(0, MAX_MONEY + 1) if rng.random() < 0.5 else max(0, min(MAX_MONEY, d + rng.choice([-1, 1])))
            r[h] = (nd, v)
        elif op == 1:
            v.append(rng.choice([1, 546, COIN50, rng.randrange(1, MAX_MONEY + 1)]))
        elif op == 2 and v:
            v.pop(rng.randrange(len(v)))
        elif op == 3 and v:
            v[rng.randrange(len(v))] = rng.randrange(1, MAX_MONEY + 1)
        elif op == 5:
            del r[h]
    return {h: (d, tuple(v)) for h, (d, v) in r.items()}


def main():
    arch = load_arch()
    res = {}

    # 1. Literal vectors
    h0 = bytes(range(32))
    t933 = {h0: (513, (COIN50, COIN50))}
    e_rt = rt_encode(t933)
    e_ar = arch.encode(t933)
    check('T933 red-team bytes', e_rt.hex() == T933_HEX)
    check('T933 architect bytes', e_ar.hex() == T933_HEX)
    check('T933 length 64', len(e_rt) == 64)
    coins933 = bytes(range(0x20, 0x40))
    h_fix = sha256(b'sitoshi/R25.2.1/fixture/p2pk-two-50btc')
    e936 = rt_encode({h_fix: (0, (COIN50, COIN50))})
    check('T936 hex reproduced', e936.hex() == T936_HEX)
    check('T936 digest reproduced', tagged(TAG, e936).hex() == T936_COMMIT)
    res['literal_vectors'] = {
        't933_bytes': len(e_rt), 't933_match_redteam': e_rt.hex() == T933_HEX, 't933_match_architect': e_ar.hex() == T933_HEX,
        't933_records_digest': tagged(TAG, e_rt).hex(),
        't933_snapshot_commit_coins_20_3f': snapshot_commit(coins933, e_rt).hex(),
        't936_hex_match': e936.hex() == T936_HEX, 't936_digest_match': tagged(TAG, e936).hex() == T936_COMMIT}

    # 2. Encoder differential
    rng = random.Random(0xA01F)
    enc_eq = 0
    bases = []
    for i in range(10_000):
        r = rand_set(rng)
        a = rt_encode(r)
        if a == arch.encode(r):
            enc_eq += 1
        if r and len(bases) < 200:
            bases.append(a)
    check('10000 encodings identical', enc_eq == 10_000)

    # 3. Decoder differential on mutations
    both_ok = both_rej = disagree = crashes = noncanon = 0
    bases.append(e_rt)
    total = 0
    for b in bases:
        for _ in range(20_000 // len(bases) + 1):
            if total >= 20_000:
                break
            total += 1
            m = mutate(rng, b)
            try:
                va = ('ok', {h: (d, tuple(v)) for h, d, v in arch.decode(m)})
            except arch.DecodeError:
                va = ('rej', None)
            except Exception:
                va = ('crash', None)
                crashes += 1
            try:
                vr = ('ok', rt_decode(m))
            except Bad:
                vr = ('rej', None)
            except Exception:
                vr = ('crash', None)
                crashes += 1
            if va != vr:
                disagree += 1
            elif va[0] == 'ok':
                both_ok += 1
                if rt_encode(vr[1]) != m:
                    noncanon += 1
            elif va[0] == 'rej':
                both_rej += 1
    check('20000 mutations', total == 20_000)
    check('0 decoder disagreements', disagree == 0)
    check('0 crashes', crashes == 0)
    check('0 non-canonical accepts', noncanon == 0)
    res['differential'] = {'encodings': 10_000, 'identical_encodings': enc_eq, 'mutations': total,
                           'both_accept': both_ok, 'both_reject': both_rej, 'disagreements': disagree,
                           'crashes': crashes, 'noncanonical_accepts': noncanon}

    # 4. AU-1 replay
    h1 = sha256(b'sitoshi/redteam/au1/s1')
    h2 = sha256(b'sitoshi/redteam/au1/s2')
    honest = {h0: (513, (COIN50, COIN50)), h1: (25_000, (546, 1_000_000)), h2: (0, (COIN50,))}
    named = {
        'F1_DS_reset': {h0: (0, (COIN50, COIN50)), h1: (25_000, (546, 1_000_000)), h2: (0, (COIN50,))},
        'F2_coin_dropped': {h0: (513, (COIN50, COIN50)), h1: (25_000, (1_000_000,)), h2: (0, (COIN50,))},
        'F3_value_moved': {h0: (513, (COIN50, COIN50)), h1: (25_000, (546, COIN50)), h2: (0, (1_000_000,))},
    }
    hb = rt_encode(honest)
    n1 = Node('R25.1', coins933, hb)
    n2 = Node('R25.2', coins933, hb)
    check('honest accepted R25.1', n1.load(coins933, hb))
    check('honest accepted R25.2', n2.load(coins933, hb))
    named_r1 = {k: n1.load(coins933, rt_encode(v)) for k, v in named.items()}
    named_r2 = {k: n2.load(coins933, rt_encode(v)) for k, v in named.items()}
    check('R25.1 control accepts 3 forgeries', sum(named_r1.values()) == 3)
    check('R25.2 accepts 0 named forgeries', sum(named_r2.values()) == 0)
    rows = sorted(canon(honest).items(), reverse=True)
    noncanon_bytes = len(rows).to_bytes(4, 'little') + b''.join(
        h + d.to_bytes(8, 'little') + len(v).to_bytes(4, 'little') + b''.join(x.to_bytes(8, 'little') for x in v) for h, (d, v) in rows)
    check('reordered honest bytes rejected', not n2.load(coins933, noncanon_bytes))
    check('wrong coins hash rejected', not n2.load(sha256(b'other'), hb))
    rnd_total = rnd_noop = r1_acc = r2_acc = 0
    hc = canon(honest)
    for _ in range(20_000):
        f = forge(rng, honest)
        if canon(f) == hc:
            rnd_noop += 1
            continue
        rnd_total += 1
        fb = rt_encode(f)
        r1_acc += n1.load(coins933, fb)
        r2_acc += n2.load(coins933, fb)
    check('R25.1 accepts every random forgery', r1_acc == rnd_total)
    check('R25.2 accepts 0 random forgeries', r2_acc == 0)

    # 5. Teeth check: D_S left out of the hash
    def strip(rec):
        return rt_encode({h: (1, v) for h, (d, v) in canon(rec).items()})
    mutant_f1 = snapshot_commit(coins933, strip(named['F1_DS_reset'])) == snapshot_commit(coins933, strip(honest))
    check('mutant without D_S accepts F1', mutant_f1)

    res['au1_replay'] = {'named_R25_1': named_r1, 'named_R25_2': named_r2,
                         'random_forgeries': rnd_total, 'random_noop_skipped': rnd_noop,
                         'random_accepted_R25_1': r1_acc, 'random_accepted_R25_2': r2_acc,
                         'mutant_without_DS_accepts_F1': mutant_f1,
                         'outer_combine': 'SHA256d(coins_hash || TaggedHash(TAG, record_bytes)) -- AU-1f: spec must state this'}
    res['failures'] = FAILS
    res['status'] = 'PASS' if not FAILS else 'FAIL'
    print(json.dumps(res, indent=1, sort_keys=True))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())

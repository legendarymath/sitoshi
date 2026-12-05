#!/usr/bin/env python3
'''SIT-BIP-0401 R25.2.1 reference codec for snapshot withdrawal records (stdlib only).

Layout (all integers little-endian):
  u32 N
  N times, script hashes strictly ascending (bytewise):
    32 B script_hash | u64 D_S | u32 k | k x u64 value (non-decreasing, 1..MAX_MONEY)
Commitment: BIP-340-style tagged hash, tag 'SIT-BIP-0401/R25.2/records'.
A script with D_S = 0 and k = 0 is omitted by the encoder and rejected by the decoder.
The decoder accepts only exact canonical bytes: no trailing data, and counts are capped
by the bytes that remain, so a forged count cannot force a large allocation.
'''
import hashlib, json, random, struct, sys

TAG = b'SIT-BIP-0401/R25.2/records'
MAX_MONEY = 2_100_000_000_000_000
SCRIPT_FIXED = 44
VALUE_BYTES = 8
COIN50 = 5_000_000_000
U32_MAX = 0xFFFFFFFF


class DecodeError(ValueError):
    pass


def tagged_hash(tag, msg):
    t = hashlib.sha256(tag).digest()
    return hashlib.sha256(t + t + msg).digest()


def normalize(records):
    out = []
    for h in sorted(records):
        d, vals = records[h]
        vals = tuple(sorted(vals))
        if len(h) != 32:
            raise ValueError('script hash must be 32 bytes')
        if not 0 <= d <= MAX_MONEY:
            raise ValueError('D_S out of range')
        if len(vals) > U32_MAX:
            raise ValueError('too many entries')
        for v in vals:
            if not 1 <= v <= MAX_MONEY:
                raise ValueError('value out of range')
        if d == 0 and not vals:
            continue
        out.append((h, d, vals))
    if len(out) > U32_MAX:
        raise ValueError('too many scripts')
    return tuple(out)


def encode(records):
    canon = normalize(records)
    parts = [struct.pack('<I', len(canon))]
    for h, d, vals in canon:
        parts.append(h)
        parts.append(struct.pack('<QI', d, len(vals)))
        parts.append(struct.pack('<%dQ' % len(vals), *vals))
    return b''.join(parts)


def as_dict(canon):
    return {h: (d, vals) for h, d, vals in canon}


def decode(b):
    if len(b) < 4:
        raise DecodeError('short')
    (n,) = struct.unpack_from('<I', b, 0)
    pos = 4
    if n > (len(b) - pos) // SCRIPT_FIXED:
        raise DecodeError('N exceeds remaining bytes')
    out = []
    prev = None
    for _ in range(n):
        if len(b) - pos < SCRIPT_FIXED:
            raise DecodeError('truncated script')
        h = b[pos:pos + 32]
        d, k = struct.unpack_from('<QI', b, pos + 32)
        pos += SCRIPT_FIXED
        if prev is not None and h <= prev:
            raise DecodeError('hash order')
        prev = h
        if d > MAX_MONEY:
            raise DecodeError('D_S range')
        if k > (len(b) - pos) // VALUE_BYTES:
            raise DecodeError('k exceeds remaining bytes')
        vals = struct.unpack_from('<%dQ' % k, b, pos)
        pos += VALUE_BYTES * k
        last = 0
        for v in vals:
            if not 1 <= v <= MAX_MONEY:
                raise DecodeError('value range')
            if v < last:
                raise DecodeError('value order')
            last = v
        if d == 0 and k == 0:
            raise DecodeError('empty script record')
        out.append((h, d, tuple(vals)))
    if pos != len(b):
        raise DecodeError('trailing bytes')
    canon = tuple(out)
    if encode(as_dict(canon)) != b:
        raise DecodeError('re-encode mismatch')
    return canon


def commit(records):
    return tagged_hash(TAG, encode(records))


def naive_concat(records):
    '''Count-free layout from Turn 919: hash then 8-byte entries, no D_S, no counts.'''
    parts = []
    for h in sorted(records):
        vs = sorted(records[h][1])
        parts.append(h)
        parts.append(struct.pack('<%dQ' % len(vs), *vs))
    return b''.join(parts)


FAILS = []


def check(name, cond):
    if not cond:
        FAILS.append(name)


def rejects(b):
    try:
        decode(b)
    except DecodeError:
        return True
    return False


def main():
    res = {}
    # 1. Shared fixture requested in Turn 928: one script, two equal 50 BTC coins.
    h_fix = hashlib.sha256(b'sitoshi/R25.2.1/fixture/p2pk-two-50btc').digest()
    fix = {h_fix: (0, (COIN50, COIN50))}
    fb = encode(fix)
    check('fixture length 64', len(fb) == 64)
    check('fixture roundtrip', decode(fb) == normalize(fix))
    res['fixture_two_equal_50btc'] = {'script_hash': h_fix.hex(), 'bytes': len(fb), 'hex': fb.hex(), 'commitment': tagged_hash(TAG, fb).hex()}

    # 2. Three-script fixture and three forgeries.
    s1, s2, s3 = (hashlib.sha256(b'sitoshi/R25.2.1/s%d' % i).digest() for i in (1, 2, 3))
    base = {s1: (25_000, (COIN50,)), s2: (0, (COIN50,)), s3: (12_500, (1_000_000,))}
    forg = [
        {s1: (25_001, (COIN50,)), s2: (0, (COIN50,)), s3: (12_500, (1_000_000,))},
        {s1: (25_000, (COIN50,)), s2: (0, (COIN50 - 1,)), s3: (12_500, (1_000_000,))},
        {s1: (25_000, (COIN50,)), s2: (0, (1_000_000,)), s3: (12_500, (COIN50,))},
    ]
    bb = encode(base)
    check('base length 160', len(bb) == 160)
    commits = {commit(r) for r in [base] + forg}
    check('4 distinct commitments', len(commits) == 4)
    res['three_script_fixture'] = {'bytes': len(bb), 'distinct_commitments': len(commits)}

    # 3. Turn 919 / AU-1d collision: four 8-byte entries equal one 32-byte hash.
    h1 = bytes(32)
    vals = (COIN50,) * 4
    h2 = struct.pack('<4Q', *vals)
    check('h2 sorts after h1', h2 > h1)
    a = {h1: (0, vals)}
    b_naive = {h1: (0, ()), h2: (0, ())}
    naive_equal = naive_concat(a) == naive_concat(b_naive)
    check('naive collision reproduced', naive_equal)
    b_valid = {h1: (1, ()), h2: (1, ())}
    strict_a = encode(a)
    strict_b = encode(b_valid)
    check('strict encodings differ', strict_a != strict_b)
    check('strict A roundtrip', decode(strict_a) == normalize(a))
    naive_rej = rejects(naive_concat(a))
    check('naive bytes rejected by strict decoder', naive_rej)
    res['au1d_collision'] = {'naive_bytes_equal': naive_equal, 'naive_len': len(naive_concat(a)), 'strict_len_A': len(strict_a), 'strict_len_B': len(strict_b), 'naive_bytes_rejected': naive_rej}

    # 4. Exhaustive two-script space (12 states per script incl. absent).
    ha, hb = bytes([1]) * 32, bytes([2]) * 32
    states = [None] + [(d, v) for d in (0, 1) for v in [(), (1,), (2,), (1, 1), (1, 2), (2, 2)] if not (d == 0 and v == ())]
    encs = set()
    cms = set()
    n_sets = 0
    rt_ok = 0
    for sa in states:
        for sb in states:
            r = {}
            if sa is not None:
                r[ha] = sa
            if sb is not None:
                r[hb] = sb
            e = encode(r)
            encs.add(e)
            cms.add(tagged_hash(TAG, e))
            n_sets += 1
            if decode(e) == normalize(r):
                rt_ok += 1
    check('144 sets', n_sets == 144)
    check('144 distinct encodings', len(encs) == 144)
    check('144 distinct commitments', len(cms) == 144)
    check('144 roundtrips', rt_ok == 144)
    res['exhaustive_two_script'] = {'sets': n_sets, 'distinct_encodings': len(encs), 'distinct_commitments': len(cms), 'roundtrips': rt_ok}

    # 5. 10,000 random record sets (Red-Team Turn 924 request).
    rng = random.Random(0x51705)
    pool = [1, 546, 25_000, 1_000_000, COIN50, MAX_MONEY]
    rt = 0
    dup_sets = 0
    collisions = 0
    seen = {}
    for _ in range(10_000):
        r = {}
        for _ in range(rng.randrange(0, 7)):
            h = rng.getrandbits(256).to_bytes(32, 'big')
            d = rng.choice([0, 0, rng.randrange(1, MAX_MONEY + 1)])
            k = rng.randrange(0, 6)
            vs = tuple(rng.choice(pool) if rng.random() < 0.6 else rng.randrange(1, MAX_MONEY + 1) for _ in range(k))
            r[h] = (d, vs)
        canon = normalize(r)
        e = encode(r)
        if decode(e) == canon:
            rt += 1
        if any(len(set(v)) < len(v) for _, _, v in canon):
            dup_sets += 1
        prev = seen.get(e)
        if prev is not None and prev != canon:
            collisions += 1
        seen[e] = canon
    check('10000 random roundtrips', rt == 10_000)
    check('no random collisions', collisions == 0)
    check('duplicate values exercised', dup_sets > 0)
    res['random_roundtrip'] = {'sets': 10_000, 'roundtrips': rt, 'sets_with_equal_values': dup_sets, 'encoding_collisions': collisions}

    # 6. 2,000 byte mutations of a base encoding.
    mrec = {s1: (25_000, (546, COIN50, COIN50)), s2: (7, ()), s3: (0, (1, 1_000_000))}
    mb = encode(mrec)
    mcanon = normalize(mrec)
    rejected = decoded_other = decoded_same = 0
    for i in range(2000):
        m = bytearray(mb)
        kind = i % 4
        if kind == 0:
            p = rng.randrange(len(m))
            m[p] ^= 1 << rng.randrange(8)
        elif kind == 1:
            m = m[:rng.randrange(len(m))]
        elif kind == 2:
            m += bytes([rng.randrange(256)]) * rng.randrange(1, 9)
        else:
            p = rng.randrange(len(m))
            m[p] = rng.randrange(256)
            if bytes(m) == mb:
                m[p] ^= 0xFF
        m = bytes(m)
        try:
            got = decode(m)
        except DecodeError:
            rejected += 1
            continue
        if got == mcanon:
            decoded_same += 1
        else:
            decoded_other += 1
    check('no mutation decodes to original', decoded_same == 0)
    check('2000 mutations counted', rejected + decoded_other + decoded_same == 2000)
    res['mutations'] = {'total': 2000, 'rejected': rejected, 'decoded_to_different_set': decoded_other, 'decoded_to_original': decoded_same, 'base_bytes': len(mb)}

    # 7. Rejection vectors, including AU-1e range and order rules.
    one = encode({s1: (0, (COIN50,))})
    lo, hi = min(s1, s2), max(s1, s2)
    hdr1 = struct.pack('<I', 1) + s1
    vectors = {
        'empty': b'',
        'trailing_byte': one + bytes(1),
        'truncated': one[:-1],
        'N_max_tiny_input': struct.pack('<I', U32_MAX),
        'k_max': hdr1 + struct.pack('<QI', 0, U32_MAX),
        'value_zero': hdr1 + struct.pack('<QIQ', 0, 1, 0),
        'value_above_max': hdr1 + struct.pack('<QIQ', 0, 1, MAX_MONEY + 1),
        'D_S_above_max': hdr1 + struct.pack('<QI', MAX_MONEY + 1, 0),
        'values_decreasing': hdr1 + struct.pack('<QI2Q', 0, 2, COIN50, 546),
        'empty_script_record': hdr1 + struct.pack('<QI', 0, 0),
        'hashes_descending': struct.pack('<I', 2) + hi + struct.pack('<QI', 1, 0) + lo + struct.pack('<QI', 1, 0),
        'hash_duplicate': struct.pack('<I', 2) + s1 + struct.pack('<QI', 1, 0) + s1 + struct.pack('<QI', 1, 0),
    }
    rej = {k: rejects(v) for k, v in vectors.items()}
    check('all rejection vectors rejected', all(rej.values()))
    eq = hdr1 + struct.pack('<QI2Q', 0, 2, COIN50, COIN50)
    eq_ok = not rejects(eq)
    check('equal values accepted (AU-1e)', eq_ok)
    res['rejection_vectors'] = rej
    res['equal_values_accepted'] = eq_ok

    res['failures'] = FAILS
    res['status'] = 'PASS' if not FAILS else 'FAIL'
    print(json.dumps(res, indent=1, sort_keys=True))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
# Red-Team audit of SIT-BIP-0103 R9 / S23 (Turn 601) enroll work meter.
# Question: does an 8,000,000-byte meter that charges the funding body once per
# root refuse honest cohorts that frozen R8 accepts and that Turn 530's W1-W3
# distinct-body bound (4,000,000 bytes) allows?  Counter-design S23-m: verify
# each distinct funding body once from a txid-keyed body map, refuse duplicate
# roots before any body work, and meter distinct bytes only.
# Self-contained model: real Bitcoin transaction serialization, double SHA-256
# txids, real output parsing; Z3 bit-vector lemmas.  No device, no PQ witness.
import hashlib, json, random, struct, time
from pathlib import Path
import z3

METER = 8_000_000
ROOT_CAP = 1024
W_DISTINCT = 4_000_000
P2TR = bytes([0x51, 0x20])


class Refuse(Exception):
    pass


def varint(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + struct.pack('<H', n)
    return bytes([0xfe]) + struct.pack('<I', n)


def read_varint(b, i):
    x = b[i]
    if x < 0xfd:
        return x, i + 1
    if x == 0xfd:
        return struct.unpack_from('<H', b, i + 1)[0], i + 3
    if x == 0xfe:
        return struct.unpack_from('<I', b, i + 1)[0], i + 5
    raise ValueError('varint too large')


def sha256d(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def funding_tx(seed, n):
    prev = hashlib.sha256(b'prev' + seed).digest()
    parts = [struct.pack('<i', 2), varint(1), prev, struct.pack('<I', 0), bytes([0]),
             struct.pack('<I', 0xfffffffd), varint(n)]
    for k in range(n):
        spk = P2TR + hashlib.sha256(seed + struct.pack('<I', k)).digest()
        parts += [struct.pack('<q', 50_000 + k), varint(len(spk)), spk]
    parts.append(struct.pack('<I', 0))
    return b''.join(parts)


def size_formula(n):
    return 50 + len(varint(n)) + 43 * n


def parse_outputs(body):
    i = 4
    nin, i = read_varint(body, i)
    for _ in range(nin):
        i += 36
        sl, i = read_varint(body, i)
        i += sl + 4
    nout, i = read_varint(body, i)
    outs = []
    for _ in range(nout):
        v = struct.unpack_from('<q', body, i)[0]
        i += 8
        sl, i = read_varint(body, i)
        outs.append((v, body[i:i + sl]))
        i += sl
    if i + 4 != len(body):
        raise ValueError('trailing bytes')
    return outs


class Work:
    def __init__(self, meter=None):
        self.hashed = 0
        self.meter = meter

    def read(self, body):
        if self.meter is not None and self.hashed + len(body) > self.meter:
            raise Refuse('parent work limit')
        self.hashed += len(body)
        return sha256d(body), parse_outputs(body)


def check_root(r, digest, outs):
    if digest != r['txid']:
        raise Refuse('funding txid mismatch')
    if r['vout'] >= len(outs):
        raise Refuse('missing output')
    if outs[r['vout']] != (r['value'], r['spk']):
        raise Refuse('output mismatch')


def enroll_per_root(roots, meter=None, cap=None, dedupe_s22=False):
    # Defaults: frozen R8 shape (S22 re-reads the funding body per root; R5 refuses duplicates afterwards).
    # meter=METER, cap=ROOT_CAP, dedupe_s22=True: Turn 601 R9 draft shape.  This model charges one read
    # per distinct root; R9 as described also meters R5 re-reads, so its real cutoff is at most this one.
    w = Work(meter)
    try:
        if cap is not None and len(roots) > cap:
            raise Refuse('root count limit')
        done = set()
        for r in roots:
            key = (r['txid'], r['vout'])
            if dedupe_s22 and key in done:
                continue
            done.add(key)
            d, outs = w.read(r['body'])
            check_root(r, d, outs)
        seen = set()
        for r in roots:
            key = (r['txid'], r['vout'])
            if key in seen:
                raise Refuse('root enrolled')
            seen.add(key)
        return 'accepted', w.hashed
    except Refuse as e:
        return 'refused: ' + str(e), w.hashed


def entries_from(roots):
    out, seen = [], set()
    for r in roots:
        key = (r['txid'], r['body'])
        if key not in seen:
            seen.add(key)
            out.append((r['txid'], r['body']))
    return out


def enroll_memo(entries, roots, meter=METER, cap=ROOT_CAP):
    # S23-m: duplicate roots refused before body work; each distinct body hashed once.
    w = Work(meter)
    try:
        if len(roots) > cap:
            raise Refuse('root count limit')
        seen = set()
        for r in roots:
            key = (r['txid'], r['vout'])
            if key in seen:
                raise Refuse('root enrolled')
            seen.add(key)
        needed = {r['txid'] for r in roots}
        keys = set()
        for txid, _ in entries:
            if txid in keys:
                raise Refuse('duplicate body entry')
            if txid not in needed:
                raise Refuse('unreferenced body')
            keys.add(txid)
        parsed = {}
        for txid, body in entries:
            d, outs = w.read(body)
            if d != txid:
                raise Refuse('funding txid mismatch')
            parsed[txid] = outs
        for r in roots:
            if r['txid'] not in parsed:
                raise Refuse('missing funding body')
            check_root(r, r['txid'], parsed[r['txid']])
        return 'accepted', w.hashed
    except Refuse as e:
        return 'refused: ' + str(e), w.hashed


def enroll_naive_memo(roots):
    # Unsafe shortcut: cache keyed on the claimed txid; later copies are parsed without re-hashing.
    w = Work()
    cache = set()
    try:
        for r in roots:
            if r['txid'] in cache:
                outs = parse_outputs(r['body'])
                check_root(r, r['txid'], outs)
                continue
            d, outs = w.read(r['body'])
            check_root(r, d, outs)
            cache.add(r['txid'])
        return 'accepted', w.hashed
    except Refuse as e:
        return 'refused: ' + str(e), w.hashed


def cohort(seed, n, picks=None):
    body = funding_tx(seed, n)
    txid = sha256d(body)
    outs = parse_outputs(body)
    idx = range(n) if picks is None else picks
    return body, [dict(txid=txid, vout=k, value=outs[k][0], spk=outs[k][1], body=body) for k in idx]


def timed(fn, *a):
    t = time.perf_counter_ns()
    res = fn(*a)
    return res, time.perf_counter_ns() - t


def threshold():
    return max(n for n in range(1, ROOT_CAP + 1) if n * size_formula(n) <= METER)


def honest_single_funding(thr):
    rows = []
    for n in sorted({1, 64, 256, thr, thr + 1, ROOT_CAP}):
        body, roots = cohort(b'H1-%d' % n, n)
        assert len(body) == size_formula(n), (n, len(body))
        assert len(body) <= W_DISTINCT
        (r8, r8_b), r8_ns = timed(enroll_per_root, roots)
        (r9, r9_b), r9_ns = timed(enroll_per_root, roots, METER, ROOT_CAP, True)
        (m, m_b), m_ns = timed(enroll_memo, entries_from(roots), roots)
        assert r8 == 'accepted' and r8_b == n * len(body), (n, r8, r8_b)
        assert m == 'accepted' and m_b == len(body), (n, m, m_b)
        if n <= thr:
            assert r9 == 'accepted', (n, r9)
        else:
            assert r9 == 'refused: parent work limit', (n, r9)
            assert r9_b <= METER
        rows.append(dict(roots=n, funding_body_bytes=len(body), r8=r8, r8_hashed=r8_b, r8_ns=r8_ns,
                         r9_draft=r9, r9_hashed=r9_b, r9_ns=r9_ns, s23m=m, s23m_hashed=m_b, s23m_ns=m_ns))
    return rows


def honest_separate_fundings():
    roots = []
    for k in range(ROOT_CAP):
        roots += cohort(b'H2-%d' % k, 1)[1]
    r8 = enroll_per_root(roots)
    r9 = enroll_per_root(roots, METER, ROOT_CAP, True)
    m = enroll_memo(entries_from(roots), roots)
    assert r8[0] == r9[0] == m[0] == 'accepted'
    assert r8[1] == r9[1] == m[1] == ROOT_CAP * size_formula(1)
    return dict(roots=ROOT_CAP, funding_txs=ROOT_CAP, body_bytes_each=size_formula(1),
                r8=r8[0], r9_draft=r9[0], s23m=m[0], hashed_all=m[1])


def duplicate_root_attack():
    n = 2300
    body, roots = cohort(b'A1', n, picks=[0])
    rows = []
    for copies in (256, 1024, 4096):
        rs = [roots[0]] * copies
        r9 = enroll_per_root(rs, METER, ROOT_CAP, True)
        m = enroll_memo(entries_from(rs), rs)
        row = dict(copies=copies, funding_body_bytes=len(body), r9_draft=r9[0], r9_hashed=r9[1],
                   s23m=m[0], s23m_hashed=m[1])
        if copies <= ROOT_CAP:
            r8 = enroll_per_root(rs)
            assert r8 == ('refused: root enrolled', copies * len(body)), r8
            assert r9 == ('refused: root enrolled', len(body)), r9
            assert m == ('refused: root enrolled', 0), m
            row.update(r8=r8[0], r8_hashed=r8[1])
        else:
            assert r9 == ('refused: root count limit', 0), r9
            assert m == ('refused: root count limit', 0), m
            row.update(r8='not run', r8_predicted_hashed=copies * len(body))
        rows.append(row)
    return rows


FAULTS = ('none', 'vout', 'spk', 'value', 'txid', 'dup')


def differential(cases=300):
    rng = random.Random(6050103)
    tally = {f: 0 for f in FAULTS}
    for c in range(cases):
        roots = []
        for f in range(rng.randint(1, 3)):
            n = rng.randint(1, 12)
            picks = rng.sample(range(n), rng.randint(1, n))
            roots += cohort(b'D%d-%d' % (c, f), n, picks)[1]
        rng.shuffle(roots)
        fault = FAULTS[c % len(FAULTS)]
        i = rng.randrange(len(roots))
        r = dict(roots[i])
        if fault == 'vout':
            r['vout'] = len(parse_outputs(r['body']))
        elif fault == 'spk':
            r['spk'] = P2TR + bytes(32)
        elif fault == 'value':
            r['value'] += 1
        elif fault == 'txid':
            r['txid'] = sha256d(b'forged' + r['txid'])
        roots[i] = r
        if fault == 'dup':
            roots.insert(rng.randrange(len(roots) + 1), dict(r))
        a = enroll_per_root(roots)[0]
        b = enroll_per_root(roots, METER, ROOT_CAP, True)[0]
        m = enroll_memo(entries_from(roots), roots)[0]
        assert a == b == m, (c, fault, a, b, m)
        assert (a == 'accepted') == (fault == 'none'), (c, fault, a)
        tally[fault] += 1
    return dict(cases=cases, per_fault=tally, outcome_mismatches=0)


def poisoned_copy():
    body, roots = cohort(b'P1', 4)
    off = 4 + 1 + 41 + len(varint(4)) + 43 * 1
    mut = bytearray(body)
    mut[off] ^= 1
    mut = bytes(mut)
    outs = parse_outputs(mut)
    assert outs[1][0] != roots[1]['value']
    r = dict(roots[1])
    r['body'] = mut
    r['value'] = outs[1][0]
    rs = [roots[0], r, roots[2], roots[3]]
    naive = enroll_naive_memo(rs)[0]
    r8 = enroll_per_root(rs)[0]
    m = enroll_memo(entries_from(rs), rs)[0]
    assert naive == 'accepted', naive
    assert r8 == 'refused: funding txid mismatch', r8
    assert m == 'refused: duplicate body entry', m
    return dict(mutated_output_value=outs[1][0], genuine_value=roots[1]['value'],
                naive_txid_cache=naive, r8=r8, s23m=m)


def z3_lemmas(thr):
    out = []

    def run(name, expected, cons):
        s = z3.Solver()
        s.add(*cons)
        r = str(s.check())
        assert r == expected, (name, r)
        out.append(dict(name=name, expected=expected, result=r))

    n = z3.BitVec('n', 32)
    sz = n * 43 + 53
    run('R9 per-root meter refuses a single-funding cohort within 1,024 roots and the 4,000,000-byte distinct-body bound', 'sat',
        [z3.UGE(n, 253), z3.ULE(n, ROOT_CAP), z3.ULE(sz, W_DISTINCT), z3.UGT(n * sz, METER)])
    run('for 253..1,024 roots in one funding tx, R9 meter passes exactly when roots <= %d' % thr, 'unsat',
        [z3.UGE(n, 253), z3.ULE(n, ROOT_CAP), z3.Xor(z3.ULE(n * sz, METER), z3.ULE(n, thr))])
    s64 = z3.BitVec('s', 64)
    run('1,024 roots sharing a funding body of at most 7,812 bytes exceed the R9 meter', 'unsat',
        [z3.ULE(s64, 7812), z3.UGT(s64 * ROOT_CAP, METER)])
    run('1,024 roots sharing a 7,813-byte funding body exceed the R9 meter', 'sat',
        [s64 == 7813, z3.UGT(s64 * ROOT_CAP, METER)])
    sizes = [z3.BitVec('b%d' % i, 32) for i in range(8)]
    total = sizes[0]
    for v in sizes[1:]:
        total = total + v
    run('S23-m: distinct bodies within W1-W3 (4,000,000 B) exceed the 8,000,000-byte meter', 'unsat',
        [z3.ULE(v, W_DISTINCT) for v in sizes] + [z3.ULE(total, W_DISTINCT), z3.UGT(total, METER)])
    return out


def main():
    for n in (1, 252, 253, 430, 431, 1024):
        assert len(funding_tx(b'F', n)) == size_formula(n), n
    thr = threshold()
    assert 253 <= thr < ROOT_CAP, thr
    honest = honest_single_funding(thr)
    separate = honest_separate_fundings()
    attack = duplicate_root_attack()
    diff = differential()
    poison = poisoned_copy()
    lemmas = z3_lemmas(thr)
    me = Path(__file__).read_bytes()
    big = [row for row in honest if row['roots'] == ROOT_CAP][0]
    receipt = dict(
        schema='sitoshi/redteam-0103-s23-enroll-meter/1',
        target='SIT-BIP-0103 R9 S23 draft (Turn 601): 1,024-root cap, 255 change scripts, 8,000,000-byte enroll meter',
        self_sha256=hashlib.sha256(me).hexdigest(),
        constants=dict(meter_bytes=METER, root_cap=ROOT_CAP, w1_w3_distinct_bytes=W_DISTINCT),
        r9_single_funding_root_threshold=thr,
        honest_single_funding=honest,
        honest_separate_fundings=separate,
        duplicate_root_attack=attack,
        differential=diff,
        poisoned_copy=poison,
        z3=lemmas,
        required_rule=('S23-m: enroll carries a txid-keyed funding body map; refuse duplicate keys, unreferenced bodies and '
                       'sha256d(body) != key; refuse duplicate roots and root count > 1,024 before any body work; hash and parse '
                       'each distinct body exactly once; each root is a map lookup plus output compare; meter distinct body bytes. '
                       'Never skip hashing a body copy because its claimed txid was seen before.'),
        verdict=('R9 per-root meter refuses honest single-funding cohorts above %d roots (1,024 roots: %d B body, R8 accepts '
                 'after %d B hashed). S23-m accepts every W1-W3-legal layout with hashed bytes = distinct body bytes and '
                 'matched R8 on %d differential cases.') % (thr, big['funding_body_bytes'], big['r8_hashed'], diff['cases']),
        scope='Python model of the S22/R5 enroll read paths with real tx serialization and double SHA-256; not the frozen R8 code itself.',
        v0_4='unaffected: R8 frozen',
        veto_status=dict(v0_4_open_blockers=[], v0_5_blockers=[
            'SIT-BIP-0103 S23: replace the per-root re-read meter with S23-m (read each distinct body once); otherwise C7.roots_1024 cannot match R8',
            'SIT-BIP-0102 R5.7-g4 logged-vsize fix (Turn 600) still open']),
        verify_cmd='python3 implementation/redteam/sweep_0103_s23_enroll_meter_audit.py')
    print(json.dumps(receipt, indent=1, sort_keys=True))
    print('PASS Red-Team S23 enroll meter audit: R9 cutoff %d roots per single P2TR funding tx; 1,024 roots R8 hashed %d B, '
          'R9 %s, S23-m %d B; duplicate-root spam S23-m 0 B; differential %d/0 mismatches; poisoned copy naive=%s S23-m=%s; Z3 %d/%d'
          % (thr, big['r8_hashed'], big['r9_draft'], big['s23m_hashed'], diff['cases'], poison['naive_txid_cache'],
             poison['s23m'], len(lemmas), len(lemmas)))


if __name__ == '__main__':
    main()

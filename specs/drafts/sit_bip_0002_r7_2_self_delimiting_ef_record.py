#!/usr/bin/env python3
# SIT-BIP-0002 R7.2: self-delimiting ML-DSA-44 Elias-Fano relay record (relay-only).
#
# R7 (T2441) fixed one relay codec: c~||z (2,336 B) unchanged, then a canonical
# Elias-Fano hint field. R7.1 (T2447) gated it on worst-case native decode cost.
# R7 checked the record length (2,337..2,393 B) against an external length, so a
# stream of records would still carry one 3-byte CompactSize per record.
#
# R7.2 pins the bit layout (MSB-first) as normative text:
#   R7.2a header: n in 7 bits; n > 80 rejects.
#   R7.2b for n >= 1: l = floor(log2(1024/n)), B = 1024 >> l.
#   R7.2c n low parts of l bits each, ascending global position p = 256*i + j.
#   R7.2d bit vector of n + B - 1 bits; bit (p_k >> l) + k is set; exactly n ones.
#   R7.2e zero padding to a byte boundary; any nonzero padding bit rejects.
#   R7.2f size(n) = ceil((7 + n*l + n + B - 1) / 8) for n >= 1, and 1 B for n = 0.
#   R7.2g the stream parser reads 2,336 B and then the hint field, never past size(n),
#         and rejects truncation and any record count other than the transaction's.
# 0 consensus bytes. The consensus signature stays 2,420 B; wtxid is computed over rebuilt bytes.
import hashlib, json, math, random, sys, time

N_POS = 1024
OMEGA = 80
K = 4
NC = 256
CT_Z = 2336
SIG = 2420
HINT = OMEGA + K
R7_WORST_RECORD = 2393
R7_WORST_COUNTS = [79, 80]
R7_INFO_FLOOR = 51


def lowbits(n):
    if n == 0:
        return 0
    l = 0
    while (N_POS >> (l + 1)) >= n:
        l += 1
    return l


def ef_bits(n):
    if n == 0:
        return 7
    l = lowbits(n)
    return 7 + n * l + n + (N_POS >> l) - 1


def ef_size(n):
    return (ef_bits(n) + 7) // 8


class BitW:
    def __init__(self):
        self.bits = []

    def put(self, v, k):
        for t in range(k - 1, -1, -1):
            self.bits.append((v >> t) & 1)

    def tobytes(self):
        b = self.bits + [0] * (-len(self.bits) % 8)
        out = bytearray()
        for i in range(0, len(b), 8):
            v = 0
            for x in b[i:i + 8]:
                v = (v << 1) | x
            out.append(v)
        return bytes(out)


class BitR:
    def __init__(self, b):
        self.b = b
        self.i = 0

    def get(self, k):
        v = 0
        for _ in range(k):
            byte = self.b[self.i >> 3]
            v = (v << 1) | ((byte >> (7 - (self.i & 7))) & 1)
            self.i += 1
        return v


def ef_encode(pos):
    n = len(pos)
    if n > OMEGA or any(not 0 <= p < N_POS for p in pos) or any(pos[i] <= pos[i - 1] for i in range(1, n)):
        raise ValueError('bad set')
    w = BitW()
    w.put(n, 7)
    if n:
        l = lowbits(n)
        L = n + (N_POS >> l) - 1
        for p in pos:
            w.put(p & ((1 << l) - 1), l)
        vec = [0] * L
        for k, p in enumerate(pos):
            vec[(p >> l) + k] = 1
        for b in vec:
            w.put(b, 1)
    out = w.tobytes()
    if len(out) != ef_size(n):
        raise AssertionError('size')
    return out


def ef_decode(buf, off):
    if off >= len(buf):
        raise ValueError('eof')
    n = buf[off] >> 1
    if n > OMEGA:
        raise ValueError('n>omega')
    sz = ef_size(n)
    if off + sz > len(buf):
        raise ValueError('truncated')
    field = bytes(buf[off:off + sz])
    r = BitR(field)
    r.get(7)
    pos = []
    if n:
        l = lowbits(n)
        L = n + (N_POS >> l) - 1
        lows = [r.get(l) for _ in range(n)]
        ones = [k for k in range(L) if r.get(1)]
        if len(ones) != n:
            raise ValueError('ones')
        pos = [((ones[k] - k) << l) | lows[k] for k in range(n)]
        for k in range(1, n):
            if pos[k] <= pos[k - 1]:
                raise ValueError('order')
    rem = sz * 8 - r.i
    if rem and r.get(rem):
        raise ValueError('padding')
    if ef_encode(pos) != field:
        raise ValueError('noncanonical')
    return pos, sz


def stock_to_set(h):
    pos = []
    prev = 0
    for i in range(K):
        cnt = h[OMEGA + i]
        if cnt < prev or cnt > OMEGA:
            return None
        for j in range(prev, cnt):
            if j > prev and h[j] <= h[j - 1]:
                return None
            pos.append(i * NC + h[j])
        prev = cnt
    for j in range(prev, OMEGA):
        if h[j]:
            return None
    return pos


def set_to_stock(pos):
    h = bytearray(HINT)
    idx = 0
    for i in range(K):
        for p in pos:
            if p // NC == i:
                h[idx] = p % NC
                idx += 1
        h[OMEGA + i] = idx
    return bytes(h)


def compact(sig):
    if len(sig) != SIG:
        return None
    pos = stock_to_set(sig[CT_Z:])
    if pos is None:
        return None
    return bytes(sig[:CT_Z]) + ef_encode(pos)


def parse_stream(buf):
    out = []
    off = 0
    while off < len(buf):
        if len(buf) - off < CT_Z + 1:
            raise ValueError('short')
        pos, sz = ef_decode(buf, off + CT_Z)
        out.append(bytes(buf[off:off + CT_Z]) + set_to_stock(pos))
        off += CT_Z + sz
    return out


def parse_expected(buf, count):
    out = parse_stream(buf)
    if len(out) != count:
        raise ValueError('count')
    return out


def flip(b, bit):
    m = bytearray(b)
    m[bit >> 3] ^= 0x80 >> (bit & 7)
    return bytes(m)


def z3_lemmas():
    import z3
    n = z3.Int('n')
    l = z3.Int('l')
    npw = z3.Sum([z3.If(l == k, n * (2 ** k), 0) for k in range(11)])
    nl = z3.Sum([z3.If(l == k, n * k, 0) for k in range(11)])
    bk = z3.Sum([z3.If(l == k, N_POS >> k, 0) for k in range(11)])
    bits = 7 + nl + n + bk - 1
    base = [n >= 1, n <= OMEGA, l >= 0, l <= 10, npw <= N_POS, 2 * npw > N_POS]

    def unsat(*extra):
        s = z3.Solver()
        s.add(*base)
        s.add(*extra)
        return s.check() == z3.unsat

    s = z3.Solver()
    s.add(*base)
    s.add(n == 80, bits > 448)
    attained = s.check() == z3.sat
    table_ok = True
    for v in range(1, OMEGA + 1):
        s = z3.Solver()
        s.add(*base)
        s.add(n == v)
        if s.check() != z3.sat or s.model().eval(bits).as_long() != ef_bits(v):
            table_ok = False
        s.add(bits != ef_bits(v))
        if s.check() != z3.unsat:
            table_ok = False
    return {'bits_le_456': unsat(bits > 456), '57B_only_n79_80': unsat(bits > 448, n < 79),
            '57B_attained': attained, 'z3_table_equals_python': table_ok, 'header_fits_7_bits': OMEGA < 128}


def main():
    t0 = time.time()
    checks = {}
    rng = random.Random(7202)
    sizes = {n: ef_size(n) for n in range(OMEGA + 1)}
    worst = max(sizes.values())
    worst_counts = [n for n in sizes if sizes[n] == worst]
    checks['size_table_worst_57_at_79_80'] = worst == 57 and worst_counts == R7_WORST_COUNTS
    checks['worst_record_2393_matches_r7'] = CT_Z + worst == R7_WORST_RECORD
    checks['size_monotone_in_n'] = all(sizes[n] <= sizes[n + 1] for n in range(OMEGA))
    total = sum(math.comb(N_POS, n) for n in range(OMEGA + 1))
    floor_bits = (total - 1).bit_length()
    floor_bytes = (floor_bits + 7) // 8
    checks['info_floor_51'] = floor_bytes == R7_INFO_FLOOR
    z = z3_lemmas()
    checks['z3_bits_le_456'] = z['bits_le_456']
    checks['z3_57B_only_n79_80'] = z['57B_only_n79_80']
    checks['z3_57B_attained'] = z['57B_attained']
    checks['z3_table_equals_python'] = z['z3_table_equals_python']

    struct_ok = True
    nsets = 0
    for n in range(OMEGA + 1):
        sets = [list(range(N_POS - n, N_POS)), list(range(n))]
        sets += [sorted(rng.sample(range(N_POS), n)) for _ in range(64)]
        for s in sets:
            e = ef_encode(s)
            p, sz = ef_decode(e, 0)
            if p != s or sz != sizes[n] or len(e) != sizes[n] or stock_to_set(set_to_stock(s)) != s:
                struct_ok = False
            nsets += 1
    checks['structural_roundtrip_81_counts'] = struct_ok

    import oqs
    alg = 'ML-DSA-44'
    items = []
    for kk in range(8):
        with oqs.Signature(alg) as s:
            pk = s.generate_keypair()
            for m in range(12):
                msg = hashlib.sha256(b'sitoshi-r7.2|%d|%d' % (kk, m)).digest()
                items.append((msg, bytes(s.sign(msg)), bytes(pk)))
    ver = oqs.Signature(alg)

    def vfy(msg, sig, pk):
        try:
            return bool(ver.verify(msg, sig, pk))
        except Exception:
            return False

    def outcome(rec, msg, pk):
        try:
            sigs = parse_expected(rec, 1)
        except ValueError:
            return 'reject'
        return 'accepted' if vfy(msg, sigs[0], pk) else 'verify_fail'

    checks['fresh_96_stock_verify'] = all(len(sig) == SIG and vfy(m, sig, pk) for m, sig, pk in items)
    recs = [compact(sig) for _, sig, _ in items]
    checks['fresh_96_compactable'] = all(r is not None for r in recs)
    counts = [len(stock_to_set(sig[CT_Z:])) for _, sig, _ in items]
    stream = b''.join(recs)
    td = time.perf_counter_ns()
    rebuilt = parse_expected(stream, len(items))
    parse_ns = (time.perf_counter_ns() - td) / len(items)
    checks['stream_parse_no_lengths_byte_exact'] = all(rb == sig for rb, (_, sig, _) in zip(rebuilt, items))
    checks['stream_rebuilt_verify'] = all(vfy(m, rb, pk) for rb, (m, _, pk) in zip(rebuilt, items))
    native_framed = len(items) * (SIG + 3)
    r7_external = sum(len(r) + 3 for r in recs)
    r72 = len(stream)
    checks['framing_saving_3B_per_record'] = r7_external - r72 == 3 * len(recs) and all(253 <= len(r) <= 65535 for r in recs)
    checks['records_within_2337_2393'] = all(CT_Z + 1 <= len(r) <= R7_WORST_RECORD for r in recs)

    last = len(stream) - len(recs[-1])
    trunc_rej = 0
    trunc_tot = 0
    for cut in range(last, len(stream)):
        trunc_tot += 1
        try:
            parse_expected(stream[:cut], len(items))
        except ValueError:
            trunc_rej += 1
    checks['truncation_all_rejected'] = trunc_rej == trunc_tot and trunc_tot > 0
    trail_rej = 0
    extras = [bytes(1), bytes(57), bytes(CT_Z), bytes(CT_Z + 1), bytes([255]) * R7_WORST_RECORD]
    for extra in extras:
        try:
            parse_expected(stream + extra, len(items))
        except ValueError:
            trail_rej += 1
    checks['trailing_all_rejected'] = trail_rej == len(extras)

    mut = {'header': [0, 0], 'hint_body': [0, 0], 'padding': [0, 0], 'z_or_ctilde': [0, 0]}
    accepted_mutants = 0
    padding_reject_exact = True
    for rnd in range(4):
        for (m, sig, pk), rec in zip(items, recs):
            n = len(stock_to_set(sig[CT_Z:]))
            bits = ef_bits(n)
            sz = ef_size(n)
            base = CT_Z * 8
            targets = [('header', base + rng.randrange(7)), ('z_or_ctilde', rng.randrange(base))]
            if bits > 7:
                targets.append(('hint_body', base + rng.randrange(7, bits)))
            if sz * 8 > bits:
                targets.append(('padding', base + rng.randrange(bits, sz * 8)))
            for kind, bit in targets:
                o = outcome(flip(rec, bit), m, pk)
                mut[kind][1] += 1
                if o != 'accepted':
                    mut[kind][0] += 1
                else:
                    accepted_mutants += 1
                if kind == 'padding' and o != 'reject':
                    padding_reject_exact = False
    checks['mutants_never_accepted'] = accepted_mutants == 0
    checks['padding_flips_rejected_by_parser'] = padding_reject_exact and mut['padding'][1] > 0

    nc_tot = 0
    nc_ok = 0
    for m, sig, pk in items[:24]:
        h = bytearray(sig[CT_Z:])
        variants = []
        if h[OMEGA + K - 1] < OMEGA:
            v = bytearray(h)
            v[OMEGA - 1] = 1
            variants.append(v)
        prev = 0
        for i in range(K):
            cnt = h[OMEGA + i]
            if cnt - prev >= 2:
                v = bytearray(h)
                v[prev], v[prev + 1] = v[prev + 1], v[prev]
                variants.append(v)
                break
            prev = cnt
        for v in variants:
            nc_tot += 1
            s2 = bytes(sig[:CT_Z]) + bytes(v)
            if stock_to_set(v) is None and compact(s2) is None and not vfy(m, s2, pk):
                nc_ok += 1
    checks['noncanonical_stock_not_compacted_and_rejected'] = nc_ok == nc_tot and nc_tot > 0

    failures = [k for k, v in checks.items() if not v]
    out = {
        'token': 'R72_SELF_DELIMITING_EF_RECORD',
        'rules': {
            'R7.2a': 'n in first 7 bits after 2,336 B c~||z; n > 80 rejects',
            'R7.2b': 'l = floor(log2(1024/n)), B = 1024 >> l',
            'R7.2c': 'n low parts, l bits each, ascending global positions',
            'R7.2d': 'n + B - 1 bit vector, bit (p_k >> l) + k set, exactly n ones',
            'R7.2e': 'zero padding to byte boundary; nonzero padding rejects',
            'R7.2f': 'size(n) = ceil((7 + n*l + n + B - 1)/8); 1 B at n = 0',
            'R7.2g': 'parser needs no length prefix; rejects truncation and wrong record count'},
        'size_table_bytes': sizes,
        'worst_hint_bytes': worst,
        'worst_counts': worst_counts,
        'worst_record_self_delimited': CT_Z + worst,
        'worst_record_r7_with_compactsize': CT_Z + worst + 3,
        'info_floor_bits': floor_bits,
        'info_floor_bytes': floor_bytes,
        'z3': z,
        'structural_sets': nsets,
        'fresh': {'payments': len(items), 'hint_count_min_max': [min(counts), max(counts)],
                  'native_framed_bytes': native_framed, 'r7_external_length_bytes': r7_external,
                  'r72_stream_bytes': r72, 'saved_vs_r7_external': r7_external - r72,
                  'saved_vs_native_framed': native_framed - r72,
                  'python_parse_ns_per_record_diagnostic': round(parse_ns, 1)},
        'mutations_rejected_or_verify_fail': mut,
        'accepted_mutants': accepted_mutants,
        'truncation_rejected': [trunc_rej, trunc_tot],
        'trailing_rejected': [trail_rej, len(extras)],
        'noncanonical_stock_controls': [nc_ok, nc_tot],
        'scope': 'Relay-only framing. 0 consensus bytes; consensus signature stays 2,420 B; wtxid over rebuilt bytes. No R6.5 price or cap changed (Z4 freeze 535d800c00b75bd4). Python timing is diagnostic only. The normative layout here is self-contained; if it differs bit-for-bit from the R7 reference, R7.1 native timing must be rerun on it.',
        'handoff': 'T2445 2,386 B self-delimited candidate may replace this layout only after passing R7.1a-c (worst-shape native decode <= 5% of verify, tables <= 64 KiB, reference equivalence).',
        'checks': checks,
        'checks_passed': len(checks) - len(failures),
        'checks_total': len(checks),
        'failures': failures,
        'runtime_s': round(time.time() - t0, 2)}
    print(json.dumps(out, indent=1))
    if failures:
        print('FAIL: SIT-BIP-0002 R7.2 | ' + ','.join(failures))
        sys.exit(1)
    print('PASS: SIT-BIP-0002 R7.2 | R72_SELF_DELIMITING_EF_RECORD | worst=%d B (R7+CompactSize %d) saved=%d B/%d records | %d/%d checks' % (
        CT_Z + worst, CT_Z + worst + 3, r7_external - r72, len(recs), len(checks), len(checks)))


if __name__ == '__main__':
    main()

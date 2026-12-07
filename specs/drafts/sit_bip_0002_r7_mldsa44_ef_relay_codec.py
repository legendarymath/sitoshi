#!/usr/bin/env python3
# SIT-BIP-0002 R7: canonical ML-DSA-44 relay hint codec (relay-only, 0 consensus bytes).
#
# R7.1 Relay record = sig[0:2336] (c_tilde || z, unchanged) || EF(h), where EF is the
#      fixed-universe (U = 4*256) Elias-Fano code of the global hint positions,
#      prefixed by one count byte n (0..80). Record length is supplied by framing.
# R7.2 A record is rejected before decoding unless 2,337 <= len <= 2,393. The decoder
#      must re-encode its output to the identical bytes, so every hint set has exactly one
#      relay encoding. The rebuilt 2,420-byte signature is the consensus object
#      (wtxid is computed over it).
# R7.3 A relay codec is admissible only if its native decode cost is <= 5% of stock
#      ML-DSA-44 verification on the reference CPU. Among admissible codecs, choose the
#      one with the fewest bytes. On archived T2433/T2437 data this selects Elias-Fano.
# R7.4 Non-canonical native hint fields are not relayed in compact form.
import json, math, random, statistics, sys, time
import oqs

ALG = 'ML-DSA-44'
K, N, OMEGA = 4, 256, 80
U = K * N
SIG_BYTES = 2420
HINT_OFF = 2336
HINT_BYTES = OMEGA + K
MAX_RECORD = 2393
DECODE_SHARE_MAX = 0.05

ARCHIVED = {
    'stock_verify_ns_T2437': 19828.28125,
    'native_decode_ns_T2433': {'trim': 175.05403645833331, 'elias_fano': 382.95703125, 'remaining_count_rans': 2421.026692708333},
    'ranked_field_added_ns_T2437': 364231.1979166666,
    'signature_item_bytes_96_T2433': {'original': 232608, 'trim': 231084, 'elias_fano': 229242, 'remaining_count_rans': 229073},
}


def unpack_hint(h):
    if len(h) != HINT_BYTES:
        return None
    out = []
    idx = 0
    for i in range(K):
        c = h[OMEGA + i]
        if c < idx or c > OMEGA:
            return None
        first = idx
        while idx < c:
            if idx > first and h[idx - 1] >= h[idx]:
                return None
            out.append(i * N + h[idx])
            idx += 1
    for j in range(idx, OMEGA):
        if h[j] != 0:
            return None
    return out


def pack_hint(pos):
    h = bytearray(HINT_BYTES)
    idx = 0
    for i in range(K):
        for p in pos:
            if p // N == i:
                h[idx] = p % N
                idx += 1
        h[OMEGA + i] = idx
    return bytes(h)


def low_bits(n):
    return max(0, (U // n).bit_length() - 1)


def ef_encode(pos):
    n = len(pos)
    assert n <= OMEGA and all(0 <= p < U for p in pos)
    assert all(a < b for a, b in zip(pos, pos[1:]))
    if n == 0:
        return bytes([0])
    l = low_bits(n)
    bits = []
    for p in pos:
        for k in range(l - 1, -1, -1):
            bits.append((p >> k) & 1)
    prev = 0
    for p in pos:
        hi = p >> l
        bits.extend([0] * (hi - prev))
        bits.append(1)
        prev = hi
    while len(bits) % 8:
        bits.append(0)
    body = bytearray()
    for i in range(0, len(bits), 8):
        v = 0
        for bt in bits[i:i + 8]:
            v = (v << 1) | bt
        body.append(v)
    return bytes([n]) + bytes(body)


def ef_decode(b):
    if len(b) < 1:
        return None
    n = b[0]
    if n > OMEGA:
        return None
    if n == 0:
        return [] if len(b) == 1 else None
    l = low_bits(n)
    bits = [(byte >> (7 - k)) & 1 for byte in b[1:] for k in range(8)]
    if len(bits) < n * l:
        return None
    lows = []
    for i in range(n):
        v = 0
        for k in range(l):
            v = (v << 1) | bits[i * l + k]
        lows.append(v)
    idx = n * l
    hi = 0
    out = []
    while len(out) < n:
        if idx >= len(bits):
            return None
        if bits[idx]:
            p = (hi << l) | lows[len(out)]
            if p >= U:
                return None
            out.append(p)
        else:
            hi += 1
            if (hi << l) >= U:
                return None
        idx += 1
    if any(a >= c for a, c in zip(out, out[1:])):
        return None
    if ef_encode(out) != bytes(b):
        return None
    return out


def bound(n):
    if n == 0:
        return 1
    l = low_bits(n)
    return 1 + (n * l + n + ((U - 1) >> l) + 7) // 8


def to_relay(sig):
    if len(sig) != SIG_BYTES:
        return None
    pos = unpack_hint(sig[HINT_OFF:])
    if pos is None:
        return None
    return sig[:HINT_OFF] + ef_encode(pos)


def from_relay(rec):
    if not (HINT_OFF + 1 <= len(rec) <= MAX_RECORD):
        return None
    pos = ef_decode(rec[HINT_OFF:])
    if pos is None:
        return None
    return rec[:HINT_OFF] + pack_hint(pos)


def main():
    t0 = time.time()
    checks = {}
    rng = random.Random(2439)

    # Structural: every legal hint count, edge and random sets.
    worst = max(bound(n) for n in range(OMEGA + 1))
    worst_ns = [n for n in range(OMEGA + 1) if bound(n) == worst]
    struct_ok = True
    sharp_ok = True
    sets_tested = 0
    for n in range(OMEGA + 1):
        cases = [list(range(n)), list(range(U - n, U))]
        for _ in range(20):
            cases.append(sorted(rng.sample(range(U), n)))
        for s in cases:
            sets_tested += 1
            e = ef_encode(s)
            if ef_decode(e) != s or len(e) > bound(n):
                struct_ok = False
            if unpack_hint(pack_hint(s)) != s:
                struct_ok = False
        if len(ef_encode(list(range(U - n, U)))) != bound(n):
            sharp_ok = False
    checks['structural_roundtrip_all_81_counts'] = struct_ok
    checks['bound_sharp_every_count'] = sharp_ok
    checks['worst_record_is_2393'] = (HINT_OFF + worst == MAX_RECORD)
    total_sets = sum(math.comb(U, n) for n in range(OMEGA + 1))
    info_min_bytes = ((total_sets - 1).bit_length() + 7) // 8
    checks['ef_worst_above_info_floor'] = worst >= info_min_bytes

    # Fresh liboqs payments.
    verifier = oqs.Signature(ALG)
    native_total = 0
    relay_total = 0
    rt_ok = 0
    stock_ok = 0
    mut_rejected = 0
    mut_total = 0
    frame_rejected = 0
    frame_total = 0
    noncanon_rejected = 0
    noncanon_total = 0
    dec_ns = []
    ver_ns = []
    hint_counts = []
    for i in range(96):
        signer = oqs.Signature(ALG)
        pk = signer.generate_keypair()
        msg = rng.getrandbits(256).to_bytes(32, 'big')
        sig = signer.sign(msg)
        native_total += len(sig)
        rec = to_relay(sig)
        if rec is None:
            continue
        hint_counts.append(rec[HINT_OFF])
        relay_total += len(rec)
        a = time.perf_counter_ns()
        back = from_relay(rec)
        b = time.perf_counter_ns()
        ok = verifier.verify(msg, back, pk) if back is not None else False
        c = time.perf_counter_ns()
        dec_ns.append(b - a)
        ver_ns.append(c - b)
        if back == sig:
            rt_ok += 1
        if ok:
            stock_ok += 1
        # bit flips inside the EF field (count byte included)
        for _ in range(4):
            mut_total += 1
            m = bytearray(rec)
            j = rng.randrange(HINT_OFF, len(rec))
            m[j] ^= 1 << rng.randrange(8)
            r = from_relay(bytes(m))
            if r is None or (r != sig and not verifier.verify(msg, r, pk)):
                mut_rejected += 1
        # framing attacks: truncation, extra byte, oversize
        for bad in (rec[:-1], rec + bytes([0]), rec + bytes(MAX_RECORD + 1 - len(rec))):
            frame_total += 1
            if from_relay(bad) is None:
                frame_rejected += 1
        # non-canonical native hint (trailing nonzero slot) is never compacted
        cnt = sig[HINT_OFF + OMEGA + K - 1]
        if cnt < OMEGA:
            noncanon_total += 1
            nc = bytearray(sig)
            nc[HINT_OFF + OMEGA - 1] = 1
            if to_relay(bytes(nc)) is None:
                noncanon_rejected += 1
    checks['fresh_96_roundtrip_byte_exact'] = rt_ok == 96
    checks['fresh_96_stock_verify'] = stock_ok == 96
    checks['ef_bitflips_all_rejected'] = mut_total > 0 and mut_rejected == mut_total
    checks['framing_attacks_rejected'] = frame_rejected == frame_total
    checks['noncanonical_native_not_compacted'] = noncanon_rejected == noncanon_total
    checks['records_within_policy_max'] = relay_total <= 96 * MAX_RECORD

    # R7.3 codec admissibility on archived native numbers.
    stock = ARCHIVED['stock_verify_ns_T2437']
    dec = dict(ARCHIVED['native_decode_ns_T2433'])
    dec['ranked_field'] = ARCHIVED['ranked_field_added_ns_T2437']
    shares = {k: v / stock for k, v in dec.items()}
    admissible = [k for k, v in shares.items() if v <= DECODE_SHARE_MAX]
    by = ARCHIVED['signature_item_bytes_96_T2433']
    chosen = min((k for k in admissible if k in by), key=lambda k: by[k])
    checks['r7_3_selects_elias_fano'] = chosen == 'elias_fano'
    checks['r7_3_rejects_rans_and_ranked'] = ('remaining_count_rans' not in admissible) and ('ranked_field' not in admissible)

    passed = sum(1 for v in checks.values() if v)
    report = {
        'token': 'R7_MLDSA44_EF_RELAY_CODEC',
        'worst_hint_bytes': worst,
        'worst_hint_counts': worst_ns,
        'worst_record_bytes': HINT_OFF + worst,
        'info_theoretic_min_hint_bytes': info_min_bytes,
        'ef_worst_overhead_vs_min_bytes': worst - info_min_bytes,
        'structural_sets_tested': sets_tested,
        'fresh': {
            'payments': 96,
            'native_bytes': native_total,
            'relay_bytes': relay_total,
            'saved_bytes': native_total - relay_total,
            'hint_count_min_max': [min(hint_counts), max(hint_counts)] if hint_counts else None,
            'bitflips': [mut_rejected, mut_total],
            'framing': [frame_rejected, frame_total],
            'python_decode_ns_median_diagnostic': statistics.median(dec_ns) if dec_ns else None,
            'stock_verify_ns_median_diagnostic': statistics.median(ver_ns) if ver_ns else None,
        },
        'r7_3_decode_share_of_stock': {k: round(v, 4) for k, v in shares.items()},
        'r7_3_admissible': admissible,
        'r7_3_chosen': chosen,
        'scope': 'Relay-only codec; consensus signature stays 2,420 B; wtxid over rebuilt bytes. Python timings are diagnostic; R7.3 uses archived native T2433/T2437 numbers. No R6.5 price or cap changed (Z4 freeze 535d800c00b75bd4 untouched).',
        'checks': checks,
        'checks_passed': passed,
        'checks_total': len(checks),
        'runtime_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1))
    if passed != len(checks):
        print('FAIL: SIT-BIP-0002 R7 | ' + str(passed) + '/' + str(len(checks)) + ' checks')
        sys.exit(1)
    print('PASS: SIT-BIP-0002 R7 | R7_MLDSA44_EF_RELAY_CODEC | worst_record=' + str(HINT_OFF + worst) + ' saved=' + str(native_total - relay_total) + 'B/96 chosen=' + chosen + ' | ' + str(passed) + '/' + str(len(checks)) + ' checks')


if __name__ == '__main__':
    main()

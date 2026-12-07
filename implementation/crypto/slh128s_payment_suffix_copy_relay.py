"""Measure a bounded, lossless reply format for independently signed payments.

Both formats carry magic, mode and count. Keys and ordered messages are supplied
by the application. A compact reply adds a little-endian presence bitmap. A set
bit introduces a big-endian 16-bit word: five bits of prior record index and
nine bits of suffix length in 16-byte units. The literal prefix follows. An
unset bit introduces a full signature. All signatures undergo stock verification.

For each depth d, partition records by their final d units. The first member
of each class in transmission order must supply unit d from the end. Every
later member can copy it. Choosing the longest prior suffix realizes all these
savings simultaneously. Summing n - class_count(d) gives the exact maximum
number of omitted units for this format. Depth one also fixes the number of
reference words. Thus reordering cannot improve the encoded length, even if
communicating the permutation were free. This bound is specific to one suffix
reference per record. It makes no claim about general signature compression.
"""
import hashlib
import json
import os
import platform
import random
import statistics
import struct
import time

import oqs


ALG = 'SLH_DSA_PURE_SHA2_128S'
MAGIC = b'SLS1'
RAW, COPY = 0, 1
UNIT = 16
SIZE = 7856
MAX_COUNT = 32
HEADER = 6


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def header(mode, count):
    return MAGIC + bytes((mode, count))


def validate_records(records):
    if not 1 <= len(records) <= MAX_COUNT or any(len(s) != SIZE for s in records):
        raise ValueError('signature dimensions')


def common_units(left, right):
    end = SIZE
    while end and left[end - UNIT:end] == right[end - UNIT:end]:
        end -= UNIT
    return (SIZE - end) // UNIT


def encode(records):
    validate_records(records)
    n = len(records)
    raw = header(RAW, n) + b''.join(records)
    bitmap = bytearray((n + 7) // 8)
    body = bytearray()
    omitted = refs = 0
    for i, signature in enumerate(records):
        best = parent = 0
        for j in range(i):
            units = common_units(signature, records[j])
            if units > best:
                best, parent = units, j
        if best:
            bitmap[i // 8] |= 1 << (i % 8)
            body.extend(struct.pack('>H', (parent << 9) | best))
            refs += 1
            omitted += best
        body.extend(signature[:SIZE - UNIT * best])
    compact = header(COPY, n) + bytes(bitmap) + bytes(body)
    chosen = compact if len(compact) < len(raw) else raw
    return raw, chosen, omitted, refs


def decode(packet, expected_count):
    if len(packet) < HEADER or packet[:4] != MAGIC:
        raise ValueError('reply header')
    mode, n = packet[4:6]
    if n != expected_count or not 1 <= n <= MAX_COUNT:
        raise ValueError('reply count')
    raw_size = HEADER + n * SIZE
    if mode == RAW:
        if len(packet) != raw_size:
            raise ValueError('raw length')
        return [packet[p:p + SIZE] for p in range(HEADER, raw_size, SIZE)]
    bitmap_size = (n + 7) // 8
    pos = HEADER + bitmap_size
    if mode != COPY or not pos <= len(packet) < raw_size:
        raise ValueError('compact header or length')
    flags = int.from_bytes(packet[HEADER:pos], 'little')
    if flags >> n:
        raise ValueError('unused bitmap bits')
    result = []
    for i in range(n):
        suffix = b''
        if flags & (1 << i):
            if pos + 2 > len(packet):
                raise ValueError('short reference')
            word = int.from_bytes(packet[pos:pos + 2], 'big')
            pos += 2
            parent, units = word >> 9, word & 511
            if parent >= i or not 1 <= units <= SIZE // UNIT:
                raise ValueError('reference bounds')
            suffix = result[parent][-UNIT * units:]
        end = pos + SIZE - len(suffix)
        if end > len(packet):
            raise ValueError('short literal')
        result.append(packet[pos:end] + suffix)
        pos = end
    if pos != len(packet):
        raise ValueError('trailing bytes')
    return result


def size_oracle(records):
    n = len(records)
    omitted = refs = 0
    for depth in range(UNIT, SIZE + 1, UNIT):
        duplicate_count = n - len({s[-depth:] for s in records})
        if not duplicate_count:
            break
        if depth == UNIT:
            refs = duplicate_count
        omitted += duplicate_count
    raw_size = HEADER + n * SIZE
    compact_size = raw_size + (n + 7) // 8 + 2 * refs - UNIT * omitted
    return min(raw_size, compact_size), omitted, refs


def checked_encoding(records):
    raw, chosen, omitted, refs = encode(records)
    require((len(chosen), omitted, refs) == size_oracle(records), 'partition bound')
    require(decode(raw, len(records)) == records, 'raw round trip')
    require(decode(chosen, len(records)) == records, 'compact round trip')
    return raw, chosen, omitted, refs


def framing_controls():
    # Exact repeats reach the maximum suffix and require a zero-length literal.
    base = bytes(SIZE)
    _, pair, _, _ = checked_encoding([base, base])
    require(pair[4] == COPY, 'repeat mode')
    offset = HEADER + 1 + SIZE
    for word in (0, 492, (1 << 9) | 491):
        changed = pair[:offset] + struct.pack('>H', word) + pair[offset + 2:]
        expect_invalid(changed, 2)
    expect_invalid(pair[:offset + 1], 2)
    expect_invalid(pair + b'x', 2)
    expect_invalid(pair[:HEADER] + bytes([pair[HEADER] | 128]) + pair[HEADER + 1:], 2)
    expect_invalid(pair, 1)
    expect_invalid(header(RAW, 0), 0)
    expect_invalid(header(RAW, 33), 33)
    # Nested matches, two suffix classes, and a 32nd record copying record 30.
    blocks = [bytes([i]) * SIZE for i in range(31)]
    checked_encoding(blocks + [blocks[30]])
    nested = [base, bytes([1]) * UNIT + base[UNIT:], bytes([2]) * (SIZE - UNIT) + base[-UNIT:], bytes([3]) * SIZE]
    for i in range(len(nested)):
        checked_encoding(nested[i:] + nested[:i])


def expect_invalid(packet, count):
    try:
        decode(packet, count)
    except ValueError:
        return
    raise AssertionError('malformed reply accepted')


def verify_reply(verifier, pk, messages, packet):
    sigs = decode(packet, len(messages))
    return all(verifier.verify(m, s, pk) for m, s in zip(messages, sigs))


def panel(verifier, pk, messages, sigs, key_number):
    n = len(sigs)
    raw, chosen, omitted, refs = checked_encoding(sigs)
    rng = random.Random(1000 * key_number + n)
    for _ in range(6):
        permutation = list(sigs)
        rng.shuffle(permutation)
        _, reordered, u, r = checked_encoding(permutation)
        require((len(reordered), u, r) == (len(chosen), omitted, refs), 'order dependence')
    require(verify_reply(verifier, pk, messages, raw), 'raw warmup')
    require(verify_reply(verifier, pk, messages, chosen), 'chosen warmup')
    changed = list(messages)
    changed[-1] = hashlib.sha256(b'negative' + changed[-1]).digest()
    require(not verify_reply(verifier, pk, changed, chosen), 'changed payment accepted')
    costs = {'raw': [], 'chosen': []}
    packets = {'raw': raw, 'chosen': chosen}
    for rep in range(8):
        order = ('raw', 'chosen') if rep % 2 == 0 else ('chosen', 'raw')
        for label in order:
            start = time.thread_time_ns()
            ok = verify_reply(verifier, pk, messages, packets[label])
            elapsed = time.thread_time_ns() - start
            require(ok, 'timed verification')
            costs[label].append(elapsed)
    added = statistics.median(c - r for c, r in zip(costs['chosen'], costs['raw']))
    return {'key': key_number, 'payments': n, 'raw_B': len(raw), 'selected_B': len(chosen), 'mode': 'copy' if chosen[4] == COPY else 'raw', 'saved_B': len(raw) - len(chosen), 'copied_units_16B': omitted, 'references_in_copy_candidate': refs, 'receiver_thread_ns': costs, 'median_paired_extra_receiver_ns': added, 'raw_fixture_sha256': hashlib.sha256(raw).hexdigest()}


def main():
    framing_controls()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(ALG in oqs.get_enabled_sig_mechanisms(), 'required pure SHA2-128s provider')
    panels = []
    keys = []
    for key_number in (1, 2):
        with oqs.Signature(ALG) as signer, oqs.Signature(ALG) as verifier:
            pk = signer.generate_keypair()
            keys.append(pk.hex())
            msgs = [hashlib.sha256(b'Sitoshi/suffix-copy/payment/v1' + bytes((key_number, i))).digest() for i in range(MAX_COUNT)]
            sigs = [signer.sign(msg) for msg in msgs]
            for n in (1, 4, 16, 32):
                panels.append(panel(verifier, pk, msgs[:n], sigs[:n], key_number))
    require(keys[0] != keys[1], 'keys must be independent fixtures')
    print(json.dumps({'status': 'verified', 'algorithm': ALG, 'machine': platform.machine(), 'cpu': cpu, 'public_keys_hex': keys, 'panels': panels, 'scope': 'Fresh keys and synthetic ordered payment digests. Receiver timing includes parsing, reconstruction and stock liboqs verification. Keys, messages, signing, transport and sender encoding are outside the timer. Results concern relay bytes only. T2770 used different fixtures.'}))


if __name__ == '__main__':
    main()

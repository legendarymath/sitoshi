"""Measure two-erasure repair of independently signed disclosure records.

The receiver knows the ordered positions of its surviving records. Each absent
record contains a suite tag, signature and public key. Its length, suite, key
and signature are all withheld. The sidecar identifies the longest position
so the receiver can assign a suffix covered only by XOR. The fixture digest
stands in for an externally known batch identifier. This is a research codec.
"""
import hashlib
import itertools
import json
import os
import platform
import statistics
import struct
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path

import oqs

SUITES = ('QRUOV-1q31L3-aes', 'QRUOV-1q127L3-aes', 'MAYO-2')
BITS = (5, 7, 0)
GROUPS = 256  # Eight field symbols per group, GROUPS groups per chunk.
BASE = 1861  # Archived T2303 getdata + cmpctblock exchange.
OUTPUT = Path('benchmarks/qruov_unequal_record_repair.json')
MAGIC = bytes.fromhex('fabfb5da')
COMMAND = b'pqrepair'.ljust(12, b'\0')
HEADER = struct.Struct('<32sBBHHB')  # batch, version, flags, widths, longest slot


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def field_word(word, k, order):
    """Return eight digits interpreted in radix q, or -1 for a reserved digit."""
    q = (1 << k) - 1
    value = int.from_bytes(word, order)
    result = 0
    for _ in range(8):
        digit = value & q
        if digit == q:
            return -1
        result = result * q + digit
        value >>= k
    return result


def word_bytes(number, k, order):
    q = (1 << k) - 1
    value = 0
    for _ in range(8):
        number, digit = divmod(number, q)
        value = (value << k) | digit
    return value.to_bytes(k, order)


def chunk_sizes(k):
    radix = ((1 << k) - 1) ** 8
    packed_size = ((radix ** GROUPS - 1).bit_length() + 7) // 8
    return radix, GROUPS * k, packed_size


def pack_key(pk, k):
    raw = b'\0' + pk
    if not k:
        return raw
    # Probe only this key. Send the chosen alignment and byte order explicitly.
    # Partial chunks and any chunk containing a reserved digit remain literal.
    def score(layout):
        offset, order = layout
        start = 32 + offset
        return sum(field_word(pk[i:i+k], k, order) >= 0
                   for i in range(start, min(start + 128*k, len(pk)-k+1), k))
    layouts = itertools.product(range(k), ('little', 'big'))
    offset, order = max(layouts, key=score)
    head = 32 + offset
    radix, stride, size = chunk_sizes(k)
    count = (len(pk) - head) // stride
    flags = bytearray((count + 7) // 8)
    parts = []
    for n in range(count):
        start = head + n * stride
        chunk = pk[start:start+stride]
        acc = 0
        for i in range(0, stride, k):
            value = field_word(chunk[i:i+k], k, order)
            if value < 0:
                parts.append(chunk)
                break
            acc = acc * radix + value
        else:
            flags[n//8] |= 1 << (n % 8)
            parts.append(acc.to_bytes(size, 'little'))
    mode = 1 + offset + k * (order == 'big')
    coded = bytes([mode]) + pk[:head] + flags + b''.join(parts) + pk[head+count*stride:]
    return coded if len(coded) < len(raw) else raw


def unpack_key(data, k, length):
    check(bool(data), 'empty key encoding')
    mode = data[0]
    if mode == 0:
        check(len(data) == length+1, 'literal key length')
        return data[1:]
    check(k > 0 and mode <= 2*k, 'unknown layout')
    order = 'big' if mode > k else 'little'
    head = 32 + (mode-1) % k
    radix, stride, size = chunk_sizes(k)
    count, tail = divmod(length-head, stride)
    flag_bytes = (count+7)//8
    flags = int.from_bytes(data[1+head:1+head+flag_bytes], 'little')
    check(flags >> count == 0, 'unused chunk bits')
    cursor = 1+head+flag_bytes
    out = bytearray(data[1:1+head])
    for n in range(count):
        if flags & (1 << n):
            acc = int.from_bytes(data[cursor:cursor+size], 'little')
            cursor += size
            words = []
            for _ in range(GROUPS):
                acc, word = divmod(acc, radix)
                words.append(word_bytes(word, k, order))
            check(acc == 0, 'chunk outside field range')
            out.extend(b''.join(reversed(words)))
        else:
            out.extend(data[cursor:cursor+stride])
            cursor += stride
    check(len(data) == cursor+tail, 'packed key length')
    out.extend(data[cursor:])
    check(len(out) == length, 'decoded key length')
    return bytes(out)


def gf_mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 256:
            a ^= 0x11d
    return result


GF = tuple(bytes(gf_mul(i, j) for j in range(256)) for i in range(256))
INV = {a: GF[a].index(1) for a in range(1, 256)}


def make_record(tag, sig, key):
    body = bytes([tag]) + sig + key
    return struct.pack('<H', len(body)) + body


def equations(records, second_width):
    first = second = 0
    for index, record in records.items():
        first ^= int.from_bytes(record, 'little')
        weighted = record[:second_width].translate(GF[index])
        second ^= int.from_bytes(weighted, 'little')
    return first, second


def sidecar(records, batch, packed, unequal):
    order = sorted(records, key=lambda i: (-len(records[i]), i))
    longest = order[0]
    width = len(records[longest])
    other = len(records[order[1]]) if unequal else width
    first, second = equations(records, other)
    flags = int(packed) | (int(unequal) << 1)
    body = HEADER.pack(batch, 1, flags, width, other, longest)
    body += first.to_bytes(width, 'little') + second.to_bytes(other, 'little')
    frame = MAGIC + COMMAND + struct.pack('<I', len(body)) + sha(sha(body))[:4] + body
    return frame, width, other, order


def recover(frame, batch, survivors, sizes):
    body = frame[24:]
    check(frame[:16] == MAGIC+COMMAND and len(body) >= HEADER.size, 'frame header')
    check(struct.unpack_from('<I', frame, 16)[0] == len(body), 'frame length')
    check(frame[20:24] == sha(sha(body))[:4], 'frame checksum')
    ident, version, flags, width, other, longest = HEADER.unpack_from(body)
    check(ident == batch and version == 1 and flags < 4, 'batch or codec')
    check(0 < other <= width and len(body) == HEADER.size+width+other, 'row sizes')
    check(flags & 2 or width == other, 'equal-row framing')
    absent = sorted(set(range(256))-survivors.keys())
    check(1 <= len(absent) <= 2, 'requires one or two erasures')
    p, q = equations(survivors, other)
    p ^= int.from_bytes(body[HEADER.size:HEADER.size+width], 'little')
    q ^= int.from_bytes(body[HEADER.size+width:], 'little')
    xor = p.to_bytes(width, 'little')
    if len(absent) == 1:
        i = absent[0]
        check(xor[:other].translate(GF[i]) == q.to_bytes(other, 'little'), 'single parity')
        padded = {i: xor}
    else:
        i, j = absent
        weighted_i = int.from_bytes(xor[:other].translate(GF[i]), 'little')
        right = (q ^ weighted_i).to_bytes(other, 'little').translate(GF[INV[i ^ j]])
        left = bytes(a ^ b for a, b in zip(xor[:other], right))
        padded = {i: left, j: right}
        if longest in padded:
            padded[longest] += xor[other:]
        else:
            check(not any(xor[other:]), 'unexpected suffix')
    result = {}
    for i, record in padded.items():
        length = int.from_bytes(record[:2], 'little') + 2
        check(3 <= length <= len(record) and not any(record[length:]), 'record padding')
        tag = record[2]
        check(tag < len(sizes), 'suite tag')
        key_length, sig_length = sizes[tag]
        cut = 3+sig_length
        sig, data = record[3:cut], record[cut:length]
        pk = unpack_key(data, BITS[tag], key_length) if flags & 1 else data
        check(len(pk) == key_length and len(sig) == sig_length, 'suite lengths')
        result[i] = tag, sig, pk
    return result


def codec_controls():
    # Exercise the packed branch even if an installed library changes its layout.
    for k in (5, 7):
        radix, stride, _ = chunk_sizes(k)
        word = word_bytes(radix//3, k, 'little')
        pk = bytes(32) + word*GROUPS + bytes([255])*stride + word*(GROUPS*3) + b'end'
        coded = pack_key(pk, k)
        check(coded[0] and unpack_key(coded, k, len(pk)) == pk, 'mixed-chunk control')
        literal = bytes([255]) * len(pk)
        check(pack_key(literal, k) == b'\0'+literal, 'literal fallback')
        for order in ('little', 'big'):
            for value in (0, 1, radix//2, radix-1):
                check(field_word(word_bytes(value, k, order), k, order) == value, 'word inverse')


def main():
    codec_controls()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    # A permutation avoids making the exceptional record the first or last payment.
    tags = ([0]*148 + [1] + [2]*107)
    tags = [tags[(73*i+19) % 256] for i in range(256)]
    originals, raw, packed, digests = {}, {}, {}, {}
    key_savings = [[] for _ in SUITES]
    encode_ns = [[] for _ in SUITES]
    decode_ns = [[] for _ in SUITES]
    with ExitStack() as stack:
        engines = [stack.enter_context(oqs.Signature(name)) for name in SUITES]
        sizes = [(e.details['length_public_key'], e.details['length_signature']) for e in engines]
        check(sizes[:2] == [(23641, 157), (24256, 200)], 'named QRUOV profile drift')
        for i, tag in enumerate(tags):
            engine = engines[tag]
            pk = engine.generate_keypair()
            msg = sha(b'Sitoshi/disclosure-repair/v1' + bytes([i, tag]) + sha(pk))
            sig = engine.sign(msg)
            check((len(pk), len(sig)) == sizes[tag] and engine.verify(msg, sig, pk), 'authorization')
            originals[i], digests[i] = (tag, sig, pk), msg
            start = time.thread_time_ns()
            coded = pack_key(pk, BITS[tag])
            encode_ns[tag].append(time.thread_time_ns()-start)
            start = time.thread_time_ns()
            decoded = unpack_key(coded, BITS[tag], len(pk))
            decode_ns[tag].append(time.thread_time_ns()-start)
            check(decoded == pk, 'key round trip')
            key_savings[tag].append(len(pk)-len(coded))
            raw[i] = make_record(tag, sig, pk)
            packed[i] = make_record(tag, sig, coded)
        batch = sha(b''.join(raw.values()))
        panels = []
        for use_packing, unequal in itertools.product((False, True), repeat=2):
            records = packed if use_packing else raw
            frame, first, second, order = sidecar(records, batch, use_packing, unequal)
            groups = [[i for i in records if tags[i] == t] for t in range(3)]
            cases = {(order[0],), (order[1],), (order[0], order[1]), (0, 255)}
            for a, b in itertools.combinations_with_replacement(range(3), 2):
                if a != b or len(groups[a]) > 1:
                    cases.add(tuple(sorted((groups[a][0], groups[b][-1]))))
            checked = []
            for absent in sorted(cases):
                survivors = {i: r for i, r in records.items() if i not in absent}
                recovered = recover(frame, batch, survivors, sizes)
                check(set(recovered) == set(absent), 'missing slots')
                for i, (tag, sig, pk) in recovered.items():
                    check((tag, sig, pk) == originals[i], 'record mismatch')
                    check(engines[tag].verify(digests[i], sig, pk), 'recovered authorization')
                checked.append(list(absent))
            total = BASE + len(frame)
            panels.append(dict(packed_keys=use_packing, unequal_rows=unequal,
                               row_bytes=[first, second], sidecar_frame_B=len(frame),
                               longest_slot=order[0], recovered_cases=checked,
                               archived_base_plus_frame_B=total, headroom_to_50000_B=50000-total))
        check(panels[1]['sidecar_frame_B'] <= panels[0]['sidecar_frame_B'], 'raw width ordering')
        check(panels[3]['sidecar_frame_B'] <= panels[2]['sidecar_frame_B'], 'packed width ordering')
    report = dict(status='PASS', batch_sha256=batch.hex(), cpu=core, architecture=platform.machine(),
                  liboqs=str(oqs.oqs_version()), suites=list(SUITES), profile_pk_sig_B=sizes,
                  counts=[tags.count(i) for i in range(3)], archived_T2303_base_B=BASE,
                  frame_overhead_B=24+HEADER.size, panels=panels,
                  key_savings_B_by_suite=key_savings, encode_thread_ns_by_suite=encode_ns,
                  decode_thread_ns_by_suite=decode_ns,
                  scope='Independent synthetic authorizations. Measured sidecar bytes cover keys and signatures. Archived base excludes the extra data needed to reconstruct complete missing Bitcoin transactions. Packing timings are for Python on one host core.')
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=OUTPUT.parent, delete=False) as tmp:
        json.dump(report, tmp, indent=2)
        tmp.write('\n')
        name = tmp.name
    os.replace(name, OUTPUT)
    print(json.dumps(dict(status='PASS', dataset=str(OUTPUT), panels=panels,
                          median_key_savings_B=dict(zip(SUITES, map(statistics.median, key_savings))))))


if __name__ == '__main__':
    main()

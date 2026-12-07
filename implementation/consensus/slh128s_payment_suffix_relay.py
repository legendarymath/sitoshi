"""Measure optional SLH-DSA signature-column relay on freshly signed payment digests.

Wire format: SLH1, uint16 little-endian record count, uint8 mode. Mode 0
contains plain signatures. Mode 1 starts with a low-bit-first reference bitmap.
A set bit introduces two uint8 fields (distance to an earlier record, number
of shared 16-byte components), followed by the literal signature prefix.
Keys, digests and transaction order are common inputs to all three codecs.
"""
import bisect
import hashlib
import json
import os
import platform
import statistics
import struct
import tempfile
import time
import zlib
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import oqs

SIZE = 7856
STEP = 16
MAX_SHARED = 88
MAX_BATCH = 256
HEADER = struct.Struct('<4sHB')
MAGIC = b'SLH1'
ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks' / 'slh128s_payment_suffix_relay.json'


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def header(n, mode):
    return HEADER.pack(MAGIC, n, mode)


def common_components(a, b):
    # The keys are reversed byte strings. Test only complete components.
    lo, hi = 0, MAX_SHARED
    while lo < hi:
        mid = (lo + hi + 1) // 2
        end = mid * STEP
        if a[:end] == b[:end]:
            lo = mid
        else:
            hi = mid - 1
    return lo


def encode(records):
    n = len(records)
    require(1 <= n <= MAX_BATCH, 'batch count')
    mask = bytearray((n + 7) // 8)
    payload = bytearray()
    ordered = []
    for i, sig in enumerate(records):
        require(len(sig) == SIZE, 'signature length')
        key = sig[-MAX_SHARED * STEP:][::-1]
        pos = bisect.bisect_left(ordered, (key, -1))
        # A longest prefix match in a sorted set occurs at a neighbor.
        best, source = 0, 0
        for candidate, index in ordered[max(0, pos - 1):pos + 1]:
            matched = common_components(candidate, key)
            if matched > best:
                best, source = matched, index
        ordered.insert(pos, (key, i))
        if best:
            mask[i // 8] |= 1 << (i % 8)
            payload.extend((i - source, best))
        payload.extend(sig[:SIZE - best * STEP])
    if len(mask) + len(payload) >= n * SIZE:
        return header(n, 0) + b''.join(records)
    return header(n, 1) + mask + payload


def decode(frame):
    require(len(frame) >= HEADER.size, 'short header')
    magic, n, mode = HEADER.unpack_from(frame)
    require(magic == MAGIC and 1 <= n <= MAX_BATCH, 'header')
    at = HEADER.size
    if mode == 0:
        require(len(frame) == at + n * SIZE, 'raw length')
        return [frame[i:i + SIZE] for i in range(at, len(frame), SIZE)]
    require(mode == 1, 'mode')
    end = at + (n + 7) // 8
    require(len(frame) >= end, 'bitmap length')
    mask = frame[at:end]
    require(not n % 8 or mask[-1] < 1 << (n % 8), 'unused bitmap bits')
    at = end
    records = []
    for i in range(n):
        suffix = b''
        if mask[i // 8] & (1 << (i % 8)):
            require(at + 2 <= len(frame), 'short reference')
            distance, components = frame[at:at + 2]
            require(1 <= distance <= i and 1 <= components <= MAX_SHARED, 'reference range')
            at += 2
            suffix = records[i - distance][-components * STEP:]
        end = at + SIZE - len(suffix)
        require(end <= len(frame), 'short literal')
        records.append(frame[at:end] + suffix)
        at = end
    require(at == len(frame), 'trailing bytes')
    return records


def codec_controls():
    # An exhaustive earlier-record search is the independent size oracle.
    vectors = []
    for i in range(MAX_BATCH - 1):
        vectors.append(hashlib.shake_256(struct.pack('<H', i)).digest(SIZE))
    vectors.append(vectors[0])
    for i, blocks in [(3, 1), (8, 43), (16, 44), (32, 87)]:
        cut = SIZE - STEP * blocks
        vectors[i] = vectors[i][:cut] + vectors[i - 1][cut:]
    expected = MAX_BATCH * SIZE + (MAX_BATCH + 7) // 8
    for i, sig in enumerate(vectors):
        longest = 0
        for previous in vectors[:i]:
            k = 0
            while k < MAX_SHARED:
                end = SIZE - k * STEP
                if sig[end - STEP:end] != previous[end - STEP:end]:
                    break
                k += 1
            longest = max(longest, k)
        if longest:
            expected += 2 - longest * STEP
    wire = encode(vectors)
    require(len(wire) == HEADER.size + min(expected, MAX_BATCH * SIZE), 'oracle size')
    require(decode(wire) == vectors, 'oracle round trip')
    raw = encode(vectors[:1])
    require(raw == header(1, 0) + vectors[0] and decode(raw) == vectors[:1], 'raw fallback')
    prefix = header(2, 1) + bytes([2]) + vectors[0]
    for bad in [wire[:-1], wire + b'x', raw[:-1], header(0, 0), header(257, 0),
                header(1, 2), header(1, 1) + bytes([2]), header(2, 1) + bytes([1, 1, 1]),
                prefix + bytes([0, 1]), prefix + bytes([2, 1]), prefix + bytes([1, 0]),
                prefix + bytes([1, MAX_SHARED + 1])]:
        try:
            decode(bad)
        except ValueError:
            continue
        raise ValueError('malformed frame accepted')


def payment(i):
    return hashlib.sha256(b'Sitoshi/SLH-suffix-relay/payment/v1' + struct.pack('<I', i)).digest()


def sign_chunk(args):
    alg, shared_pk, shared_sk, start, stop = args
    rows = []
    with oqs.Signature(alg, secret_key=shared_sk) as shared:
        for i in range(start, stop):
            msg = payment(i)
            with oqs.Signature(alg) as independent:
                pk = independent.generate_keypair()
                sig = independent.sign(msg)
            repeated = shared.sign(msg)
            require(len(repeated) == len(sig) == SIZE, 'unexpected signature size')
            require(shared.verify(msg, repeated, shared_pk) and shared.verify(msg, sig, pk), 'fixture verify')
            rows.append((i, pk, sig, repeated))
    return rows


def deflate_frame(sigs):
    body = b''.join(sigs)
    compressed = zlib.compress(body, level=1)
    if len(compressed) < len(body):
        return header(len(sigs), 2) + compressed
    return header(len(sigs), 0) + body


def inflate_frame(frame):
    magic, n, mode = HEADER.unpack_from(frame)
    require(magic == MAGIC and 1 <= n <= MAX_BATCH, 'deflate header')
    if mode == 0:
        return decode(frame)
    require(mode == 2, 'deflate mode')
    stream = zlib.decompressobj()
    body = stream.decompress(frame[HEADER.size:], n * SIZE + 1)
    require(len(body) == n * SIZE and stream.eof and not stream.unused_data, 'deflate length')
    return [body[i:i + SIZE] for i in range(0, len(body), SIZE)]


def timed(fn, arg):
    start = time.process_time_ns()
    result = fn(arg)
    return result, time.process_time_ns() - start


def measure(layout, batch, verifier):
    keys, digests, sigs = map(list, zip(*batch))
    n = len(batch)
    codecs = {'raw': (lambda items: header(len(items), 0) + b''.join(items), decode),
              'suffix': (encode, decode), 'deflate1': (deflate_frame, inflate_frame)}
    rows = {}
    for name, (pack, unpack) in codecs.items():
        wire = pack(sigs)
        restored = unpack(wire)
        require(restored == sigs, 'warmup round trip')
        require(all(verifier.verify(m, s, k) for k, m, s in zip(keys, digests, restored)), 'restored authorization')
        rows[name] = {'frame_B': len(wire), 'mode': HEADER.unpack_from(wire)[2],
                      'frame_sha256': hashlib.sha256(wire).hexdigest(), 'encode_cpu_ns': [], 'decode_cpu_ns': []}
    names = list(codecs)
    for trial in range(6):
        # Each codec occupies each timing position twice.
        order = names[trial % 3:] + names[:trial % 3]
        if trial >= 3:
            order.reverse()
        for name in order:
            pack, unpack = codecs[name]
            wire, enc = timed(pack, sigs)
            restored, dec = timed(unpack, wire)
            require(restored == sigs and hashlib.sha256(wire).hexdigest() == rows[name]['frame_sha256'], 'timed replay')
            rows[name]['encode_cpu_ns'].append(enc)
            rows[name]['decode_cpu_ns'].append(dec)
    for row in rows.values():
        row['saving_vs_raw_B'] = rows['raw']['frame_B'] - row['frame_B']
        for phase in ('encode', 'decode'):
            row[phase + '_median_cpu_ns'] = statistics.median(row[phase + '_cpu_ns'])
    return {'layout': layout, 'signatures': n, 'distinct_keys': len(set(keys)), 'codecs': rows}


def main():
    codec_controls()
    alg = next(a for a in oqs.get_enabled_sig_mechanisms() if a.upper().replace('-', '').replace('_', '') in
               ('SLHDSAPURESHA2128S', 'SLHDSASHA2128S'))
    cpus = sorted(os.sched_getaffinity(0))
    workers = min(8, len(cpus))
    with oqs.Signature(alg) as wallet:
        shared_pk = wallet.generate_keypair()
        shared_sk = wallet.export_secret_key()
    tasks = [(alg, shared_pk, shared_sk, i, min(i + 8, MAX_BATCH)) for i in range(0, MAX_BATCH, 8)]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        signed = [entry for chunk in pool.map(sign_chunk, tasks) for entry in chunk]
    del shared_sk, tasks
    require([r[0] for r in signed] == list(range(MAX_BATCH)), 'payment order')
    require(len({shared_pk} | {r[1] for r in signed}) == MAX_BATCH + 1, 'distinct key fixture')
    unique = [(pk, payment(i), sig) for i, pk, sig, _ in signed]
    shared = [(shared_pk, payment(i), sig) for i, _, _, sig in signed]
    mixed = [unique[i] if i % 2 else shared[i] for i in range(MAX_BATCH)]
    corpus = hashlib.sha256()
    for row in unique + shared:
        for field in row:
            corpus.update(field)
    os.sched_setaffinity(0, {cpus[0]})
    try:
        with oqs.Signature(alg) as verifier:
            require(not verifier.verify(payment(1), shared[0][2], shared_pk), 'changed digest accepted')
            require(not verifier.verify(payment(0), shared[0][2], unique[0][0]), 'changed key accepted')
            rows = [measure(name, records[:n], verifier) for n in (1, 16, 64, MAX_BATCH)
                    for name, records in [('independent', unique), ('one_key', shared), ('alternating', mixed)]]
    finally:
        os.sched_setaffinity(0, set(cpus))
    report = {'status': 'PASS', 'algorithm': alg, 'liboqs': oqs.oqs_version(), 'machine': platform.machine(),
              'python': platform.python_version(), 'zlib': zlib.ZLIB_RUNTIME_VERSION, 'codec_cpu': cpus[0],
              'sign_workers': workers, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'corpus_sha256': corpus.hexdigest(), 'signature_B': SIZE, 'component_B': STEP,
              'max_referenced_components': MAX_SHARED, 'common_frame_header_B': HEADER.size, 'rows': rows,
              'scope': 'Fresh liboqs keys and signatures on synthetic indexed digests. Signature-column frames only. All modes carry their header and can use raw fallback. Timers cover resident Python codec calls on one pinned CPU. Whole transaction transport, block validation time and consensus weight are outside this measurement.'}
    DEST.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=DEST.parent, delete=False) as out:
        tmp = Path(out.name)
        try:
            json.dump(report, out, indent=2, allow_nan=False)
            out.write('\n')
        except BaseException:
            out.close()
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp, DEST)
    finally:
        tmp.unlink(missing_ok=True)
    summary = [{'layout': r['layout'], 'n': r['signatures'], 'keys': r['distinct_keys'],
                'suffix_saved_B': r['codecs']['suffix']['saving_vs_raw_B'],
                'deflate_saved_B': r['codecs']['deflate1']['saving_vs_raw_B'],
                'suffix_median_encode_cpu_ns': r['codecs']['suffix']['encode_median_cpu_ns'],
                'suffix_median_decode_cpu_ns': r['codecs']['suffix']['decode_median_cpu_ns']} for r in rows]
    print(json.dumps({'status': 'PASS', 'dataset': DEST.relative_to(ROOT).as_posix(),
                      'corpus_sha256': corpus.hexdigest(), 'rows': summary}))


if __name__ == '__main__':
    main()

"""Lossless relay of independently keyed SQIsign-p324-3 signatures.

The receiver knows the ordered inputs, their key commitments, and the suite.
The authorization frame includes its format, count, signatures and, in cold
mode, every public key. It excludes transactions and P2P message envelopes.
The experiment uses synthetic 32-byte payment digests. It tests no new
signature scheme and assigns no consensus discount.
"""
import hashlib
import json
import os
import platform
import statistics
import time
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from multiprocessing import get_context

SUITE = 'SQIsign-p324-3'
PANELS = (16, 64, 256)
BUDGET = 50_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def count_bytes(n):
    require(n in PANELS, 'unsupported count')
    return bytes([n]) if n < 253 else b'\xfd' + n.to_bytes(2, 'little')


@lru_cache(maxsize=768)
def limb_bytes(radix, n):
    return ((radix ** n - 1).bit_length() + 7) // 8


def pack(sigs, keys=None):
    n, width = len(sigs), len(sigs[0])
    count = count_bytes(n)
    require(width > 0 and all(len(s) == width for s in sigs), 'signature width')
    inline = keys is not None
    if inline:
        require(len(keys) == n and all(len(k) == len(keys[0]) for k in keys), 'key vector')
    suffix = b''.join(keys) if inline else b''
    mask = bytearray((width + 7) // 8)
    columns = bytearray()
    for j, column in enumerate(zip(*sigs)):
        low, high = min(column), max(column)
        radix = high - low + 1
        size = limb_bytes(radix, n)
        if size + 2 >= n:
            columns.extend(column)
            continue
        mask[j // 8] |= 1 << (j % 8)
        columns.extend((low, high))
        rank = 0
        for digit in column:
            rank = rank * radix + digit - low
        columns.extend(rank.to_bytes(size, 'big'))
    compact = bytes(mask + columns)
    raw = b''.join(sigs)
    selected = len(compact) < len(raw)
    mode = (2 if inline else 0) + int(selected)
    return bytes([mode]) + count + (compact if selected else raw) + suffix


def unpack(frame, n, width, key_width, inline):
    count = count_bytes(n)
    start = 1 + len(count)
    key_size = n * key_width if inline else 0
    require(start + key_size <= len(frame) <= start + n * width + key_size, 'frame length')
    require(frame[0] in ((2, 3) if inline else (0, 1)) and frame[1:start] == count, 'header')
    end = len(frame) - key_size
    body = frame[start:end]
    keys = [frame[i:i + key_width] for i in range(end, len(frame), key_width)] if inline else None
    if frame[0] & 1:
        pos = (width + 7) // 8
        require(len(body) >= pos, 'bitmap')
        cols = []
        for j in range(width):
            if not body[j // 8] & (1 << (j % 8)):
                require(pos + n <= len(body), 'literal column')
                cols.append(body[pos:pos + n])
                pos += n
                continue
            require(pos + 2 <= len(body), 'range descriptor')
            low, high = body[pos:pos + 2]
            pos += 2
            require(high >= low, 'reversed range')
            radix = high - low + 1
            size = limb_bytes(radix, n)
            require(size + 2 < n and pos + size <= len(body), 'column length')
            rank = int.from_bytes(body[pos:pos + size], 'big')
            pos += size
            col = bytearray(n)
            for i in range(n - 1, -1, -1):
                rank, digit = divmod(rank, radix)
                col[i] = low + digit
            require(rank == 0, 'rank overflow')
            cols.append(col)
        require(pos == len(body), 'trailing bytes')
        sigs = list(map(bytes, zip(*cols)))
    else:
        require(len(body) == n * width, 'raw vector length')
        sigs = [body[i:i + width] for i in range(0, len(body), width)]
    require(pack(sigs, keys) == frame, 'noncanonical frame')
    return sigs, keys


def codec_tests():
    # Exercise raw and compact branches regardless of the live suite distribution.
    cases = [([bytes([i % 3, 7]) for i in range(16)], 1),
             ([bytes([i * 17, 255 - i * 17]) for i in range(16)], 0)]
    for sigs, expected in cases:
        for keys in (None, [bytes([i]) for i in range(16)]):
            frame = pack(sigs, keys)
            inline = keys is not None
            require(frame[0] % 2 == expected, 'fixture format')
            require(unpack(frame, 16, 2, 1, inline) == (sigs, keys), 'fixture round trip')
            malformed = [frame[:-1], frame + b'\x00', bytes([4]) + frame[1:]]
            if expected:
                malformed += [frame[:2] + bytes([frame[2] | 128]) + frame[3:]]
                malformed += [bytes([2 * int(inline), 16]) + b''.join(sigs) + (b''.join(keys) if inline else b'')]
            for bad in malformed:
                try:
                    unpack(bad, 16, 2, 1, inline)
                except ValueError:
                    continue
                raise ValueError('accepted malformed fixture')


def make_payment(i):
    import oqs
    msg = hashlib.sha256(b'Sitoshi/sqi-range/v1' + i.to_bytes(4, 'big')).digest()
    with oqs.Signature(SUITE) as ctx:
        pk = bytes(ctx.generate_keypair())
        sig = bytes(ctx.sign(msg))
    return msg, pk, sig


def timed(fn):
    start = time.thread_time_ns()
    result = fn()
    return result, time.thread_time_ns() - start


def main():
    import oqs
    codec_tests()
    cpus = sorted(os.sched_getaffinity(0))
    workers = min(8, len(cpus))
    with ProcessPoolExecutor(max_workers=workers, mp_context=get_context('spawn')) as pool:
        payments = list(pool.map(make_payment, range(max(PANELS)), chunksize=4))
    os.sched_setaffinity(0, {cpus[0]})
    msgs, public_keys, signatures = [list(field) for field in zip(*payments)]
    width, kw = len(signatures[0]), len(public_keys[0])
    require(len(set(public_keys)) == len(payments), 'keys must be independent records')
    require(all(len(p) == kw for p in public_keys), 'variable public-key width')
    commitments = [hashlib.sha256(k).digest() for k in public_keys]
    receipt = dict(suite=SUITE, cpu=cpus[0], machine=platform.machine(), keygen_workers=workers,
                   oqs_version=str(oqs.oqs_version()) if callable(getattr(oqs, 'oqs_version', None)) else 'unreported',
                   sig_B=width, key_B=kw, corpus_sha256=hashlib.sha256(b''.join(b''.join(p) for p in payments)).hexdigest(), panels=[])
    with oqs.Signature(SUITE) as verifier:
        for n in PANELS:
            sigs, keys = signatures[:n], public_keys[:n]
            compact_frame = pack(sigs)
            cold_frame = pack(sigs, keys)
            raw_size = 1 + len(count_bytes(n)) + n * width
            decode = lambda: unpack(compact_frame, n, width, kw, False)
            decoded, cache_part = decode()
            cold_sigs, cold_keys = unpack(cold_frame, n, width, kw, True)
            require(decoded == cold_sigs == sigs and cache_part is None and cold_keys == keys, 'live recovery')
            require([hashlib.sha256(k).digest() for k in cold_keys] == commitments[:n], 'funding-key commitment')
            def verify_batch():
                return all(verifier.verify(m, s, k) for m, s, k in zip(msgs[:n], decoded, cold_keys))
            require(verify_batch(), 'live verification')
            decode_ns, verify_ns = [], []
            for r in range(5):
                if r % 2 == 0:
                    _, d = timed(decode)
                    valid, v = timed(verify_batch)
                else:
                    valid, v = timed(verify_batch)
                    _, d = timed(decode)
                require(valid, 'timed verification')
                decode_ns.append(d)
                verify_ns.append(v)
            receipt['panels'].append(dict(inputs=n, format='range' if compact_frame[0] & 1 else 'raw',
                raw_warm_frame_B=raw_size, selected_warm_frame_B=len(compact_frame), selected_cold_frame_B=len(cold_frame),
                prior_key_payload_B=n * kw, saving_B=raw_size - len(compact_frame),
                warm_margin_B=BUDGET - len(compact_frame), cold_margin_B=BUDGET - len(cold_frame),
                warm_at_most_50000=len(compact_frame) <= BUDGET, warm_strictly_below_50000=len(compact_frame) < BUDGET,
                canonical_decode_thread_ns=decode_ns, liboqs_batch_verify_thread_ns=verify_ns,
                median_paired_decode_to_verify=statistics.median(d / v for d, v in zip(decode_ns, verify_ns))))
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()

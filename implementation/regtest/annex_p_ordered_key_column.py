"""Measure reply-local PQ key transposition on signed, synthetic blocktxn messages.

The fixture grammar is Bitcoin witness serialization with one input, one output
and two witness items (signature, public key). The signed message is a fixture
commitment to the stripped transaction. Outpoints are synthetic. This is a
relay serialization experiment, independent of script execution or admission.
"""
import ctypes as ct
import ctypes.util
import hashlib
import json
import os
import platform
import random
import statistics
import struct
import tempfile
import time
from pathlib import Path

import oqs


COUNT = 512
LIMIT = 4_100_000  # Local harness allocation bound, including reply framing.
METHODS = ('ML-DSA-44', 'Falcon-padded-512')
KEY_SIZES = (1312, 897)
MODES = ('plain', 'whole', 'column', 'references')
ROUNDS = 8
DEST = Path(__file__).resolve().parents[2] / 'benchmarks/annex_p_ordered_key_column.json'


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def compact(n):
    require(0 <= n <= 0xffffffff, 'fixture CompactSize out of range')
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


class Reader:
    def __init__(self, data):
        require(len(data) <= LIMIT, 'fixture exceeds allocation bound')
        self.data = data
        self.pos = 0

    def take(self, size):
        end = self.pos + size
        require(0 <= size and end <= len(self.data), 'truncated field')
        result = self.data[self.pos:end]
        self.pos = end
        return result

    def count(self):
        first = self.take(1)[0]
        if first < 253:
            return first
        require(first in (253, 254), 'fixture length too large')
        size = 2 if first == 253 else 4
        value = int.from_bytes(self.take(size), 'little')
        require(value >= (253 if size == 2 else 65536), 'noncanonical CompactSize')
        return value

    def finish(self):
        require(self.pos == len(self.data), 'trailing reply bytes')


class Zstd:
    def __init__(self):
        self.lib = ct.CDLL(ctypes.util.find_library('zstd') or 'libzstd.so.1')
        size = ct.c_size_t
        def bind(name, result, *args):
            fn = getattr(self.lib, name)
            fn.restype = result
            fn.argtypes = list(args)
            return fn
        self.bound = bind('ZSTD_compressBound', size, size)
        self.compress_into = bind('ZSTD_compress', size, ct.c_void_p, size, ct.c_char_p, size, ct.c_int)
        self.decompress_into = bind('ZSTD_decompress', size, ct.c_void_p, size, ct.c_char_p, size)
        self.frame_size = bind('ZSTD_getFrameContentSize', ct.c_ulonglong, ct.c_char_p, size)
        self.frame_bytes = bind('ZSTD_findFrameCompressedSize', size, ct.c_char_p, size)
        self.is_error = bind('ZSTD_isError', ct.c_uint, size)
        self.error_name = bind('ZSTD_getErrorName', ct.c_char_p, size)
        self.version = bind('ZSTD_versionString', ct.c_char_p)().decode()

    def checked(self, n):
        if self.is_error(n):
            raise ValueError(self.error_name(n).decode())
        return n

    def compress(self, data, level):
        dst = ct.create_string_buffer(self.bound(len(data)))
        n = self.checked(self.compress_into(dst, len(dst), data, len(data), level))
        return dst[:n]

    def decompress(self, data):
        require(self.checked(self.frame_bytes(data, len(data))) == len(data), 'expected one frame')
        size = self.frame_size(data, len(data))
        require(0 < size <= LIMIT, 'missing or oversized frame length')
        dst = ct.create_string_buffer(size)
        require(self.checked(self.decompress_into(dst, size, data, len(data))) == size, 'frame length')
        return dst[:size]


def header(r):
    r.take(32)
    n = r.count()
    require(0 < n <= COUNT, 'reply transaction count')
    return r.data[:r.pos], n


def key_prefix(r):
    start = r.pos
    require(r.take(6) == bytes.fromhex('020000000001'), 'fixture version or witness marker')
    require(r.count() == 1, 'input count')
    r.take(36)
    require(r.count() == 0, 'fixture scriptSig')
    r.take(4)
    require(r.count() == 1, 'output count')
    r.take(8)
    r.take(r.count())
    require(r.count() == 2, 'witness item count')
    r.take(r.count())
    length = r.count()
    require(length in KEY_SIZES, 'unknown fixture key size')
    return r.data[start:r.pos], length


def transform(raw, mode):
    r = Reader(raw)
    head, n = header(r)
    chunks = [head]
    keys = []
    seen = {}
    for index in range(n):
        prefix, length = key_prefix(r)
        key = r.take(length)
        chunks.append(prefix)
        if mode == 'column':
            keys.append(key)
        elif key in seen:
            chunks.extend((b'\x01', compact(seen[key])))
        else:
            seen[key] = index
            chunks.extend((b'\x00', key))
        chunks.append(r.take(4))
    r.finish()
    return b''.join(chunks + keys)


def restore(payload, mode):
    r = Reader(payload)
    head, n = header(r)
    chunks = [head]
    if mode == 'column':
        rows = []
        for _ in range(n):
            prefix, length = key_prefix(r)
            rows.append((prefix, length, r.take(4)))
        require(sum(length for _, length, _ in rows) == len(payload) - r.pos, 'key column length')
        for prefix, length, locktime in rows:
            chunks.extend((prefix, r.take(length), locktime))
    else:
        literals = {}
        expanded = len(head)
        for index in range(n):
            prefix, length = key_prefix(r)
            tag = r.take(1)
            if tag == b'\x00':
                key = r.take(length)
                literals[index] = key
            else:
                require(tag == b'\x01', 'unknown reference tag')
                slot = r.count()
                require(slot in literals, 'expected earlier literal')
                key = literals[slot]
                require(len(key) == length, 'reference key length')
            expanded += len(prefix) + length + 4
            require(expanded <= LIMIT, 'expanded reply too large')
            chunks.extend((prefix, key, r.take(4)))
    r.finish()
    return b''.join(chunks)


def encode(zstd, raw, mode, level):
    if mode == 'plain':
        return b'\x00' + raw
    payload = raw if mode == 'whole' else transform(raw, mode)
    return bytes([MODES.index(mode)]) + zstd.compress(payload, level)


def decode(zstd, wire):
    require(bool(wire) and wire[0] < len(MODES), 'unknown relay mode')
    mode = MODES[wire[0]]
    if mode == 'plain':
        require(len(wire) - 1 <= LIMIT, 'plain reply too large')
        return wire[1:]
    payload = zstd.decompress(wire[1:])
    return payload if mode == 'whole' else restore(payload, mode)


def signed_rows(method, key_count):
    rows = []
    public_keys = set()
    for owner in range(key_count):
        with oqs.Signature(method) as signer:
            key = signer.generate_keypair()
            require(len(key) == KEY_SIZES[METHODS.index(method)] and key not in public_keys, 'public key')
            public_keys.add(key)
            for seq in range(owner, COUNT, key_count):
                identity = method.encode() + struct.pack('<II', key_count, seq)
                outpoint = digest(b'prevout' + identity) + bytes(4)
                script = b'\x52\x20' + digest(b'output' + identity)
                body = (b'\x01' + outpoint + b'\x00' + b'\xff' * 4 + b'\x01'
                        + struct.pack('<Q', 50000) + compact(len(script)) + script)
                version = struct.pack('<I', 2)
                locktime = bytes(4)
                msg = digest(b'Sitoshi Annex P relay fixture\x00' + version + body + locktime)
                sig = signer.sign(msg)
                require(signer.verify(msg, sig, key), 'signature fixture failed')
                witness = b'\x02' + compact(len(sig)) + sig + compact(len(key)) + key
                tx = version + b'\x00\x01' + body + witness + locktime
                rows.append((seq, owner, tx))
    require(len(rows) == COUNT, 'fixture count')
    return rows


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError('malformed fixture accepted')


def measure(zstd, raw, level, seed):
    wire = {mode: encode(zstd, raw, mode, level) for mode in MODES}
    for mode in MODES:
        require(decode(zstd, wire[mode]) == raw, 'warm round trip ' + mode)
    samples = {mode: {'wire_B': len(wire[mode]), 'encode_thread_ns': [], 'decode_thread_ns': []} for mode in MODES}
    base_order = list(MODES)
    random.Random(seed).shuffle(base_order)
    for i in range(ROUNDS):
        order = base_order if i < 4 else base_order[::-1]
        offset = i % 4
        for mode in order[offset:] + order[:offset]:
            start = time.thread_time_ns()
            encoded = encode(zstd, raw, mode, level)
            mid = time.thread_time_ns()
            rebuilt = decode(zstd, encoded)
            end = time.thread_time_ns()
            require(encoded == wire[mode] and rebuilt == raw, 'timed round trip ' + mode)
            samples[mode]['encode_thread_ns'].append(mid - start)
            samples[mode]['decode_thread_ns'].append(end - mid)
            del encoded, rebuilt
    for val in samples.values():
        val['median_encode_thread_ns'] = statistics.median(val['encode_thread_ns'])
        val['median_decode_thread_ns'] = statistics.median(val['decode_thread_ns'])
    return samples


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    zstd = Zstd()
    for v in (0, 252, 253, 65535, 65536):
        r = Reader(compact(v))
        require(r.count() == v, 'CompactSize boundary')
        r.finish()
    reject(Reader(b'\xfd\x01\x00').count)
    panels = []
    for method in METHODS:
        for k in (16, 256, 512):
            rows = signed_rows(method, k)
            layouts = ('interleaved',) if k == COUNT else ('interleaved', 'grouped')
            for layout in layouts:
                order = sorted(rows, key=lambda t: t[0] if layout == 'interleaved' else (t[1], t[0]))
                txs = b''.join(tx for _, _, tx in order)
                raw = digest(b'synthetic header id' + digest(txs)) + compact(COUNT) + txs
                column = transform(raw, 'column')
                require(len(column) == len(raw) and restore(column, 'column') == raw, 'column permutation')
                reject(restore, column[:-1], 'column')
                reject(restore, column + b'\x00', 'column')
                reject(decode, zstd, encode(zstd, raw, 'column', 1) + b'\x00')
                for level in (1, 3):
                    samples = measure(zstd, raw, level, k + level)
                    sizes = {m: v['wire_B'] for m, v in samples.items()}
                    panels.append({'method': method, 'distinct_keys': k, 'layout': layout, 'level': level,
                                   'reply_sha256': digest(raw).hex(), 'raw_reply_B': len(raw),
                                   'modes': samples, 'column_saving_vs_whole_B': sizes['whole'] - sizes['column'],
                                   'column_saving_vs_references_B': sizes['references'] - sizes['column']})
    require(len(panels) == 20, 'incomplete panel matrix')
    result = {'status': 'PASS', 'arch': platform.machine(), 'kernel': platform.release(), 'cpu': cpu,
              'python': platform.python_version(), 'zstd': zstd.version, 'transactions_per_panel': COUNT,
              'fresh_key_generation_per_method_and_key_count': True, 'timed_rounds': ROUNDS,
              'wire_unit': 'One mode byte plus the payload or one complete Zstandard frame.',
              'timing_scope': 'Warm single-thread Python framing and native one-shot Zstandard. Timed paths begin with an ordinary reply or a received wire message. Signature generation and verification occur during fixture setup.',
              'fixture_scope': 'Synthetic unfunded outpoints and two-item PQ witnesses. Equality uses the original reply bytes. This run measures neither Bitcoin Core block acceptance nor a receiver-side witness commitment check.',
              'panels': panels}
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent, delete=False) as fp:
        tmp = Path(fp.name)
        json.dump(result, fp, indent=2, allow_nan=False)
        fp.write('\n')
    try:
        require(json.loads(tmp.read_text(encoding='utf-8')) == result, 'dataset readback')
        os.replace(tmp, DEST)
    finally:
        tmp.unlink(missing_ok=True)
    focus = [{'method': p['method'], 'layout': p['layout'], 'level': p['level'],
              'whole_minus_column_B': p['column_saving_vs_whole_B'],
              'references_minus_column_B': p['column_saving_vs_references_B'],
              'median_decode_us': {m: v['median_decode_thread_ns'] / 1000 for m, v in p['modes'].items()}}
             for p in panels if p['distinct_keys'] == 256]
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + DEST.name, 'panels': len(panels), 'keys_256': focus}))


if __name__ == '__main__':
    main()

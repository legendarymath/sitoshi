"""Measure self-contained compact-block reply encodings on signed PQ payment fixtures.

The ordinary payload follows Bitcoin blocktxn framing. Transactions use a modeled
2-item witness (signature, disclosed key) and a fixture-specific signing digest.
This is a transport experiment, not a Core acceptance or consensus charge test.
"""
import ctypes as ct
import ctypes.util
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import struct
import sys
import tempfile
import time

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'annex_p_zstd_reply_crossover.json'
COUNT = 512
LIMIT = 4_000_000  # Local byte limit for each uncompressed test payload.
LOCK = bytes(4)
METHODS = ('ML-DSA-44', 'Falcon-padded-512')
MODES = ('plain', 'zstd', 'references', 'references_zstd')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def compact(n):
    require(0 <= n <= 0xffffffff, 'fixture integer out of range')
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def take(stream, count):
    data = stream.read(count)
    require(len(data) == count, 'truncated reply')
    return data


def number(stream):
    tag = take(stream, 1)[0]
    if tag < 253:
        return tag
    require(tag != 255, 'count exceeds fixture limit')
    value = int.from_bytes(take(stream, 2 if tag == 253 else 4), 'little')
    require(compact(value)[0] == tag, 'noncanonical CompactSize')
    return value


def item(data):
    return compact(len(data)) + data


def prefix(prev, destination):
    # Version, marker/flag, one input, empty scriptSig, sequence, one P2TR-shaped output.
    return (b'\x02\x00\x00\x00\x00\x01\x01' + prev + bytes(4) + b'\x00'
            + b'\xfd\xff\xff\xff\x01' + struct.pack('<Q', 50000)
            + b'\x22\x51\x20' + destination)


PREFIX_BYTES = len(prefix(bytes(32), bytes(32)))


class Zstd:
    def __init__(self):
        self.lib = ct.CDLL(ctypes.util.find_library('zstd') or 'libzstd.so.1')
        size, ptr = ct.c_size_t, ct.c_void_p
        for name, args, result in (
            ('ZSTD_compressBound', [size], size),
            ('ZSTD_compress', [ptr, size, ptr, size, ct.c_int], size),
            ('ZSTD_decompress', [ptr, size, ptr, size], size),
            ('ZSTD_getFrameContentSize', [ptr, size], ct.c_ulonglong),
            ('ZSTD_findFrameCompressedSize', [ptr, size], size),
            ('ZSTD_isError', [size], ct.c_uint),
            ('ZSTD_getErrorName', [size], ct.c_char_p),
            ('ZSTD_versionString', [], ct.c_char_p),
        ):
            fn = getattr(self.lib, name)
            fn.argtypes, fn.restype = args, result

    def checked(self, result):
        if self.lib.ZSTD_isError(result):
            raise ValueError(self.lib.ZSTD_getErrorName(result).decode())
        return result

    def compress(self, data):
        capacity = self.lib.ZSTD_compressBound(len(data))
        buf = ct.create_string_buffer(capacity)
        size = self.checked(self.lib.ZSTD_compress(buf, capacity, data, len(data), 1))
        return buf.raw[:size]

    def decompress(self, data):
        require(self.checked(self.lib.ZSTD_findFrameCompressedSize(data, len(data))) == len(data), 'extra frame data')
        size = self.lib.ZSTD_getFrameContentSize(data, len(data))
        require(0 < size <= LIMIT, 'invalid decoded size')
        buf = ct.create_string_buffer(size)
        actual = self.checked(self.lib.ZSTD_decompress(buf, size, data, len(data)))
        require(actual == size, 'decoded size mismatch')
        return buf.raw


def transcode(payload, pk_bytes, sig_bytes, restoring):
    # Restricted fixture grammar. Each reference stream starts with an empty table.
    # Code 0 introduces a varbytes key. Positive codes name earlier literals, from 1.
    require(len(payload) <= LIMIT, 'payload exceeds fixture limit')
    src = io.BytesIO(payload)
    out = bytearray(take(src, 32))
    count = number(src)
    require(0 < count <= COUNT, 'unexpected transaction count')
    out.extend(compact(count))
    ids, keys = {}, []
    for _ in range(count):
        out.extend(take(src, PREFIX_BYTES))
        require(take(src, 1) == b'\x02', 'expected two witness items')
        require(number(src) == sig_bytes, 'unexpected signature length')
        out.extend(b'\x02' + item(take(src, sig_bytes)))
        if restoring:
            code = number(src)
            if code:
                require(code <= len(keys), 'reference outside this reply')
                pk = keys[code - 1]
            else:
                require(number(src) == pk_bytes, 'unexpected key length')
                pk = take(src, pk_bytes)
                require(pk not in ids, 'duplicate literal')
                keys.append(pk)
                ids[pk] = len(keys)
            out.extend(item(pk))
        else:
            require(number(src) == pk_bytes, 'unexpected key length')
            pk = take(src, pk_bytes)
            code = ids.get(pk, 0)
            out.extend(compact(code))
            if not code:
                ids[pk] = len(ids) + 1
                out.extend(item(pk))
        out.extend(take(src, 4))
        require(len(out) <= LIMIT, 'rebuilt payload exceeds fixture limit')
    require(src.read(1) == b'', 'trailing transaction data')
    return bytes(out)


def encode(mode, plain, pk_bytes, sig_bytes, zstd):
    body = transcode(plain, pk_bytes, sig_bytes, False) if mode >= 2 else plain
    if mode in (1, 3):
        body = zstd.compress(body)
    return bytes([mode]) + body


def decode(wire, pk_bytes, sig_bytes, zstd):
    require(wire and wire[0] < len(MODES), 'unknown relay mode')
    mode, body = wire[0], wire[1:]
    if mode in (1, 3):
        body = zstd.decompress(body)
    if mode >= 2:
        body = transcode(body, pk_bytes, sig_bytes, True)
    require(len(body) <= LIMIT, 'reply exceeds limit')
    return body


def fixtures(method, owners):
    rows = [None] * COUNT
    public_keys = set()
    with oqs.Signature(method) as verifier:
        pk_bytes = verifier.details['length_public_key']
        sig_bytes = verifier.details['length_signature']
        for owner in range(owners):
            with oqs.Signature(method) as signer:
                pk = signer.generate_keypair()
                require(len(pk) == pk_bytes and pk not in public_keys, 'invalid key fixture')
                public_keys.add(pk)
                for index in range(owner, COUNT, owners):
                    label = method.encode() + struct.pack('<II', owners, index)
                    body = prefix(digest(b'prev' + label), digest(b'dest' + label))
                    message = digest(b'Sitoshi/relay-fixture/v1' + body + LOCK)
                    sig = signer.sign(message)
                    require(len(sig) == sig_bytes and verifier.verify(message, sig, pk), 'signature fixture failed')
                    rows[index] = body + b'\x02' + item(sig) + item(pk) + LOCK
    require(all(rows) and len(set(rows)) == COUNT, 'incomplete fixture cohort')
    return rows, pk_bytes, sig_bytes


def measure(plain, pk_bytes, sig_bytes, zstd):
    calls = (pk_bytes, sig_bytes, zstd)
    wires = [encode(m, plain, *calls) for m in range(4)]
    require(all(decode(w, *calls) == plain for w in wires), 'warm-up reconstruction failed')
    records = [{'mode': name, 'wire_B': len(wire), 'saved_vs_unmodified_blocktxn_B': len(plain) - len(wire),
                'wire_sha256': digest(wire).hex(), 'encode_thread_ns': [], 'decode_thread_ns': []}
               for name, wire in zip(MODES, wires)]
    for r in range(7):
        for offset in range(4):
            m = (r + offset) % 4
            t0 = time.thread_time_ns()
            wire = encode(m, plain, *calls)
            t1 = time.thread_time_ns()
            recovered = decode(wire, *calls)
            t2 = time.thread_time_ns()
            require(wire == wires[m] and recovered == plain, 'timed replay changed bytes')
            records[m]['encode_thread_ns'].append(t1 - t0)
            records[m]['decode_thread_ns'].append(t2 - t1)
    return {'ordinary_payload_B': len(plain), 'ordinary_sha256': digest(plain).hex(), 'modes': records,
            'explicit_refs_advantage_over_zstd_B': len(wires[1]) - len(wires[2]),
            'refs_before_zstd_advantage_over_zstd_B': len(wires[1]) - len(wires[3])}


def self_test(zstd):
    for n in (0, 1, 252, 253, 255, 256, 65535, 65536):
        require(number(io.BytesIO(compact(n))) == n, 'CompactSize boundary')
    head = bytes(32) + compact(1) + prefix(bytes(32), bytes(32)) + b'\x02' + item(b's')
    literal = head + item(b'k') + LOCK
    require(decode(encode(3, literal, 1, 1, zstd), 1, 1, zstd) == literal, 'literal round trip')
    for bad in (b'\x02' + head + compact(1) + LOCK, b'\x01' + zstd.compress(literal) + b'x'):
        try:
            decode(bad, 1, 1, zstd)
        except ValueError:
            continue
        raise ValueError('invalid fixture accepted')


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    zstd = Zstd()
    self_test(zstd)
    panels = []
    for method in METHODS:
        for owners in (16, 256, 512):
            rows, pk_bytes, sig_bytes = fixtures(method, owners)
            orders = {'interleaved': list(range(COUNT))}
            if owners < COUNT:
                orders['grouped'] = sorted(range(COUNT), key=lambda i: i % owners)
            # Order-independent fixture identity allows direct comparison between layouts.
            cohort_hash = digest(b''.join(sorted(digest(tx) for tx in rows))).hex()
            for layout, order in orders.items():
                transactions = b''.join(rows[i] for i in order)
                block_id = digest(b'fixture block' + transactions)
                panel = measure(block_id + compact(COUNT) + transactions, pk_bytes, sig_bytes, zstd)
                panel.update(method=method, distinct_keys=owners, payments=COUNT, layout=layout,
                             cohort_sha256=cohort_hash, pk_B=pk_bytes, sig_B=sig_bytes)
                panels.append(panel)
    report = {'status': 'PASS', 'cpu': cpu, 'machine': platform.machine(), 'python': sys.version.split()[0],
              'liboqs': str(oqs.oqs_version()), 'zstd': zstd.lib.ZSTD_versionString().decode(), 'zstd_level': 1,
              'scope': 'Signed synthetic two-item witness fixtures. Each negotiated mode includes one selector byte. Ordinary payload excludes the P2P envelope. Fresh Zstandard frames and empty reply-local tables. Times include Python framing and copies. No network, mempool, Core validation or peer cache.',
              'panels': panels}
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATA.parent, delete=False, encoding='utf-8') as tmp:
        name = tmp.name
        try:
            json.dump(report, tmp, indent=2, allow_nan=False)
            tmp.write('\n')
        except BaseException:
            os.unlink(name)
            raise
    try:
        require(json.loads(Path(name).read_text()) == report, 'dataset readback failed')
        os.replace(name, DATA)
    finally:
        Path(name).unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'panels': [
        {'method': p['method'], 'keys': p['distinct_keys'], 'order': p['layout'],
         'wire_B': {row['mode']: row['wire_B'] for row in p['modes']},
         'refs_before_zstd_advantage_B': p['refs_before_zstd_advantage_over_zstd_B']} for p in panels]}))


if __name__ == '__main__':
    main()

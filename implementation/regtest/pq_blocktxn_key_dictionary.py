"""Measure response-local PQ key reuse in serialized blocktxn workload fixtures.

The fixture has one input, one output and a two-item experimental witness [sig, pk].
Each real PQ signature covers a domain-separated digest of the stripped fixture.
This is a transport benchmark. It does not execute a proposed Bitcoin spend rule.
The response header is a fixture identifier. No node or mempool is contacted.
"""
import hashlib
import io
import json
import os
import platform
import statistics
import struct
import sys
import tempfile
import time
import zlib
from contextlib import ExitStack
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'benchmarks' / 'pq_blocktxn_key_dictionary.json'
METHODS = ('ML-DSA-44', 'Falcon-padded-512')
SIZES = {2420: 1312, 666: 897}
MODES = ('blocktxn', 'deflate', 'dictionary', 'dictionary_deflate')
N = 1024
MAX_TX_BYTES = 4_000_000
MAX_RESPONSE = MAX_TX_BYTES + 41
MAX_ENVELOPE = MAX_RESPONSE + 65_536
RESERVE_WU = 4000
VERSION = struct.pack('<I', 2)
SEQUENCE = bytes.fromhex('fdffffff')
LOCKTIME = bytes(4)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def require(test, message):
    if not test:
        raise ValueError(message)


def compact(n):
    require(0 <= n <= 0xffffffff, 'fixture count outside range')
    if n < 253:
        return bytes([n])
    if n < 65536:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def item(data):
    return compact(len(data)) + data


class Reader(io.BytesIO):
    def take(self, n):
        data = self.read(n)
        require(len(data) == n, 'truncated response')
        return data

    def count(self, maximum):
        first = self.take(1)[0]
        if first < 253:
            value = first
        else:
            require(first in (253, 254), 'oversized CompactSize')
            size, minimum = (2, 253) if first == 253 else (4, 65536)
            value = int.from_bytes(self.take(size), 'little')
            require(value >= minimum, 'nonminimal CompactSize')
        require(value <= maximum, 'count exceeds limit')
        return value


def dictionary(data, expand):
    require(len(data) <= MAX_RESPONSE, 'overlong input')
    reader = Reader(data)
    out = bytearray(reader.take(32))
    count = reader.count(N)
    out.extend(compact(count))
    keys, indices = [], {}
    for _ in range(count):
        head = reader.take(93)
        require(head[:7] == VERSION + b'\x00\x01\x01' and
                head[43:49] == b'\x00' + SEQUENCE + b'\x01' and
                head[57:60] == b'\x22\x51\x20' and head[92] == 2,
                'unsupported transaction layout')
        sig_len = reader.count(max(SIZES))
        require(sig_len in SIZES, 'unsupported signature length')
        sig = reader.take(sig_len)
        length = reader.count(max(SIZES.values()))
        if expand and length == 0:
            index = reader.count(N - 1)
            require(index < len(keys), 'forward or unknown key reference')
            key = keys[index]
            encoded = item(key)
        else:
            require(length == SIZES[sig_len], 'wrong literal key length')
            key = reader.take(length)
            if key in indices:
                require(not expand, 'duplicate dictionary definition')
                encoded = b'\x00' + compact(indices[key])
            else:
                indices[key] = len(keys)
                keys.append(key)
                encoded = item(key)
        require(len(key) == SIZES[sig_len], 'wrong reference key type')
        tail = reader.take(4)
        require(len(out) + len(head) + len(compact(sig_len)) + sig_len + len(encoded) + 4 <= MAX_RESPONSE,
                'expanded response exceeds limit')
        out.extend(head + item(sig) + encoded + tail)
    require(not reader.read(1), 'trailing response bytes')
    return bytes(out)


def inflate(data):
    stream = zlib.decompressobj()
    result = stream.decompress(data, MAX_RESPONSE + 1)
    require(len(result) <= MAX_RESPONSE and stream.eof and not stream.unused_data,
            'overlong, truncated or concatenated DEFLATE frame')
    return result


def encode(raw, mode):
    if mode == 'blocktxn':
        return raw
    if mode == 'deflate':
        return b'Z' + zlib.compress(raw, 1)
    packed = dictionary(raw, False)
    if mode == 'dictionary':
        return b'K' + packed
    require(mode == 'dictionary_deflate', 'unknown encoder')
    return b'D' + zlib.compress(packed, 1)


def decode(frame, mode):
    require(len(frame) <= MAX_ENVELOPE, 'frame exceeds limit')
    if mode == 'blocktxn':
        return frame
    tag = {'deflate': b'Z', 'dictionary': b'K', 'dictionary_deflate': b'D'}[mode]
    require(frame[:1] == tag, 'unexpected codec tag')
    body = frame[1:]
    if mode != 'dictionary':
        body = inflate(body)
    return body if mode == 'deflate' else dictionary(body, True)


def fixtures(pool):
    rows = []
    with ExitStack() as stack:
        wallets = []
        for k in range(pool):
            signer = stack.enter_context(oqs.Signature(METHODS[k % 2]))
            wallets.append((signer, signer.generate_keypair()))
        verifiers = [stack.enter_context(oqs.Signature(m)) for m in METHODS]
        require(len({pk for _, pk in wallets}) == pool, 'duplicate generated key')
        for i in range(N):
            signer, pk = wallets[i % pool]
            serial = struct.pack('<I', i)
            txin = sha(b'Sitoshi/relay/prevout/' + pk + serial) + bytes(4) + b'\x00' + SEQUENCE
            txout = struct.pack('<Q', 10000 + i) + b'\x22\x51\x20' + sha(b'Sitoshi/relay/output/' + serial)
            body = b'\x01' + txin + b'\x01' + txout
            stripped = VERSION + body + LOCKTIME
            digest = sha(b'Sitoshi/relay/fixture/v1\x00' + stripped)
            sig = signer.sign(digest)
            verifier = verifiers[i % 2]
            require(SIZES.get(len(sig)) == len(pk) and verifier.verify(digest, sig, pk), 'signature failed')
            if i < 2:
                require(not verifier.verify(sha(digest), sig, pk), 'changed digest verified')
            tx = VERSION + b'\x00\x01' + body + b'\x02' + item(sig) + item(pk) + LOCKTIME
            rows.append((tx, pk, 3 * len(stripped) + len(tx)))
    require(len({hash256(tx) for tx, _, _ in rows}) == N, 'duplicate witness transaction')
    require(sum(w for _, _, w in rows) + RESERVE_WU <= 4_000_000, 'panel exceeds block weight budget')
    return rows


def must_reject(call, *args):
    try:
        call(*args)
    except (ValueError, zlib.error):
        return
    raise AssertionError('invalid frame accepted')


def controls(rows):
    tx = rows[0][0]
    raw = bytes(32) + compact(2) + tx + tx
    packed = dictionary(raw, False)
    require(dictionary(packed, True) == raw and packed[-6:-4] == b'\x00\x00', 'repeat control')
    must_reject(dictionary, raw, True)
    must_reject(dictionary, packed[:-5] + b'\x01' + packed[-4:], True)
    must_reject(dictionary, packed[:-1], True)
    must_reject(dictionary, packed + b'x', True)
    must_reject(dictionary, bytes(32) + b'\xfd\x02\x00' + raw[33:], True)
    must_reject(inflate, zlib.compress(b'x') + zlib.compress(b'y'))
    must_reject(inflate, zlib.compress(b'x')[:-1])
    must_reject(inflate, zlib.compress(bytes(MAX_RESPONSE + 1)))
    for n in (0, 1, 252, 253, 1023, 1024, 65535, 65536):
        require(Reader(compact(n)).count(n) == n, 'CompactSize boundary')


def measure(raw):
    results = {m: {'encode_thread_ns': [], 'decode_thread_ns': []} for m in MODES}
    clock = time.thread_time_ns
    for rotation in range(len(MODES)):
        order = MODES[rotation:] + MODES[:rotation]
        for mode in order:
            start = clock()
            frame = encode(raw, mode)
            mid = clock()
            recovered = decode(frame, mode)
            end = clock()
            require(recovered == raw, 'transaction bytes changed')
            row = results[mode]
            row['wire_B'] = len(frame)
            row['encode_thread_ns'].append(mid - start)
            row['decode_thread_ns'].append(end - mid)
    for row in results.values():
        for op in ('encode', 'decode'):
            row['median_' + op + '_thread_ns'] = statistics.median(row[op + '_thread_ns'])
    return results


def save(report):
    OUT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=OUT.parent, delete=False) as f:
        temp = Path(f.name)
        try:
            json.dump(report, f, indent=2, allow_nan=False)
            f.write('\n')
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp, OUT)
    finally:
        temp.unlink(missing_ok=True)


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    require(os.sched_getaffinity(0) == {core}, 'affinity failed')
    selection = sorted(range(N), key=lambda i: sha(b'Sitoshi/relay/misses/' + struct.pack('<I', i)))
    report = {'status': 'PASS', 'cpu': core, 'machine': platform.machine(), 'python': sys.version,
              'zlib': zlib.ZLIB_RUNTIME_VERSION, 'liboqs': str(oqs.oqs_version()),
              'algorithms': METHODS, 'reserve_WU': RESERVE_WU,
              'scope': 'Synthetic blocktxn payloads. Request, network envelope, socket IO, wtxid hashing and signature verification excluded from codec timing. Plain blocktxn timing is identity dispatch. DEFLATE uses a zlib wrapper at level 1. Experimental wire sizes include a one-byte codec tag. Zero misses sends no response. Fresh random keys per layout.',
              'panels': []}
    for pool in (N, 128, 8):
        rows = fixtures(pool)
        controls(rows)
        block_id = hash256(b'Sitoshi/relay/block/' + b''.join(hash256(tx) for tx, _, _ in rows))
        for missing in (0, 16, 64, 256, N):
            indices = sorted(selection[:missing])
            picked = [rows[i] for i in indices]
            raw = block_id + compact(missing) + b''.join(tx for tx, _, _ in picked) if missing else b''
            unique = len({key for _, key, _ in picked})
            measured = measure(raw) if missing else {mode: {'wire_B': 0} for mode in MODES}
            if missing:
                expected_saving = 0
                seen = {}
                for _, key, _ in picked:
                    if key in seen:
                        expected_saving += len(item(key)) - 1 - len(compact(seen[key]))
                    else:
                        seen[key] = len(seen)
                require(len(raw) - measured['dictionary']['wire_B'] == expected_saving - 1,
                        'dictionary byte accounting mismatch')
            report['panels'].append({'key_pool': pool, 'missing': missing, 'distinct_missing_keys': unique,
                'full_fixture_tx_WU': sum(w for _, _, w in rows), 'response_sha256': sha(raw).hex(),
                'formats': measured})
    require(len(report['panels']) == 15, 'missing panels')
    save(report)
    summary = [{'key_pool': p['key_pool'], 'wire_B': {k: v['wire_B'] for k, v in p['formats'].items()}}
               for p in report['panels'] if p['missing'] == N]
    print(json.dumps({'status': 'PASS', 'dataset': str(OUT.relative_to(ROOT)), 'full_responses': summary}))


if __name__ == '__main__':
    main()

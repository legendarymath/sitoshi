"""Measure lossless ML-DSA-44 relay framing on identical valid signatures.

Each externally delimited frame starts with a codec byte and CompactSize count.
Stock carries complete signatures. Trim carries the prefix, four end offsets and
used positions of each signature. Split formats carry contiguous literal prefixes
followed by one raw DEFLATE stream of hint rows. Delta takes byte differences
modulo 256 within each row, resetting at each signature. Every format reconstructs
the standard signature before verification. None changes the Bitcoin witness.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import sys
import tempfile
import time
import zlib

import numpy as np
import oqs

SUITE = 'ML-DSA-44'
SIG = 2420
PREFIX = 2336
POSITIONS = 80
HINT = SIG - PREFIX
SIZES = (16, 64, 256, 1024)
MODES = ('stock', 'trim', 'whole_deflate', 'hint_deflate', 'delta_hint_deflate')
DEST = Path(__file__).resolve().parents[2] / 'benchmarks' / 'mldsa44_batch_hint_deflate.json'


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def header(mode, n):
    require(1 <= n <= max(SIZES), 'frame count outside panel')
    count = bytes([n]) if n < 253 else b'\xfd' + n.to_bytes(2, 'little')
    return bytes([MODES.index(mode)]) + count


def deflate(data):
    stream = zlib.compressobj(level=1, wbits=-15)
    return stream.compress(data) + stream.flush()


def inflate_exact(data, size):
    stream = zlib.decompressobj(-15)
    result = stream.decompress(data, size + 1)
    require(len(result) == size and stream.eof, 'wrong inflated length or incomplete stream')
    require(not stream.unused_data and not stream.unconsumed_tail, 'extra compressed data')
    return result


def encode(mode, raw):
    n, remainder = divmod(len(raw), SIG)
    require(remainder == 0, 'partial signature')
    head = header(mode, n)
    if mode == 'stock':
        return head + raw
    if mode == 'whole_deflate':
        return head + deflate(raw)
    rows = np.frombuffer(raw, np.uint8).reshape(n, SIG)
    if mode == 'trim':
        out = bytearray(head)
        for row in rows:
            used = int(row[-1])
            require(used <= POSITIONS, 'invalid final offset')
            out.extend(row[:PREFIX].tobytes())
            out.extend(row[-4:].tobytes())
            out.extend(row[PREFIX:PREFIX + used].tobytes())
        return bytes(out)
    hints = rows[:, PREFIX:]
    if mode == 'delta_hint_deflate':
        diff = np.empty_like(hints)
        diff[:, 0] = hints[:, 0]
        np.subtract(hints[:, 1:], hints[:, :-1], out=diff[:, 1:])
        hints = diff
    return head + rows[:, :PREFIX].tobytes() + deflate(hints.tobytes())


def decode(frame):
    require(len(frame) >= 2 and frame[0] < len(MODES), 'invalid header')
    mode, n, offset = MODES[frame[0]], frame[1], 2
    if n == 253:
        require(len(frame) >= 4, 'short count')
        n, offset = int.from_bytes(frame[2:4], 'little'), 4
    require(frame[:offset] == header(mode, n), 'noncanonical count')
    data = memoryview(frame)[offset:]
    if mode == 'stock':
        require(len(data) == n * SIG, 'wrong stock length')
        return data
    if mode == 'whole_deflate':
        return memoryview(inflate_exact(data, n * SIG))
    if mode == 'trim':
        out = bytearray(n * SIG)
        pos = 0
        for i in range(n):
            base = i * SIG
            end = pos + PREFIX + 4
            require(end <= len(data), 'short trim header')
            ends = data[end - 4:end]
            used = ends[3]
            require(ends[0] <= ends[1] <= ends[2] <= used <= POSITIONS, 'invalid offsets')
            require(end + used <= len(data), 'short trim payload')
            out[base:base + PREFIX] = data[pos:end - 4]
            out[base + PREFIX:base + PREFIX + used] = data[end:end + used]
            out[base + SIG - 4:base + SIG] = ends
            pos = end + used
        require(pos == len(data), 'trailing trim bytes')
        return memoryview(out)
    split = n * PREFIX
    require(len(data) > split, 'missing hint stream')
    hints = np.frombuffer(inflate_exact(data[split:], n * HINT), np.uint8).reshape(n, HINT)
    rows = np.empty((n, SIG), dtype=np.uint8)
    rows[:, :PREFIX] = np.frombuffer(data[:split], np.uint8).reshape(n, PREFIX)
    if mode == 'delta_hint_deflate':
        np.cumsum(hints, axis=1, dtype=np.uint8, out=rows[:, PREFIX:])
    else:
        rows[:, PREFIX:] = hints
    return memoryview(rows).cast('B')


def must_reject(frame):
    try:
        decode(frame)
    except (ValueError, zlib.error):
        return
    raise RuntimeError('accepted malformed frame')


def fixture():
    messages = [hashlib.sha256(b'Sitoshi ML-DSA hint DEFLATE fixture\x00' + i.to_bytes(4, 'big')).digest() for i in range(max(SIZES))]
    keys, signatures = [], [None] * len(messages)
    for k in range(8):
        with oqs.Signature(SUITE) as signer:
            keys.append(signer.generate_keypair())
            for i in range(k, len(messages), 8):
                sig = signer.sign(messages[i])
                require(len(sig) == SIG and sig[-1] <= POSITIONS, 'unexpected ML-DSA layout')
                require(not any(sig[PREFIX + sig[-1]:-4]), 'nonzero hint padding')
                signatures[i] = sig
    require(len(set(keys)) == len(keys), 'duplicate fixture key')
    return messages, keys, b''.join(signatures)


def verify_batch(verifier, decoded, messages, keys):
    require(len(decoded) == SIG * len(messages), 'decoded batch count mismatch')
    for i, message in enumerate(messages):
        sig = bytes(decoded[i * SIG:(i + 1) * SIG])
        require(verifier.verify(message, sig, keys[i % len(keys)]), 'stock verification failed')


def run_panel(verifier, raw, messages, keys):
    frames = {mode: encode(mode, raw) for mode in MODES}
    trials = {mode: [] for mode in MODES}
    for frame in frames.values():
        decoded = decode(frame)
        require(decoded == raw, 'round-trip mismatch')
        verify_batch(verifier, decoded, messages, keys)
        must_reject(frame[:-1])
        must_reject(frame + b'\x00')
    orders = []
    for direction in (MODES, MODES[::-1]):
        for shift in range(len(MODES)):
            order = direction[shift:] + direction[:shift]
            orders.append(order)
            for mode in order:
                start = time.thread_time_ns()
                sent = encode(mode, raw)
                encoded = time.thread_time_ns()
                require(sent == frames[mode], 'nondeterministic encoder')
                start_rx = time.thread_time_ns()
                decoded = decode(sent)
                restored = time.thread_time_ns()
                verify_batch(verifier, decoded, messages, keys)
                done = time.thread_time_ns()
                trials[mode].append({'sender_ns': encoded - start, 'decode_ns': restored - start_rx, 'receiver_ns': done - start_rx})
                del decoded, sent
    summary = {}
    for mode, frame in frames.items():
        rows = trials[mode]
        paired = [row['receiver_ns'] / stock['receiver_ns'] for row, stock in zip(rows, trials['stock'])]
        summary[mode] = {'bytes': len(frame), 'saved_vs_stock_B': len(frames['stock']) - len(frame), 'saved_vs_trim_B': len(frames['trim']) - len(frame), 'median_sender_ms': statistics.median(r['sender_ns'] for r in rows) / 1e6, 'median_decode_ms': statistics.median(r['decode_ns'] for r in rows) / 1e6, 'median_receiver_ms': statistics.median(r['receiver_ns'] for r in rows) / 1e6, 'median_paired_receiver_over_stock': statistics.median(paired), 'frame_sha256': hashlib.sha256(frame).hexdigest()}
    return {'payments': len(messages), 'orders': orders, 'trials': trials, 'summary': summary}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'failed CPU pin')
    messages, keys, raw = fixture()
    must_reject(b'\x00\xfd\x01\x00' + raw[:SIG])
    must_reject(header('hint_deflate', 1) + raw[:PREFIX] + deflate(bytes(HINT + 1)))
    with oqs.Signature(SUITE) as verifier:
        require(not verifier.verify(messages[1], raw[:SIG], keys[0]), 'wrong message accepted')
        require(not verifier.verify(messages[0], raw[:SIG], keys[1]), 'wrong key accepted')
        panels = [run_panel(verifier, raw[:n * SIG], messages[:n], keys) for n in SIZES]
    record = {'status': 'PASS', 'suite': SUITE, 'cpu': cpu, 'platform': platform.platform(), 'python': sys.version.split()[0], 'numpy': np.__version__, 'zlib': zlib.ZLIB_RUNTIME_VERSION, 'liboqs': oqs.oqs_version(), 'liboqs_python': oqs.oqs_python_version(), 'deflate_level': 1, 'fixture_sha256': hashlib.sha256(b''.join(keys) + b''.join(messages) + raw).hexdigest(), 'panels': panels, 'scope': 'Each byte count includes mode, CompactSize and payload. CPU uses the calling thread clock. Sender starts with contiguous stock signatures. Receiver includes Python frame handling, NumPy transforms where used, and liboqs-python verification. Keys and digests are in memory. The benchmark excludes outer transport framing, link time, sighash construction and Bitcoin Core validation.'}
    payload = (json.dumps(record, indent=2, allow_nan=False) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DEST.parent, prefix=DEST.name + '.', delete=False) as tmp:
        name = tmp.name
        try:
            tmp.write(payload)
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            os.unlink(name)
            raise
    try:
        os.replace(name, DEST)
    finally:
        Path(name).unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + DEST.name, 'sha256': hashlib.sha256(payload).hexdigest(), 'payments': SIZES[-1], 'summary': panels[-1]['summary']}))


if __name__ == '__main__':
    main()

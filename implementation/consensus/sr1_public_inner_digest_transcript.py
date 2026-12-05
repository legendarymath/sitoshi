"""Compare two complete experimental MPC-in-the-head transcripts for master HMAC.

The checkpoint profile publicly discloses SHA512(ipad || seed). Both profiles
prove a relation to an externally supplied full BIP-32 master digest. This is
an experimental transcript codec, without a production ZK or QROM claim.
Run from the repository root. Only the measurement dataset is persisted.
"""
import hashlib
import hmac
import json
import math
import os
import platform
import secrets
import statistics
import struct
import tempfile
import time
from pathlib import Path

import numpy as np


KEY = b'Bitcoin seed'
PAD = KEY.ljust(128, b'\0')
IPAD = bytes(b ^ 0x36 for b in PAD)
OPAD = bytes(b ^ 0x5c for b in PAD)
ROUNDS = 383
MAGIC = b'SR1I\x01'
MASK64 = (1 << 64) - 1
GATES_PER_BLOCK = 64 * 3 * 63 + 80 * (7 * 63 + 2 * 64) + 8 * 63
DATASET = Path('benchmarks/sr1_public_inner_digest_transcript.json')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def icbrt(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


primes = []
for candidate in range(2, 410):
    if all(candidate % d for d in range(2, math.isqrt(candidate) + 1)):
        primes.append(candidate)
IV = [math.isqrt(p << 128) & MASK64 for p in primes[:8]]
K = [icbrt(p << 192) & MASK64 for p in primes[:80]]
require(len(K) == 80 and K[-1] == 0x6c44198c4a475817, 'SHA-512 constants')


def rotate(x, k):
    return ((x >> k) | (x << (64 - k))) & MASK64


def pad_midstate(block):
    w = list(struct.unpack('>16Q', block))
    for t in range(16, 80):
        x, y = w[t - 15], w[t - 2]
        s0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
        s1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
        w.append((w[t - 16] + s0 + w[t - 7] + s1) & MASK64)
    a, b, c, d, e, f, g, h = IV
    for k, word in zip(K, w):
        t1 = h + (rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)) + (g ^ (e & (f ^ g))) + k + word
        t2 = (rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)) + (a ^ ((a ^ b) & (a ^ c)))
        a, b, c, d, e, f, g, h = (t1 + t2) & MASK64, a, b, c, (d + t1) & MASK64, e, f, g
    return [(x + y) & MASK64 for x, y in zip(IV, (a, b, c, d, e, f, g, h))]


INNER_IV = pad_midstate(IPAD)
OUTER_IV = pad_midstate(OPAD)


def planes(rows):
    """Transpose equal-length byte rows into integers, one bit per repetition."""
    matrix = np.frombuffer(b''.join(rows), dtype=np.uint8).reshape(len(rows), -1)
    bits = np.unpackbits(matrix, axis=1, bitorder='little')
    packed = np.packbits(bits, axis=0, bitorder='little').T.copy()
    return [int.from_bytes(row, 'little') for row in packed]


def byte_rows(wires, n):
    width = (n + 7) // 8
    buf = b''.join(x.to_bytes(width, 'little') for x in wires)
    matrix = np.frombuffer(buf, dtype=np.uint8).reshape(len(wires), width)
    bits = np.unpackbits(matrix, axis=1, bitorder='little')[:, :n]
    packed = np.packbits(bits.T, axis=1, bitorder='little')
    return [row.tobytes() for row in packed]


def xor(a, b):
    return tuple(x ^ y for x, y in zip(a, b))


def xor_words(a, b):
    return [xor(x, y) for x, y in zip(a, b)]


class Circuit:
    def __init__(self, seeds, ids, size, supplied=None):
        self.n = len(seeds[0])
        self.parties = len(seeds)
        self.zero = (0,) * self.parties
        self.one = tuple(sum(1 << r for r, pid in enumerate(slot) if pid == 0) for slot in ids)
        self.random = [planes([hashlib.shake_256(b'SR1I/tape/' + s).digest(size) for s in slot]) for slot in seeds]
        self.supplied = None if supplied is None else planes(supplied)
        self.trace = [[] for _ in seeds]
        self.index = 0

    def gate(self, a, b):
        i = self.index
        self.index += 1
        values = []
        for j in range(self.parties):
            if self.supplied is not None and j == 1:
                value = self.supplied[i]
            else:
                k = (j + 1) % self.parties
                value = (a[j] & (b[j] ^ b[k])) ^ (a[k] & b[j]) ^ self.random[j][i] ^ self.random[k][i]
            self.trace[j].append(value)
            values.append(value)
        return tuple(values)

    def constant(self, x):
        return [self.one if (x >> b) & 1 else self.zero for b in range(64)]

    def add(self, a, b):
        carry = self.zero
        out = []
        for i, (x, y) in enumerate(zip(a, b)):
            out.append(xor(xor(x, y), carry))
            if i < 63:
                carry = xor(carry, self.gate(xor(x, carry), xor(y, carry)))
        return out

    def sigma(self, w, i, j, k, shift=False):
        tail = w[k:] + ([self.zero] * k if shift else w[:k])
        return xor_words(xor_words(w[i:] + w[:i], w[j:] + w[:j]), tail)

    def compression(self, initial, message):
        w = list(message) + [self.constant(1 << 63)] + [self.constant(0) for _ in range(6)] + [self.constant(192 * 8)]
        for t in range(16, 80):
            s0 = self.sigma(w[t - 15], 1, 8, 7, True)
            s1 = self.sigma(w[t - 2], 19, 61, 6, True)
            w.append(self.add(self.add(w[t - 16], s0), self.add(w[t - 7], s1)))
        state = [self.constant(x) for x in initial]
        a, b, c, d, e, f, g, h = state
        for k, word in zip(K, w):
            choice = [xor(z, self.gate(x, xor(y, z))) for x, y, z in zip(e, f, g)]
            maj = [xor(x, self.gate(xor(x, y), xor(x, z))) for x, y, z in zip(a, b, c)]
            t1 = self.add(self.add(h, self.sigma(e, 14, 18, 41)), self.add(choice, self.constant(k)))
            t1 = self.add(t1, word)
            t2 = self.add(self.sigma(a, 28, 34, 39), maj)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]


def word_order(bits):
    # Reverse bytes within each word. Bit order within each byte stays little-endian.
    return [bits[base + 8 * (7 - j) + k] for base in range(0, len(bits), 64) for j in range(8) for k in range(8)]


def trace_bytes(mode):
    gates = GATES_PER_BLOCK * (2 - mode)
    require(gates % 8 == 0, 'trace byte alignment')
    return gates // 8


def evaluate(mode, shares, seeds, ids, supplied=None):
    circuit = Circuit(seeds, ids, trace_bytes(mode), supplied)
    inputs = word_order(list(zip(*(planes(slot) for slot in shares))))
    words = circuit.compression(INNER_IV, [inputs[i:i + 64] for i in range(0, 512, 64)])
    if mode == 0:
        words = circuit.compression(OUTER_IV, words)
    require(circuit.index == 8 * trace_bytes(mode), 'executed gate count')
    outputs = word_order([wire for word in words for wire in word])
    result = [byte_rows([wire[j] for wire in outputs], circuit.n) for j in range(circuit.parties)]
    return result, [byte_rows(slot, circuit.n) for slot in circuit.trace]


def xor_bytes(*items):
    value = 0
    for item in items:
        value ^= int.from_bytes(item, 'little')
    return value.to_bytes(len(items[0]), 'little')


def commitment(context, r, party, seed, share, trace, output):
    prefix = b'SR1I/view/' + context + struct.pack('>HB', r, party)
    return hashlib.sha256(prefix + seed + share + trace + output).digest()


def challenges(context, records, n):
    xof = hashlib.shake_256(b'SR1I/challenge/' + context + records)
    length = n + 32
    while True:
        draws = [x % 3 for x in xof.digest(length) if x < 255]
        if len(draws) >= n:
            return draws[:n]
        length *= 2


def make_header(mode, n, checkpoint):
    return MAGIC + struct.pack('>BH', mode, n) + checkpoint


def prove(mode, n, secret, digest):
    inner = hashlib.sha512(IPAD + secret).digest()
    checkpoint = inner if mode else b''
    header = make_header(mode, n, checkpoint)
    context = hashlib.sha256(header + digest).digest()
    shares = [[secrets.token_bytes(64) for _ in range(n)] for _ in range(2)]
    shares.append([xor_bytes(a, b, secret) for a, b in zip(*shares)])
    seeds = [[secrets.token_bytes(32) for _ in range(n)] for _ in range(3)]
    out, traces = evaluate(mode, shares, seeds, [[j] * n for j in range(3)])
    records = bytearray()
    for r in range(n):
        require(xor_bytes(*(slot[r] for slot in out)) == (inner if mode else digest), 'independent hashlib oracle')
        for j in range(3):
            records.extend(commitment(context, r, j, seeds[j][r], shares[j][r], traces[j][r], out[j][r]))
            records.extend(out[j][r])
    wire = bytearray(header + records)
    for r, j in enumerate(challenges(context, records, n)):
        k = (j + 1) % 3
        wire.extend(seeds[j][r] + shares[j][r] + seeds[k][r] + shares[k][r] + traces[k][r])
    return bytes(wire)


def verify(wire, digest, mode, n):
    require(len(digest) == 64 and mode in (0, 1) and 0 < n <= 65535, 'public parameters')
    base = make_header(mode, n, b'')
    head = len(base) + 64 * mode
    size = trace_bytes(mode)
    stride = 192 + size
    start = head + 288 * n
    require(len(wire) == start + stride * n and wire.startswith(base), 'proof framing')
    target = wire[len(base):head] if mode else digest
    if mode:
        require(hmac.compare_digest(hashlib.sha512(OPAD + target).digest(), digest), 'public outer HMAC')
    context = hashlib.sha256(wire[:head] + digest).digest()
    records = wire[head:start]
    ids0 = challenges(context, records, n)
    ids = [ids0, [(j + 1) % 3 for j in ids0]]
    seeds, shares, supplied = [[], []], [[], []], []
    for r in range(n):
        record = records[288 * r:288 * (r + 1)]
        require(xor_bytes(*(record[k + 32:k + 96] for k in (0, 96, 192))) == target, 'output relation')
        pos = start + r * stride
        for j in range(2):
            seeds[j].append(wire[pos:pos + 32])
            shares[j].append(wire[pos + 32:pos + 96])
            pos += 96
        supplied.append(wire[pos:pos + size])
    out, traces = evaluate(mode, shares, seeds, ids, supplied)
    for r in range(n):
        for j in range(2):
            p = ids[j][r]
            offset = r * 288 + p * 96
            expected = commitment(context, r, p, seeds[j][r], shares[j][r], traces[j][r], out[j][r])
            require(hmac.compare_digest(records[offset:offset + 96], expected + out[j][r]), 'opened view')
    return True


def flip(data, offset):
    return data[:offset] + bytes([data[offset] ^ 1]) + data[offset + 1:]


def rejected(wire, digest, mode, n):
    try:
        verify(wire, digest, mode, n)
    except ValueError as error:
        return str(error)
    raise AssertionError('accepted malformed proof')


def main():
    allowed = sorted(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {allowed[0]})
    require(len(os.sched_getaffinity(0)) == 1, 'one-core affinity')
    secret = secrets.token_bytes(64)
    digest = hmac.digest(KEY, secret, 'sha512')
    rows = []
    wires = []
    for mode, name in enumerate(('private_inner_digest', 'public_inner_digest')):
        begin = time.perf_counter_ns()
        wire = prove(mode, ROUNDS, secret, digest)
        prove_ns = time.perf_counter_ns() - begin
        wires.append(wire)
        gates = trace_bytes(mode) * 8
        header = len(make_header(mode, ROUNDS, b''))
        parts = {'fixed_header': header, 'checkpoint': 64 * mode, 'commitments': ROUNDS * 96, 'output_shares': ROUNDS * 192, 'opened_tape_seeds': ROUNDS * 64, 'opened_input_shares': ROUNDS * 128, 'opened_and_traces': ROUNDS * trace_bytes(mode)}
        require(sum(parts.values()) == len(wire), 'serialized component accounting')
        rows.append({'profile': name, 'proof_bytes': len(wire), 'parts_bytes': parts, 'and_gates_per_repetition': gates, 'proof_sha256': hashlib.sha256(wire).hexdigest(), 'prove_wall_ns': prove_ns, 'verify_wall_ns': [], 'verify_thread_ns': []})
    for order in ((0, 1), (1, 0), (0, 1), (1, 0)):
        for mode in order:
            wall, cpu = time.perf_counter_ns(), time.thread_time_ns()
            verify(wires[mode], digest, mode, ROUNDS)
            rows[mode]['verify_thread_ns'].append(time.thread_time_ns() - cpu)
            rows[mode]['verify_wall_ns'].append(time.perf_counter_ns() - wall)
    for mode, row in enumerate(rows):
        wire = wires[mode]
        row['median_verify_wall_ms'] = statistics.median(row['verify_wall_ns']) / 1e6
        row['median_verify_thread_ms'] = statistics.median(row['verify_thread_ns']) / 1e6
        row['fits_29999_bytes'] = len(wire) <= 29999
        controls = {'truncated': rejected(wire[:-1], digest, mode, ROUNDS), 'trailing': rejected(wire + b'\0', digest, mode, ROUNDS), 'last_trace_bit': rejected(flip(wire, len(wire) - 1), digest, mode, ROUNDS), 'changed_master_digest': rejected(wire, flip(digest, 0), mode, ROUNDS), 'wrong_profile': rejected(wire, digest, 1 - mode, ROUNDS)}
        if mode:
            controls['changed_checkpoint'] = rejected(flip(wire, len(make_header(mode, ROUNDS, b''))), digest, mode, ROUNDS)
        row['rejected_controls'] = controls
    delta = len(wires[0]) - len(wires[1])
    require(delta == ROUNDS * (trace_bytes(0) - trace_bytes(1)) - 64, 'matched checkpoint delta')
    report = {'status': 'PASS', 'repetitions': ROUNDS, 'threshold_bytes_inclusive': 29999, 'affinity_cpu': allowed[0], 'machine': platform.machine(), 'python': platform.python_version(), 'numpy': np.__version__, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'rows': rows, 'net_proof_bytes_saved': delta, 'quantum_soundness_bits': None, 'scope': 'Matched experimental XOR-sharing transcripts with fresh private random tapes. Every proof includes all three commitments and output shares per repetition. The split statement discloses a seed-derived inner digest. The public input is the full BIP-32 master HMAC digest. This dataset excludes HD child derivation and Bitcoin spend authorization. No wallet privacy, zero-knowledge, or QROM security assessment is inferred.'}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as stream:
        tmp = Path(stream.name)
        json.dump(report, stream, indent=2, sort_keys=True)
        stream.write('\n')
    try:
        require(json.loads(tmp.read_text(encoding='utf-8')) == report, 'dataset round trip')
        tmp.replace(DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET), 'dataset_sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(), 'net_bytes_saved': delta, 'rows': [{k: row[k] for k in ('profile', 'proof_bytes', 'median_verify_thread_ms', 'fits_29999_bytes')} for row in rows]}))


if __name__ == '__main__':
    main()

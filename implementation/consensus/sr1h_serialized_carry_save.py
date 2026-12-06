"""Measure two Boolean circuits for the R8 last-hardened-hop HMAC statement.

Research proof format. The verifier consumes a public 37-byte CKD message and
64-byte expected HMAC. It does not establish ancestry, coin ownership, payment
binding, or the safety of publishing the parent scalar. Disposable fixture only.
Run without -O. Requires Python 3 and NumPy. No network or node access.
"""
import argparse
import hashlib
import hmac
import json
import math
import os
import platform
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from array import array
from pathlib import Path

import numpy as np

REPS = 219
LANE_BYTES = (REPS + 7) // 8
ONES = (1 << REPS) - 1
MASK = (1 << 64) - 1
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
MAGIC = b'SR8MPC01'
MODES = ('ripple', 'carry_save')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def xor_bytes(left, right):
    require(len(left) == len(right), 'xor length')
    return bytes(a ^ b for a, b in zip(left, right))


def cube_root(n):
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            return x
        x = y


def constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    iv = [math.isqrt(p << 128) & MASK for p in primes[:8]]
    k = [cube_root(p << 192) & MASK for p in primes]
    require(iv[0] == 0x6a09e667f3bcc908 and k[-1] == 0x6c44198c4a475817, 'SHA constants')
    return iv, k


IV, K = constants()


def word(n):
    return [(n >> j) & 1 for j in range(64)]


def rotate(x, n):
    return x[n:] + x[:n]


def shift(x, n):
    return x[n:] + [0] * n


class Circuit:
    # Wires 0 and 1 are public constants. Wires 2..257 hold the secret key.
    def __init__(self, mode):
        self.mode = mode
        self.ops = bytearray()
        self.left = array('I')
        self.right = array('I')
        self.ands = 0

    def gate(self, op, a, b):
        wire = 258 + len(self.ops)
        self.ops.append(op)
        self.left.append(a)
        self.right.append(b)
        self.ands += op
        return wire

    def xor(self, a, b):
        if a == b:
            return 0
        if not a or not b:
            return a or b
        return self.gate(0, a, b)

    def product(self, a, b):
        if not a or not b:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        return self.gate(1, a, b)

    def majority(self, a, b, c, ab):
        return self.xor(a, self.product(ab, self.xor(a, c)))

    def add(self, a, b):
        out = []
        carry = 0
        for j, (x, y) in enumerate(zip(a, b)):
            xy = self.xor(x, y)
            out.append(self.xor(xy, carry))
            if j < 63:
                carry = self.majority(x, y, carry, xy)
        return out

    def reduce(self, words):
        words = list(words)
        while len(words) > 2:
            if self.mode == 'ripple':
                words = [self.add(words[0], words[1])] + words[2:]
                continue
            sums, carries = [], [0]
            for j, (x, y, z) in enumerate(zip(*words[:3])):
                xy = self.xor(x, y)
                sums.append(self.xor(xy, z))
                if j < 63:
                    carries.append(self.majority(x, y, z, xy))
            words = words[3:] + [sums, carries]
        return words

    def total(self, *words):
        a, b = self.reduce(words)
        return self.add(a, b)

    def xor3(self, a, b, c):
        return [self.xor(self.xor(x, y), z) for x, y, z in zip(a, b, c)]

    def compress(self, start, block):
        a, b, c, d, e, f, g, h = start
        w = list(block)
        for t in range(80):
            if t >= 16:
                x, y = w[t - 15], w[t - 2]
                s0 = self.xor3(rotate(x, 1), rotate(x, 8), shift(x, 7))
                s1 = self.xor3(rotate(y, 19), rotate(y, 61), shift(y, 6))
                w.append(self.total(w[t - 16], s0, w[t - 7], s1))
            big0 = self.xor3(rotate(a, 28), rotate(a, 34), rotate(a, 39))
            big1 = self.xor3(rotate(e, 14), rotate(e, 18), rotate(e, 41))
            choice = [self.xor(z, self.product(x, self.xor(y, z))) for x, y, z in zip(e, f, g)]
            maj = [self.majority(x, y, z, self.xor(x, y)) for x, y, z in zip(a, b, c)]
            wk = [w[t], word(K[t])]
            if all(v < 2 for v in w[t]):
                wk = [self.add(*wk)]
            parts = self.reduce([h, big1, choice] + wk)
            if self.mode == 'ripple':
                parts = [self.add(*parts)]
            new_e = self.total(d, *parts)
            new_a = self.total(big0, maj, *parts)
            a, b, c, d, e, f, g, h = new_a, a, b, c, new_e, e, f, g
        return [self.add(x, y) for x, y in zip(start, (a, b, c, d, e, f, g, h))]

    def key_pad(self, pad):
        octets = []
        for i in range(128):
            octets.append([self.xor(2 + 8 * i + j if i < 32 else 0, (pad >> j) & 1) for j in range(8)])
        return [sum(octets[i:i + 8][::-1], []) for i in range(0, 128, 8)]

    def build(self, msg):
        require(len(msg) == 37 and msg[0] == 0 and msg[33] >= 128, 'hardened CKD message')
        iv = list(map(word, IV))
        inner = self.compress(iv, self.key_pad(0x36))
        block = msg + b'\x80' + bytes(74) + (165 * 8).to_bytes(16, 'big')
        inner = self.compress(inner, [word(n) for n in struct.unpack('>16Q', block)])
        outer = self.compress(iv, self.key_pad(0x5c))
        digest = self.compress(outer, inner + [word(1 << 63)] + [word(0)] * 6 + [word(192 * 8)])
        self.outputs = [bit for w in digest for byte in range(7, -1, -1) for bit in w[8 * byte:8 * byte + 8]]
        return self


def columns(rows, bits):
    # Transpose independently seeded repetitions into Python integer bit lanes.
    data = np.frombuffer(b''.join(rows), dtype=np.uint8).reshape(REPS, -1)
    unpacked = np.unpackbits(data, axis=1, bitorder='little')[:, :bits]
    packed = np.ascontiguousarray(np.packbits(unpacked, axis=0, bitorder='little').T)
    return [int.from_bytes(r.tobytes(), 'little') for r in packed]


def rows(cols):
    data = b''.join(n.to_bytes(LANE_BYTES, 'little') for n in cols)
    matrix = np.frombuffer(data, dtype=np.uint8).reshape(-1, LANE_BYTES)
    unpacked = np.unpackbits(matrix, axis=1, bitorder='little')[:, :REPS]
    return [r.tobytes() for r in np.packbits(unpacked.T, axis=1, bitorder='little')]


def context(mode, pub):
    return sha(MAGIC + bytes([MODES.index(mode)]) + struct.pack('>H', REPS) + pub)


def position(rep, party):
    return struct.pack('>HB', rep, party)


def tape(ctx, rep, party, seed, size):
    return hashlib.shake_256(b'T' + ctx + position(rep, party) + seed).digest(size)


def commit(ctx, rep, party, seed, share, view, out):
    return sha(b'C' + ctx + position(rep, party) + seed + share + view + out)


def challenges(root):
    size = REPS * 2
    while True:
        stream = hashlib.shake_256(b'E' + root).digest(size)
        values = [v % 3 for v in stream if v < 255]
        if len(values) >= REPS:
            return values[:REPS]
        size *= 2


def evaluate(circuit, inputs, masks, supplied=None):
    # For party i the AND output is xi*yi + xi*yj + xj*yi + ri + rj,
    # where j is i+1 modulo three and + is XOR. During verification the
    # second opened view supplies its AND outputs. Its commitment is checked.
    parties = len(inputs)
    wires = [[0, ONES] + columns(inp, 256) for inp in inputs]
    views = [[] for _ in inputs]
    index = 0
    for op, a, b in zip(circuit.ops, circuit.left, circuit.right):
        if not op:
            for ws in wires:
                ws.append(ws[a] ^ ws[b])
            continue
        for p, ws in enumerate(wires):
            if supplied is not None and p == 1:
                val = supplied[index]
            else:
                q = (p + 1) % parties
                other = wires[q]
                val = (ws[a] & ws[b]) ^ (ws[a] & other[b]) ^ (other[a] & ws[b]) ^ masks[p][index] ^ masks[q][index]
            ws.append(val)
            views[p].append(val)
        index += 1
    require(index == circuit.ands, 'AND stream length')
    return [rows(v) for v in views], [rows([ws[k] for k in circuit.outputs]) for ws in wires]


def root_hash(ctx, commits, outputs):
    acc = hashlib.sha256(b'F' + ctx)
    for i in range(REPS):
        for p in range(3):
            acc.update(commits[p][i])
            acc.update(outputs[p][i])
    return acc.digest()


def write_proof(c, pub, secret, path):
    ctx = context(c.mode, pub)
    size = (c.ands + 7) // 8
    seeds = [[os.urandom(32) for _ in range(REPS)] for _ in range(3)]
    shares = [[os.urandom(32) for _ in range(REPS)] for _ in range(2)]
    shares.append([xor_bytes(secret, xor_bytes(a, b)) for a, b in zip(*shares)])
    masks = [columns([tape(ctx, i, p, seed, size) for i, seed in enumerate(seeds[p])], c.ands) for p in range(3)]
    views, outs = evaluate(c, shares, masks)
    require(all(xor_bytes(a, xor_bytes(b, d)) == pub[37:] for a, b, d in zip(*outs)), 'HMAC oracle mismatch')
    commits = [[commit(ctx, i, p, seeds[p][i], shares[p][i], views[p][i], outs[p][i]) for i in range(REPS)] for p in range(3)]
    root = root_hash(ctx, commits, outs)
    with path.open('wb') as fp:
        fp.write(MAGIC + bytes([MODES.index(c.mode)]) + root)
        for i, p in enumerate(challenges(root)):
            q, u = (p + 1) % 3, (p + 2) % 3
            fp.write(commits[u][i] + seeds[p][i] + seeds[q][i] + shares[p][i] + shares[q][i] + views[q][i])
    return [challenges(root).count(j) for j in range(3)]


def verify(c, pub, wire):
    size = (c.ands + 7) // 8
    stride = 160 + size
    prefix = MAGIC + bytes([MODES.index(c.mode)])
    if len(wire) != len(prefix) + 32 + REPS * stride or not wire.startswith(prefix):
        return False
    root = wire[len(prefix):len(prefix) + 32]
    turns = challenges(root)
    ctx = context(c.mode, pub)
    records = [wire[len(prefix) + 32 + i * stride:len(prefix) + 32 + (i + 1) * stride] for i in range(REPS)]
    if c.ands % 8 and any(r[-1] >> (c.ands % 8) for r in records):
        return False
    shares = [[r[96 + j * 32:128 + j * 32] for r in records] for j in range(2)]
    seeds = [[r[32 + j * 32:64 + j * 32] for r in records] for j in range(2)]
    masks = [columns([tape(ctx, i, (turns[i] + j) % 3, seed, size) for i, seed in enumerate(seeds[j])], c.ands) for j in range(2)]
    views, opened = evaluate(c, shares, masks, columns([r[160:] for r in records], c.ands))
    commits = [[None] * REPS for _ in range(3)]
    outs = [[None] * REPS for _ in range(3)]
    for i, p in enumerate(turns):
        for j in range(2):
            party = (p + j) % 3
            outs[party][i] = opened[j][i]
            commits[party][i] = commit(ctx, i, party, seeds[j][i], shares[j][i], views[j][i], opened[j][i])
        hidden = (p + 2) % 3
        commits[hidden][i] = records[i][:32]
        outs[hidden][i] = xor_bytes(pub[37:], xor_bytes(opened[0][i], opened[1][i]))
    return hmac.compare_digest(root_hash(ctx, commits, outs), root)


def fixture():
    # BIP-32 test-vector seed, then m/84'/0'. Derive the final 0' separately.
    node = hmac.digest(b'Bitcoin seed', bytes(range(16)), 'sha512')
    k, chain = int.from_bytes(node[:32], 'big'), node[32:]
    for index in (84, 0):
        msg = b'\x00' + k.to_bytes(32, 'big') + struct.pack('>I', index | 0x80000000)
        digest = hmac.digest(chain, msg, 'sha512')
        delta = int.from_bytes(digest[:32], 'big')
        k = (k + delta) % ORDER
        require(delta < ORDER and k != 0, 'invalid fixture child')
        chain = digest[32:]
    msg = b'\x00' + k.to_bytes(32, 'big') + bytes.fromhex('80000000')
    return chain, msg + hmac.digest(chain, msg, 'sha512')


def verifier_process(mode, statement, proof):
    pub = Path(statement).read_bytes()
    require(len(pub) == 101, 'statement length')
    start = time.thread_time_ns()
    circuit = Circuit(mode).build(pub[:37])
    build = time.thread_time_ns() - start
    wire = Path(proof).read_bytes()
    samples = []
    for _ in range(3):
        start = time.thread_time_ns()
        require(verify(circuit, pub, wire), 'valid proof rejected')
        samples.append(time.thread_time_ns() - start)
    require(not verify(circuit, pub, wire[:-1]), 'truncation accepted')
    damaged = bytearray(wire)
    damaged[len(MAGIC) + 1 + 32] ^= 1
    require(not verify(circuit, pub, bytes(damaged)), 'changed commitment accepted')
    wrong = pub[:-1] + bytes([pub[-1] ^ 1])
    require(not verify(circuit, wrong, wire), 'changed digest accepted')
    print(json.dumps({'circuit_build_thread_ns': build, 'verify_thread_ns': samples, 'median_verify_ms': statistics.median(samples) / 1e6, 'negative_cases_passed': ['truncated_wire', 'changed_commitment', 'changed_public_digest']}))


def benchmark(dataset):
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    key, pub = fixture()
    report = {'schema': 1, 'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery', 'revision': 'R8', 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'python': sys.version.split()[0], 'numpy': np.__version__, 'platform': platform.platform(), 'pinned_cpu': cpu, 'repetitions': REPS, 'statement_hex': pub.hex(), 'fixture': 'public seed 000102030405060708090a0b0c0d0e0f, last hardened step of m/84h/0h/0h', 'modes': {}, 'scope': 'One public test fixture and a research MPC-in-the-head encoding. Verifier CPU samples exclude file reads and circuit construction. Proof randomness is fresh. No security-bit rating, zero-knowledge certification, spending authorization, or relay acceptance is inferred.'}
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        statement = base / 'statement.bin'
        statement.write_bytes(pub)
        for mode in MODES:
            c = Circuit(mode).build(pub[:37])
            path = base / (mode + '.proof')
            start = time.thread_time_ns()
            histogram = write_proof(c, pub, key, path)
            prove_ns = time.thread_time_ns() - start
            size = path.stat().st_size
            view_bytes = (c.ands + 7) // 8
            require(size == 41 + REPS * (160 + view_bytes), 'serialized length drift')
            require(all(histogram), 'challenge coverage')
            row = {'and_gates': c.ands, 'xor_gates': len(c.ops) - c.ands, 'opened_view_bytes_per_repetition': view_bytes, 'total_view_bytes': REPS * view_bytes, 'framing_seeds_shares_commitments_bytes': size - REPS * view_bytes, 'proof_bytes': size, 'proof_sha256': sha(path.read_bytes()).hex(), 'prover_thread_ns': prove_ns, 'challenge_histogram': histogram, 'hmac_matches': REPS}
            del c
            result = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--verify', mode, str(statement), str(path)], check=True, capture_output=True, text=True)
            row.update(json.loads(result.stdout))
            report['modes'][mode] = row
    a, b = (report['modes'][m] for m in MODES)
    report['ripple_minus_carry_save_bytes'] = a['proof_bytes'] - b['proof_bytes']
    report['smaller_proof'] = 'tie' if a['proof_bytes'] == b['proof_bytes'] else min(MODES, key=lambda m: report['modes'][m]['proof_bytes'])
    target = Path(dataset)
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=target.parent, delete=False, encoding='utf-8') as fp:
        json.dump(report, fp, indent=2, sort_keys=True)
        fp.write('\n')
        staging = Path(fp.name)
    try:
        require(json.loads(staging.read_text()) == report, 'dataset round trip')
        os.replace(staging, target)
    finally:
        staging.unlink(missing_ok=True)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--dataset')
    group.add_argument('--verify', nargs=3, metavar=('MODE', 'STATEMENT', 'PROOF'))
    args = parser.parse_args()
    if args.verify:
        require(args.verify[0] in MODES, 'unknown circuit')
        verifier_process(*args.verify)
    else:
        benchmark(args.dataset)

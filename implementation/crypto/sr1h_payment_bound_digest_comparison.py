"""Paired R8/R9 research proofs for one disposable BIP32 account and payment.

The expected prevout and payment are verifier inputs external to the proof.
Both profiles use the same three-party XOR-sharing proof. Each response opens
adjacent views and transmits the second party's AND outputs. This experiment
measures that format only. The repetition count is a comparison parameter.
"""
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
from pathlib import Path

import numpy as np

REPS = 219
MASK = (1 << REPS) - 1
DOMAIN = b'Sitoshi/SR1H/paired-payment/research/1\x00'
HARD = (1 << 31).to_bytes(4, 'big')
CTX = struct.Struct('<32sIQ22sQ34s')
FIELD = (1 << 256) - (1 << 32) - 977
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
BASE = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798, 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def require(value, reason):
    if not value:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).digest()


def xor_bytes(a, b):
    require(len(a) == len(b), 'xor width')
    return bytes(x ^ y for x, y in zip(a, b))


def point_add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u and (y + v) % FIELD == 0:
        return None
    if x == u:
        slope = 3 * x * x * pow(2 * y, -1, FIELD)
    else:
        slope = (v - y) * pow(u - x, -1, FIELD)
    slope %= FIELD
    z = (slope * slope - x - u) % FIELD
    return z, (slope * (x - z) - y) % FIELD


def base_mul(scalar):
    point, result = BASE, None
    while scalar:
        if scalar & 1:
            result = point_add(result, point)
        point = point_add(point, point)
        scalar >>= 1
    return result


def compressed(point):
    require(point is not None, 'invalid child point')
    return bytes([2 | (point[1] & 1)]) + point[0].to_bytes(32, 'big')


def hash160_script(point):
    return b'\x00\x14' + hashlib.new('ripemd160', sha(compressed(point))).digest()


def anchor_script(parent, digest):
    k = int.from_bytes(parent, 'big')
    offset = int.from_bytes(digest[:32], 'big')
    require(0 < k < ORDER and offset < ORDER, 'BIP32 scalar range')
    point = base_mul((k + offset) % ORDER)
    chain = digest[32:]
    for index in (0, 0):
        child = hmac.digest(chain, compressed(point) + index.to_bytes(4, 'big'), 'sha512')
        offset = int.from_bytes(child[:32], 'big')
        require(offset < ORDER, 'BIP32 public offset range')
        point = point_add(point, base_mul(offset))
        chain = child[32:]
    return hash160_script(point)


def statement_bytes(rev, public, context):
    require(rev in (8, 9) and len(public) == (96 if rev == 8 else 160), 'statement length')
    require(len(context) == CTX.size, 'prevout/payment length')
    txid, vout, previous, spent_script, payment, destination = CTX.unpack(context)
    require(spent_script == anchor_script(public[:32], public[32:96]), 'spent script mismatch')
    require(0 < payment <= previous <= 21000000 * 100000000, 'payment range')
    require(destination.startswith(b'\x00\x20'), 'fixture destination type')
    # Fixed transaction template: v2, one empty-scriptSig input, one P2WSH output.
    tx = (struct.pack('<iB', 2, 1) + txid + struct.pack('<IBI', vout, 0, 0xfffffffd)
          + struct.pack('<BQB', 1, payment, len(destination)) + destination + bytes(4))
    return DOMAIN + bytes([rev]) + public + struct.pack('<QB', previous, len(spent_script)) + spent_script + tx


class Circuit:
    def __init__(self):
        self.ops = []
        self.ands = 0

    def gate(self, op, a, b):
        wire = 258 + len(self.ops)
        self.ops.append((op, a, b))
        return wire

    def xor(self, a, b):
        if a == b:
            return 0
        if a == 0 or b == 0:
            return a | b
        return self.gate(0, a, b)

    def both(self, a, b):
        if a == 0 or b == 0:
            return 0
        if a == 1 or b == 1 or a == b:
            return b if a == 1 else a
        self.ands += 1
        return self.gate(1, a, b)

    def wx(self, a, b):
        return [self.xor(x, y) for x, y in zip(a, b)]

    def choice(self, a, b, c):
        return [self.xor(z, self.both(x, self.xor(y, z))) for x, y, z in zip(a, b, c)]

    def majority(self, a, b, c):
        return [self.xor(x, self.both(self.xor(x, y), self.xor(x, z))) for x, y, z in zip(a, b, c)]

    def add(self, a, b):
        out, carry = [], 0
        for i, (x, y) in enumerate(zip(a, b)):
            diff = self.xor(x, y)
            out.append(self.xor(diff, carry))
            if i != 63:
                carry = self.xor(x, self.both(diff, self.xor(x, carry)))
        return out

    def total(self, first, *rest):
        for word in rest:
            first = self.add(first, word)
        return first

    def sigma(self, word, a, b, c, shift=False):
        last = word[c:] + ([0] * c if shift else word[:c])
        return self.wx(self.wx(word[a:] + word[:a], word[b:] + word[:b]), last)

    def compress(self, state, block):
        words = [sum(block[i:i + 8][::-1], []) for i in range(0, 128, 8)]
        for i in range(16, 80):
            words.append(self.total(self.sigma(words[i - 2], 19, 61, 6, True), words[i - 7],
                                    self.sigma(words[i - 15], 1, 8, 7, True), words[i - 16]))
        a, b, c, d, e, f, g, h = state
        for k, w in zip(ROUND, words):
            t = self.total(h, self.sigma(e, 14, 18, 41), self.choice(e, f, g), k, w)
            u = self.add(self.sigma(a, 28, 34, 39), self.majority(a, b, c))
            a, b, c, d, e, f, g, h = self.add(t, u), a, b, c, self.add(d, t), e, f, g
        return [self.add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]


def bits(x, width):
    return [(x >> i) & 1 for i in range(width)]


def cbytes(data):
    return [bits(x, 8) for x in data]


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


PRIMES = [n for n in range(2, 410) if all(n % d for d in range(2, math.isqrt(n) + 1))][:80]
IV = [bits(math.isqrt(p << 128), 64) for p in PRIMES[:8]]
ROUND = [bits(cube_root(p << 192), 64) for p in PRIMES]


def finish_block(payload):
    size = len(payload)
    return payload + cbytes(b'\x80' + bytes(111 - size) + ((128 + size) * 8).to_bytes(16, 'big'))


def byte_order(words):
    return [word[i:i + 8] for word in words for i in range(56, -1, -8)]


def relation(rev, public):
    circuit = Circuit()
    key = [list(range(2 + 8 * i, 10 + 8 * i)) for i in range(32)] + cbytes(bytes(96))
    def pad(mask):
        return [circuit.wx(octet, bits(mask, 8)) for octet in key]
    inner_state = circuit.compress(IV, pad(0x36))
    outer_state = circuit.compress(IV, pad(0x5c))
    message = b'\x00' + public[:32] + HARD
    inner = byte_order(circuit.compress(inner_state, finish_block(cbytes(message))))
    outer_input = inner if rev == 8 else cbytes(public[96:])
    outer = byte_order(circuit.compress(outer_state, finish_block(outer_input)))
    circuit.outputs = sum(outer + (inner if rev == 9 else []), [])
    return circuit


def columns(rows, count):
    data = np.frombuffer(b''.join(rows), dtype=np.uint8).reshape(REPS, -1)
    unpacked = np.unpackbits(data, axis=1, bitorder='little')[:, :count]
    packed = np.packbits(unpacked.T, axis=1, bitorder='little')
    return [int.from_bytes(row.tobytes(), 'little') for row in packed]


def party_rows(values, party):
    width = (REPS + 7) // 8
    stream = b''.join(((v >> (REPS * party)) & MASK).to_bytes(width, 'little') for v in values)
    packed = np.frombuffer(stream, dtype=np.uint8).reshape(-1, width)
    bits_by_rep = np.unpackbits(packed, axis=1, bitorder='little')[:, :REPS].T
    return [r.tobytes() for r in np.packbits(bits_by_rep, axis=1, bitorder='little')]


def join_columns(groups, count):
    sets = [columns(group, count) for group in groups]
    return [sum(v << (REPS * i) for i, v in enumerate(cell)) for cell in zip(*sets)]


def tape(seed, length):
    return hashlib.shake_256(DOMAIN + b'T' + seed).digest(length)


def evaluate(circuit, seeds, shares, neighbor_trace=None):
    # Each Python integer carries all repetitions. The successive REPS-bit
    # lanes hold cyclically adjacent parties. Public one is one in every view.
    full = neighbor_trace is None
    lanes = len(seeds)
    width = (circuit.ands + 7) // 8
    tapes = join_columns([[tape(s, width) for s in group] for group in seeds], circuit.ands)
    inputs = join_columns(shares, 256)
    ones = (1 << (lanes * REPS)) - 1
    wires = [0, ones] + inputs
    log = []
    received = None if full else columns(neighbor_trace, circuit.ands)
    def next_party(v):
        return (v >> REPS) | ((v & MASK) << (2 * REPS))
    for op, a, b in circuit.ops:
        x, y = wires[a], wires[b]
        if op == 0:
            wires.append(x ^ y)
            continue
        i = len(log)
        r = tapes[i]
        if full:
            value = (x & y) ^ (next_party(x) & y) ^ (x & next_party(y)) ^ r ^ next_party(r)
        else:
            first = ((x & y) ^ ((x >> REPS) & y) ^ (x & (y >> REPS)) ^ r ^ (r >> REPS)) & MASK
            value = first | (received[i] << REPS)
        log.append(value)
        wires.append(value)
    outs = [wires[j] for j in circuit.outputs]
    traces = [party_rows(log, p) for p in range(lanes if full else 1)]
    return traces, [party_rows(outs, p) for p in range(lanes)]


def commit(index, party, seed, share, trace, out):
    h = hashlib.sha256(DOMAIN + b'V' + struct.pack('<HB', index, party) + seed + share)
    h.update(trace)
    h.update(out)
    return h.digest()


def challenges(statement, table):
    root = sha(DOMAIN + b'C' + sha(statement) + sha(table))
    result = []
    counter = 0
    while len(result) < REPS:
        block = sha(root + counter.to_bytes(4, 'little'))
        result.extend(v % 3 for v in block if v < 255)
        counter += 1
    return result[:REPS]


def prove(circuit, public, statement, secret):
    seeds = [[os.urandom(32) for _ in range(REPS)] for _ in range(3)]
    shares = [[os.urandom(32) for _ in range(REPS)] for _ in range(2)]
    shares.append([xor_bytes(secret, xor_bytes(x, y)) for x, y in zip(*shares)])
    traces, outs = evaluate(circuit, seeds, shares)
    table = bytearray()
    for i in range(REPS):
        require(xor_bytes(outs[0][i], xor_bytes(outs[1][i], outs[2][i])) == public[32:], 'hashlib HMAC oracle')
        for p in range(3):
            table.extend(commit(i, p, seeds[p][i], shares[p][i], traces[p][i], outs[p][i]))
            table.extend(outs[p][i])
    response = bytearray()
    for i, p in enumerate(challenges(statement, table)):
        q = (p + 1) % 3
        response.extend(seeds[p][i] + shares[p][i] + seeds[q][i] + shares[q][i] + traces[q][i])
    return bytes(table + response)


def verify(rev, public, context, proof):
    statement = statement_bytes(rev, public, context)
    circuit = relation(rev, public)
    size = len(public) - 32
    stride = size + 32
    width = (circuit.ands + 7) // 8
    header = REPS * 3 * stride
    require(len(proof) == header + REPS * (128 + width), 'proof length')
    table = proof[:header]
    chosen = challenges(statement, table)
    seeds, shares, received = [[], []], [[], []], []
    for i in range(REPS):
        start = header + i * (128 + width)
        record = proof[start:start + 128 + width]
        for side in range(2):
            at = side * 64
            seeds[side].append(record[at:at + 32])
            shares[side].append(record[at + 32:at + 64])
        trace = record[128:]
        if circuit.ands % 8:
            require(trace[-1] >> (circuit.ands % 8) == 0, 'trace padding')
        received.append(trace)
        offsets = [(3 * i + p) * stride + 32 for p in range(3)]
        a, b, c = [table[o:o + size] for o in offsets]
        require(xor_bytes(a, xor_bytes(b, c)) == public[32:], 'claimed outputs')
    logs, outs = evaluate(circuit, seeds, shares, received)
    for i, first in enumerate(chosen):
        for side, traces in enumerate((logs[0], received)):
            p = (first + side) % 3
            at = (i * 3 + p) * stride
            out = outs[side][i]
            require(out == table[at + 32:at + stride], 'opened output')
            digest = commit(i, p, seeds[side][i], shares[side][i], traces[i], out)
            require(hmac.compare_digest(digest, table[at:at + 32]), 'opened view')
    return {'and_gates': circuit.ands, 'proof_bytes': len(proof), 'commitment_and_output_bytes': header,
            'response_bytes': len(proof) - header}


def fixture():
    # Only synthetic account material made for public regression tests.
    node = hmac.digest(b'Bitcoin seed', hashlib.sha512(DOMAIN + b'fixture').digest(), 'sha512')
    scalar, chain = int.from_bytes(node[:32], 'big'), node[32:]
    require(0 < scalar < ORDER, 'master fixture')
    for index in (84, 0):
        data = b'\x00' + scalar.to_bytes(32, 'big') + (index + (1 << 31)).to_bytes(4, 'big')
        child = hmac.digest(chain, data, 'sha512')
        delta = int.from_bytes(child[:32], 'big')
        require(delta < ORDER, 'hardened fixture offset')
        scalar, chain = (scalar + delta) % ORDER, child[32:]
        require(scalar, 'zero fixture child')
    parent = scalar.to_bytes(32, 'big')
    message = b'\x00' + parent + HARD
    digest = hmac.digest(chain, message, 'sha512')
    inner = hashlib.sha512(xor_bytes(chain.ljust(128, b'\x00'), bytes([0x36]) * 128) + message).digest()
    # Build the expected prevout independently by following private CKD.
    scalar = (scalar + int.from_bytes(digest[:32], 'big')) % ORDER
    cc = digest[32:]
    for index in (0, 0):
        child = hmac.digest(cc, compressed(base_mul(scalar)) + index.to_bytes(4, 'big'), 'sha512')
        delta = int.from_bytes(child[:32], 'big')
        require(delta < ORDER, 'normal fixture offset')
        scalar, cc = (scalar + delta) % ORDER, child[32:]
        require(scalar, 'zero normal child')
    ctx = CTX.pack(sha(DOMAIN + b'disposable outpoint'), 0, 100000, hash160_script(base_mul(scalar)),
                   99000, b'\x00\x20' + sha(DOMAIN + b'destination fixture'))
    return chain, parent + digest, inner, ctx


def run():
    if hasattr(os, 'sched_getaffinity'):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    secret, public8, inner, ctx = fixture()
    panels = {}
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        def child(rev, expected):
            proc = subprocess.run([sys.executable, __file__, '--verify', str(rev), str(root)], capture_output=True, text=True)
            require(proc.returncode == expected, f'child rc={proc.returncode}: {proc.stderr[-500:]} {proc.stdout[-500:]}')
            return json.loads(proc.stdout)
        for rev, public in ((8, public8), (9, public8 + inner)):
            (root / 'public').write_bytes(public)
            (root / 'context').write_bytes(ctx)
            circuit = relation(rev, public)
            proof = prove(circuit, public, statement_bytes(rev, public, ctx), secret)
            del circuit
            (root / 'proof').write_bytes(proof)
            runs = [child(rev, 0) for _ in range(3)]
            result = dict(runs[0])
            result['verifier_cpu_ns'] = [r['cpu_ns'] for r in runs]
            result['median_verifier_cpu_ns'] = statistics.median(result['verifier_cpu_ns'])
            del result['cpu_ns']
            result['proof_sha256'] = sha(proof).hex()
            result['public_anchor_bytes'] = len(public)
            result['proof_plus_anchor_bytes'] = len(proof) + len(public)
            txid, vout, previous, script, payment, dest = CTX.unpack(ctx)
            cases = {'changed_recipient': CTX.pack(txid, vout, previous, script, payment, dest[:-1] + bytes([dest[-1] ^ 1])),
                     'one_sat_less': CTX.pack(txid, vout, previous, script, payment - 1, dest),
                     'changed_outpoint': CTX.pack(txid, vout + 1, previous, script, payment, dest),
                     'wrong_prevout_script': CTX.pack(txid, vout, previous, script[:-1] + bytes([script[-1] ^ 1]), payment, dest)}
            rejected = {}
            for label, changed in cases.items():
                (root / 'context').write_bytes(changed)
                rejected[label] = child(rev, 2)['reason']
            (root / 'context').write_bytes(ctx)
            header = result['commitment_and_output_bytes']
            damaged = bytearray(proof)
            damaged[header] ^= 1
            (root / 'proof').write_bytes(damaged)
            rejected['damaged_opening'] = child(rev, 2)['reason']
            (root / 'proof').write_bytes(proof[:-1])
            rejected['truncated'] = child(rev, 2)['reason']
            result['rejections'] = rejected
            panels[rev] = result
    print(json.dumps({'status': 'PASS', 'scheme': 'research three-party MPC-in-the-head', 'repetitions': REPS,
                      'r8': panels[8], 'r9': panels[9],
                      'r8_minus_r9_proof_plus_anchor_bytes': panels[8]['proof_plus_anchor_bytes'] - panels[9]['proof_plus_anchor_bytes'],
                      'machine': platform.machine(), 'python': platform.python_version(), 'numpy': np.__version__,
                      'source_sha256': sha(Path(__file__).read_bytes()).hex(),
                      'scope': 'One disposable account and a fixed one-input, one-output payment. Verifier CPU includes circuit construction and public path checks, excluding file I/O. Both profiles disclose account signing material. VOLE size, post-quantum proof security, disclosure safety, chain lookup and Bitcoin relay remain open.'}, sort_keys=True))


if __name__ == '__main__':
    if len(sys.argv) == 4 and sys.argv[1] == '--verify':
        directory = Path(sys.argv[3])
        public, ctx, proof = [(directory / name).read_bytes() for name in ('public', 'context', 'proof')]
        started = time.thread_time_ns()
        try:
            report = verify(int(sys.argv[2]), public, ctx, proof)
        except ValueError as error:
            print(json.dumps({'status': 'REJECT', 'reason': str(error)}))
            sys.exit(2)
        report['cpu_ns'] = time.thread_time_ns() - started
        print(json.dumps(report))
    else:
        require(len(sys.argv) == 1, 'usage: run with no arguments for the paired benchmark')
        run()

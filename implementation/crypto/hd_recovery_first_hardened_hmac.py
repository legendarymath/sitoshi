"""Measure a packed, three-party MPC-in-the-head proof of two linked BIP32 HMACs.

Public statement: for some 64-byte S, let I = HMAC-SHA512('Bitcoin seed', S).
The right half of HMAC-SHA512(I[32:], 0x00 || I[:32] || ser32(86')) equals C.
The master digest stays on shared wires across the HMAC boundary. This statement
contains no scalar range predicate, public key, funded outpoint or spend authority.
Only public test-vector seed material is used by the benchmark.
"""
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

import numpy as np

R = 219
MASK = (1 << 64) - 1
INDEX = 0x80000056
# Each SHA512 compression uses 760 additions and 160 Boolean products.
# Two public master-key pad blocks are precomputed. Six blocks remain private.
WORDS = 6 * (760 + 160)
AUX = WORDS * 8
MAGIC = b'SITHD1\x01'
DOMAIN = b'Sitoshi/bench/first-hardened-hmac/v1/'
CTX = hashlib.sha256(b'Sitoshi public recovery benchmark session').digest()
U = np.uint64


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def constants():
    primes = []
    for n in range(2, 420):
        if all(n % d for d in range(2, math.isqrt(n) + 1)):
            primes.append(n)
    iv = [math.isqrt(p << 128) & MASK for p in primes[:8]]
    k = []
    for p in primes[:80]:
        value = p << 192
        lo, hi = 0, 1 << 68
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if mid ** 3 <= value:
                lo = mid
            else:
                hi = mid
        k.append(lo & MASK)
    require(len(k) == 80, 'SHA512 constants')
    return iv, k


IV, K = constants()


class Plain:
    shape = (1, 1)

    def c(self, x):
        # Giving every party the same public word XOR-shares it among three.
        return np.full(self.shape, x, dtype=np.uint64)

    def add(self, x, y):
        return x + y

    def product(self, x, y):
        return x & y


class Shared(Plain):
    def __init__(self, seeds, neighbor=None):
        self.proving = neighbor is None
        self.shape = (len(seeds), R)
        self.tape = np.empty((WORDS, *self.shape), dtype=np.uint64)
        self.views = np.empty_like(self.tape)
        for party, row in enumerate(seeds):
            for rep, seed in enumerate(row):
                raw = hashlib.shake_256(DOMAIN + b'tape' + seed).digest(AUX)
                self.tape[:, party, rep] = np.frombuffer(raw, dtype='<u8')
        self.neighbor = neighbor
        self.gate = 0

    def operands(self, x, y):
        pos = self.gate
        require(pos < WORDS, 'gate overflow')
        self.gate += 1
        r = self.tape[pos]
        if self.proving:
            xn, yn, rn = (np.roll(v, -1, axis=0) for v in (x, y, r))
        else:
            xn, yn, rn = x[1], y[1], r[1]
            x, y, r = x[0], y[0], r[0]
        base = (x & y) ^ (x & yn) ^ (xn & y) ^ r ^ rn
        return pos, base, x ^ y, xn ^ yn

    def record(self, pos, first):
        if self.proving:
            self.views[pos] = first
        else:
            self.views[pos, 0] = first
            self.views[pos, 1] = self.neighbor[pos]
        return self.views[pos]

    def product(self, x, y):
        pos, base, _, _ = self.operands(x, y)
        return self.record(pos, base)

    def add(self, x, y):
        pos, base, p, pn = self.operands(x, y)
        # Majority carry = ((x XOR carry) AND (y XOR carry)) XOR carry.
        # Expanding the shared product makes each local carry recurrence linear
        # in the local and adjacent carry. Bit zero starts clear in every view.
        q = p ^ pn
        carry = np.zeros_like(base)
        if self.proving:
            for _ in range(63):
                adjacent = np.roll(carry, -1, axis=0)
                carry = (base ^ (q & carry) ^ (p & adjacent)) << U(1)
        else:
            fixed = base ^ (p & self.neighbor[pos])
            for _ in range(63):
                carry = (fixed ^ (q & carry)) << U(1)
        return x ^ y ^ self.record(pos, carry)


def rot(x, n):
    return (x >> U(n)) ^ (x << U(64 - n))


def compress(op, state, block):
    w = list(block)
    require(len(w) == 16, 'SHA512 block width')
    add = op.add
    for i in range(16, 80):
        x, y = w[i - 15], w[i - 2]
        s0 = rot(x, 1) ^ rot(x, 8) ^ (x >> U(7))
        s1 = rot(y, 19) ^ rot(y, 61) ^ (y >> U(6))
        w.append(add(add(w[i - 16], s0), add(w[i - 7], s1)))
    a, b, c, d, e, f, g, h = state
    for k, word in zip(K, w):
        ch = g ^ op.product(e, f ^ g)
        maj = a ^ op.product(a ^ b, a ^ c)
        big1 = rot(e, 14) ^ rot(e, 18) ^ rot(e, 41)
        big0 = rot(a, 28) ^ rot(a, 34) ^ rot(a, 39)
        t1 = add(add(h, big1), add(ch, add(op.c(k), word)))
        t2 = add(big0, maj)
        a, b, c, d, e, f, g, h = add(t1, t2), a, b, c, add(d, t1), e, f, g
    return [add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]


def public_midstate(pad):
    op = Plain()
    key = b'Bitcoin seed'.ljust(128, b'\0')
    raw = bytes(v ^ pad for v in key)
    words = [op.c(int.from_bytes(raw[i:i + 8], 'big')) for i in range(0, 128, 8)]
    return [int(x[0, 0]) for x in compress(op, [op.c(v) for v in IV], words)]


MASTER_IN = public_midstate(0x36)
MASTER_OUT = public_midstate(0x5c)


def digest_block(op, words):
    require(len(words) == 8, '64-byte SHA512 message suffix')
    return list(words) + [op.c(1 << 63)] + [op.c(0)] * 6 + [op.c(192 * 8)]


def circuit(op, shares):
    seed = []
    for i in range(0, 64, 8):
        seed.append(np.array([[int.from_bytes(s[i:i + 8], 'big') for s in row] for row in shares], dtype=np.uint64))
    inner = compress(op, [op.c(v) for v in MASTER_IN], digest_block(op, seed))
    master = compress(op, [op.c(v) for v in MASTER_OUT], digest_block(op, inner))
    scalar, key = master[:4], master[4:]
    # 00 || ser256(master scalar) || ser32(index) || SHA512 padding.
    msg = [scalar[0] >> U(8)]
    msg.extend((x << U(56)) ^ (y >> U(8)) for x, y in zip(scalar, scalar[1:]))
    msg.append((scalar[-1] << U(56)) ^ op.c((INDEX << 24) | (0x80 << 16)))
    msg += [op.c(0)] * 10 + [op.c((128 + 37) * 8)]
    mids = []
    for pad in (0x36, 0x5c):
        p = op.c(int.from_bytes(bytes([pad]) * 8, 'big'))
        mids.append(compress(op, [op.c(v) for v in IV], [v ^ p for v in key] + [p] * 12))
    inner = compress(op, mids[0], msg)
    child = compress(op, mids[1], digest_block(op, inner))
    return [[b''.join(int(v[lane, rep]).to_bytes(8, 'big') for v in child[4:]) for rep in range(op.shape[1])] for lane in range(op.shape[0])]


def native(seed):
    master = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    msg = b'\0' + master[:32] + INDEX.to_bytes(4, 'big')
    return hmac.digest(master[32:], msg, 'sha512')[32:]


def xor3(a, b, c):
    return bytes(x ^ y ^ z for x, y, z in zip(a, b, c))


def aux_bytes(op, lane, rep):
    return op.views[:, lane, rep].astype('<u8', copy=False).tobytes()


def commit(rep, party, seed, share, aux, out):
    return hashlib.sha256(DOMAIN + b'view' + rep.to_bytes(2, 'big') + bytes([party]) + seed + share + aux + out).digest()


def challenges(statement, context, prefix):
    require(len(statement) == len(context) == 32, 'statement/context width')
    shake = hashlib.shake_256(DOMAIN + b'challenge' + MAGIC + statement + context + prefix)
    size = R + 32
    while True:
        digits = [v % 3 for v in shake.digest(size) if v < 255]
        if len(digits) >= R:
            return digits[:R]
        size *= 2


def prove(secret, statement, context):
    shares = [[os.urandom(64) for _ in range(R)] for _ in range(2)]
    shares.append([xor3(secret, a, b) for a, b in zip(*shares)])
    seeds = [[os.urandom(32) for _ in range(R)] for _ in range(3)]
    op = Shared(seeds)
    outs = circuit(op, shares)
    require(op.gate == WORDS, 'prover gate count')
    prefix = bytearray()
    for rep in range(R):
        require(xor3(*(row[rep] for row in outs)) == statement, 'private circuit vs native HMAC')
        for p in range(3):
            prefix.extend(commit(rep, p, seeds[p][rep], shares[p][rep], aux_bytes(op, p, rep), outs[p][rep]))
        prefix.extend(b''.join(row[rep] for row in outs))
    proof = bytearray(MAGIC + prefix)
    for rep, p in enumerate(challenges(statement, context, prefix)):
        q = (p + 1) % 3
        for lane in (p, q):
            proof.extend(seeds[lane][rep] + shares[lane][rep])
        proof.extend(aux_bytes(op, q, rep))
    return proof


def verify(proof, statement, context):
    stride = 192 + AUX
    start = len(MAGIC) + R * 192
    require(len(proof) == start + R * stride and proof[:len(MAGIC)] == MAGIC, 'proof framing')
    prefix = proof[len(MAGIC):start]
    choices = challenges(statement, context, prefix)
    seeds, shares = [[], []], [[], []]
    adjacent = np.empty((WORDS, R), dtype=np.uint64)
    expected = []
    for rep, p in enumerate(choices):
        q = (p + 1) % 3
        row = prefix[192 * rep:192 * (rep + 1)]
        hashes = [row[32 * j:32 * (j + 1)] for j in range(3)]
        outs = [row[96 + 32 * j:128 + 32 * j] for j in range(3)]
        require(xor3(*outs) == statement, 'public child chain code')
        pos = start + rep * stride
        for lane in range(2):
            seeds[lane].append(proof[pos:pos + 32])
            shares[lane].append(proof[pos + 32:pos + 96])
            pos += 96
        raw = proof[pos:pos + AUX]
        require(commit(rep, q, seeds[1][-1], shares[1][-1], raw, outs[q]) == hashes[q], 'adjacent commitment')
        adjacent[:, rep] = np.frombuffer(raw, dtype='<u8')
        expected.append((hashes[p], outs[p], outs[q]))
    op = Shared(seeds, adjacent)
    outs = circuit(op, shares)
    require(op.gate == WORDS, 'verifier gate count')
    for rep, p in enumerate(choices):
        digest, left, right = expected[rep]
        require((outs[0][rep], outs[1][rep]) == (left, right), 'opened outputs')
        require(commit(rep, p, seeds[0][rep], shares[0][rep], aux_bytes(op, 0, rep), left) == digest, 'reconstructed commitment')


def flipped(data, offset):
    return data[:offset] + bytes([data[offset] ^ 1]) + data[offset + 1:]


def verifier_main(path, statement, context):
    proof = Path(path).read_bytes()
    start = time.perf_counter_ns()
    verify(proof, statement, context)
    elapsed = (time.perf_counter_ns() - start) / 1e6
    first = len(MAGIC) + R * 192
    controls = {}
    for label, data, target, ctx in (
        ('different_child_chain_code', proof, flipped(statement, 0), context),
        ('different_session', proof, statement, flipped(context, 0)),
        ('changed_first_opened_input_share', flipped(proof, first + 32), statement, context),
        ('changed_adjacent_gate_word', flipped(proof, first + 192), statement, context),
        ('truncated', proof[:-1], statement, context),
        ('trailing', proof + b'\0', statement, context),
    ):
        try:
            verify(data, target, ctx)
        except ValueError as error:
            controls[label] = str(error)
        else:
            raise AssertionError(label)
    return {'fresh_process_verify_ms_one_pass': elapsed, 'rejection_controls': controls}


def main():
    mnemonic = ('abandon ' * 11 + 'about').encode()
    secret = hashlib.pbkdf2_hmac('sha512', mnemonic, b'mnemonic', 2048)
    for seed in (bytes(64), bytes(range(64)), bytes([255]) * 64, secret):
        require(circuit(Plain(), [[seed]])[0][0] == native(seed), 'clear circuit vs standard library')
    target = native(secret)
    start = time.perf_counter_ns()
    proof = prove(secret, target, CTX)
    prover_ms = (time.perf_counter_ns() - start) / 1e6
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / 'first-hardened.proof'
        path.write_bytes(proof)
        result = subprocess.run([sys.executable, __file__, '--verify', str(path), target.hex(), CTX.hex()], capture_output=True, text=True)
        if result.returncode:
            raise RuntimeError(result.stderr[-3000:])
        report = json.loads(result.stdout)
    report.update(schema='sitoshi/hd-recovery-first-hardened-hmac/1', result='PASS',
                  relation='64-byte seed to first hardened BIP86 child chain code',
                  public_child_chain_code_hex=target.hex(), private_compressions=WORDS // 920,
                  stdlib_differential_seeds=4, repetitions=R, recorded_words_per_view=WORDS,
                  serialized_proof_bytes=len(proof), proof_sha256=hashlib.sha256(proof).hexdigest(),
                  prover_ms_one_pass=prover_ms, turn820_reported_master_only_bytes=3307784,
                  difference_from_turn820_bytes=len(proof) - 3307784,
                  payload_exceeds_block_even_at_one_wu_per_byte=len(proof) > 4000000,
                  scope='Experimental packed MPC transcript with SHA256 commitments and SHAKE256 challenges. Fresh verifier shares circuit code. Times exclude verifier startup and file I/O. No proof of BIP39 origin, scalar validity, account ownership, or post-quantum security level. Size verdict applies only to this encoding.',
                  verify_cmd='python3 implementation/crypto/hd_recovery_first_hardened_hmac.py')
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    if len(sys.argv) == 5 and sys.argv[1] == '--verify':
        print(json.dumps(verifier_main(sys.argv[2], bytes.fromhex(sys.argv[3]), bytes.fromhex(sys.argv[4]))))
    elif len(sys.argv) == 1:
        main()
    else:
        raise SystemExit('expected no arguments, or --verify PROOF CHAIN_CODE_HEX SESSION_HEX')

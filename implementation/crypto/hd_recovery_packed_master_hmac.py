"""Measure a packed three-party MPC-in-the-head proof of the BIP32 master chain code.

Research encoding. The public statement is a 32-byte session and a 32-byte chain
code. The witness is a 64-byte seed. The verifier has its own process entry point
and shares the circuit description with the prover. No wallet keys are read.
"""
import hashlib
import hmac
import json
import math
from pathlib import Path
import secrets
import subprocess
import sys
import tempfile
import time

import numpy as np


REPS = 219
WORDS = 1840
MASK = (1 << 64) - 1
MAGIC = b'SHDMITH1'
DOMAIN = b'Sitoshi/BIP32-master-MITH/packed-v1/'
PUBLIC_PER_ROUND = 3 * (32 + 32)
OPEN_PER_ROUND = 2 * (32 + 64) + 8 * WORDS
PROOF_BYTES = len(MAGIC) + REPS * (PUBLIC_PER_ROUND + OPEN_PER_ROUND)
VERIFY_CMD = 'python3 implementation/crypto/hd_recovery_packed_master_hmac.py'


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def xor_bytes(a, b):
    return bytes(x ^ y for x, y in zip(a, b, strict=True))


def cube_root(n):
    low, high = 0, 1 << ((n.bit_length() + 2) // 3)
    while low + 1 < high:
        mid = (low + high) // 2
        if mid ** 3 <= n:
            low = mid
        else:
            high = mid
    return low


# SHA-512 specifies the fractional square and cube roots of consecutive primes.
PRIMES = [p for p in range(2, 410) if all(p % d for d in range(2, math.isqrt(p) + 1))][:80]
IV = [math.isqrt(p << 128) & MASK for p in PRIMES[:8]]
K = [cube_root(p << 192) & MASK for p in PRIMES]


def rotate(x, n):
    return (x >> n) | ((x << (64 - n)) & MASK)


class Plain:
    const = staticmethod(int)

    @staticmethod
    def add(x, y):
        return (x + y) & MASK

    @staticmethod
    def band(x, y):
        return x & y


def compress(ops, state, block):
    w = list(block)
    for t in range(16, 80):
        x, y = w[t - 15], w[t - 2]
        s0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
        s1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
        v = ops.add(w[t - 16], s0)
        v = ops.add(v, w[t - 7])
        w.append(ops.add(v, s1))
    a, b, c, d, e, f, g, h = state
    for t in range(80):
        ch = g ^ ops.band(e, f ^ g)
        maj = a ^ ops.band(a ^ b, a ^ c)
        v = ops.add(h, rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41))
        v = ops.add(v, ch)
        v = ops.add(v, ops.const(K[t]))
        v = ops.add(v, w[t])
        z = ops.add(rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39), maj)
        next_a = ops.add(v, z)
        next_e = ops.add(d, v)
        a, b, c, d, e, f, g, h = next_a, a, b, c, next_e, e, f, g
    return [ops.add(old, new) for old, new in zip(state, (a, b, c, d, e, f, g, h))]


def pad_state(byte):
    key = b'Bitcoin seed'.ljust(128, b'\0')
    pad = bytes(v ^ byte for v in key)
    return compress(Plain, IV, [int.from_bytes(pad[i:i + 8], 'big') for i in range(0, 128, 8)])


INNER = pad_state(0x36)
OUTER = pad_state(0x5c)


def master(ops, seed_words):
    # Each final block follows a public 128-byte key pad and carries 64 bytes.
    tail = [ops.const(1 << 63)] + [ops.const(0)] * 6 + [ops.const(1536)]
    inner = compress(ops, [ops.const(v) for v in INNER], list(seed_words) + tail)
    return compress(ops, [ops.const(v) for v in OUTER], inner + tail)[4:]


class Views:
    def __init__(self, seeds, supplied=None):
        self.parties = len(seeds)
        self.supplied = supplied
        self.log = []
        self.zero = np.zeros((self.parties, REPS), dtype=np.uint64)
        streams = b''.join(hashlib.shake_256(DOMAIN + b'tape' + seed).digest(8 * WORDS)
                           for row in seeds for seed in row)
        self.tape = np.frombuffer(streams, dtype='<u8').reshape(self.parties, REPS, WORDS).transpose(2, 0, 1)

    def const(self, v):
        # Replication shares a public constant under XOR with three parties.
        return np.full_like(self.zero, v)

    def gate(self, x, y, add):
        k = len(self.log)
        r = self.tape[k]
        if self.supplied is None:
            neighbor = [1, 2, 0]
            xn, yn = x[neighbor], y[neighbor]
            base = (x & y) ^ (x & yn) ^ (xn & y) ^ r ^ r[neighbor]
            record = base
            if add:
                # For carry c, majority(x,y,c) = ((x^c) & (y^c)) ^ c.
                # Expanding the cyclic shared AND cancels both mixed c_i*c_j terms.
                p = x ^ y
                m = p ^ p[neighbor]
                record = self.zero.copy()
                for bit in range(63):
                    step = base ^ (m & record) ^ (p & record[neighbor])
                    record |= (step & np.uint64(1 << bit)) << 1
        else:
            # The challenge opens adjacent parties i,j. Derive i from both
            # tapes and j's recorded gate. No seed of the third party is used.
            other = self.supplied[k]
            base = (x[0] & y[0]) ^ (x[0] & y[1]) ^ (x[1] & y[0]) ^ r[0] ^ r[1]
            own = base
            if add:
                require(not np.any(other & np.uint64(1)), 'carry into bit zero')
                p = x[0] ^ y[0]
                # Solve c = q ^ (m & (c << 1)) by prefix doubling.
                own = (base ^ (p & other)) << 1
                m = (p ^ x[1] ^ y[1]) << 1
                for shift in (1, 2, 4, 8, 16, 32):
                    own ^= m & (own << shift)
                    m &= m << shift
            record = np.stack((own, other))
        self.log.append(record)
        return x ^ y ^ record if add else record

    def add(self, x, y):
        return self.gate(x, y, True)

    def band(self, x, y):
        return self.gate(x, y, False)


def execute(seeds, shares, supplied=None):
    ops = Views(seeds, supplied)
    packed = b''.join(piece for row in shares for piece in row)
    words = np.frombuffer(packed, dtype='>u8').astype(np.uint64).reshape(len(seeds), REPS, 8)
    digest = master(ops, words.transpose(2, 0, 1))
    require(len(ops.log) == WORDS, 'circuit gate count')
    outputs = np.stack(digest, axis=-1).astype('>u8')
    logs = np.stack(ops.log).transpose(1, 2, 0).astype('<u8')
    return outputs, logs


def commit(seed, share, log):
    return hashlib.sha256(DOMAIN + b'view' + seed + share + log.tobytes()).digest()


def challenges(statement, table):
    xof = hashlib.shake_256(DOMAIN + b'challenge' + MAGIC + statement + table)
    size = REPS * 2
    while True:
        values = [v % 3 for v in xof.digest(size) if v < 255]
        if len(values) >= REPS:
            return values[:REPS]
        size *= 2


def prove(secret, statement):
    seeds = [[secrets.token_bytes(32) for _ in range(REPS)] for _ in range(3)]
    shares = [[secrets.token_bytes(64) for _ in range(REPS)] for _ in range(2)]
    shares.append([xor_bytes(secret, xor_bytes(a, b)) for a, b in zip(*shares)])
    outputs, logs = execute(seeds, shares)
    table = bytearray()
    for t in range(REPS):
        out = [outputs[p, t].tobytes() for p in range(3)]
        require(xor_bytes(xor_bytes(out[0], out[1]), out[2]) == statement[32:], 'native HMAC mismatch')
        for p in range(3):
            table.extend(commit(seeds[p][t], shares[p][t], logs[p, t]) + out[p])
    proof = bytearray(MAGIC) + table
    for t, i in enumerate(challenges(statement, bytes(table))):
        j = (i + 1) % 3
        for p in (i, j):
            proof.extend(seeds[p][t] + shares[p][t])
        proof.extend(logs[j, t].tobytes())
    require(len(proof) == PROOF_BYTES, 'prover framing')
    return bytes(proof)


def verify(statement, proof):
    require(len(statement) == 64, 'statement length')
    require(len(proof) == PROOF_BYTES and proof.startswith(MAGIC), 'proof framing')
    offset = len(MAGIC) + REPS * PUBLIC_PER_ROUND
    table = proof[len(MAGIC):offset]
    selected = challenges(statement, table)
    seeds, shares, neighbors = [[], []], [[], []], []
    for t in range(REPS):
        start = t * PUBLIC_PER_ROUND
        outs = [table[start + 64 * p + 32:start + 64 * (p + 1)] for p in range(3)]
        require(xor_bytes(xor_bytes(outs[0], outs[1]), outs[2]) == statement[32:], 'public chain code')
        for slot in range(2):
            seeds[slot].append(proof[offset:offset + 32])
            shares[slot].append(proof[offset + 32:offset + 96])
            offset += 96
        neighbors.append(np.frombuffer(proof, dtype='<u8', count=WORDS, offset=offset))
        offset += WORDS * 8
    require(offset == len(proof), 'unconsumed bytes')
    outputs, logs = execute(seeds, shares, np.stack(neighbors, axis=1))
    for t, i in enumerate(selected):
        for slot in range(2):
            p = (i + slot) % 3
            start = t * PUBLIC_PER_ROUND + p * 64
            expected = commit(seeds[slot][t], shares[slot][t], logs[slot, t]) + outputs[slot, t].tobytes()
            require(hmac.compare_digest(expected, table[start:start + 64]), 'opened view')


def flip(data, index, mask=1):
    return data[:index] + bytes([data[index] ^ mask]) + data[index + 1:]


def bench():
    secret = secrets.token_bytes(64)
    chain = hmac.digest(b'Bitcoin seed', secret, 'sha512')[32:]
    statement = secrets.token_bytes(32) + chain
    started = time.perf_counter_ns()
    proof = prove(secret, statement)
    prove_ns = time.perf_counter_ns() - started
    del secret
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'statement').write_bytes(statement)
        (root / 'proof').write_bytes(proof)
        run = subprocess.run([sys.executable, __file__, 'verify', str(root / 'statement'), str(root / 'proof')],
                             check=True, text=True, stdout=subprocess.PIPE)
        verified = json.loads(run.stdout)
    opening = len(MAGIC) + REPS * PUBLIC_PER_ROUND
    cases = {'changed_session': (flip(statement, 0), proof), 'changed_chain_code': (flip(statement, 32), proof),
             'changed_view_commitment': (statement, flip(proof, len(MAGIC))),
             'changed_seed_share': (statement, flip(proof, opening + 32)),
             'changed_neighbor_word': (statement, flip(proof, opening + 192, 2)),
             'truncated': (statement, proof[:-1]), 'trailing': (statement, proof + b'\0')}
    rejected = {}
    for name, (public, candidate) in cases.items():
        try:
            verify(public, candidate)
        except ValueError as err:
            rejected[name] = str(err)
        else:
            raise RuntimeError('accepted control ' + name)
    print(json.dumps({'schema': 'sitoshi/hd-recovery-packed-master-hmac/1', 'result': 'PASS',
                      'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'proof_sha256': hashlib.sha256(proof).hexdigest(), 'repetitions': REPS,
                      'private_seed_bytes': 64, 'public_statement_bytes': len(statement),
                      'recorded_words_per_view': WORDS, 'serialized_proof_bytes': len(proof),
                      'turn_812_reported_proof_bytes': 32601222, 'bytes_saved_vs_turn_812': 32601222 - len(proof),
                      'proof_payload_alone_within_4000000_wu_at_one_wu_per_byte': len(proof) <= 4000000,
                      'prover_ms_one_pass': prove_ns / 1e6, **verified, 'rejection_controls': rejected,
                      'scope': 'Master chain code only. Fresh-process verification shares the circuit source. Timing excludes verifier startup and file reads. Transaction framing, script admission, full HD derivation, funded-output binding, zero knowledge and quantum soundness require separate validation.',
                      'verify_cmd': VERIFY_CMD}, sort_keys=True))


if __name__ == '__main__':
    if len(sys.argv) == 4 and sys.argv[1] == 'verify':
        public_path, proof_path = map(Path, sys.argv[2:])
        require(public_path.stat().st_size == 64 and proof_path.stat().st_size == PROOF_BYTES, 'file lengths')
        public, blob = public_path.read_bytes(), proof_path.read_bytes()
        start = time.perf_counter_ns()
        verify(public, blob)
        print(json.dumps({'fresh_process_verify_ms_one_pass': (time.perf_counter_ns() - start) / 1e6}))
    elif len(sys.argv) == 1:
        bench()
    else:
        raise SystemExit('usage: script.py [verify STATEMENT PROOF]')

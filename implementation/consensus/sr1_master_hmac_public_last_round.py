"""Serialize and replay two experimental three-party MPC-in-the-head proofs.

The relation is HMAC-SHA512('Bitcoin seed', seed64) == public_digest64.
The application supplies an additional opaque 32-byte context. This benchmark
uses synthetic keys. It does not implement the public BIP-86 suffix, the SR-1
record, a Bitcoin sighash, a wallet disclosure policy, or a reviewed NIZK.

Each proof opens adjacent parties in 224 independent three-party XOR sharings.
The first opened AND output is recomputable. The response supplies the second
opened party's AND outputs. Hashes bind all three views and output shares before
the Fiat-Shamir challenge. Independent Python hmac supplies the public digest.
"""

import hashlib
import hmac
import json
import math
import os
import platform
import secrets
import statistics
import tempfile
import time
from pathlib import Path

import numpy as np

ROUNDS = 224
WIDTH = ROUNDS // 8
LANES = (1 << ROUNDS) - 1
MASK64 = (1 << 64) - 1
MAGIC = b'SR0B'
DOMAIN = b'Sitoshi/SR1/master-hmac/3party/224/v1/'
NAMES = ('full_forward', 'public_last_round')


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return hi if hi ** 3 == n else lo


def sha_constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    return ([math.isqrt(p << 128) & MASK64 for p in primes[:8]],
            [cube_root(p << 192) & MASK64 for p in primes])


IV, K = sha_constants()


def word(n):
    return [(n >> i) & 1 for i in range(64)]


def public_number(w):
    return sum(bit << i for i, bit in enumerate(w))


def xor(a, b):
    if isinstance(a, int):
        if isinstance(b, int):
            return a ^ b
        return tuple(x ^ LANES for x in b) if a else b
    if isinstance(b, int):
        return xor(b, a)
    return tuple(x ^ y for x, y in zip(a, b))


def columns(rows, count):
    # Column j is one Python integer holding wire j across all repetitions.
    raw = np.frombuffer(b''.join(rows), dtype=np.uint8).reshape(ROUNDS, -1)
    bits = np.unpackbits(raw, axis=1, bitorder='little')[:, :count]
    packed = np.packbits(bits.T, axis=1, bitorder='little')
    return [int.from_bytes(row.tobytes(), 'little') for row in packed]


def rows_from_columns(cols):
    buf = b''.join(x.to_bytes(WIDTH, 'little') for x in cols)
    raw = np.frombuffer(buf, dtype=np.uint8).reshape(len(cols), WIDTH)
    bits = np.unpackbits(raw, axis=1, bitorder='little')
    packed = np.packbits(bits.T, axis=1, bitorder='little')
    return [row.tobytes() for row in packed]


def swap_words(data):
    return b''.join(data[i:i + 8][::-1] for i in range(0, len(data), 8))


class Gates:
    def __init__(self, mode, tapes=(), supplied=None):
        self.mode = mode
        self.tapes = tapes
        self.supplied = supplied
        self.log = [[] for _ in tapes]
        self.count = 0

    def and_bit(self, a, b):
        if isinstance(a, int):
            return b if a else 0
        if isinstance(b, int):
            return a if b else 0
        i = self.count
        self.count += 1
        if self.mode == 'count':
            return (0,)
        m = [t[i] for t in self.tapes]
        def local(j, k):
            return (a[j] & b[j]) ^ (a[j] & b[k]) ^ (a[k] & b[j]) ^ m[j] ^ m[k]
        if self.mode == 'prove':
            out = (local(0, 1), local(1, 2), local(2, 0))
        else:
            out = (local(0, 1), self.supplied[i])
        for dest, value in zip(self.log, out):
            dest.append(value)
        return out

    def add(self, a, b):
        carry = 0
        out = []
        for i, (x, y) in enumerate(zip(a, b)):
            out.append(xor(xor(x, y), carry))
            if i != 63:
                carry = xor(carry, self.and_bit(xor(x, carry), xor(y, carry)))
        return out

    def total(self, *words):
        result = words[0]
        for other in words[1:]:
            result = self.add(result, other)
        return result

    def choose(self, e, f, g):
        return [xor(z, self.and_bit(x, xor(y, z))) for x, y, z in zip(e, f, g)]

    def majority(self, a, b, c):
        return [xor(x, self.and_bit(xor(x, y), xor(x, z))) for x, y, z in zip(a, b, c)]


def sigma(w, a, b, c, shifted=False):
    third = w[c:] + ([0] * c if shifted else w[:c])
    return [xor(xor(x, y), z) for x, y, z in zip(w[a:] + w[:a], w[b:] + w[:b], third)]


def compress(engine, initial, block, reverse_last=False):
    schedule = list(block)
    for t in range(16, 80):
        schedule.append(engine.total(schedule[t - 16], sigma(schedule[t - 15], 1, 8, 7, True),
                                     schedule[t - 7], sigma(schedule[t - 2], 19, 61, 6, True)))
    a, b, c, d, e, f, g, h = initial
    for t in range(79 if reverse_last else 80):
        t1 = engine.total(h, sigma(e, 14, 18, 41), engine.choose(e, f, g), word(K[t]), schedule[t])
        t2 = engine.add(sigma(a, 28, 34, 39), engine.majority(a, b, c))
        a, b, c, d, e, f, g, h = engine.add(t1, t2), a, b, c, engine.add(d, t1), e, f, g
    if reverse_last:
        return [a, b, c, d, e, f, g, engine.add(h, schedule[79])]
    return [engine.add(x, y) for x, y in zip(initial, (a, b, c, d, e, f, g, h))]


def numbers(data):
    return [int.from_bytes(data[i:i + 8], 'big') for i in range(0, len(data), 8)]


def pad_state(byte):
    key = b'Bitcoin seed'.ljust(128, b'\0')
    block = bytes(x ^ byte for x in key)
    return compress(Gates('count'), list(map(word, IV)), list(map(word, numbers(block))))


INNER = pad_state(0x36)
OUTER = pad_state(0x5c)
TAIL = [word(1 << 63)] + [word(0) for _ in range(6)] + [word(1536)]


def circuit(engine, seed_bits, profile):
    first = [seed_bits[i:i + 64] for i in range(0, 512, 64)]
    inner = compress(engine, INNER, first + TAIL)
    return compress(engine, OUTER, inner + TAIL, reverse_last=bool(profile))


def rotate(x, n):
    return ((x >> n) | (x << (64 - n))) & MASK64


def target(digest, profile):
    if profile == 0:
        return digest
    # Undo feed-forward. Six shifted registers and both round sums are public.
    a, b, c, d, e, f, g, h = [(v - public_number(iv)) & MASK64 for v, iv in zip(numbers(digest), OUTER)]
    t2 = (rotate(b, 28) ^ rotate(b, 34) ^ rotate(b, 39)) + ((b & c) ^ (b & d) ^ (c & d))
    t1 = a - t2
    last = t1 - (rotate(f, 14) ^ rotate(f, 18) ^ rotate(f, 41)) - ((f & g) ^ (~f & h)) - K[79]
    expected = (b, c, d, e - t1, f, g, h, last)
    return b''.join((v & MASK64).to_bytes(8, 'big') for v in expected)


def bxor(*parts):
    n = int.from_bytes(parts[0], 'big')
    for part in parts[1:]:
        n ^= int.from_bytes(part, 'big')
    return n.to_bytes(len(parts[0]), 'big')


def evaluate(mode, seeds, inputs, profile, gate_count, supplied=None):
    size = (gate_count + 7) // 8
    tapes = [columns([hashlib.shake_256(DOMAIN + b'tape' + s).digest(size) for s in party], gate_count)
             for party in seeds]
    engine = Gates(mode, tapes, supplied)
    wires = list(zip(*(columns([swap_words(v) for v in party], 512) for party in inputs)))
    result = circuit(engine, wires, profile)
    require(engine.count == gate_count, 'secret-dependent gate schedule')
    outputs = []
    for p in range(len(seeds)):
        cols = [(LANES * bit if isinstance(bit, int) else bit[p]) for w in result for bit in w]
        outputs.append([swap_words(row) for row in rows_from_columns(cols)])
    return [rows_from_columns(log) for log in engine.log], outputs


def commit(seed, inp, gates):
    return hashlib.sha256(DOMAIN + b'view' + seed + inp + gates).digest()


def transcript(profile, digest, context, commitments, outputs):
    state = hashlib.sha256(DOMAIN + b'challenge' + bytes([profile]) + digest + context)
    for i in range(ROUNDS):
        for p in range(3):
            state.update(commitments[p][i])
            state.update(outputs[p][i])
    return state.digest()


def openings(challenge):
    result = []
    counter = 0
    while len(result) < ROUNDS:
        block = hashlib.sha256(DOMAIN + b'open' + challenge + counter.to_bytes(4, 'big')).digest()
        result.extend(v % 3 for v in block if v < 255)
        counter += 1
    return result[:ROUNDS]


def prove(secret, digest, context, profile, gates):
    seeds = [[secrets.token_bytes(32) for _ in range(ROUNDS)] for _ in range(3)]
    inputs = [[secrets.token_bytes(64) for _ in range(ROUNDS)] for _ in range(2)]
    inputs.append([bxor(secret, a, b) for a, b in zip(*inputs)])
    views, outputs = evaluate('prove', seeds, inputs, profile, gates)
    expected = target(digest, profile)
    require(all(bxor(*shares) == expected for shares in zip(*outputs)), 'HMAC relation mismatch')
    commits = [[commit(s, x, v) for s, x, v in zip(seeds[p], inputs[p], views[p])] for p in range(3)]
    challenge = transcript(profile, digest, context, commits, outputs)
    chunks = [MAGIC, bytes([profile]), challenge]
    for i, p in enumerate(openings(challenge)):
        q, h = (p + 1) % 3, (p + 2) % 3
        chunks.extend((seeds[p][i], inputs[p][i], seeds[q][i], inputs[q][i], views[q][i], commits[h][i]))
    return b''.join(chunks)


def verify(proof, digest, context, profile, gates):
    if len(context) != 32 or len(digest) != 64 or profile not in (0, 1):
        return False
    size = (gates + 7) // 8
    if len(proof) != 37 + ROUNDS * (224 + size) or proof[:5] != MAGIC + bytes([profile]):
        return False
    challenge = proof[5:37]
    seeds, inputs = [[], []], [[], []]
    views, hidden = [], []
    for i in range(ROUNDS):
        pos = 37 + i * (224 + size)
        for j in range(2):
            seeds[j].append(proof[pos:pos + 32])
            inputs[j].append(proof[pos + 32:pos + 96])
            pos += 96
        view = proof[pos:pos + size]
        if gates % 8 and view[-1] >> (gates % 8):
            return False
        views.append(view)
        hidden.append(proof[pos + size:pos + size + 32])
    replay, opened_outputs = evaluate('verify', seeds, inputs, profile, gates, columns(views, gates))
    expected = target(digest, profile)
    commits = [[None] * ROUNDS for _ in range(3)]
    outputs = [[None] * ROUNDS for _ in range(3)]
    for i, p in enumerate(openings(challenge)):
        q, h = (p + 1) % 3, (p + 2) % 3
        for j, k in enumerate((p, q)):
            commits[k][i] = commit(seeds[j][i], inputs[j][i], replay[j][i])
            outputs[k][i] = opened_outputs[j][i]
        commits[h][i] = hidden[i]
        outputs[h][i] = bxor(expected, outputs[p][i], outputs[q][i])
    return hmac.compare_digest(challenge, transcript(profile, digest, context, commits, outputs))


def changed(blob, pos):
    return blob[:pos] + bytes([blob[pos] ^ 1]) + blob[pos + 1:]


def public_controls():
    for seed in (bytes(64), bytes(range(64)), bytes([255]) * 64, secrets.token_bytes(64)):
        digest = hmac.digest(b'Bitcoin seed', seed, 'sha512')
        bits = [b for value in numbers(seed) for b in word(value)]
        for profile in (0, 1):
            out = circuit(Gates('count'), bits, profile)
            encoded = b''.join(public_number(w).to_bytes(8, 'big') for w in out)
            require(encoded == target(digest, profile), 'independent HMAC control failed')


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity failed')
    public_controls()
    secret = secrets.token_bytes(64)
    digest = hmac.digest(b'Bitcoin seed', secret, 'sha512')
    require(0 < int.from_bytes(digest[:32], 'big') < int('fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141', 16), 'invalid synthetic BIP-32 master scalar')
    context = hashlib.sha256(b'Sitoshi SR1 synthetic spend context A').digest()
    results, proofs, counts = [], [], []
    for profile, name in enumerate(NAMES):
        counter = Gates('count')
        circuit(counter, [(0,)] * 512, profile)
        gates = counter.count
        counts.append(gates)
        start = time.process_time_ns()
        proof = prove(secret, digest, context, profile, gates)
        elapsed = time.process_time_ns() - start
        proofs.append(proof)
        results.append({'profile': name, 'and_gates': gates, 'proof_bytes': len(proof),
                        'proof_sha256': hashlib.sha256(proof).hexdigest(), 'prove_cpu_ns': elapsed,
                        'verify_cpu_ns': []})
    # Counterbalance timing order. All byte counts are lengths of serialized responses.
    for order in ((0, 1), (1, 0), (1, 0), (0, 1)):
        for p in order:
            start = time.process_time_ns()
            accepted = verify(proofs[p], digest, context, p, counts[p])
            elapsed = time.process_time_ns() - start
            require(accepted, 'honest proof rejected')
            results[p]['verify_cpu_ns'].append(elapsed)
    for p, row in enumerate(results):
        proof = proofs[p]
        cases = {'scalar': (proof, changed(digest, 0), context),
                 'chain_code': (proof, changed(digest, 32), context),
                 'context': (proof, digest, changed(context, 0)),
                 'opened_and_message': (changed(proof, 37 + 192), digest, context),
                 'hidden_commitment': (changed(proof, len(proof) - 1), digest, context),
                 'truncated': (proof[:-1], digest, context),
                 'trailing_byte': (proof + bytes(1), digest, context),
                 'other_profile': (proofs[1 - p], digest, context)}
        rejected = {k: not verify(blob, d, ctx, p, counts[p]) for k, (blob, d, ctx) in cases.items()}
        require(all(rejected.values()), 'negative control accepted: ' + str(rejected))
        row.update(rejections=rejected, median_verify_cpu_ns=statistics.median(row['verify_cpu_ns']))
    saved = len(proofs[0]) - len(proofs[1])
    require(saved > 0 and counts[1] < counts[0], 'public last round did not shrink the serialized proof')
    report = {'status': 'PASS', 'scheme': 'SR-1 r=0 experimental three-party Boolean proof',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'public_digest_sha256': hashlib.sha256(digest).hexdigest(), 'repetitions': ROUNDS,
              'python': platform.python_version(), 'numpy': np.__version__, 'machine': platform.machine(),
              'affinity_cpu': cpu, 'profiles': results, 'serialized_bytes_saved': saved,
              'and_gates_saved': counts[0] - counts[1], 'candidate_below_30000_bytes': len(proofs[1]) < 30000,
              'scope': 'One synthetic 64-byte seed. Proof bytes include header, challenge and all responses. The public statement, spending transaction and Bitcoin framing are external. CPU samples include parsing, tape expansion, circuit replay and Fiat-Shamir hashing. The verifier shares circuit code with the prover. No QROM or production security claim.'}
    path = Path('benchmarks/sr1_master_hmac_public_last_round.json')
    path.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=path.parent, delete=False, encoding='utf-8') as f:
        json.dump(report, f, indent=2, sort_keys=True)
        f.write('\n')
        tmp = f.name
    os.replace(tmp, path)
    require(json.loads(path.read_text(encoding='utf-8')) == report, 'dataset replay mismatch')
    print(json.dumps({'status': 'PASS', 'dataset': str(path), 'dataset_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                      'profiles': [{k: r[k] for k in ('profile', 'and_gates', 'proof_bytes', 'median_verify_cpu_ns')} for r in results],
                      'serialized_bytes_saved': saved, 'candidate_below_30000_bytes': len(proofs[1]) < 30000}, sort_keys=True))


if __name__ == '__main__':
    main()

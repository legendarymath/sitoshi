"""Measure a three-party MPC-in-the-head proof of a BIP32 master chain code.

Public relation: right256(HMAC-SHA512(b'Bitcoin seed', seed64)) == claim32.
The transcript also binds a 32-byte application context. The prover samples a
fresh synthetic seed. This component has no child derivation or UTXO input.
The experimental proof encoding has had no independent cryptographic review.
"""
import argparse
from array import array
import hashlib
import hmac
import json
from math import isqrt
import os
from pathlib import Path
import platform
import secrets
import statistics
import struct
import subprocess
import sys
import tempfile
from time import perf_counter_ns


ROUNDS = 219
MASK = (1 << 64) - 1
DOMAIN = b'Sitoshi/BIP32-Master-ChainCode/MITH/v1/'
MAGIC = b'SMH1' + struct.pack('<H', ROUNDS)
HEADER_ROW = 3 * (32 + 32)
# Each secret compression uses 64 schedule expansions with three additions,
# seven additions per round and eight feed-forward additions. Each addition
# has twelve word-AND gates. Choose and majority use one each per round.
GATES = 2 * ((64 * 3 + 80 * 7 + 8) * 12 + 2 * 80)
LOG_BYTES = GATES * 8
OPEN_BYTES = 2 * (32 + 64) + LOG_BYTES
REL_PATH = 'implementation/consensus/hd_recovery_master_hmac_mith.py'
DATA_PATH = 'benchmarks/hd_recovery_master_hmac_mith.json'
VERIFY_CMD = f'python3 {REL_PATH} --output {DATA_PATH}'


class InvalidProof(ValueError):
    pass


def require(ok, reason):
    if not ok:
        raise InvalidProof(reason)


def words_le(data):
    result = array('Q')
    if result.itemsize != 8:
        raise RuntimeError('requires 64-bit unsigned long long')
    result.frombytes(data)
    if sys.byteorder == 'big':
        result.byteswap()
    return result


def encode_words(values):
    if sys.byteorder == 'little':
        return values.tobytes()
    copy = values[:]
    copy.byteswap()
    return copy.tobytes()


def cube_root(value):
    low, high = 0, 1 << ((value.bit_length() + 2) // 3)
    while high - low > 1:
        mid = (low + high) // 2
        if mid ** 3 <= value:
            low = mid
        else:
            high = mid
    return low


def sha_constants():
    primes = []
    candidate = 2
    while len(primes) < 80:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    return ([isqrt(p << 128) & MASK for p in primes[:8]],
            [cube_root(p << 192) & MASK for p in primes])


IV, ROUND_K = sha_constants()


def pack_lanes(values):
    return sum(word << (64 * index) for index, word in enumerate(values))


class Circuit:
    """Pack one clear word, three XOR shares, or two opened shares into lanes."""

    def __init__(self, seeds=(), neighbor=None):
        self.width = len(seeds) or 1
        self.ones = pack_lanes([1] * self.width)
        self.tapes = [words_le(hashlib.shake_256(DOMAIN + b'tape' + seed).digest(LOG_BYTES)) for seed in seeds]
        self.logs = [array('Q') for _ in seeds]
        self.neighbor = neighbor
        self.used = 0

    def public(self, word):
        # Sharing a public constant as (c,c,c) XOR-reconstructs c.
        return word * self.ones

    def left(self, value, shift):
        return (value << shift) & self.public((MASK << shift) & MASK)

    def right(self, value, shift):
        return (value >> shift) & self.public(MASK >> shift)

    def rotate(self, value, shift):
        return self.right(value, shift) | self.left(value, 64 - shift)

    def nonlinear(self, x, y):
        if self.width == 1:
            return x & y
        i = self.used
        self.used += 1
        # Party j uses the words and masks of parties j and (j+1) mod 3.
        if self.width == 2:
            first = ((x & y) ^ (x & (y >> 64)) ^ ((x >> 64) & y)) & MASK
            first ^= self.tapes[0][i] ^ self.tapes[1][i]
            self.logs[0].append(first)
            return first | (self.neighbor[i] << 64)
        masks = self.tapes[0][i] | (self.tapes[1][i] << 64) | (self.tapes[2][i] << 128)
        next_x = (x >> 64) | ((x & MASK) << 128)
        next_y = (y >> 64) | ((y & MASK) << 128)
        next_masks = (masks >> 64) | ((masks & MASK) << 128)
        result = (x & y) ^ (x & next_y) ^ (next_x & y) ^ masks ^ next_masks
        for j, log in enumerate(self.logs):
            log.append((result >> (64 * j)) & MASK)
        return result

    def add(self, x, y):
        if self.width == 1:
            return (x + y) & MASK
        half_sum = x ^ y
        propagate = half_sum
        generate = self.nonlinear(x, y)
        for span in (1, 2, 4, 8, 16, 32):
            generate ^= self.nonlinear(propagate, self.left(generate, span))
            if span < 32:
                propagate = self.nonlinear(propagate, self.left(propagate, span))
        return half_sum ^ self.left(generate, 1)


def compress(circuit, initial, block):
    add, rot = circuit.add, circuit.rotate
    schedule = list(block)
    for i in range(16, 80):
        x, y = schedule[i - 15], schedule[i - 2]
        s0 = rot(x, 1) ^ rot(x, 8) ^ circuit.right(x, 7)
        s1 = rot(y, 19) ^ rot(y, 61) ^ circuit.right(y, 6)
        schedule.append(add(add(schedule[i - 16], s0), add(schedule[i - 7], s1)))
    a, b, c, d, e, f, g, h = initial
    for constant, word in zip(ROUND_K, schedule):
        choose = g ^ circuit.nonlinear(e, f ^ g)
        majority = a ^ circuit.nonlinear(a ^ b, a ^ c)
        s1 = rot(e, 14) ^ rot(e, 18) ^ rot(e, 41)
        s0 = rot(a, 28) ^ rot(a, 34) ^ rot(a, 39)
        t1 = add(add(h, s1), add(choose, add(circuit.public(constant), word)))
        t2 = add(s0, majority)
        a, b, c, d, e, f, g, h = add(t1, t2), a, b, c, add(d, t1), e, f, g
    return [add(x, y) for x, y in zip(initial, (a, b, c, d, e, f, g, h))]


def key_midstate(pad):
    block = bytes(x ^ pad for x in b'Bitcoin seed'.ljust(128, b'\0'))
    return compress(Circuit(), IV, struct.unpack('>16Q', block))


IPAD, OPAD = key_midstate(0x36), key_midstate(0x5c)


def master(circuit, input_shares):
    values = [struct.unpack('>8Q', share) for share in input_shares]
    words = [pack_lanes(group) for group in zip(*values)]
    suffix = [circuit.public(x) for x in [1 << 63, 0, 0, 0, 0, 0, 0, 192 * 8]]
    for midstate in (IPAD, OPAD):
        words = compress(circuit, [circuit.public(x) for x in midstate], words + suffix)
    if circuit.width > 1:
        require(circuit.used == GATES, 'circuit gate count')
    return [struct.pack('>8Q', *((x >> (64 * j)) & MASK for x in words)) for j in range(circuit.width)]


def xor3(a, b, c):
    return bytes(x ^ y ^ z for x, y, z in zip(a, b, c))


def commit(context, row, party, seed, share, log, output):
    digest = hashlib.sha256(DOMAIN + b'view' + context + struct.pack('<HB', row, party) + seed + share)
    digest.update(log)
    digest.update(output)
    return digest.digest()


def challenges(claim, context, headers):
    sponge = hashlib.shake_256(DOMAIN + b'challenge' + MAGIC + claim + context)
    sponge.update(headers)
    length = ROUNDS * 2
    while True:
        selected = [x % 3 for x in sponge.digest(length) if x < 255]
        if len(selected) >= ROUNDS:
            return selected[:ROUNDS]
        length *= 2


def prove(witness, claim, context):
    headers, saved = bytearray(), []
    for row in range(ROUNDS):
        seeds = [secrets.token_bytes(32) for _ in range(3)]
        shares = [secrets.token_bytes(64), secrets.token_bytes(64)]
        shares.append(xor3(witness, *shares))
        circuit = Circuit(seeds)
        outputs = [digest[32:] for digest in master(circuit, shares)]
        require(xor3(*outputs) == claim, 'prover relation')
        logs = [encode_words(log) for log in circuit.logs]
        for party in range(3):
            headers.extend(commit(context, row, party, seeds[party], shares[party], logs[party], outputs[party]))
            headers.extend(outputs[party])
        saved.append((seeds, shares, logs))
    proof = bytearray(MAGIC) + headers
    for first, (seeds, shares, logs) in zip(challenges(claim, context, headers), saved):
        second = (first + 1) % 3
        proof.extend(seeds[first] + shares[first] + seeds[second] + shares[second])
        proof.extend(logs[second])
    return proof


def verify(proof, claim, context):
    require(len(claim) == len(context) == 32, 'statement width')
    require(len(proof) == len(MAGIC) + ROUNDS * (HEADER_ROW + OPEN_BYTES), 'proof length')
    data = memoryview(proof)
    require(data[:len(MAGIC)] == MAGIC, 'proof version')
    start = len(MAGIC) + ROUNDS * HEADER_ROW
    headers = data[len(MAGIC):start]
    for row, first in enumerate(challenges(claim, context, headers)):
        second = (first + 1) % 3
        head = headers[row * HEADER_ROW:(row + 1) * HEADER_ROW]
        outputs = [head[j * 64 + 32:(j + 1) * 64] for j in range(3)]
        require(xor3(*outputs) == claim, 'public output')
        pos = start + row * OPEN_BYTES
        opening = data[pos:pos + OPEN_BYTES]
        seeds = [bytes(opening[:32]), bytes(opening[96:128])]
        shares = [opening[32:96], opening[128:192]]
        neighbor = opening[192:]
        circuit = Circuit(seeds, words_le(neighbor))
        computed = master(circuit, shares)
        for j, (party, log) in enumerate(((first, encode_words(circuit.logs[0])), (second, neighbor))):
            output = computed[j][32:]
            require(output == outputs[party], 'opened output')
            expected = commit(context, row, party, seeds[j], bytes(shares[j]), log, output)
            require(expected == head[64 * party:64 * party + 32], 'view commitment')


def rejection(call):
    try:
        call()
    except InvalidProof as error:
        return str(error)
    raise RuntimeError('negative control accepted')


def benchmark():
    mnemonic = b'abandon ' * 11 + b'about'
    bip39_fixture = hashlib.pbkdf2_hmac('sha512', mnemonic, b'mnemonicTREZOR', 2048)
    witness = secrets.token_bytes(64)
    for seed in (bytes(64), bytes(range(64)), bip39_fixture, witness):
        ref = hmac.digest(b'Bitcoin seed', seed, 'sha512')
        require(master(Circuit(), [seed])[0] == ref, 'clear HMAC differs from hashlib')
    claim = hmac.digest(b'Bitcoin seed', witness, 'sha512')[32:]
    context = secrets.token_bytes(32)
    start = perf_counter_ns()
    proof = prove(witness, claim, context)
    prove_ns = perf_counter_ns() - start
    proof_hash = hashlib.sha256(proof).hexdigest()
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / 'master.proof'
        path.write_bytes(proof)
        child = subprocess.run([sys.executable, '-I', '-S', str(Path(__file__).resolve()), '--verify-proof', str(path), '--claim', claim.hex(), '--context', context.hex()], check=True, capture_output=True, text=True)
        verification = json.loads(child.stdout)
        require(verification['proof_sha256'] == proof_hash and verification['accepted'], 'fresh verifier receipt')
    wrong_claim = bytes([claim[0] ^ 1]) + claim[1:]
    wrong_context = bytes([context[0] ^ 1]) + context[1:]
    controls = {
        'changed_chain_code': rejection(lambda: verify(proof, wrong_claim, context)),
        'changed_session_context': rejection(lambda: verify(proof, claim, wrong_context)),
        'truncated_opening': rejection(lambda: verify(memoryview(proof)[:-1], claim, context)),
        'trailing_byte': rejection(lambda: verify(proof + b'\x00', claim, context)),
    }
    first_log = len(MAGIC) + ROUNDS * HEADER_ROW + 192
    proof[first_log] ^= 1
    controls['changed_neighbor_gate_word'] = rejection(lambda: verify(proof, claim, context))
    return {
        'schema': 'sitoshi/hd-recovery-master-hmac-mith/1', 'result': 'PASS',
        'relation': 'Rightmost 32 bytes of BIP32 master HMAC for a private 64-byte seed',
        'scope': 'Experimental three-party XOR-sharing SHA-512 circuit with SHA-256 view commitments and SHAKE256 Fiat-Shamir challenges. Component measurement only. Ownership of a funded output, BIP39 seed origin, end-to-end proof composition and quantum security require separate evidence.',
        'profile': {'backend': 'MPC-in-the-head', 'repetitions': ROUNDS, 'word_and_gates_per_repetition': GATES, 'public_hmac_pad_midstates': 2},
        'serialized_proof_bytes': len(proof), 'proof_sha256': proof_hash,
        'proof_byte_breakdown': {'prefix': len(MAGIC), 'commitments_and_output_shares': ROUNDS * HEADER_ROW, 'opened_seeds_and_input_shares': ROUNDS * 192, 'opened_neighbor_gate_words': ROUNDS * LOG_BYTES},
        'external_statement_bytes': len(claim) + len(context), 'claim_hex': claim.hex(), 'context_hex': context.hex(),
        'prove_ns_one_run': prove_ns, 'fresh_process_verifier': verification, 'rejection_controls': controls,
        'stdlib_full_digest_checks': 4, 'python': platform.python_version(), 'machine': platform.machine(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'verify_cmd': VERIFY_CMD,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    parser.add_argument('--verify-proof', type=Path)
    parser.add_argument('--claim')
    parser.add_argument('--context')
    args = parser.parse_args()
    if args.verify_proof:
        proof = args.verify_proof.read_bytes()
        claim, context = bytes.fromhex(args.claim), bytes.fromhex(args.context)
        timings = []
        for _ in range(3):
            start = perf_counter_ns()
            verify(proof, claim, context)
            timings.append(perf_counter_ns() - start)
        print(json.dumps({'accepted': True, 'proof_sha256': hashlib.sha256(proof).hexdigest(), 'verify_ns': timings, 'median_verify_ms': statistics.median(timings) / 1e6, 'timing_scope': 'One verifier process, three sequential full verifications. Input file read and interpreter startup excluded.'}))
        return
    record = benchmark()
    encoded = json.dumps(record, indent=2, sort_keys=True) + '\n'
    if args.output:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as tmp:
            tmp.write(encoded)
        os.replace(tmp.name, args.output)
    print(encoded, end='')


if __name__ == '__main__':
    main()

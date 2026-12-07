"""SIT-BIP-0501 research draft. Detached openings for the master HMAC component.

Public input Y is SHA512(HMAC-SHA512(key='Bitcoin seed', message=S)) for a
private 64-byte S. The extra hash keeps the master scalar candidate and chain
code inside the circuit. A Bitcoin output and its derivation path are outside
this relation. The self-test uses a public synthetic seed. This experimental
transcript has no wallet deployment or independently established QROM bound.

Wire grammar, in order, with no optional trailing bytes:
  magic 'SMHO', suite byte 1, encoding byte, then 219 records in index order.
  Each record is challenge u8, hidden commitment[32], left input share[64],
  left tape seed[32], right input share[64], right tape seed[32], right AND
  stream[B]. Test encoding 1 appends left AND stream[B] to each record.
  Encoding 0 is the compact profile. A caller selects the expected profile.
  B = ceil(G/8) for G AND gates in the circuit emitted below. AND output j
  occupies bit j%8 of byte j//8. Unused high bits must be zero. Public input
  bytes are external to the proof. Each opened view includes its output share
  in its commitment. The verifier derives the hidden output share from Y.

This compares two serializations of exactly the same logical transcript. The
explicit encoding is a measurement control. Its bytes are not the R10.5
baseline. Changing a profile, circuit or repetition count needs a suite review.
"""
import hashlib
import hmac
import json
import math
from pathlib import Path
import secrets
import struct
import subprocess
import sys
import tempfile
import time

import numpy as np
from numba import njit


DOMAIN = b'Sitoshi/SR1/master-commitment/openings/v1\x00'
MAGIC = b'SMHO\x01'
REPETITIONS = 219
FIRST_GATE = 514  # public zero, public one, then 512 input wires
MASK64 = (1 << 64) - 1


def sha_constants():
    primes = []
    candidate = 2
    while len(primes) < 80:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    iv = [math.isqrt(p << 128) & MASK64 for p in primes[:8]]
    constants = []
    for p in primes:
        value = p << 192
        low, high = 0, 1 << ((value.bit_length() + 2) // 3)
        while high - low > 1:
            mid = (high + low) // 2
            if mid ** 3 <= value:
                low = mid
            else:
                high = mid
        constants.append(low & MASK64)
    return iv, constants


def circuit():
    gates = []
    and_count = 0

    def emit(op, a, b):
        wire = FIRST_GATE + len(gates)
        gates.append((op, a, b))
        return wire

    def xor(a, b):
        if a == b:
            return 0
        if not a or not b:
            return a or b
        return emit(0, a, b)

    def both(a, b):
        nonlocal and_count
        if not a or not b:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        and_count += 1
        return emit(1, a, b)

    def word(n):
        return [(n >> i) & 1 for i in range(64)]

    def three(x, y, z):
        return [xor(xor(a, b), c) for a, b, c in zip(x, y, z)]

    def rotate(x, n):
        return x[n:] + x[:n]

    def shift(x, n):
        return x[n:] + [0] * n

    def add(x, y):
        out = []
        carry = 0
        for i, (a, b) in enumerate(zip(x, y)):
            delta = xor(a, b)
            out.append(xor(delta, carry))
            if i != 63:
                carry = xor(a, both(delta, xor(a, carry)))
        return out

    iv, constants = sha_constants()
    initial = [word(n) for n in iv]

    def compress(state, block):
        words = list(block)
        for i in range(16, 80):
            x, y = words[i - 15], words[i - 2]
            s0 = three(rotate(x, 1), rotate(x, 8), shift(x, 7))
            s1 = three(rotate(y, 19), rotate(y, 61), shift(y, 6))
            words.append(add(add(add(words[i - 16], s0), words[i - 7]), s1))
        a, b, c, d, e, f, g, h = state
        for k, w in zip(constants, words):
            big1 = three(rotate(e, 14), rotate(e, 18), rotate(e, 41))
            choose = [xor(z, both(x, xor(y, z))) for x, y, z in zip(e, f, g)]
            t1 = add(add(add(add(h, big1), choose), word(k)), w)
            big0 = three(rotate(a, 28), rotate(a, 34), rotate(a, 39))
            majority = [xor(x, both(xor(x, y), xor(x, z))) for x, y, z in zip(a, b, c)]
            a, b, c, d, e, f, g, h = add(t1, add(big0, majority)), a, b, c, add(d, t1), e, f, g
        return [add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]

    def pad_state(pad):
        key = b'Bitcoin seed'.ljust(128, b'\x00')
        raw = bytes(value ^ pad for value in key)
        return compress(initial, [word(n) for n in struct.unpack('>16Q', raw)])

    def final_block(message_words, total_bytes):
        return message_words + [word(1 << 63)] + [word(0) for _ in range(6)] + [word(total_bytes * 8)]

    seed = [[2 + 8 * (8 * w + 7 - i // 8) + i % 8 for i in range(64)] for w in range(8)]
    inner = compress(pad_state(0x36), final_block(seed, 192))
    master = compress(pad_state(0x5c), final_block(inner, 192))
    digest = compress(initial, final_block(master, 64))
    output_ids = [w[8 * byte + bit] for w in digest for byte in reversed(range(8)) for bit in range(8)]
    return np.asarray(gates, dtype=np.int32), np.asarray(output_ids, dtype=np.int32), and_count


@njit
def simulate_three(gates, output_ids, shares, tapes):
    wires = np.empty((FIRST_GATE + len(gates), 3), dtype=np.uint8)
    messages = np.empty_like(tapes)
    result = np.empty((3, 512), dtype=np.uint8)
    for party in range(3):
        wires[0, party] = 0
        wires[1, party] = 1
        wires[2:FIRST_GATE, party] = shares[party]
    j = 0
    for i in range(len(gates)):
        op, a, b = gates[i]
        dest = FIRST_GATE + i
        for p in range(3):
            if op == 0:
                wires[dest, p] = wires[a, p] ^ wires[b, p]
            else:
                q = (p + 1) % 3
                z = ((wires[a, p] & wires[b, p]) ^ (wires[a, p] & wires[b, q]) ^
                     (wires[a, q] & wires[b, p]) ^ tapes[p, j] ^ tapes[q, j])
                wires[dest, p] = z
                messages[p, j] = z
        j += op
    for p in range(3):
        for i in range(512):
            result[p, i] = wires[output_ids[i], p]
    return messages, result


@njit
def replay_pair(gates, output_ids, left_input, right_input, left_tape, right_tape, supplied):
    left = np.empty(FIRST_GATE + len(gates), dtype=np.uint8)
    right = np.empty_like(left)
    left[0], left[1] = 0, 1
    right[0], right[1] = 0, 1
    left[2:FIRST_GATE] = left_input
    right[2:FIRST_GATE] = right_input
    recovered = np.empty_like(supplied)
    j = 0
    for i in range(len(gates)):
        op, a, b = gates[i]
        dest = FIRST_GATE + i
        if op == 0:
            left[dest] = left[a] ^ left[b]
            right[dest] = right[a] ^ right[b]
        else:
            left[dest] = ((left[a] & (left[b] ^ right[b])) ^ (right[a] & left[b]) ^
                          left_tape[j] ^ right_tape[j])
            right[dest] = supplied[j]
            recovered[j] = left[dest]
            j += 1
    return recovered, left[output_ids], right[output_ids]


def bits(data):
    return np.unpackbits(np.frombuffer(data, dtype=np.uint8), bitorder='little')


def packed(data):
    return np.packbits(data, bitorder='little').tobytes()


def xor_bytes(a, b):
    if len(a) != len(b):
        raise ValueError('unequal share sizes')
    return bytes(x ^ y for x, y in zip(a, b))


def party_tag(index, party):
    return struct.pack('<HB', index, party)


def tape(index, party, key, count):
    data = hashlib.shake_256(DOMAIN + b'T' + party_tag(index, party) + key).digest((count + 7) // 8)
    return bits(data)[:count]


def commitment(index, party, share, key, stream, out):
    return hashlib.sha256(DOMAIN + b'V' + party_tag(index, party) + share + key + stream + out).digest()


def challenges(statement, transcript):
    source = hashlib.shake_256(DOMAIN + b'C' + struct.pack('<H', REPETITIONS) + statement + transcript)
    size = REPETITIONS + 32
    while True:
        values = [b % 3 for b in source.digest(size) if b < 255]
        if len(values) >= REPETITIONS:
            return values[:REPETITIONS]
        size *= 2


def prove(layout, witness, statement):
    gates, outputs, count = layout
    records = []
    transcript = bytearray()
    for index in range(REPETITIONS):
        s0, s1 = secrets.token_bytes(64), secrets.token_bytes(64)
        shares = [s0, s1, xor_bytes(xor_bytes(s0, s1), witness)]
        keys = [secrets.token_bytes(32) for _ in range(3)]
        tapes = np.stack([tape(index, p, keys[p], count) for p in range(3)])
        messages, results = simulate_three(gates, outputs, np.stack([bits(s) for s in shares]), tapes)
        streams = [packed(v) for v in messages]
        outs = [packed(v) for v in results]
        if xor_bytes(xor_bytes(outs[0], outs[1]), outs[2]) != statement:
            raise ValueError('circuit differs from standard-library HMAC and SHA512')
        commits = [commitment(index, p, shares[p], keys[p], streams[p], outs[p]) for p in range(3)]
        transcript.extend(b''.join(commits + outs))
        records.append((shares, keys, streams, commits))
    compact = bytearray(MAGIC + b'\x00')
    explicit = bytearray(MAGIC + b'\x01')
    for p, (shares, keys, streams, commits) in zip(challenges(statement, transcript), records):
        q, hidden = (p + 1) % 3, (p + 2) % 3
        record = bytes([p]) + commits[hidden] + shares[p] + keys[p] + shares[q] + keys[q] + streams[q]
        compact.extend(record)
        explicit.extend(record)
        explicit.extend(streams[p])
    return bytes(compact), bytes(explicit)


def expected_size(count, mode):
    return len(MAGIC) + 1 + REPETITIONS * (225 + (1 + mode) * ((count + 7) // 8))


def verify(layout, statement, proof, mode):
    gates, outputs, count = layout
    width = (count + 7) // 8
    if mode not in (0, 1) or len(statement) != 64 or len(proof) != expected_size(count, mode):
        return False
    if not proof.startswith(MAGIC + bytes([mode])):
        return False
    pos = len(MAGIC) + 1

    def take(n):
        nonlocal pos
        part = proof[pos:pos + n]
        pos += n
        return part

    transcript = bytearray()
    received = []
    for index in range(REPETITIONS):
        p = take(1)[0]
        if p > 2:
            return False
        q, hidden = (p + 1) % 3, (p + 2) % 3
        hidden_commit = take(32)
        ls, lk = take(64), take(32)
        rs, rk = take(64), take(32)
        right_stream = take(width)
        if count % 8 and right_stream[-1] >> (count % 8):
            return False
        recovered, lo, ro = replay_pair(gates, outputs, bits(ls), bits(rs), tape(index, p, lk, count),
                                        tape(index, q, rk, count), bits(right_stream)[:count])
        left_stream = packed(recovered)
        if mode == 1 and take(width) != left_stream:
            return False
        outs = [None] * 3
        outs[p], outs[q] = packed(lo), packed(ro)
        outs[hidden] = xor_bytes(xor_bytes(statement, outs[p]), outs[q])
        commits = [None] * 3
        commits[p] = commitment(index, p, ls, lk, left_stream, outs[p])
        commits[q] = commitment(index, q, rs, rk, right_stream, outs[q])
        commits[hidden] = hidden_commit
        transcript.extend(b''.join(commits + outs))
        received.append(p)
    return pos == len(proof) and received == challenges(statement, transcript)


def warm_verifier():
    empty = np.empty((0, 3), dtype=np.int32)
    outputs = np.zeros(512, dtype=np.int32)
    share = np.zeros(512, dtype=np.uint8)
    tape_bits = np.empty(0, dtype=np.uint8)
    replay_pair(empty, outputs, share, share, tape_bits, tape_bits, tape_bits)


def detached(layout, statement_hex, filename, mode):
    if mode not in (0, 1):
        raise ValueError('unknown encoding')
    statement = bytes.fromhex(statement_hex)
    with open(filename, 'rb') as handle:
        proof = handle.read(expected_size(layout[2], mode) + 1)
    warm_verifier()
    start = time.process_time_ns()
    valid = verify(layout, statement, proof, mode)
    elapsed = time.process_time_ns() - start
    print(json.dumps({'valid': valid, 'serialized_B': len(proof), 'verify_process_cpu_ns': elapsed}))
    return 0 if valid else 1


def flipped(data, index, mask=1):
    return data[:index] + bytes([data[index] ^ mask]) + data[index + 1:]


def selftest(layout):
    witness = hashlib.sha512(b'Sitoshi public synthetic seed / master opening wire').digest()
    master = hmac.digest(b'Bitcoin seed', witness, 'sha512')
    statement = hashlib.sha512(master).digest()
    compact, explicit = prove(layout, witness, statement)
    rows = []
    with tempfile.TemporaryDirectory() as folder:
        for mode, proof in enumerate((compact, explicit)):
            path = Path(folder) / f'profile-{mode}.bin'
            path.write_bytes(proof)
            run = subprocess.run([sys.executable, __file__, 'verify', statement.hex(), str(path), str(mode)],
                                 check=True, capture_output=True, text=True)
            row = json.loads(run.stdout)
            if row['valid'] is not True or row['serialized_B'] != len(proof):
                raise AssertionError('detached replay mismatch')
            rows.append(row)
    header = len(MAGIC) + 1
    width = (layout[2] + 7) // 8
    if len(explicit) - len(compact) != REPETITIONS * width:
        raise AssertionError('wire delta differs from recovered stream lengths')
    cases = [
        ('truncation', statement, compact[:-1], 0),
        ('trailing byte', statement, compact + b'\x00', 0),
        ('profile substitution', statement, explicit, 0),
        ('invalid challenge', statement, compact[:header] + b'\xff' + compact[header + 1:], 0),
        ('wrong public commitment', flipped(statement, 0), compact, 0),
        ('hidden commitment', statement, flipped(compact, header + 1), 0),
        ('right AND stream', statement, flipped(compact, header + 225), 0),
        ('redundant left stream', statement, flipped(explicit, header + 225 + width), 1),
    ]
    if layout[2] % 8:
        cases.append(('nonzero padding', statement, flipped(compact, header + 224 + width, 128), 0))
    for label, public, data, mode in cases:
        if verify(layout, public, data, mode):
            raise AssertionError('accepted ' + label)
    print(json.dumps({'status': 'master_commitment_openings_verified', 'repetitions': REPETITIONS,
                      'AND_gates': layout[2], 'compact': rows[0], 'explicit_control': rows[1],
                      'saved_B': len(explicit) - len(compact), 'negative_cases': [r[0] for r in cases],
                      'scope': 'Synthetic master HMAC commitment only. Each CPU sample covers one detached verification after JIT warmup and excludes file I/O and circuit construction. Output enrollment, derivation, QROM security and complete recovery proof size remain open.'}))


if __name__ == '__main__':
    if sys.argv[1:] == ['selftest']:
        selftest(circuit())
    elif len(sys.argv) == 5 and sys.argv[1] == 'verify':
        sys.exit(detached(circuit(), sys.argv[2], sys.argv[3], int(sys.argv[4])))
    else:
        sys.exit('Use selftest or verify PUBLIC_HEX PROOF_FILE PROFILE')

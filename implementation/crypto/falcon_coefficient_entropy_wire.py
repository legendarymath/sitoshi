"""Measure reversible Falcon-padded-512 encodings on identical liboqs signatures.

The experimental header identifies a storage/transport encoding in this fixture.
Every verification still consumes a standard, byte-exact padded signature.
"""
import bisect
import hashlib
import json
import os
import platform
import statistics
import struct
import sys
import time
from decimal import Decimal, ROUND_HALF_EVEN, localcontext

import oqs


PROFILE = 'Falcon-padded-512'
DEGREE = 512
LIMIT = 2047
PADDED = 666
PREFIX = 41
FALCON_TAG = 0x39
EXPERIMENT_TAG = 0xe1
SCALE_BITS = 18
TOTAL = 1 << SCALE_BITS
LOW = 1 << 23
MAX_STATE = LOW << 8
ROWS = 1024
KEYS = 16


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def fixed_model():
    # Fixed before sampling. Decimal is used only to generate the model table.
    # The encoder and decoder use integer arithmetic. Each symbol has support.
    with localcontext() as ctx:
        ctx.prec = 64
        ctx.rounding = ROUND_HALF_EVEN
        denominator = Decimal(2 * 165 * 165)
        weights = [int(Decimal(1 << 60) * (-Decimal(i * i) / denominator).exp())
                   for i in range(LIMIT + 1)]
    mass = [weights[abs(i)] for i in range(-LIMIT, LIMIT + 1)]
    remaining = TOTAL - len(mass)
    mass_sum = sum(mass)
    shares = [divmod(w * remaining, mass_sum) for w in mass]
    frequency = [1 + whole for whole, _ in shares]
    ranked = sorted(range(len(mass)), key=lambda i: (-shares[i][1], i))
    for i in ranked[:TOTAL - sum(frequency)]:
        frequency[i] += 1
    cumulative = [0]
    for value in frequency:
        cumulative.append(cumulative[-1] + value)
    require(cumulative[-1] == TOTAL and min(frequency) > 0, 'frequency normalization')
    return cumulative


def parse_padded(sig):
    require(len(sig) == PADDED and sig[0] == FALCON_TAG, 'padded Falcon header')
    cursor = PREFIX * 8

    def bit():
        nonlocal cursor
        require(cursor < PADDED * 8, 'short coefficient stream')
        value = (sig[cursor >> 3] >> (7 - cursor % 8)) & 1
        cursor += 1
        return value

    coefficients = []
    for _ in range(DEGREE):
        negative = bit()
        magnitude = 0
        for _ in range(7):
            magnitude = 2 * magnitude + bit()
        while bit() == 0:
            magnitude += 128
            require(magnitude <= LIMIT, 'coefficient magnitude')
        require(magnitude != 0 or not negative, 'negative zero')
        coefficients.append(-magnitude if negative else magnitude)
    used = (cursor + 7) // 8
    unused = (-cursor) % 8
    require((sig[used - 1] & ((1 << unused) - 1)) == 0, 'nonzero last-byte padding')
    require(not any(sig[used:]), 'nonzero whole-byte padding')
    return coefficients, sig[:used]


def pack_padded(nonce, coefficients):
    require(len(nonce) == PREFIX - 1 and len(coefficients) == DEGREE, 'Falcon dimensions')
    out = bytearray([FALCON_TAG])
    out.extend(nonce)
    pending = 0
    bits = 0
    for value in coefficients:
        magnitude = abs(value)
        require(magnitude <= LIMIT, 'coefficient out of range')
        octet = (128 if value < 0 else 0) | (magnitude & 127)
        unary_bits = (magnitude >> 7) + 1
        width = 8 + unary_bits
        pending = (pending << width) | (octet << unary_bits) | 1
        bits += width
        while bits >= 8:
            bits -= 8
            out.append(pending >> bits)
            pending &= (1 << bits) - 1
        require(len(out) <= PADDED, 'coefficient stream exceeds padded profile')
    if bits:
        out.append(pending << (8 - bits))
    require(len(out) <= PADDED, 'final byte exceeds padded profile')
    return bytes(out).ljust(PADDED, b'\x00')


def encode_entropy(nonce, coefficients, table):
    require(len(nonce) == PREFIX - 1 and len(coefficients) == DEGREE, 'entropy dimensions')
    state = LOW
    tail = bytearray()
    for value in reversed(coefficients):
        require(-LIMIT <= value <= LIMIT, 'entropy coefficient range')
        symbol = value + LIMIT
        start = table[symbol]
        frequency = table[symbol + 1] - start
        threshold = ((LOW >> SCALE_BITS) << 8) * frequency
        while state >= threshold:
            tail.append(state & 255)
            state >>= 8
        quotient, remainder = divmod(state, frequency)
        state = (quotient << SCALE_BITS) + remainder + start
    return bytes([EXPERIMENT_TAG]) + nonce + state.to_bytes(4, 'little') + bytes(reversed(tail))


def restore_entropy(frame, table):
    # Each symbol can emit at most three bytes at this precision, even at frequency one.
    require(PREFIX + 4 <= len(frame) <= PREFIX + 4 + 3 * DEGREE, 'entropy length')
    require(frame[0] == EXPERIMENT_TAG, 'entropy header')
    state = int.from_bytes(frame[PREFIX:PREFIX + 4], 'little')
    require(LOW <= state < MAX_STATE, 'initial entropy state')
    cursor = PREFIX + 4
    coefficients = []
    for _ in range(DEGREE):
        slot = state & (TOTAL - 1)
        symbol = bisect.bisect_right(table, slot) - 1
        start = table[symbol]
        frequency = table[symbol + 1] - start
        coefficients.append(symbol - LIMIT)
        state = frequency * (state >> SCALE_BITS) + slot - start
        while state < LOW:
            require(cursor < len(frame), 'truncated entropy stream')
            state = (state << 8) | frame[cursor]
            cursor += 1
    require(state == LOW and cursor == len(frame), 'entropy terminator or trailing bytes')
    return pack_padded(frame[1:PREFIX], coefficients)


def restore_trimmed(frame):
    # The final unary terminator sets a bit in the final used octet.
    require(PREFIX < len(frame) <= PADDED, 'trimmed length')
    require(frame[0] == FALCON_TAG and frame[-1] != 0, 'trimmed framing')
    return frame.ljust(PADDED, b'\x00')


def witness_item_size(item):
    length = len(item)
    require(length <= 65535, 'fixture CompactSize range')
    return length + (1 if length < 253 else 3)


def expect_reject(operation):
    try:
        operation()
    except ValueError:
        return
    raise AssertionError('invalid encoding accepted')


def distribution(values):
    ordered = sorted(values)
    return {'min': ordered[0], 'median': statistics.median(ordered),
            'p95_nearest_rank': ordered[(95 * len(ordered) + 99) // 100 - 1], 'max': ordered[-1]}


def main():
    require(PROFILE in oqs.get_enabled_sig_mechanisms(), 'required liboqs profile unavailable')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    table = fixed_model()
    packed_table = struct.pack('<' + 'I' * len(table), *table)
    corpus_hash = hashlib.sha256()
    fixtures = []
    key_list = []
    with oqs.Signature(PROFILE) as verifier:
        for wallet in range(KEYS):
            with oqs.Signature(PROFILE) as signer:
                key = signer.generate_keypair()
                key_list.append(key)
                for payment in range(ROWS // KEYS):
                    message = hashlib.sha256(b'Sitoshi/FalconEntropy/v1' + struct.pack('>HH', wallet, payment)).digest()
                    signature = signer.sign(message)
                    coefficients, trimmed = parse_padded(signature)
                    encoded = encode_entropy(signature[1:PREFIX], coefficients, table)
                    require(restore_trimmed(trimmed) == signature, 'trimmed round trip')
                    require(restore_entropy(encoded, table) == signature, 'entropy round trip')
                    require(verifier.verify(message, signature, key), 'liboqs rejected original')
                    fixtures.append((payment, wallet, key, message, signature, trimmed, encoded))
        require(len(set(key_list)) == KEYS and len(fixtures) == ROWS, 'fixture count')
        fixtures.sort(key=lambda row: (row[0], row[1]))
        require(len({row[3] for row in fixtures}) == ROWS, 'distinct digest count')
        for _, wallet, key, message, sig, trimmed, encoded in fixtures:
            corpus_hash.update(key + message + sig)
            if wallet == 0:
                expect_reject(lambda: restore_entropy(encoded + b'\x00', table))
                expect_reject(lambda: restore_entropy(encoded[:-1], table))
                expect_reject(lambda: restore_entropy(b'\x00' + encoded[1:], table))
                expect_reject(lambda: restore_entropy(encoded[:PREFIX] + b'\x00' * 4 + encoded[PREFIX + 4:], table))
                expect_reject(lambda: restore_trimmed(trimmed + b'\x00'))
                changed_nonce = encoded[:1] + bytes([encoded[1] ^ 1]) + encoded[2:]
                recovered = restore_entropy(changed_nonce, table)
                require(not verifier.verify(message, recovered, key), 'modified nonce accepted')
                require(not verifier.verify(message, sig, key_list[1]), 'different enrolled key accepted')
        # All three paths enter the same native verifier. Rotate execution order,
        # warming each path before collecting paired whole-corpus CPU times.
        def verify_pass(mode, rows):
            begin = time.thread_time_ns()
            for _, _, key, message, sig, trimmed, encoded in rows:
                if mode == 'trimmed':
                    sig = restore_trimmed(trimmed)
                elif mode == 'entropy':
                    sig = restore_entropy(encoded, table)
                require(verifier.verify(message, sig, key), 'timed verification failed')
            return time.thread_time_ns() - begin

        modes = ['padded', 'trimmed', 'entropy']
        for mode in modes:
            verify_pass(mode, fixtures[:16])
        timing = {mode: [] for mode in modes}
        for order in (modes, modes[1:] + modes[:1], modes[2:] + modes[:2]):
            for mode in order:
                timing[mode].append(verify_pass(mode, fixtures))
    batches = []
    for count in (16, 64, 256, 1024):
        batch = fixtures[:count]
        totals = {mode: sum(witness_item_size(row[column]) for row in batch)
                  for mode, column in zip(modes, (4, 5, 6))}
        batches.append({'independent_signatures': count, 'wallet_keys': len({row[2] for row in batch}),
                        'serialized_signature_item_bytes': totals,
                        'entropy_bytes_saved_over_trimmed': totals['trimmed'] - totals['entropy']})
    delta = [len(row[5]) - len(row[6]) for row in fixtures]
    print(json.dumps({'status': 'PASS', 'profile': PROFILE, 'liboqs': oqs.oqs_version(),
          'cpu_affinity': cpu, 'arch': platform.machine(), 'python': sys.version.split()[0],
          'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
          'corpus_sha256': corpus_hash.hexdigest(), 'fixtures': ROWS, 'fresh_keys': KEYS,
          'model_sha256_le_u32': hashlib.sha256(packed_table).hexdigest(),
          'shared_model_bytes_as_u32_offsets': len(packed_table), 'batches': batches,
          'individual_item_lengths_before_CompactSize': {mode: distribution([len(r[c]) for r in fixtures])
              for mode, c in zip(modes, (4, 5, 6))}, 'paired_bytes_saved_over_trimmed': distribution(delta),
          'entropy_shorter_equal_longer': [sum(x > 0 for x in delta), sum(x == 0 for x in delta), sum(x < 0 for x in delta)],
          'whole_corpus_thread_cpu_ns': timing,
          'median_cpu_ns_per_verified_signature': {m: statistics.median(timing[m]) / ROWS for m in modes},
          'scope': 'Fixed public model shared by encoders and decoders. Each item includes its own header, nonce and Bitcoin CompactSize prefix. Totals exclude public keys, scripts and other transaction bytes. Python reconstruction plus liboqs verification on one host core. Fresh random keys and signatures on each run. This is a transport experiment; the signature algorithm and signed digest are identical across all three paths.'}, sort_keys=True))


if __name__ == '__main__':
    main()

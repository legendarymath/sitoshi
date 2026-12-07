"""Measure reversible transport encodings of independent Falcon-padded-512 signatures.

The raw control removes only canonical trailing padding. The second encoding
uses a fixed integer frequency table for magnitude quotients and five literal
bits per coefficient. Both use the existing one-byte header position. A peer
must negotiate this experimental vector format before using it. Consensus and
liboqs always receive the original padded signature. No encoder training,
shared signing keys, key cache or seed sharing is used.
"""
import hashlib
import json
import math
import statistics
import struct
from bisect import bisect_right
from itertools import accumulate

import oqs

SUITE = 'Falcon-padded-512'
COUNT = 256
N = 512
PADDED = 666
NATIVE = 0x39
ENTROPY = 0xf9
SALT_END = 41
SCALE = 4096
LOWER = 1 << 23
LITERAL_BYTES = N * 5 // 8


def require(condition, message):
    if not condition:
        raise ValueError(message)


def frequencies():
    # Fold a symmetric 423-trial binomial about its half-integer midpoint.
    # Every quotient gets a slot. Largest-remainder allocation breaks ties by index.
    weights = [math.comb(423, 212 + q) for q in range(128)]
    total = sum(weights)
    parts = [divmod(w * (SCALE - len(weights)), total) for w in weights]
    freq = [1 + whole for whole, _ in parts]
    order = sorted(range(len(freq)), key=lambda q: (-parts[q][1], q))
    for q in order[:SCALE - sum(freq)]:
        freq[q] += 1
    require(sum(freq) == SCALE and min(freq) > 0, 'invalid model')
    return freq


FREQ = frequencies()
START = [0, *accumulate(FREQ)]


def ans_encode(symbols):
    state = LOWER
    tail = bytearray()
    for q in reversed(symbols):
        freq = FREQ[q]
        while state >= ((LOWER // SCALE) << 8) * freq:
            tail.append(state & 255)
            state >>= 8
        whole, rem = divmod(state, freq)
        state = whole * SCALE + rem + START[q]
    return struct.pack('<I', state) + bytes(reversed(tail))


def ans_decode(blob):
    require(len(blob) >= 4, 'missing initial state')
    state = int.from_bytes(blob[:4], 'little')
    require(LOWER <= state < LOWER * 256, 'initial state out of range')
    pos = 4
    symbols = []
    for _ in range(N):
        slot = state % SCALE
        q = bisect_right(START, slot) - 1
        symbols.append(q)
        state = FREQ[q] * (state // SCALE) + slot - START[q]
        while state < LOWER:
            require(pos < len(blob), 'truncated entropy stream')
            state = (state << 8) | blob[pos]
            pos += 1
    require(state == LOWER and pos == len(blob), 'noncanonical terminal state')
    return symbols


def read_native(sig):
    require(len(sig) == PADDED and sig[0] == NATIVE, 'unexpected Falcon profile')
    body = sig[SALT_END:]
    bits = int.from_bytes(body, 'big')
    remaining = len(body) * 8

    def take(width):
        nonlocal remaining
        require(remaining >= width, 'truncated coefficient')
        remaining -= width
        return (bits >> remaining) & ((1 << width) - 1)

    coeffs = []
    for _ in range(N):
        first = take(8)
        mag = first & 127
        while take(1) == 0:
            mag += 128
            require(mag <= 2047, 'coefficient out of range')
        require(mag or first < 128, 'negative zero')
        coeffs.append(-mag if first >= 128 else mag)
    require(bits & ((1 << remaining) - 1) == 0, 'nonzero padding')
    used = (len(body) * 8 - remaining + 7) // 8
    return coeffs, sig[:SALT_END + used]


def native_from_coeffs(salt, coeffs):
    bits = 0
    width = 0
    for value in coeffs:
        mag = abs(value)
        high = mag >> 7
        first = (128 if value < 0 else 0) | (mag & 127)
        bits = (((bits << 8) | first) << (high + 1)) | 1
        width += 9 + high
        require(width <= (PADDED - SALT_END) * 8, 'oversize native signature')
    body = (bits << (-width % 8)).to_bytes((width + 7) // 8, 'big')
    return (bytes([NATIVE]) + salt + body).ljust(PADDED, b'\x00')


def forms(sig):
    coeffs, trimmed = read_native(sig)
    literals = 0
    symbols = []
    for value in coeffs:
        mag = abs(value)
        literals = (literals << 5) | (16 if value < 0 else 0) | (mag & 15)
        symbols.append(mag >> 4)
    entropy = bytes([ENTROPY]) + sig[1:SALT_END] + literals.to_bytes(LITERAL_BYTES, 'big') + ans_encode(symbols)
    return trimmed, entropy


def choose(trimmed, entropy):
    return entropy if len(entropy) < len(trimmed) else trimmed


def decode(frame):
    require(SALT_END < len(frame) <= PADDED, 'invalid frame length')
    if frame[0] == NATIVE:
        native = frame.ljust(PADDED, b'\x00')
    else:
        require(frame[0] == ENTROPY, 'unknown tag')
        stop = SALT_END + LITERAL_BYTES
        symbols = ans_decode(frame[stop:])
        literals = int.from_bytes(frame[SALT_END:stop], 'big')
        coeffs = []
        for i, high in enumerate(symbols):
            field = (literals >> (5 * (N - 1 - i))) & 31
            mag = high * 16 + (field & 15)
            require(mag or field < 16, 'negative zero literal')
            coeffs.append(-mag if field & 16 else mag)
        native = native_from_coeffs(frame[1:SALT_END], coeffs)
    require(choose(*forms(native)) == frame, 'noncanonical frame')
    return native


def item(data):
    size = len(data)
    require(size <= 65535, 'fixture item too large')
    prefix = bytes([size]) if size < 253 else b'\xfd' + struct.pack('<H', size)
    return prefix + data


def vector(pk, signature):
    return b'\x02' + item(pk) + item(signature)


def rejected(frame):
    try:
        decode(frame)
    except ValueError:
        return True
    return False


def main():
    for pattern in ([0] * N, [127] * N, list(range(128)) * 4):
        require(ans_decode(ans_encode(pattern)) == pattern, 'entropy boundary round trip')
    keys = set()
    corpus = hashlib.sha256()
    rows = []
    wins = 0
    for i in range(COUNT):
        msg = hashlib.sha256(b'Sitoshi/Falcon/payment-codec/v1' + struct.pack('>I', i)).digest()
        with oqs.Signature(SUITE) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        require(len(pk) == 897 and pk not in keys, 'unexpected or repeated public key')
        keys.add(pk)
        trimmed, entropy = forms(sig)
        frame = choose(trimmed, entropy)
        coeffs, _ = read_native(sig)
        require(native_from_coeffs(sig[1:SALT_END], coeffs) == sig, 'native coding mismatch')
        restored = decode(frame)
        require(restored == sig, 'original bytes changed')
        with oqs.Signature(SUITE) as verifier:
            require(verifier.verify(msg, restored, pk), 'liboqs rejected restored signature')
            changed_msg = bytes([msg[0] ^ 1]) + msg[1:]
            require(not verifier.verify(changed_msg, restored, pk), 'changed digest accepted')
        require(rejected(frame[:-1]) and rejected(frame + b'\x00'), 'bad frame length accepted')
        require(rejected(b'\x00' + frame[1:]), 'unknown tag accepted')
        other = trimmed if frame[0] == ENTROPY else entropy
        require(rejected(other), 'alternative representation accepted')
        wins += int(frame[0] == ENTROPY)
        corpus.update(msg + pk + sig)
        rows.append([len(vector(pk, x)) for x in (sig, trimmed, entropy, frame)])
    columns = list(zip(*rows))
    totals = list(map(sum, columns))
    require(totals[3] <= totals[1] <= totals[0], 'wire size regression')
    names = ['padded', 'trimmed', 'entropy_before_selection', 'selected']
    sizes = {name: {'sum_B': sum(col), 'min_B': min(col), 'median_B': statistics.median(col), 'max_B': max(col)} for name, col in zip(names, columns)}
    print(json.dumps({'status': 'PASS', 'suite': SUITE, 'independent_keys': len(keys), 'verified_restorations': len(rows), 'changed_digest_rejections': len(rows), 'entropy_selected': wins, 'two_item_vectors': sizes, 'padding_saved_B': totals[0] - totals[1], 'incremental_entropy_saved_B': totals[1] - totals[3], 'model_sha256': hashlib.sha256(struct.pack('<128H', *FREQ)).hexdigest(), 'corpus_sha256': corpus.hexdigest(), 'scope': 'Fresh keys and signatures vary per run. Sizes cover serialized two-item vectors in a negotiated relay format. Bitcoin consensus weight, FN-DSA conformance and physical sampler behavior are outside this measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()

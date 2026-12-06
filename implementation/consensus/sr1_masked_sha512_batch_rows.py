"""Measure the masked SHA-512 row component of the frozen R7.15 ledger.

All seeds and mask coefficients are public benchmark fixtures. A row contains
one SHA-512 working state per recovery. The other wallet columns, AIR,
commitments, quotient, FRI and transaction are outside the measured wire.
"""
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import platform
import random
import statistics
import struct
import sys
import tempfile
import time

import numpy as np

P = 2013265921
N = 1 << 15
DOMAIN = 1 << 19
GEN = 31
QUERIES = 121
MASK_TERMS = 1024  # Public fixture choice, not a privacy parameter claim.
WORD = (1 << 64) - 1
STATE_LIMIT = 1 << 512
LOW_DIGITS = 16
HIGH_RADIX = (STATE_LIMIT + P**LOW_DIGITS - 1) // P**LOW_DIGITS
TARGET = 30720
DEST = Path('benchmarks/sr1_masked_sha512_batch_rows.json')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rejects(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise AssertionError('negative control accepted')


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


primes = [i for i in range(2, 500) if all(i % j for j in range(2, math.isqrt(i) + 1))][:80]
IV = tuple(math.isqrt(p << 128) & WORD for p in primes[:8])
K = tuple(cube_root(p << 192) & WORD for p in primes)


def rot(x, n):
    return ((x >> n) | (x << (64 - n))) & WORD


def compress(initial, block):
    words = list(struct.unpack('>16Q', block))
    for i in range(16, 80):
        x, y = words[i - 15], words[i - 2]
        s0 = rot(x, 1) ^ rot(x, 8) ^ (x >> 7)
        s1 = rot(y, 19) ^ rot(y, 61) ^ (y >> 6)
        words.append((words[i - 16] + s0 + words[i - 7] + s1) & WORD)
    state = initial
    rows = []
    for k, w in zip(K, words):
        a, b, c, d, e, f, g, h = state
        choice = (e & f) ^ (~e & g)
        majority = (a & b) ^ (a & c) ^ (b & c)
        t1 = h + (rot(e, 14) ^ rot(e, 18) ^ rot(e, 41)) + choice + k + w
        t2 = (rot(a, 28) ^ rot(a, 34) ^ rot(a, 39)) + majority
        state = ((t1 + t2) & WORD, a, b, c, (d + t1) & WORD, e, f, g)
        rows.append(int.from_bytes(struct.pack('>8Q', *state), 'big'))
    return tuple((x + y) & WORD for x, y in zip(initial, state)), rows


def hmac_fixture(i):
    seed = hashlib.shake_256(b'Sitoshi/SR1/row-fixture/v1' + bytes([i])).digest(64)
    key = b'Bitcoin seed'.ljust(128, b'\0')
    body = seed
    rows = []
    for pad in (0x36, 0x5c):
        initial, _ = compress(IV, bytes(x ^ pad for x in key))
        block = body + b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big')
        digest, rounds = compress(initial, block)
        rows.extend(rounds)
        body = struct.pack('>8Q', *digest)
    require(body == hmac.digest(b'Bitcoin seed', seed, 'sha512'), 'BIP-32 master HMAC mismatch')
    return rows


def digits(x, radix, count):
    result = []
    for _ in range(count):
        x, digit = divmod(x, radix)
        result.append(digit)
    require(x == 0, 'integer exceeds digit capacity')
    return result


def join(values, radix):
    x = 0
    for v in reversed(values):
        x = x * radix + int(v)
    return x


def tail_cells(n, pooled):
    if not pooled:
        return n
    count, capacity = 0, 1
    while capacity < HIGH_RADIX**n:
        capacity *= P
        count += 1
    return count


def encode_states(states, pooled):
    lows, highs = [], []
    for state in states:
        require(0 <= state < STATE_LIMIT, 'invalid SHA-512 state')
        high, low = divmod(state, P**LOW_DIGITS)
        lows.extend(digits(low, P, LOW_DIGITS))
        highs.append(high)
    tail = digits(join(highs, HIGH_RADIX), P, tail_cells(len(states), True)) if pooled else highs
    return lows + tail


def decode_states(row, n, pooled):
    split = n * LOW_DIGITS
    require(len(row) == split + tail_cells(n, pooled), 'wrong state column count')
    require(all(0 <= v < P for v in row), 'invalid field cell')
    tail = row[split:]
    highs = digits(join(tail, P), HIGH_RADIX, n) if pooled else tail
    states = []
    for i, high in enumerate(highs):
        low = join(row[i * LOW_DIGITS:(i + 1) * LOW_DIGITS], P)
        value = low + high * P**LOW_DIGITS
        require(value < STATE_LIMIT, 'unused state encoding')
        states.append(value)
    return states


def wire_width(cols):
    return ((P**cols - 1).bit_length() + 7) // 8


def encode_opening(row, width):
    require(all(0 <= v < P for v in row), 'noncanonical residue')
    return join(row, P).to_bytes(width, 'little')


def decode_opening(raw, cols, width):
    require(len(raw) == width, 'wrong opening length')
    return digits(int.from_bytes(raw, 'little'), P, cols)


def query_geometry():
    positions = random.Random(0x05010715).sample(range(DOMAIN), QUERIES)
    generator = pow(GEN, (P - 1) // DOMAIN, P)
    trace_root = pow(GEN, (P - 1) // N, P)
    require(pow(generator, DOMAIN // 2, P) == P - 1, 'evaluation root order')
    require(pow(trace_root, N // 2, P) == P - 1, 'trace root order')
    xs = [GEN * pow(generator, i, P) % P for i in positions]
    zeros = [(pow(x, N, P) - 1) % P for x in xs]
    require(all(zeros), 'query on the trace subgroup')
    support = [pow(trace_root, j, P) for j in range(160)]
    inv_n = pow(N, -1, P)
    weights = [[z * inv_n * h * pow((x - h) % P, -1, P) % P for h in support] for x, z in zip(xs, zeros)]
    return positions, xs, np.array(zeros, dtype=np.int64), np.array(weights, dtype=np.int64), trace_root


def coefficient_check(trace, x, expected, root):
    # Independent inverse DFT via radix-2 FFT, followed by ordinary Horner evaluation.
    a = [int(v) for v in trace] + [0] * (N - len(trace))
    j = 0
    for i in range(1, N):
        bit = N >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    width = 2
    while width <= N:
        step = pow(root, -(N // width), P)
        half = width // 2
        for start in range(0, N, width):
            w = 1
            for k in range(start, start + half):
                left, right = a[k], a[k + half] * w % P
                a[k], a[k + half] = (left + right) % P, (left - right) % P
                w = w * step % P
        width *= 2
    value = 0
    for c in reversed(a):
        value = (value * x + c) % P
    require(value * pow(N, -1, P) % P == expected, 'inverse DFT disagrees with sparse interpolation')


def masked_openings(trace, geometry, seed, audit):
    _, xs, zeros, weights, root = geometry
    cols = trace.shape[1]
    # Each product fits int64. Reduce before accumulating at most 160 residues.
    base = np.zeros((len(xs), cols), dtype=np.int64)
    for j, row in enumerate(trace):
        base += (weights[:, j, None] * row) % P
    base %= P
    if audit:
        coefficient_check(trace[:, -1], xs[-1], int(base[-1, -1]), root)
    rng = np.random.Generator(np.random.PCG64(seed))
    coeff = rng.integers(0, P, size=(MASK_TERMS, cols), dtype=np.int64)
    masks = np.zeros_like(base)
    xcol = np.array(xs, dtype=np.int64)[:, None]
    for c in coeff[::-1]:
        masks = (masks * xcol + c) % P
    opened = (base + zeros[:, None] * masks) % P
    # A second evaluation uses powers and scalar Python integers at one full-degree opening.
    ref = sum(int(c) * pow(xs[-1], j, P) for j, c in enumerate(coeff[:, -1])) % P
    require(int(opened[-1, -1]) == (int(base[-1, -1]) + int(zeros[-1]) * ref) % P, 'mask evaluation mismatch')
    return opened.tolist()


def measure(layout, states, n, geometry):
    pooled = layout == 'pooled_high_digits'
    encoded = []
    for row in states:
        fields = encode_states(row, pooled)
        require(decode_states(fields, n, pooled) == row, 'SHA-512 state round trip')
        encoded.append(fields)
    for row in ([0] * n, [STATE_LIMIT - 1] * n, [P**LOW_DIGITS - (i % 2) for i in range(n)]):
        require(decode_states(encode_states(row, pooled), n, pooled) == row, 'boundary state')
    cols = len(encoded[0])
    rejects(decode_states, [P - 1] * cols, n, pooled)
    width = wire_width(cols)
    rows = masked_openings(np.asarray(encoded, dtype=np.int64), geometry, 715000 + 2 * n + int(pooled), n == 12)
    payload = b''.join(encode_opening(row, width) for row in rows)
    u32 = b''.join(struct.pack('<' + str(cols) + 'I', *row) for row in rows)
    require(np.frombuffer(u32, dtype='<u4').reshape(len(rows), cols).tolist() == rows, 'u32 round trip')
    blocks = [payload[i:i + width] for i in range(0, len(payload), width)]
    rejects(decode_opening, blocks[0][:-1], cols, width)
    rejects(decode_opening, blocks[0] + b'\0', cols, width)
    rejects(decode_opening, (P**cols).to_bytes(width, 'little'), cols, width)
    require(decode_opening(encode_opening([P - 1] * cols, width), cols, width) == [P - 1] * cols, 'maximum masked tuple')
    timings = []
    for _ in range(7):
        start = time.thread_time_ns()
        decoded = [decode_opening(raw, cols, width) for raw in blocks]
        timings.append(time.thread_time_ns() - start)
        require(decoded == rows, 'masked field opening round trip')
    # Replace exactly the witness components named here. The rest of the ledger
    # is Turn 1324's model. Extra constraints for a new AIR could change it.
    frozen = 259258 + 9024 * n
    replaced = frozen - 64 * QUERIES * n + len(payload)
    ood_delta = (cols - 16 * n) * 2 * 40
    return {'layout': layout, 'statements': n, 'base_field_columns': cols,
            'bytes_per_encoded_query_row': width, 'measured_opening_bytes': len(payload),
            'same_openings_u32_bytes': len(u32), 'wire_sha256': hashlib.sha256(payload).hexdigest(),
            'decode_thread_cpu_ns_121_rows': timings, 'median_decode_thread_cpu_ns': statistics.median(timings),
            'modeled_frozen_total_bytes': frozen, 'modeled_total_replacing_rows_only': replaced,
            'modeled_extra_ood_bytes_if_two_40_byte_values_per_extra_column': ood_delta,
            'modeled_headroom_after_row_replacement': TARGET * n - replaced,
            'modeled_headroom_after_row_and_ood_replacement': TARGET * n - replaced - ood_delta}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    geometry = query_geometry()
    fixtures = [hmac_fixture(i) for i in range(15)]
    panels = []
    for n in range(11, 16):
        states = list(map(list, zip(*fixtures[:n])))
        require(len(states) == 160, 'expected two compression traces')
        for layout in ('separate_high_digits', 'pooled_high_digits'):
            panels.append(measure(layout, states, n, geometry))
    data = {'status': 'PASS', 'reference': 'SIT-BIP-0501 R7.15, Turn 1324 normative ledger',
            'scope': 'Measured masked working-state row payload and radix decoding only. Fixture masks are public. Pooled high digits require cross-wallet AIR constraints. Ledger substitutions exclude the cost of those constraints and do not measure proof size, privacy, or relay acceptance.',
            'field': P, 'trace_length': N, 'nonpadding_rows': 160, 'lde_domain': DOMAIN,
            'lde_shift': GEN, 'mask_terms_per_column': MASK_TERMS, 'query_indices': geometry[0],
            'fixture_master_hmac_checks': len(fixtures), 'trace_layout': '80 inner rounds then 80 outer rounds, followed by zero rows',
            'cpu_affinity': cpu, 'machine': platform.machine(), 'python': sys.version.split()[0],
            'numpy': np.__version__, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'panels': panels}
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent, delete=False) as handle:
        temp = Path(handle.name)
        try:
            json.dump(data, handle, indent=2, allow_nan=False)
            handle.write('\n')
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temp.read_text(encoding='utf-8')) == data, 'dataset readback')
        os.replace(temp, DEST)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST), 'at_12': [r for r in panels if r['statements'] == 12]}, allow_nan=False))


if __name__ == '__main__':
    main()

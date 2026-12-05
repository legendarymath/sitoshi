"""Compare exact private x < n circuits for a 256-bit word supplied as bits.

Let B = 2**w. For a digit with public bound c, private value v, and h
mismatched higher bits, form s = B*h + v - c. Exactly the first differing
digit can have s < 0, and does so iff it is smaller. Coalesce the leading
all-ones run of n into one score, minus the number of zeros in that run.
The wallet witnesses d in [1,B] with w bits for d-1. Require product(s+d)=0.
Every factor has absolute value below the field prime. A product is zero in
a field iff a factor is zero, irrespective of the integer product's size.
The gap and intermediate products are private. Only the statement is public.
"""
import hashlib
import json
import os
import platform
import random
import statistics
import struct
import time
from pathlib import Path

import z3

ORDER = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
FIELDS = {'secp256k1_base': (1 << 256) - (1 << 32) - 977, 'BabyBear': 2013265921}
WIDTHS = (8, 11, 12, 16)
ONE = {0: 1}
ZERO = {}
BITS = [{i + 1: 1} for i in range(256)]
LEADING = 256 - ((1 << 256) - 1 - ORDER).bit_length()


def check(ok, label):
    if not ok:
        raise ValueError(label)


def plus(a, b, scale=1):
    out = a.copy()
    for k, v in b.items():
        out[k] = out.get(k, 0) + scale * v
        if not out[k]:
            del out[k]
    return out


def value(form, witness, p):
    return sum(c * witness[k] for k, c in form.items()) % p


class Circuit:
    def __init__(self, width):
        self.width = width
        self.inputs = 256 + width
        self.rows = []
        self.products = []
        for i in range(1, self.inputs + 1):
            bit = {i: 1}
            self.rows.append((bit, plus(bit, ONE, -1), ZERO))

    def product(self, left, right):
        self.products.append((left, right))
        result = {self.inputs + len(self.products): 1}
        self.rows.append((left, right, result))
        return result

    def witness(self, word, p, gap=1):
        check(0 <= word < 1 << 256, 'word width')
        check(1 <= gap <= 1 << self.width, 'gap width')
        result = [1] + [(word >> i) & 1 for i in range(256)]
        result.extend(((gap - 1) >> i) & 1 for i in range(self.width))
        for left, right in self.products:
            result.append(value(left, result, p) * value(right, result, p) % p)
        return result


def bitwise_circuit():
    circuit = Circuit(0)
    check(ORDER & 1, 'least significant bound bit')
    less = plus(ONE, BITS[0], -1)
    for i in range(1, 256):
        bound_one = (ORDER >> i) & 1
        left, right = (BITS[i], plus(ONE, less, -1)) if bound_one else (plus(ONE, BITS[i], -1), less)
        if i == 255:
            circuit.rows.append((left, right, ZERO if bound_one else ONE))
        else:
            prod = circuit.product(left, right)
            less = plus(ONE, prod, -1) if bound_one else prod
    return circuit


def digit_windows(width):
    end = 256 - LEADING
    while end:
        start = max(0, end - width)
        yield start, end
        end = start


def gap_circuit(width):
    circuit = Circuit(width)
    radix = 1 << width
    gap = plus(ONE, {257 + i: 1 << i for i in range(width)})
    misses = {0: LEADING}
    for i in range(256 - LEADING, 256):
        misses = plus(misses, BITS[i], -1)
    factors = [plus(gap, misses, -1)]
    for start, end in digit_windows(width):
        bound = (ORDER >> start) & ((1 << (end - start)) - 1)
        digit = {i + 1: 1 << (i - start) for i in range(start, end)}
        score = plus(plus(digit, ONE, -bound), misses, radix)
        factors.append(plus(score, gap))
        for i in range(start, end):
            mismatch = plus(ONE, BITS[i], -1) if (ORDER >> i) & 1 else BITS[i]
            misses = plus(misses, mismatch)
    current = factors[0]
    for factor in factors[1:-1]:
        current = circuit.product(current, factor)
    circuit.rows.append((current, factors[-1], ZERO))
    return circuit


def honest_gap(word, width):
    zeros = LEADING - (word >> (256 - LEADING)).bit_count()
    if zeros:
        return zeros
    for start, end in digit_windows(width):
        mask = (1 << (end - start)) - 1
        x, c = (word >> start) & mask, (ORDER >> start) & mask
        if x != c:
            return max(1, c - x)
    return 1


def encode(circuit, p):
    size = (p.bit_length() + 7) // 8
    wires = 1 + circuit.inputs + len(circuit.products)
    out = bytearray(b'DGR1' + bytes([size]) + p.to_bytes(size, 'big'))
    out.extend(struct.pack('>HHH', circuit.inputs, wires, len(circuit.rows)))
    for row in circuit.rows:
        for form in row:
            entries = sorted((k, c % p) for k, c in form.items() if c % p)
            out.extend(struct.pack('>H', len(entries)))
            for k, c in entries:
                out.extend(struct.pack('>H', k))
                out.extend(c.to_bytes(size, 'big'))
    return bytes(out)


def decode(data, p):
    size = data[4]
    check(data[:4] == b'DGR1' and int.from_bytes(data[5:5 + size], 'big') == p, 'field header')
    offset = 5 + size
    inputs, wires, count = struct.unpack_from('>HHH', data, offset)
    offset += 6
    rows = []
    for _ in range(count):
        row = []
        for _ in range(3):
            length, = struct.unpack_from('>H', data, offset)
            offset += 2
            form = {}
            last = -1
            for _ in range(length):
                k, = struct.unpack_from('>H', data, offset)
                offset += 2
                c = int.from_bytes(data[offset:offset + size], 'big')
                offset += size
                check(last < k < wires and 0 < c < p, 'coefficient encoding')
                form[k] = c
                last = k
            row.append(form)
        rows.append(row)
    check(offset == len(data) and 0 < inputs < wires, 'system length')
    return rows, wires


def accepts(rows, witness, p):
    return witness[0] == 1 and all((value(a, witness, p) * value(b, witness, p) - value(c, witness, p)) % p == 0 for a, b, c in rows)


def factor_lemmas(width, p):
    radix = 1 << width
    h, x, c, d = z3.Ints('higher_mismatches digit bound gap')
    factor = radix * h + x - c + d
    domain = [h >= 0, h <= 256, x >= 0, x < radix, c >= 0, c < radix, d >= 1, d <= radix]
    def unsat(expr, extra=()):
        solver = z3.Solver()
        solver.add(*domain, *extra, expr)
        check(solver.check() == z3.unsat, 'factor lemma: ' + str(expr))
    unsat(z3.Or(factor <= -p, factor >= p))
    unsat((factor == 0) != z3.And(h == 0, x < c, d == c - x))
    unsat(z3.Or(c - x < 1, c - x > radix, radix * h + x - c + (c - x) != 0), [h == 0, x < c])
    check(0 < LEADING <= radix and max(radix, LEADING) < p, 'leading-run range')
    unsat(((d - h) % p == 0) != z3.And(h > 0, d == h), [h <= LEADING])


def vectors():
    top = (1 << 256) - 1
    words = {0, 1, ORDER - 1, ORDER, ORDER + 1, top}
    for i in range(256):
        differing = ((ORDER >> i) ^ 1) << i
        words.update((differing, differing | ((1 << i) - 1)))
    for prime in FIELDS.values():
        words.update((prime - 1, prime, prime + 1))
    rng = random.Random(1230)
    words.update(rng.getrandbits(256) for _ in range(48))
    return sorted(words)


def profile(circuit, p, words):
    wire = encode(circuit, p)
    rows, nwires = decode(wire, p)
    width = circuit.width
    wrong_gap_count = 0
    for word in words:
        gap = honest_gap(word, width) if width else 1
        witness = circuit.witness(word, p, gap)
        check(len(witness) == nwires and accepts(rows, witness, p) == (word < ORDER), 'comparison disagreement')
        if width and word < ORDER:
            other = 1 + (gap % (1 << width))
            check(not accepts(rows, circuit.witness(word, p, other), p), 'accepted wrong gap')
            wrong_gap_count += 1
    fixture = ORDER - 1
    witness = circuit.witness(fixture, p, honest_gap(fixture, width) if width else 1)
    check(accepts(rows, witness, p), 'timing fixture')
    for index in (1, len(witness) - 1):
        altered = witness.copy()
        altered[index] += 2
        check(not accepts(rows, altered, p), 'changed wire accepted')
    times = []
    for _ in range(11):
        start = time.thread_time_ns()
        valid = accepts(rows, witness, p)
        times.append(time.thread_time_ns() - start)
        check(valid, 'timed replay')
    entries = sum(len(f) for row in rows for f in row)
    return {'digit_bits': width, 'common_input_bit_rows': 256, 'additional_rows': len(rows) - 256,
            'total_rows': len(rows), 'coefficient_entries': entries, 'encoded_system_bytes': len(wire),
            'system_sha256': hashlib.sha256(wire).hexdigest(), 'wrong_gap_rejections': wrong_gap_count,
            'median_thread_ns': statistics.median(times), 'thread_ns': times}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    words = vectors()
    results = {}
    for name, p in FIELDS.items():
        baseline = profile(bitwise_circuit(), p, words)
        trials = []
        for width in WIDTHS:
            factor_lemmas(width, p)
            row = profile(gap_circuit(width), p, words)
            row['rows_saved_vs_bitwise'] = baseline['total_rows'] - row['total_rows']
            row['bytes_saved_vs_bitwise'] = baseline['encoded_system_bytes'] - row['encoded_system_bytes']
            trials.append(row)
        results[name] = {'bitwise': baseline, 'private_gap': trials}
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'machine': platform.machine(), 'python': platform.python_version(),
                      'z3': z3.get_version_string(), 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'leading_ones': LEADING, 'distinct_words': len(words), 'fields': results,
                      'scope': 'Strict upper bound for one private 256-bit word. Zero is valid for a tweak. A parent or child scalar also needs a nonzero check. System bytes encode public constraints. Timings cover decoded-row witness replay. End-to-end recovery proof size, verification and privacy remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()

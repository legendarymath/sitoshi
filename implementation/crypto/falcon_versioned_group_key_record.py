"""Test a versioned, fixed-length Falcon-512 wallet key record.

Experimental wallet profile only. A caller must already know the archive profile
and have an authenticated SHA-256 digest of the standard public key. Never try
this parser on an unidentified legacy archive. Selector 6 is local to the test.
"""
import hashlib
import hmac
import json
import os
import platform
import random
import statistics
import sys
import time

Q = 12289
N = 512
SIZE = 870
SELECTOR = 6
SELECTOR_BITS = 4
BUDGET = 8 * SIZE - SELECTOR_BITS
WIDTH = [((Q ** k) - 1).bit_length() for k in range(N + 1)]


def layout(limit):
    # Minimize total bits, then group count, over all ordered partitions.
    best = [(10 ** 9, 10 ** 9)] * (N + 1)
    last = [0] * (N + 1)
    best[0] = (0, 0)
    for count in range(1, N + 1):
        for k in range(1, min(count, limit) + 1):
            bits, groups = best[count - k]
            cost = (bits + WIDTH[k], groups + 1)
            if cost < best[count]:
                best[count], last[count] = cost, k
    parts = []
    count = N
    while count and last[count]:
        k = last[count]
        parts.append(k)
        count -= k
    return best[N][0], tuple(reversed(parts))


def choose_layout():
    lo, hi = 0, N
    assert WIDTH[N] <= BUDGET
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if layout(mid)[0] <= BUDGET:
            hi = mid
        else:
            lo = mid
    bits, groups = layout(hi)
    previous_bits = layout(hi - 1)[0]
    assert sum(groups) == N and max(groups) == hi
    assert WIDTH[N] <= bits <= BUDGET < previous_bits
    return groups, bits, previous_bits


GROUPS, DATA_BITS, PREVIOUS_BITS = choose_layout()
PADDING = BUDGET - DATA_BITS
MODULI = {k: Q ** k for k in GROUPS}


def pack(fields):
    out = bytearray()
    acc = used = 0
    for value, width in fields:
        if value < 0 or value.bit_length() > width:
            raise ValueError('field width')
        acc = (acc << width) | value
        used += width
        while used >= 8:
            used -= 8
            out.append(acc >> used)
            acc &= (1 << used) - 1
    if used:
        raise ValueError('partial output byte')
    return bytes(out)


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = self.acc = self.used = 0

    def take(self, width):
        while self.used < width:
            if self.pos == len(self.data):
                raise ValueError('truncated field')
            self.acc = (self.acc << 8) | self.data[self.pos]
            self.pos += 1
            self.used += 8
        self.used -= width
        value = self.acc >> self.used
        self.acc &= (1 << self.used) - 1
        return value


def stock_digits(raw):
    if len(raw) != 897 or raw[0] != 9:
        raise ValueError('Falcon-512 stock framing')
    reader = Reader(raw[1:])
    digits = [reader.take(14) for _ in range(N)]
    if max(digits) >= Q:
        raise ValueError('stock coefficient')
    return digits


def encode(raw):
    digits = stock_digits(raw)
    def fields():
        yield SELECTOR, SELECTOR_BITS
        start = 0
        for k in GROUPS:
            value = 0
            for digit in digits[start:start + k]:
                value = value * Q + digit
            yield value, WIDTH[k]
            start += k
        yield 0, PADDING
    wire = pack(fields())
    assert len(wire) == SIZE
    return wire


def decode(wire):
    if len(wire) != SIZE:
        raise ValueError('record length')
    reader = Reader(wire)
    if reader.take(SELECTOR_BITS) != SELECTOR:
        raise ValueError('unknown format selector')
    def fields():
        yield 9, 8
        for k in GROUPS:
            value = reader.take(WIDTH[k])
            if value >= MODULI[k]:
                raise ValueError('noncanonical group')
            digits = [0] * k
            for j in range(k - 1, -1, -1):
                value, digits[j] = divmod(value, Q)
            for digit in digits:
                yield digit, 14
        if reader.take(PADDING) or reader.used or reader.pos != SIZE:
            raise ValueError('trailing bits')
    return pack(fields())


def restore(wire, expected_digest):
    raw = decode(wire)
    if not hmac.compare_digest(hashlib.sha256(raw).digest(), expected_digest):
        raise ValueError('funded key commitment mismatch')
    return raw


def oracle(raw):
    # Independent whole-integer encoder. No production bit reader or packer.
    if len(raw) != 897 or raw[0] != 9:
        raise ValueError('reference stock framing')
    body = int.from_bytes(raw[1:], 'big')
    digits = [(body >> (14 * i)) & 16383 for i in reversed(range(N))]
    assert all(d < Q for d in digits)
    acc = SELECTOR
    start = 0
    for k in GROUPS:
        rank = sum(d * Q ** j for j, d in enumerate(reversed(digits[start:start + k])))
        acc = (acc << WIDTH[k]) + rank
        start += k
    return (acc << PADDING).to_bytes(SIZE, 'big')


def must_reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError('invalid input accepted by ' + fn.__name__)


def controls():
    base = bytes([9]) + bytes(896)
    wire = encode(base)
    assert wire == oracle(base) and decode(wire) == base
    for selector in range(16):
        if selector != SELECTOR:
            must_reject(decode, bytes([(selector << 4) | (wire[0] & 15)]) + wire[1:])
    must_reject(decode, bytes([0xa1]) + wire[1:])
    must_reject(decode, wire[:-1])
    must_reject(decode, wire + bytes(1))
    if PADDING:
        must_reject(decode, wire[:-1] + bytes([wire[-1] | 1]))
    must_reject(encode, bytes([9]) + ((Q << (14 * (N - 1))).to_bytes(896, 'big')))
    for i, k in enumerate(GROUPS):
        for invalid in (MODULI[k], (1 << WIDTH[k]) - 1):
            fields = [(SELECTOR, SELECTOR_BITS)]
            fields.extend((invalid if j == i else 0, WIDTH[g]) for j, g in enumerate(GROUPS))
            fields.append((0, PADDING))
            must_reject(decode, pack(fields))
    # Exercise every coefficient position and the greatest valid group ranks.
    for i in range(N):
        raw = bytes([9]) + ((Q - 1) << (14 * i)).to_bytes(896, 'big')
        assert encode(raw) == oracle(raw) and decode(encode(raw)) == raw
    raw = bytes([9]) + pack((Q - 1, 14) for _ in range(N))
    assert encode(raw) == oracle(raw) and decode(encode(raw)) == raw


def main():
    if not __debug__:
        raise RuntimeError('self-tests require Python assertions')
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    controls()
    import oqs
    scheme = 'Falcon-padded-512'
    order = random.Random(1399)
    rows = []
    for index in range(32):
        msg = hashlib.sha256(b'Sitoshi/Falcon/archive-test/' + index.to_bytes(4, 'big')).digest()
        with oqs.Signature(scheme) as signer:
            raw = bytes(signer.generate_keypair())
            sig = signer.sign(msg)
            pin = hashlib.sha256(raw).digest()
            wire = encode(raw)
            assert wire == oracle(raw) and restore(wire, pin) == raw
            must_reject(restore, wire, bytes([pin[0] ^ 1]) + pin[1:])
            # A different, syntactically valid record must fail the original pin.
            d = stock_digits(raw)
            d[0] = (d[0] + 1) % Q
            other = encode(bytes([9]) + pack((v, 14) for v in d))
            assert decode(other) != raw
            must_reject(restore, other, pin)
            assert not signer.verify(msg + b'!', sig, raw)
            def measure_decode():
                return restore(wire, pin) == raw
            def measure_stock():
                return signer.verify(msg, sig, raw)
            def measure_full():
                return signer.verify(msg, sig, restore(wire, pin))
            funcs = {'restore': measure_decode, 'stock_verify': measure_stock, 'restore_verify': measure_full}
            samples = {name: [] for name in funcs}
            for fn in funcs.values():
                assert fn()
            for _ in range(9):
                names = list(funcs)
                order.shuffle(names)
                for name in names:
                    start = time.thread_time_ns()
                    ok = funcs[name]()
                    elapsed = time.thread_time_ns() - start
                    assert ok
                    samples[name].append(elapsed)
            rows.append({'key': index, 'stock_B': len(raw), 'record_B': len(wire), 'sig_B': len(sig), 'samples_ns': samples})
    print(json.dumps({'status': 'PASS', 'scheme': scheme, 'core': core, 'arch': platform.machine(), 'python': sys.version.split()[0], 'liboqs': oqs.oqs_version() if callable(getattr(oqs, 'oqs_version', None)) else 'unreported', 'group_lengths_in_wire_order': GROUPS, 'format_bits': SELECTOR_BITS, 'payload_bits': DATA_BITS, 'padding_bits': PADDING, 'minimum_max_group_bits': max(WIDTH[k] for k in GROUPS), 'best_payload_bits_with_one_fewer_coefficient_per_group_limit': PREVIOUS_BITS, 'unknown_selectors_rejected': 15, 'noncanonical_group_controls': 2 * len(GROUPS), 'median_of_key_median_us': {name: statistics.median(statistics.median(r['samples_ns'][name]) for r in rows) / 1000 for name in rows[0]['samples_ns']}, 'rows': rows, 'scope': 'Python archive codec and native liboqs signature verification. The 870 bytes exclude the archive profile and the independently authenticated key digest. Group optimality applies to fixed-width positional groups in coefficient order. No production format selector assigned.'}, separators=(',', ':')))


if __name__ == '__main__':
    main()

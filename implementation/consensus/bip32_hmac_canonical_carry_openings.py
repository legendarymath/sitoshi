"""Measure two serializations of identical opened BIP-32 master HMAC views.

Public fixtures, fixed-length messages, four repetitions. This is a component
benchmark. The fixtures are public and supply no wallet recovery authorization.
Run from the repository root with Python 3. The dataset is replaced only after
both encodings pass byte-level, commitment and independent HMAC checks.
"""
import hashlib
import hmac
import json
import math
import os
import platform
import struct
import tempfile
import time
from pathlib import Path

MASK = (1 << 64) - 1
REPS = 4
DOMAIN = b'Sitoshi/HMAC-carry-openings/experiment-1\x00'
HEADER = b'HC01'
DATASET = Path('benchmarks/bip32_hmac_canonical_carry_openings.json')


class Invalid(ValueError):
    pass


class Padding(Invalid):
    pass


def require(condition, message):
    if not condition:
        raise Invalid(message)


def digest(label, *parts):
    h = hashlib.sha256(DOMAIN + label + b'\x00')
    for part in parts:
        h.update(part)
    return h.digest()


def cube_root(n):
    low, high = 0, 1 << ((n.bit_length() + 2) // 3)
    while high - low > 1:
        mid = (low + high) // 2
        if mid ** 3 <= n:
            low = mid
        else:
            high = mid
    return low


primes = [n for n in range(2, 410) if all(n % k for k in range(2, math.isqrt(n) + 1))][:80]
IV = [math.isqrt(p << 128) & MASK for p in primes[:8]]
K = [cube_root(p << 192) & MASK for p in primes]


def xor(a, b):
    return tuple(x ^ y for x, y in zip(a, b))


def shl(a, bits):
    return tuple((x << bits) & MASK for x in a)


def sigma(a, i, j, k, shift=False):
    def rot(x, r):
        return ((x << (64 - r)) & MASK) | (x >> r)
    return tuple(rot(x, i) ^ rot(x, j) ^ (x >> k if shift else rot(x, k)) for x in a)


def compress(m, state, words):
    w = list(words)
    for t in range(16, 80):
        first = m.add(w[t - 16], sigma(w[t - 15], 1, 8, 7, True))
        second = m.add(w[t - 7], sigma(w[t - 2], 19, 61, 6, True))
        w.append(m.add(first, second))
    a, b, c, d, e, f, g, h = state
    for t, constant in enumerate(K):
        choose = xor(g, m.gate(e, xor(f, g)))
        majority = xor(m.gate(a, b), m.gate(xor(a, b), c))
        t1 = m.add(m.add(h, sigma(e, 14, 18, 41)), choose)
        t1 = m.add(t1, m.add(m.const(constant), w[t]))
        t2 = m.add(sigma(a, 28, 34, 39), majority)
        a, b, c, d, e, f, g, h = m.add(t1, t2), a, b, c, m.add(d, t1), e, f, g
    return [m.add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]


class Clear:
    def const(self, x):
        return (x,)

    def add(self, a, b):
        return ((a[0] + b[0]) & MASK,)

    def gate(self, a, b):
        return (a[0] & b[0],)


def pad_state(byte):
    pad = bytes(x ^ byte for x in b'Bitcoin seed'.ljust(128, b'\x00'))
    clear = Clear()
    words = [clear.const(x) for x in struct.unpack('>16Q', pad)]
    return [v[0] for v in compress(clear, [clear.const(x) for x in IV], words)]


INNER, OUTER = pad_state(0x36), pad_state(0x5c)


def master(m, input_shares):
    words = list(zip(*(struct.unpack('>8Q', s) for s in input_shares)))
    tail = [m.const(x) for x in (1 << 63, 0, 0, 0, 0, 0, 0, 192 * 8)]
    for state in (INNER, OUTER):
        words = compress(m, [m.const(x) for x in state], words + tail)
    return [struct.pack('>8Q', *v) for v in zip(*words)]


class Prefix:
    def add(self, a, b):
        initial = xor(a, b)
        prop = initial
        gen = self.gate(a, b, 0, 63)
        for distance in (1, 2, 4, 8, 16, 32):
            cross = self.gate(prop, shl(gen, distance), distance, 63)
            gen = xor(gen, cross)
            if distance < 32:
                prop = self.gate(prop, shl(prop, distance), distance, 63)
        return xor(initial, shl(gen, 1))


class Plan(Prefix):
    def __init__(self):
        self.fields = []

    def const(self, x):
        return (x,)

    def gate(self, a, b, lo=0, hi=64):
        self.fields.append((lo, hi))
        return (a[0] & b[0] & ((1 << hi) - (1 << lo)),)


def make_plan():
    plan = Plan()
    vector = bytes(64)
    require(master(plan, [vector])[0] == hmac.digest(b'Bitcoin seed', vector, 'sha512'), 'public schedule HMAC')
    return tuple(plan.fields)


class Tape:
    def __init__(self, seed, count):
        self.words = iter(struct.iter_unpack('<Q', hashlib.shake_256(DOMAIN + b'tape' + seed).digest(8 * count)))

    def next(self):
        return next(self.words)[0]


class Views(Prefix):
    def __init__(self, ids, seeds, fields, supplied=None):
        self.ids = ids
        self.tapes = [Tape(seed, len(fields)) for seed in seeds]
        self.fields = fields
        self.supplied = supplied
        self.logs = [bytearray() for _ in ids]
        self.index = 0

    def const(self, x):
        return tuple(x if party == 0 else 0 for party in self.ids)

    def gate(self, a, b, lo=0, hi=64):
        pos = self.index
        require(self.fields[pos] == (lo, hi), 'gate schedule changed')
        self.index += 1
        mask = (1 << hi) - (1 << lo)
        noise = [tape.next() for tape in self.tapes]
        values = []
        for i, log in enumerate(self.logs):
            if self.supplied is not None and i == 1:
                v = self.supplied[pos]
            else:
                j = (i + 1) % len(self.ids)
                v = ((a[i] & b[i]) ^ (a[i] & b[j]) ^ (a[j] & b[i]) ^ noise[i] ^ noise[j]) & mask
            log.extend(v.to_bytes(8, 'little'))
            values.append(v)
        return tuple(values)


def mix(items):
    a, b, c = items
    return bytes(x ^ y ^ z for x, y, z in zip(a, b, c))


def commitment(rep, party, opening, output, log):
    return digest(b'view', bytes((rep, party)), opening, output, log)


def challenges(statement, descriptors):
    root = digest(b'challenge', bytes([REPS]), statement, descriptors)
    chosen = []
    counter = 0
    while len(chosen) < REPS:
        for v in digest(b'draw', root, counter.to_bytes(4, 'big')):
            if v < 255:
                chosen.append(v % 3)
                if len(chosen) == REPS:
                    break
        counter += 1
    return chosen


def fixture(seed, fields):
    statement = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    descriptors = bytearray()
    records = []
    for rep in range(REPS):
        tag = seed + bytes([rep])
        seeds = [digest(b'fixture-tape', tag, bytes([i])) for i in range(3)]
        shares = [hashlib.shake_256(DOMAIN + b'fixture-share' + tag + bytes([i])).digest(64) for i in range(2)]
        shares.append(mix([*shares, seed]))
        machine = Views((0, 1, 2), seeds, fields)
        outputs = master(machine, shares)
        require(machine.index == len(fields) and mix(outputs) == statement, 'three-party HMAC mismatch')
        openings = [key + share for key, share in zip(seeds, shares)]
        for i in range(3):
            descriptors.extend(outputs[i] + commitment(rep, i, openings[i], outputs[i], machine.logs[i]))
        records.append((openings, machine.logs))
    return statement, bytes(descriptors), records


def wire_field(mode, lo, hi):
    if mode == 0:
        return 8, 0, (1 << hi) - (1 << lo)
    width = hi - lo
    return (width + 7) // 8, lo, (1 << width) - 1


def read_word(data, shift, mask):
    value = int.from_bytes(data, 'little')
    if value & ~mask:
        raise Padding('nonzero unused field bit')
    return value << shift


def encode(mode, statement, descriptors, records, layout):
    result = bytearray(HEADER + bytes([mode]) + descriptors)
    for (openings, logs), first in zip(records, challenges(statement, descriptors)):
        right = (first + 1) % 3
        result.extend(openings[first] + openings[right])
        for (value,), (size, shift, mask) in zip(struct.iter_unpack('<Q', logs[right]), layout):
            projected = value >> shift
            require(projected & ~mask == 0 and projected << shift == value, 'encoder discarded a live bit')
            result.extend(projected.to_bytes(size, 'little'))
    return bytes(result)


DESCRIPTOR_BYTES = REPS * 3 * 96
START = len(HEADER) + 1 + DESCRIPTOR_BYTES


def verify(blob, statement, fields, layouts):
    require(blob[:4] == HEADER and len(blob) >= START and blob[4] in (0, 1), 'header')
    layout = layouts[blob[4]]
    span = 192 + sum(size for size, _, _ in layout)
    require(len(blob) == START + REPS * span, 'length')
    descriptors = blob[5:START]
    selected = challenges(statement, descriptors)
    for rep, first in enumerate(selected):
        row = descriptors[rep * 288:(rep + 1) * 288]
        outputs = [row[j:j + 64] for j in (0, 96, 192)]
        require(mix(outputs) == statement, 'statement digest')
        pos = START + rep * span
        openings = [blob[pos:pos + 96], blob[pos + 96:pos + 192]]
        pos += 192
        supplied = []
        for size, shift, mask in layout:
            supplied.append(read_word(blob[pos:pos + size], shift, mask))
            pos += size
        ids = (first, (first + 1) % 3)
        machine = Views(ids, [x[:32] for x in openings], fields, supplied)
        observed = master(machine, [x[32:] for x in openings])
        require(machine.index == len(fields), 'incomplete replay')
        for j, party in enumerate(ids):
            require(observed[j] == outputs[party], 'opened output')
            wanted = row[party * 96 + 64:(party + 1) * 96]
            require(commitment(rep, party, openings[j], observed[j], machine.logs[j]) == wanted, 'opened commitment')
    return selected


def reject(fn, expected=Invalid):
    try:
        fn()
    except expected:
        return
    raise RuntimeError('negative control accepted')


def padding_controls(blob, statement, fields, layouts):
    layout = layouts[blob[4]]
    seen = set()
    checks = 0
    pos = START + 192
    full_mutation = None
    for size, shift, mask in layout:
        definition = (size, shift, mask)
        if definition not in seen:
            seen.add(definition)
            raw = blob[pos:pos + size]
            for bit in range(8 * size):
                if not mask & (1 << bit):
                    offset, toggle = divmod(bit, 8)
                    one = 1 << toggle
                    require(raw[offset] & one == 0, 'fixture padding already set')
                    changed = bytearray(raw)
                    changed[offset] ^= one
                    reject(lambda: read_word(changed, shift, mask), Padding)
                    checks += 1
                    if full_mutation is None:
                        full_mutation = pos + offset, one
        pos += size
    require(full_mutation is not None, 'control has no padding')
    offset, toggle = full_mutation
    changed = bytearray(blob)
    changed[offset] ^= toggle
    reject(lambda: verify(changed, statement, fields, layouts), Padding)
    return {'individual_unused_bits_checked_across_distinct_field_types': checks,
            'whole_opening_rejected_at_padding_decoder': True,
            'mutation_byte_offset': offset, 'mutation_xor_mask': toggle}


def run():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    fields = make_plan()
    layouts = [[wire_field(mode, lo, hi) for lo, hi in fields] for mode in (0, 1)]
    rows = []
    for seed in (bytes(range(64)), hashlib.sha512(b'Sitoshi public carry fixture B').digest()):
        statement, descriptors, records = fixture(seed, fields)
        row = {'public_seed_hex': seed.hex(), 'public_master_HMAC_hex': statement.hex(),
               'descriptor_sha256': hashlib.sha256(descriptors).hexdigest(), 'encodings': {}}
        for mode, name in enumerate(('word_slots', 'carry_slices')):
            blob = encode(mode, statement, descriptors, records, layouts[mode])
            start = time.process_time_ns()
            opened = verify(blob, statement, fields, layouts)
            cpu_ns = time.process_time_ns() - start
            require(opened == challenges(statement, descriptors), 'challenge mismatch')
            controls = padding_controls(blob, statement, fields, layouts)
            reject(lambda: verify(blob[:-1], statement, fields, layouts))
            reject(lambda: verify(blob + b'\x00', statement, fields, layouts))
            wrong = bytes([statement[0] ^ 1]) + statement[1:]
            reject(lambda: verify(blob, wrong, fields, layouts))
            # Change the first opened tape seed, outside every padding region.
            changed = bytearray(blob)
            changed[START] ^= 1
            reject(lambda: verify(changed, statement, fields, layouts))
            log_bytes = sum(field[0] for field in layouts[mode])
            require(len(blob) == 5 + len(descriptors) + REPS * (192 + log_bytes), 'byte accounting')
            row['encodings'][name] = {'serialized_B': len(blob), 'log_B_per_repetition': log_bytes,
                'header_B': 5, 'commitments_B': REPS * 3 * 32, 'output_shares_B': REPS * 3 * 64,
                'opened_tape_seeds_B': REPS * 2 * 32, 'opened_input_shares_B': REPS * 2 * 64,
                'detached_verify_process_cpu_ns_one_sample': cpu_ns, 'wire_sha256': hashlib.sha256(blob).hexdigest(),
                'padding_controls': controls}
        row['opened_first_parties'] = challenges(statement, descriptors)
        enc = row['encodings']
        row['saved_B'] = enc['word_slots']['serialized_B'] - enc['carry_slices']['serialized_B']
        require(row['saved_B'] > 0, 'no measured saving')
        rows.append(row)
    return {'status': 'verified', 'schema_version': 1, 'repetitions': REPS, 'pinned_logical_cpu': cpu,
        'python': platform.python_version(), 'machine': platform.machine(), 'word_AND_fields_per_view': len(fields),
        'scope': 'Public 64-byte seed fixtures. Fixed public HMAC pad states are precomputed. Each detached replay receives a public digest and serialized opening bundle. Timing includes parsing, tape expansion and commitment checks, with the fixed public schedule already available. One CPU sample per encoding and fixture. No full SR-1 proof, enrollment binding or security parameter is measured.', 'fixtures': rows}


def main():
    report = run()
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        temp = Path(out.name)
        try:
            json.dump(report, out, indent=2, allow_nan=False)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temp.read_text(encoding='utf-8')) == report, 'dataset round trip')
        os.replace(temp, DATASET)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': report['status'], 'dataset': str(DATASET), 'fixtures': [
        {'word_slots_B': f['encodings']['word_slots']['serialized_B'],
         'carry_slices_B': f['encodings']['carry_slices']['serialized_B'], 'saved_B': f['saved_B'],
         'carry_slice_padding_bit_checks': f['encodings']['carry_slices']['padding_controls']['individual_unused_bits_checked_across_distinct_field_types']}
        for f in report['fixtures']]}))


if __name__ == '__main__':
    main()

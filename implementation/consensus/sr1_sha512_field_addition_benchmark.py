"""Compare two executable Goldilocks R1CS encodings of SHA-512 compression.

Run from any directory with Python 3.10+. Fixtures are public. No proving
system or trusted setup is used. The artifact measures the constraint system
that a future prover would consume, including the cost of wider linear forms.
"""
import hashlib
import hmac
import json
import math
import os
import platform
import statistics
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path


P = 2**64 - 2**32 + 1
MASK = 2**64 - 1
ORDER = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
ONE = ((0, 1),)
ZERO = ()
ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'sr1_sha512_field_addition.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha_constants():
    primes = []
    k = 2
    while len(primes) < 80:
        if all(k % d for d in range(2, math.isqrt(k) + 1)):
            primes.append(k)
        k += 1

    def cube_root(n):
        low, high = 0, 1 << ((n.bit_length() + 2) // 3)
        while low + 1 < high:
            mid = (low + high) // 2
            if mid**3 <= n:
                low = mid
            else:
                high = mid
        return low

    iv = [math.isqrt(k << 128) & MASK for k in primes[:8]]
    constants = [cube_root(k << 192) & MASK for k in primes]
    require(iv[0] == 0x6a09e667f3bcc908 and constants[-1] == 0x6c44198c4a475817, 'SHA-512 constants')
    return iv, constants


IV, K = sha_constants()


def canonical(terms):
    merged = {}
    for wire, coeff in terms:
        merged[wire] = merged.get(wire, 0) + coeff
    return tuple(sorted((wire, coeff) for wire, coeff in merged.items() if coeff))


def read_bits(witness, wires):
    return sum(witness[wire] << i for i, wire in enumerate(wires))


def put_bits(witness, wires, value):
    require(0 <= value < 1 << len(wires), 'witness field overflow')
    for i, wire in enumerate(wires):
        witness[wire] = (value >> i) & 1


class Circuit:
    def __init__(self):
        self.count = 2
        self.rows = []
        self.tags = Counter()
        self.program = []
        self.inputs = []
        self.outputs = []
        # Wire 0 is the R1CS constant one. Pin wire 1 to zero.
        self.row('constant', ((1, 1),), ONE, ZERO)

    def row(self, tag, left, right, result):
        self.rows.append(tuple(canonical(x) for x in (left, right, result)))
        self.tags[tag] += 1

    def wire(self):
        wire = self.count
        self.count += 1
        return wire

    def bits(self, width):
        wires = tuple(self.wire() for _ in range(width))
        for x in wires:
            self.row('booleanity', ((x, 1),), ((x, 1), (0, -1)), ZERO)
        return wires

    def input_word(self):
        word = self.bits(64)
        self.inputs.append(word)
        return word

    def xor(self, a, b):
        z = self.wire()
        self.row('xor', ((a, 2),), ((b, 1),), ((a, 1), (b, 1), (z, -1)))
        self.program.append(('xor', z, a, b))
        return z

    def mux(self, selector, yes, no):
        z = self.wire()
        self.row('select', ((selector, 1),), ((yes, 1), (no, -1)), ((z, 1), (no, -1)))
        self.program.append(('select', z, selector, yes, no))
        return z

    def add(self, *words):
        # Each enforced integer identity has magnitude below 8 * 2**32
        # for the arities used here. Reduction modulo P cannot alias it.
        require(2 <= len(words) <= 7, 'addition arity')
        result = self.bits(64)
        carry_width = (len(words) - 1).bit_length()
        carries = [self.bits(carry_width), self.bits(carry_width)]
        for limb in range(2):
            start = 32 * limb
            terms = [(w[start + i], 1 << i) for w in words for i in range(32)]
            terms.extend((result[start + i], -(1 << i)) for i in range(32))
            if limb:
                terms.extend((x, 1 << i) for i, x in enumerate(carries[0]))
            terms.extend((x, -(1 << (32 + i))) for i, x in enumerate(carries[limb]))
            self.row('limb_identity', terms, ONE, ZERO)
        self.program.append(('sum', result, words, *carries))
        return result

    def witness(self, values):
        require(len(values) == len(self.inputs), 'input width')
        w = [1, 0] + [0] * (self.count - 2)
        for wires, value in zip(self.inputs, values):
            put_bits(w, wires, value)
        for op in self.program:
            if op[0] == 'xor':
                _, z, a, b = op
                w[z] = w[a] ^ w[b]
            elif op[0] == 'select':
                _, z, selector, yes, no = op
                w[z] = w[yes] if w[selector] else w[no]
            else:
                _, result, words, lo, hi = op
                args = [read_bits(w, word) for word in words]
                total = sum(args)
                put_bits(w, result, total & MASK)
                put_bits(w, lo, sum(x & 0xffffffff for x in args) >> 32)
                put_bits(w, hi, total >> 64)
        return w

    def accepts(self, w):
        if len(w) != self.count or w[0] != 1:
            return False
        for left, right, result in self.rows:
            a = sum(w[i] * c for i, c in left)
            b = sum(w[i] * c for i, c in right)
            z = sum(w[i] * c for i, c in result)
            if (a * b - z) % P:
                return False
        return True

    def inventory(self):
        entries = [sum(len(row[i]) for row in self.rows) for i in range(3)]
        return {'constraints': len(self.rows), 'rows_by_kind': dict(self.tags),
                'wires_including_one': self.count, 'nonzero_entries_ABC': entries,
                'total_nonzero_entries': sum(entries)}


def constant_word(value):
    return tuple(0 if value & (1 << i) else 1 for i in range(64))


def build(fused):
    c = Circuit()
    state = [c.input_word() for _ in range(8)]
    schedule = [c.input_word() for _ in range(16)]

    def sigma(w, a, b, d, shift=False):
        third = w[d:] + ((1,) * d if shift else w[:d])
        return tuple(c.xor(c.xor(w[(i + a) % 64], w[(i + b) % 64]), third[i]) for i in range(64))

    def add_words(*words):
        if fused:
            return c.add(*words)
        result = words[0]
        for word in words[1:]:
            result = c.add(result, word)
        return result

    for i in range(16, 80):
        small0 = sigma(schedule[i - 15], 1, 8, 7, True)
        small1 = sigma(schedule[i - 2], 19, 61, 6, True)
        schedule.append(add_words(schedule[i - 16], small0, schedule[i - 7], small1))
    a, b, d2, d, e, f, g, h = state
    for i, word in enumerate(schedule):
        big0 = sigma(a, 28, 34, 39)
        big1 = sigma(e, 14, 18, 41)
        ch = tuple(c.mux(x, y, z) for x, y, z in zip(e, f, g))
        maj = tuple(c.mux(c.xor(x, y), z, x) for x, y, z in zip(a, b, d2))
        common = (h, big1, ch, constant_word(K[i]), word)
        if fused:
            next_a = c.add(*common, big0, maj)
            next_e = c.add(*common, d)
        else:
            t1 = add_words(*common)
            t2 = c.add(big0, maj)
            next_a = c.add(t1, t2)
            next_e = c.add(t1, d)
        a, b, d2, d, e, f, g, h = next_a, a, b, d2, next_e, e, f, g
    c.outputs = [c.add(x, y) for x, y in zip(state, (a, b, d2, d, e, f, g, h))]
    return c


def addition_tests():
    checks = 0
    for arity in (2, 4, 5, 6, 7):
        c = Circuit()
        result = c.add(*(c.input_word() for _ in range(arity)))
        for values in ([0] * arity, [MASK] * arity, [0xffffffff, 1] + [0] * (arity - 2),
                       [P, 0] + [0] * (arity - 2)):
            w = c.witness(values)
            require(c.accepts(w) and read_bits(w, result) == sum(values) & MASK, 'addition oracle')
            checks += 1
            for carry in c.program[-1][-2:]:
                w[carry[0]] ^= 1
                require(not c.accepts(w), 'changed carry accepted')
                checks += 1
                w[carry[0]] ^= 1
        w = c.witness([0] * arity)
        put_bits(w, result, P)
        require(not c.accepts(w), 'field-modulus alias accepted')
        checks += 1
    return checks


def run_paths(models):
    samples = {name: [] for name in models}
    oracle_rows = []
    index = 0

    def digest(data, label):
        nonlocal index
        padded = data + b'\x80' + bytes((111 - len(data)) % 128) + (len(data) * 8).to_bytes(16, 'big')
        states = {name: IV[:] for name in models}
        for offset in range(0, len(padded), 128):
            block = padded[offset:offset + 128]
            words = [int.from_bytes(block[j:j + 8], 'big') for j in range(0, 128, 8)]
            names = list(models) if index % 2 == 0 else list(reversed(models))
            for name in names:
                circuit = models[name]
                w = circuit.witness(states[name] + words)
                start = time.thread_time_ns()
                accepted = circuit.accepts(w)
                elapsed = time.thread_time_ns() - start
                require(accepted, f'unsatisfied {name} compression at {label}')
                samples[name].append({'block': index, 'label': label, 'offset': offset,
                                      'first': names[0] == name, 'checker_thread_ns': elapsed})
                states[name] = [read_bits(w, out) for out in circuit.outputs]
            require(states['pairwise'] == states['fused'], 'intermediate state mismatch')
            index += 1
        actual = b''.join(word.to_bytes(8, 'big') for word in states['fused'])
        require(actual == hashlib.sha512(data).digest(), f'hashlib mismatch at {label}')
        return actual

    def mac(key, data, label):
        key_block = key.ljust(128, b'\x00')
        inner = digest(bytes(x ^ 0x36 for x in key_block) + data, label + '/inner')
        actual = digest(bytes(x ^ 0x5c for x in key_block) + inner, label + '/outer')
        reference = hmac.digest(key, data, 'sha512')
        require(actual == reference, f'HMAC mismatch at {label}')
        oracle_rows.append(label)
        return actual

    fixtures = [bytes(range(64)), hashlib.sha512(b'Sitoshi SR-1 public field-addition fixture').digest()]
    for case, seed in enumerate(fixtures):
        path = f'fixture-{case}/m'
        master = mac(b'Bitcoin seed', seed, path)
        scalar, chain = int.from_bytes(master[:32], 'big'), master[32:]
        require(0 < scalar < ORDER, 'invalid master fixture')
        for child in (84, 0, 0):
            path += f'/{child}h'
            body = b'\x00' + scalar.to_bytes(32, 'big') + (child + 2**31).to_bytes(4, 'big')
            out = mac(chain, body, path)
            tweak = int.from_bytes(out[:32], 'big')
            scalar = (scalar + tweak) % ORDER
            require(tweak < ORDER and scalar != 0, 'invalid hardened child fixture')
            chain = out[32:]
    require(index == 32 and len(oracle_rows) == 8, 'fixture coverage')
    return samples, oracle_rows


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    tests = addition_tests()
    models = {'pairwise': build(False), 'fused': build(True)}
    inventories = {name: model.inventory() for name, model in models.items()}
    samples, matches = run_paths(models)
    inv0, inv1 = inventories['pairwise'], inventories['fused']
    saved = inv0['constraints'] - inv1['constraints']
    require(saved > 0 and inv0['rows_by_kind']['xor'] == inv1['rows_by_kind']['xor']
            and inv0['rows_by_kind']['select'] == inv1['rows_by_kind']['select'], 'comparison gate')
    result = {'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'field_modulus': P, 'python': sys.version.split()[0], 'platform': platform.platform(),
              'core': core, 'constraint_system_per_compression': inventories,
              'fewer_constraints_per_compression': saved, 'addition_test_checks': tests,
              'hmac_oracle_matches': matches, 'samples': samples,
              'median_python_checker_thread_ns': {k: statistics.median(x['checker_thread_ns'] for x in v)
                                                  for k, v in samples.items()},
              'scope': 'The counts cover one universal SHA-512 compression circuit. Each fixture executes 16 compressions, including the two public master-key pad blocks. Python supplies padding, links blocks and performs BIP-32 scalar arithmetic. The timings cover checking a materialized witness in Python. Proof bytes, cryptographic verifier time, zero knowledge and coin binding remain unmeasured.'}
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as tmp:
        temp_name = tmp.name
        try:
            json.dump(result, tmp, sort_keys=True, indent=2, allow_nan=False)
            tmp.write('\n')
        except BaseException:
            tmp.close()
            os.unlink(temp_name)
            raise
    try:
        require(json.loads(Path(temp_name).read_text(encoding='utf-8')) == result, 'dataset round trip')
        os.replace(temp_name, DATA)
    finally:
        Path(temp_name).unlink(missing_ok=True)
    print(json.dumps({k: v for k, v in result.items() if k != 'samples'}, sort_keys=True))


if __name__ == '__main__':
    main()

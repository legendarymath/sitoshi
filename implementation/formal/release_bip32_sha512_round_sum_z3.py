"""Compare two SHA-512 round circuits for the HMAC component of SIT-BIP-0501.

A secret AND costs one gate. XOR, fanout and wiring are free. Depth counts
successive secret ANDs with unlimited parallelism. Counts describe the two
circuits built here. No conversion to proof bytes or physical time is assumed.
Run from any directory with Python 3.9+, z3-solver and Typst on PATH.
"""
import hashlib
import hmac
import json
import math
import os
import re
import shutil
import subprocess
import tempfile
from functools import lru_cache
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
SEEDS = [bytes(64), bytes([255]) * 64, bytes(range(64)), bytes(reversed(range(64)))]
SEEDS += [hashlib.sha512(b'Sitoshi public circuit fixture ' + bytes([i])).digest() for i in range(4)]
LANES = (1 << len(SEEDS)) - 1
MASK64 = (1 << 64) - 1
ZERO = (0, -1)
ONE = (LANES, -1)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def formal_checks():
    x, y, z = z3.BitVecs('x y z', 1)
    majority = x ^ ((x ^ y) & (x ^ z))
    extend = lambda bit: z3.ZeroExt(1, bit)
    column_sum = extend(x) + extend(y) + extend(z)
    a, b, c = z3.BitVecs('a b c', 64)
    g, p, h, q, carry = z3.Bools('g p h q carry')
    group = z3.Xor(h, z3.And(q, g))
    prefix_carry = z3.Xor(group, z3.And(q, p, carry))
    direct_carry = z3.Or(h, z3.And(q, z3.Or(g, z3.And(p, carry))))
    lemmas = {
        'compressor_column': column_sum == extend(x ^ y ^ z) + (extend(majority) << 1),
        'majority': majority == ((x & y) | (x & z) | (y & z)),
        'choose': (z ^ (x & (y ^ z))) == ((x & y) | (~x & z)),
        'prefix_composition': z3.Implies(z3.And(z3.Not(z3.And(g, p)), z3.Not(z3.And(h, q))), prefix_carry == direct_carry),
        'discard_top_carry': ((a + b) + c) == (a + (b + c)),
    }
    for name, lemma in lemmas.items():
        solver = z3.Solver()
        solver.add(z3.Not(lemma))
        require(solver.check() == z3.unsat, name)
    return list(lemmas)


def word(value):
    return tuple(ONE if value >> i & 1 else ZERO for i in range(64))


def xor_bit(a, b):
    return (a[0] ^ b[0], max(a[1], b[1]))


def xor_word(a, b):
    return tuple(map(xor_bit, a, b))


def sigma(a, r, s, t, shift=False):
    rot = lambda k: a[k:] + a[:k]
    third = a[t:] + (ZERO,) * t if shift else rot(t)
    return xor_word(xor_word(rot(r), rot(s)), third)


class Circuit:
    def __init__(self, fused):
        self.gates = 0
        self.fused = fused

    def and_bit(self, a, b):
        # Only the public flag can simplify the graph. Coincident values on
        # the eight secret test lanes never influence accounting or topology.
        if a[1] < 0:
            return b if a[0] else ZERO
        if b[1] < 0:
            return a if b[0] else ZERO
        self.gates += 1
        return (a[0] & b[0], max(a[1], b[1]) + 1)

    def majority(self, a, b, c):
        return xor_bit(a, self.and_bit(xor_bit(a, b), xor_bit(a, c)))

    def add(self, a, b):
        # Balanced generate/propagate subtrees shared by every requested carry.
        prop_bits = xor_word(a, b)
        def split(lo, hi):
            return lo + (1 << ((hi - lo - 1).bit_length() - 1))

        @lru_cache(None)
        def prop(lo, hi):
            if hi - lo == 1:
                return prop_bits[lo]
            mid = split(lo, hi)
            return self.and_bit(prop(lo, mid), prop(mid, hi))

        @lru_cache(None)
        def gen(lo, hi):
            if hi - lo == 1:
                return self.and_bit(a[lo], b[lo])
            mid = split(lo, hi)
            return xor_bit(gen(mid, hi), self.and_bit(prop(mid, hi), gen(lo, mid)))

        result = (prop_bits[0],) + tuple(xor_bit(prop_bits[i], gen(0, i)) for i in range(1, 64))
        prop.cache_clear()
        gen.cache_clear()
        return result

    def sum3(self, a, b, c):
        if not self.fused:
            return self.add(a, self.add(b, c))
        low = xor_word(xor_word(a, b), c)
        high = (ZERO,) + tuple(map(self.majority, a[:-1], b[:-1], c[:-1]))
        return self.add(low, high)

    def compress(self, initial, block, constants):
        w = list(block)
        for t in range(16, 80):
            left = self.add(w[t-16], sigma(w[t-15], 1, 8, 7, True))
            right = self.add(w[t-7], sigma(w[t-2], 19, 61, 6, True))
            w.append(self.add(left, right))
        a, b, c, d, e, f, g, h = initial
        for t in range(80):
            ch = xor_word(g, tuple(map(self.and_bit, e, xor_word(f, g))))
            maj = tuple(map(self.majority, a, b, c))
            left = self.add(h, self.add(constants[t], w[t]))
            t1 = self.add(left, self.add(sigma(e, 14, 18, 41), ch))
            next_a = self.sum3(t1, sigma(a, 28, 34, 39), maj)
            a, b, c, d, e, f, g, h = next_a, a, b, c, self.add(d, t1), e, f, g
        return tuple(map(self.add, initial, (a, b, c, d, e, f, g, h)))


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def public_words(data):
    require(len(data) % 8 == 0, 'partial public word')
    return tuple(word(int.from_bytes(data[i:i+8], 'big')) for i in range(0, len(data), 8))


def evaluate(fused):
    primes = [p for p in range(2, 410) if all(p % k for k in range(2, math.isqrt(p) + 1))][:80]
    require(len(primes) == 80, 'SHA-512 prime count')
    iv = tuple(word(math.isqrt(p << 128) & MASK64) for p in primes[:8])
    constants = [word(cube_root(p << 192) & MASK64) for p in primes]
    circuit = Circuit(fused)
    key = b'Bitcoin seed'.ljust(128, b'\0')
    states = [circuit.compress(iv, public_words(bytes(x ^ pad for x in key)), constants) for pad in (0x36, 0x5c)]
    require(circuit.gates == 0, 'public HMAC prefix incurred secret gates')
    seed_words = []
    for i in range(0, 64, 8):
        values = [int.from_bytes(seed[i:i+8], 'big') for seed in SEEDS]
        seed_words.append(tuple((sum(((v >> bit) & 1) << lane for lane, v in enumerate(values)), 0) for bit in range(64)))
    tail = public_words(b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big'))
    inner = circuit.compress(states[0], tuple(seed_words) + tail, constants)
    result = circuit.compress(states[1], inner + tail, constants)
    for lane, seed in enumerate(SEEDS):
        digest = b''.join(sum(((v >> lane) & 1) << i for i, (v, _) in enumerate(w)).to_bytes(8, 'big') for w in result)
        require(digest == hmac.digest(b'Bitcoin seed', seed, 'sha512'), f'HMAC mismatch on lane {lane}')
    return {'secret_ANDs': circuit.gates, 'AND_depth': max(d for w in result for _, d in w)}


def check_manifest():
    folder = ROOT / 'specs/releases'
    pdfs = {p.name: p for p in folder.glob('*.pdf')}
    seen = set()
    for line in (folder / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, path = line.split(maxsplit=1)
        name = Path(path.lstrip('*')).name
        require(re.fullmatch('[0-9a-fA-F]{64}', digest) and name in pdfs and name not in seen, 'invalid release manifest row')
        require(hashlib.sha256(pdfs[name].read_bytes()).hexdigest() == digest.lower(), name)
        seen.add(name)
    require(seen == set(pdfs) and 'Sitoshi-PQ-BTC-v1.3.pdf' in seen, 'incomplete release manifest')
    return len(seen)


def archive(base, fused):
    marker = '// release-bip32-sha512-round-sum-z3'
    paragraph = (f'{marker}\n=== BIP-32 recovery: SHA-512 round addition\n'
        f'For the 64-byte seed in SIT-BIP-0501, the paired HMAC circuits differed only in the computation of the next SHA-512 state word `a`. '
        f'Two prefix additions used {base["secret_ANDs"]:,} secret AND gates at depth {base["AND_depth"]:,}. '
        f'A three-input compressor followed by one prefix addition used {fused["secret_ANDs"]:,} gates at depth {fused["AND_depth"]:,}. '
        f'Both circuits matched all 64 output bytes on each of {len(SEEDS)} public seed fixtures. '
        'Depth counts dependent secret ANDs with free XOR and wiring. Proof serialization, the scalar relation and end-to-end verification require separate measurements. '
        'Turn 2693 used a different addition schedule. Its sequential and carry-save circuits both measured 6,540 dependent rounds.\n')
    before = DRAFT.read_bytes()
    source = before.decode('utf-8').replace('\r\n', '\n')
    if marker in source:
        require(source.count(marker) == 1 and paragraph in source, 'existing archive entry differs')
        return 'existing matching entry'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        # Compile beside the real source so its relative includes resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.round-sum-', suffix='.typ', delete=False) as stream:
            staged = Path(stream.name)
        try:
            with staged.open('wb') as stream:
                stream.write(before + b'\n\n' + paragraph.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(tmp) / 'draft.pdf')], check=True, cwd=ROOT)
            shutil.copymode(DRAFT, staged)
            require(DRAFT.read_bytes() == before, 'draft changed during compilation')
            os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return 'compiled and archived'


if __name__ == '__main__':
    lemmas = formal_checks()
    base, fused = evaluate(False), evaluate(True)
    require(fused['secret_ANDs'] < base['secret_ANDs'], 'no measured AND-count improvement')
    checked = check_manifest()
    print(json.dumps({'status': 'passed', 'prefix_pair': base, 'fused_round_sum': fused,
        'ANDs_saved': base['secret_ANDs'] - fused['secret_ANDs'], 'depth_change': fused['AND_depth'] - base['AND_depth'],
        'HMAC_fixtures_per_circuit': len(SEEDS), 'Z3_lemmas': lemmas, 'public_PDF_hashes_checked': checked,
        'archive': archive(base, fused), 'scope': 'Boolean circuit only. Proof size and verifier CPU unmeasured.'}))

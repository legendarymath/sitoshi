"""Check half-digest SHA-2 circuits used by SLH-DSA and terminal BIP32 CKD."""
import argparse
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
GENERATOR = bytes.fromhex('0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
ORDER = int('fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141', 16)
ROT = {32: ((2, 13, 22), (6, 11, 25), (7, 18, 3), (17, 19, 10)),
       64: ((28, 34, 39), (14, 18, 41), (1, 8, 7), (19, 61, 6))}
MARKER = '// release-editor: sha2-terminal-digest-projection-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer_cuberoot(n):
    low, high = 0, 1 << ((n.bit_length() + 2) // 3)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**3 <= n:
            low = mid
        else:
            high = mid
    return low


def constants(width):
    primes = [p for p in range(2, 410) if all(p % d for d in range(2, math.isqrt(p) + 1))]
    mask = (1 << width) - 1
    initial = tuple(math.isqrt(p << (2 * width)) & mask for p in primes[:8])
    rounds = 64 if width == 32 else 80
    keys = tuple(integer_cuberoot(p << (3 * width)) & mask for p in primes[:rounds])
    require(len(keys) == rounds, 'missing round constants')
    return initial, keys


PARAMS = {w: constants(w) for w in (32, 64)}


class Circuit:
    def __init__(self, width):
        self.width = width
        self.mask = (1 << width) - 1
        self.ands = 0
        self.additions = 0

    def add(self, x, y):
        # sum_i = x_i XOR y_i XOR carry_i. The carry out of the top bit is unused.
        parity = x ^ y
        carry = 0
        carries = 0
        for i in range(self.width - 1):
            bit = (x >> i) & 1
            carry = bit ^ (((parity >> i) & 1) & (bit ^ carry))
            carries |= carry << (i + 1)
            self.ands += 1
        self.additions += 1
        return parity ^ carries

    def rotate(self, x, bits):
        return ((x >> bits) | (x << (self.width - bits))) & self.mask

    def sigma(self, x, rotations, small=False):
        a, b, c = rotations
        last = x >> c if small else self.rotate(x, c)
        return self.rotate(x, a) ^ self.rotate(x, b) ^ last

    def compress(self, initial, block, half=False):
        w = self.width
        require(len(block) == 2 * w and len(initial) == 8, 'bad compression input')
        size = w // 8
        words = [int.from_bytes(block[i:i+size], 'big') for i in range(0, len(block), size)]
        upper_a, upper_e, lower_a, lower_b = ROT[w]
        keys = PARAMS[w][1]
        a, b, c, d, e, f, g, h = initial
        for i, key in enumerate(keys):
            if i >= 16:
                left = self.add(words[i-16], self.sigma(words[i-15], lower_a, True))
                right = self.add(words[i-7], self.sigma(words[i-2], lower_b, True))
                words.append(self.add(left, right))
            choose = g ^ (e & (f ^ g))
            majority = a ^ ((a ^ b) & (a ^ c))
            self.ands += 2 * w
            t1 = self.add(self.add(h, self.sigma(e, upper_e)), choose)
            t1 = self.add(self.add(t1, key), words[i])
            t2 = self.add(self.sigma(a, upper_a), majority)
            next_a = self.add(t1, t2)
            if half and i == len(keys) - 1:
                return tuple(self.add(iv, value) for iv, value in zip(initial[:4], (next_a, a, b, c)))
            a, b, c, d, e, f, g, h = next_a, a, b, c, self.add(d, t1), e, f, g
        return tuple(self.add(iv, value) for iv, value in zip(initial, (a, b, c, d, e, f, g, h)))


def formal(width):
    def unsat(claim, label):
        solver = z3.Solver()
        solver.set(timeout=30000)
        solver.add(claim)
        result = solver.check()
        require(result == z3.unsat, f'{label}: {result}')

    x, y = z3.BitVecs('x y', width)
    carry = z3.BitVecVal(0, 1)
    sums = []
    for i in range(width):
        a, b = z3.Extract(i, i, x), z3.Extract(i, i, y)
        sums.append(a ^ b ^ carry)
        carry = a ^ ((a ^ b) & (a ^ carry))
    unsat(z3.Concat(*reversed(sums)) != x + y, 'ripple addition')
    state = z3.BitVecs('a b c d e f g h', width)
    iv = z3.BitVecs('iv0 iv1 iv2 iv3 iv4 iv5 iv6 iv7', width)
    a, b, c, d, e, f, g, h = state
    key, word = z3.BitVecs('round_constant message_word', width)

    def sigma(value, offsets):
        r, s, t = offsets
        return z3.RotateRight(value, r) ^ z3.RotateRight(value, s) ^ z3.RotateRight(value, t)

    big_a, big_e = ROT[width][:2]
    # The full reference uses the textbook Boolean expressions for Ch and Maj.
    conventional_t1 = h + sigma(e, big_e) + ((e & f) ^ (~e & g)) + key + word
    conventional_t2 = sigma(a, big_a) + ((a & b) ^ (a & c) ^ (b & c))
    full = (conventional_t1 + conventional_t2, a, b, c, d + conventional_t1, e, f, g)
    t1 = h + sigma(e, big_e) + (g ^ (e & (f ^ g))) + key + word
    t2 = sigma(a, big_a) + (a ^ ((a ^ b) & (a ^ c)))
    # Discharge Boolean identities before the modular-arithmetic miter.
    fast_ch, fast_maj = g ^ (e & (f ^ g)), a ^ ((a ^ b) & (a ^ c))
    ref_ch, ref_maj = (e & f) ^ (~e & g), (a & b) ^ (a & c) ^ (b & c)
    unsat(z3.Or(fast_ch != ref_ch, fast_maj != ref_maj), 'choose and majority')
    short = (t1 + t2, a, b, c)
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(fast_ch == ref_ch, fast_maj == ref_maj)
    solver.add(z3.Or(*[iv[i] + short[i] != iv[i] + full[i] for i in range(4)]))
    require(solver.check() == z3.unsat, 'retained digest word differs')
    return ['ripple addition', 'choose and majority', 'four retained feed-forward words']


def last_block(width, tail):
    size = 2 * width
    length_size = width // 4
    zeros = size - len(tail) - 1 - length_size
    require(zeros >= 0, 'tail needs two compression blocks')
    return tail + b'\x80' + bytes(zeros) + ((size + len(tail)) * 8).to_bytes(length_size, 'big')


def compare(width, state, tail, expected):
    block = last_block(width, tail)
    control, projected = Circuit(width), Circuit(width)
    full = control.compress(state, block)
    half = projected.compress(state, block, half=True)
    encode = lambda words: b''.join(n.to_bytes(width // 8, 'big') for n in words)
    require(encode(full) == expected and encode(half) == expected[:len(expected)//2], 'digest mismatch')
    difference = control.ands - projected.ands
    require(difference == 5 * (width - 1) and control.additions - projected.additions == 5, 'unexpected gate count')
    return encode(half), (control.ands, projected.ands, difference)


def profiles():
    seed = hashlib.sha256(b'Sitoshi projection public seed').digest()[:16]
    seed_block = seed.ljust(64, b'\0')
    sha256_state = Circuit(32).compress(PARAMS[32][0], seed_block)
    chain = hashlib.sha256(b'Sitoshi terminal CKD test chain code').digest()
    outer_pad = bytes(b ^ 0x5c for b in chain.ljust(128, b'\0'))
    inner_pad = bytes(b ^ 0x36 for b in chain.ljust(128, b'\0'))
    outer_state = Circuit(64).compress(PARAMS[64][0], outer_pad)
    counts = {32: set(), 64: set()}
    for index in range(16):
        # SHA2-128s compressed addresses for WOTS_HASH and TREE respectively.
        layer = bytes([0]) + (7).to_bytes(8, 'big')
        if index % 2 == 0:
            address = layer + b'\x00' + (3).to_bytes(4, 'big') + index.to_bytes(4, 'big') + (2).to_bytes(4, 'big')
            nodes = hashlib.sha256(bytes([index])).digest()[:16]
        else:
            address = layer + b'\x02' + bytes(4) + (1).to_bytes(4, 'big') + index.to_bytes(4, 'big')
            nodes = hashlib.sha256(bytes([index])).digest()
        require(len(address) == 22, 'compressed address length')
        tail = address + nodes
        _, cost = compare(32, sha256_state, tail, hashlib.sha256(seed_block + tail).digest())
        counts[32].add(cost)
        data = GENERATOR + index.to_bytes(4, 'big')
        inner = hashlib.sha512(inner_pad + data).digest()
        expected = hmac.digest(chain, data, 'sha512')
        retained, cost = compare(64, outer_state, inner, expected)
        scalar = int.from_bytes(retained, 'big')
        require(scalar < ORDER and (scalar + 1) % ORDER != 0, 'invalid synthetic child')
        require((scalar + 1) % ORDER == (int.from_bytes(expected[:32], 'big') + 1) % ORDER, 'wrong child scalar')
        counts[64].add(cost)
    report = {}
    for w, name in ((32, 'slh_sha2_128s'), (64, 'bip32_terminal_child')):
        require(len(counts[w]) == 1, 'input-dependent gate count')
        full, half, saved = counts[w].pop()
        report[name] = dict(cases=16, full_ands=full, projected_ands=half, saved_ands=saved, saved_additions=5)
    return report


def replay_budget():
    path = ROOT / 'implementation/redteam/rt_bip32_master_opening_block_budget.py'
    for args in (['selftest'], []):
        proc = subprocess.run([sys.executable, str(path), *args], cwd=ROOT, capture_output=True, text=True, timeout=150)
        if not proc.returncode:
            break
        diagnostic = (proc.stderr + proc.stdout).lower()
        if not args or not any(token in diagnostic for token in ('usage:', 'unrecognized arguments')):
            raise RuntimeError(diagnostic[-2000:])
    require(proc.returncode == 0, 'T2729 replay failed')
    for line in reversed(proc.stdout.splitlines()):
        if line.lstrip().startswith('{'):
            data = json.loads(line)
            if data.get('status') == 'verified' and data.get('one_item_wu') == 4627481 and data.get('compact_proof_bytes') == 4627476:
                return data['one_item_wu']
    raise ValueError('missing T2729 verified result')


def check_manifest():
    seen = set()
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        name = re.search(r'Sitoshi-PQ-BTC-v[0-9]+\.[0-9]+\.pdf\b', line)
        digest = re.search(r'\b[0-9a-fA-F]{64}\b', line)
        require(name and digest, 'malformed manifest row')
        filename = name.group()
        require(filename not in seen, 'duplicate release entry')
        require(hashlib.sha256((RELEASES / filename).read_bytes()).hexdigest() == digest.group().lower(), filename)
        seen.add(filename)
    require('Sitoshi-PQ-BTC-v1.3.pdf' in seen and seen == {p.name for p in RELEASES.glob('Sitoshi-PQ-BTC-v*.pdf')}, 'incomplete public manifest')
    return len(seen)


def archive(panels, budget):
    original = DRAFT.read_bytes()
    section = ('\n\n' + MARKER + '\n== Retaining the first half of a SHA-2 digest\n\n'
               'A SHA2-128s verifier takes 16 bytes from each short SHA-256 hash. On 16 synthetic WOTS and tree inputs, computing those bytes omitted '
               + str(panels['slh_sha2_128s']['saved_ands']) + ' AND gates per final compression in the tested ripple-carry circuit. '
               'A terminal BIP32 derivation uses the left 32 HMAC-SHA512 bytes for the child scalar. Across 16 normal children, the same projection omitted '
               + str(panels['bip32_terminal_child']['saved_ands']) + ' AND gates per outer final compression. '
               'Both circuits omit the update to the fifth working word in the last round and four feed-forward sums. All earlier rounds use the full state. '
               'A wallet deriving descendants still needs the right half for the child chain code.\n\n'
               'The counts cover one explicit Boolean circuit. T2727 separately measured 1.796790 ms for 16 complete SHA2-128s verifications with its padded-block native kernel. '
               'The present test measures neither native speed nor serialized proof savings. T2729 reproduced ' + f'{budget:,}' + ' WU for the master-commitment witness item alone. '
               'That commitment uses the full master output. The terminal-child saving applies later in a recovery path.\n').encode()
    if MARKER.encode() in original:
        require(section in original, 'existing archive section differs from verified evidence')
        return 'already archived'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as scratch:
        pdf = Path(scratch) / 'check.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
        try:
            candidate.write_bytes(original + section)
            shutil.copymode(DRAFT, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=120)
            require(pdf.stat().st_size > 0 and DRAFT.read_bytes() == original, 'empty proof PDF or concurrent draft edit')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proofs = {str(w): formal(w) for w in (32, 64)}
    panels = profiles()
    budget = replay_budget()
    count = check_manifest()
    action = archive(panels, budget) if args.archive else 'verification only'
    print(json.dumps(dict(status='verified', z3_unsat=proofs, panels=panels, T2729_item_WU=budget, public_pdf_hashes_checked=count, archive=action, scope='Final-compression circuit counts. Full payment verification, proof serialization and wall-clock speed are outside these panels.')))


if __name__ == '__main__':
    main()

import argparse
from array import array
import hashlib
import hmac
import json
from math import isqrt
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
MASK = (1 << 64) - 1
START = '// BEGIN release-sr1h-round-constants-v1'
END = '// END release-sr1h-round-constants-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def certify():
    # For m operands, complementing each operand and the sum changes the
    # public addend from k to m-1-k modulo the word size.
    k = z3.Int('constant')
    for count in range(1, 6):
        words = [z3.Int(f'w{i}') for i in range(count)]
        direct = sum(words) + k
        dual = MASK - (sum(MASK - x for x in words) + count - 1 - k)
        solver = z3.Solver()
        solver.add((direct - dual) % (1 << 64) != 0)
        require(solver.check() == z3.unsat, f'modular identity, arity {count}')
    a, b, c = z3.Bools('a b c')
    ab = z3.Xor(a, b)
    parity = z3.Xor(ab, c)
    carry = z3.Xor(a, z3.And(ab, z3.Xor(a, c)))
    bit = lambda x: z3.If(x, 1, 0)
    solver = z3.Solver()
    solver.add(bit(a) + bit(b) + bit(c) != bit(parity) + 2 * bit(carry))
    require(solver.check() == z3.unsat, 'full adder')


def cube_root(value):
    low, high = 0, 1 << ((value.bit_length() + 2) // 3)
    while high - low > 1:
        middle = (low + high) // 2
        if middle ** 3 <= value:
            low = middle
        else:
            high = middle
    return low


primes = [n for n in range(2, 410) if all(n % p for p in range(2, isqrt(n) + 1))][:80]
IV = [isqrt(p << 128) & MASK for p in primes[:8]]
K = [cube_root(p << 192) & MASK for p in primes]
require(len(K) == 80 and K[-1] == 0x6c44198c4a475817, 'SHA-512 constants')


def literal(value):
    return [(value >> i) & 1 for i in range(64)]


def public_words(block):
    require(len(block) == 128, 'compression block length')
    return [literal(int.from_bytes(block[i:i + 8], 'big')) for i in range(0, 128, 8)]


def last_block(message):
    require(len(message) <= 111, 'two-block HMAC fixture')
    return public_words(message + b'\x80' + bytes(111 - len(message)) + ((128 + len(message)) * 8).to_bytes(16, 'big'))


class Circuit:
    # Wire 2*i+1 complements wire 2*i. The two low bits of each stored
    # value evaluate the same circuit on two different private assignments.
    def __init__(self, adaptive):
        self.adaptive = adaptive
        self.left = array('I', [0])
        self.right = array('I', [0])
        self.kind = bytearray([0])
        self.value = bytearray([0])
        self.and_count = 0
        self.dual_choices = 0

    def val(self, wire):
        return self.value[wire >> 1] ^ (3 if wire & 1 else 0)

    def node(self, kind, a, b, value):
        wire = 2 * len(self.kind)
        self.kind.append(kind)
        self.left.append(a)
        self.right.append(b)
        self.value.append(value)
        return wire

    def xor(self, a, b):
        if a < 2 or b < 2 or a >> 1 == b >> 1:
            return a ^ b
        return self.node(1, a, b, self.val(a) ^ self.val(b))

    def land(self, a, b):
        if a == 0 or b == 0 or a == (b ^ 1):
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        self.and_count += 1
        return self.node(2, a, b, self.val(a) & self.val(b))

    def rewind(self, mark, count):
        for column in (self.left, self.right, self.kind, self.value):
            del column[mark:]
        self.and_count = count

    def heap(self, words, constant, flip):
        result, carries = [], []
        for i in range(64):
            bits = [w[i] ^ flip for w in words] + carries
            if constant >> i & 1:
                bits.append(1)
            carries = []
            while len(bits) >= 3:
                a, b, c = bits.pop(), bits.pop(), bits.pop()
                ab = self.xor(a, b)
                bits.append(self.xor(ab, c))
                if i < 63:
                    carries.append(self.xor(a, self.land(ab, self.xor(a, c))))
            if len(bits) == 2:
                a, b = bits
                if i < 63:
                    carries.append(self.land(a, b))
                bits = [self.xor(a, b)]
            result.append(bits[0] ^ flip)
        return result

    def add(self, *terms):
        words, constant = [], 0
        for word in terms:
            if all(x < 2 for x in word):
                constant += sum(x << i for i, x in enumerate(word))
            else:
                words.append(word)
        constant &= MASK
        if not words:
            return literal(constant)
        if len(words) == 1 and constant == 0:
            return words[0]
        mark, count = len(self.kind), self.and_count
        direct = self.heap(words, constant, 0)
        if not self.adaptive or not constant:
            return direct
        direct_cost = self.and_count - count
        self.rewind(mark, count)
        dual = self.heap(words, (len(words) - 1 - constant) & MASK, 1)
        if self.and_count - count < direct_cost:
            self.dual_choices += 1
            return dual
        self.rewind(mark, count)
        return self.heap(words, constant, 0)

    def live_ands(self, outputs):
        seen = bytearray(len(self.kind))
        stack = [w >> 1 for word in outputs for w in word]
        count = 0
        while stack:
            i = stack.pop()
            if seen[i]:
                continue
            seen[i] = 1
            if self.kind[i] in (1, 2):
                count += self.kind[i] == 2
                stack.extend((self.left[i] >> 1, self.right[i] >> 1))
        return count

    def sigma(self, w, r, s, t, shift=False):
        last = w[t:] + ([0] * t if shift else w[:t])
        return [self.xor(self.xor(w[(i + r) % 64], w[(i + s) % 64]), last[i]) for i in range(64)]

    def compress(self, incoming, block):
        schedule = list(block)
        for i in range(16, 80):
            schedule.append(self.add(schedule[i - 16], self.sigma(schedule[i - 15], 1, 8, 7, True), schedule[i - 7], self.sigma(schedule[i - 2], 19, 61, 6, True)))
        a, b, c, d, e, f, g, h = incoming
        for i in range(80):
            choose = [self.xor(z, self.land(x, self.xor(y, z))) for x, y, z in zip(e, f, g)]
            majority = [self.xor(x, self.land(self.xor(x, y), self.xor(x, z))) for x, y, z in zip(a, b, c)]
            t1 = self.add(h, self.sigma(e, 14, 18, 41), choose, literal(K[i]), schedule[i])
            t2 = self.add(self.sigma(a, 28, 34, 39), majority)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(x, y) for x, y in zip(incoming, (a, b, c, d, e, f, g, h))]

    def digest(self, words, lane):
        return b''.join(sum(((self.val(w) >> lane) & 1) << i for i, w in enumerate(word)).to_bytes(8, 'big') for word in words)


def fixture(number, adaptive):
    circuit = Circuit(adaptive)
    keys = [hashlib.sha256(f'SR1H editorial fixture {number} lane {lane}'.encode()).digest() for lane in range(2)]
    message = b'\x00' + (number + 1).to_bytes(32, 'big') + (0x80000000 + number).to_bytes(4, 'big')
    def pad(key, byte):
        return bytes(x ^ byte for x in key.ljust(128, b'\x00'))
    inners = [hashlib.sha512(pad(key, 0x36) + message).digest() for key in keys]
    public_inner = inners[0]
    outers = [hashlib.sha512(pad(key, 0x5c) + public_inner).digest() for key in keys]
    require(outers[0] == hmac.digest(keys[0], message, 'sha512'), 'HMAC fixture')
    private = []
    for off in range(0, 32, 8):
        word_pair = [int.from_bytes(key[off:off + 8], 'big') for key in keys]
        private.append([circuit.node(3, 0, 0, ((word_pair[0] >> i) & 1) | (((word_pair[1] >> i) & 1) << 1)) for i in range(64)])
    padded_key = private + [literal(0) for _ in range(12)]
    def first_block(byte):
        mask = literal(int.from_bytes(bytes([byte]) * 8, 'big'))
        return [[x ^ y for x, y in zip(word, mask)] for word in padded_key]
    iv = [literal(x) for x in IV]
    inner = circuit.compress(circuit.compress(iv, first_block(0x36)), last_block(message))
    outer = circuit.compress(circuit.compress(iv, first_block(0x5c)), last_block(public_inner))
    for lane in range(2):
        require(circuit.digest(inner, lane) == inners[lane], 'inner digest')
        require(circuit.digest(outer, lane) == outers[lane], 'outer digest with fixed public inner')
    require(inners[0] != inners[1] and outers[0] != outers[1], 'distinct key assignments')
    return {'live_ands': circuit.live_ands(inner + outer), 'emitted_ands': circuit.and_count, 'complemented_additions': circuit.dual_choices}


def replay():
    files = ['implementation/formal/release_falcon_norm_bounded_archive_z3.py', 'implementation/formal/release_sr1_opened_view_byte_budget_z3.py', 'specs/drafts/sit_bip_0501_r9_inner_digest_vole_wire.py']
    receipts = []
    with tempfile.TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        for name in ('implementation', 'specs', 'benchmarks', 'site/data'):
            shutil.copytree(ROOT / name, scratch / name, ignore=shutil.ignore_patterns('__pycache__'))
        for name in files:
            proc = subprocess.run([sys.executable, name], cwd=scratch, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120, check=False)
            require(proc.returncode == 0, f'{name} exited {proc.returncode}\n{proc.stdout[-2000:]}')
            if name == files[-1]:
                require(re.search(r'fixture\s+3:\s*R9\s+203885\s+ANDs[^\n]*R8\s+214729\s+ANDs', proc.stdout), 'R9 fixture 3 benchmark drift')
            receipts.append({'file': name, 'source_sha256': hashlib.sha256((scratch / name).read_bytes()).hexdigest(), 'exit_code': proc.returncode})
    return receipts


def archive(rows):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = path.read_bytes()
    source = original.decode('utf-8')
    section = [START, '== SHA-512 additions in the SR-1H recovery circuit', '', 'The release replay reproduced 203,885 R9 AND gates and 214,729 R8 AND gates on Architect fixture 3. The paired experiment below uses two separate deterministic fixtures. Each pair has the same hidden chain-code inputs, public inner digest, public hardened derivation message and SHA-512 compression schedule.', '', 'The direct circuit adds the public constant to the other operands. The adaptive circuit also tries complementing the operands and the result. It keeps that form when it emits fewer AND gates at that addition. The table counts AND gates reachable from the two digest outputs after the entire circuit is built.', '', '#table(columns: 4, [Fixture], [Direct ANDs], [Adaptive ANDs], [Direct minus adaptive],']
    for row in rows:
        section.append(f"[{row['fixture']}], [{row['direct']['live_ands']:,}], [{row['adaptive']['live_ands']:,}], [{row['saved_live_ands']:,}],")
    section.extend([')', '', 'Z3 checked the constant rewrite modulo two to the power of 64 and the compressor carry identity. Both circuits reproduced both SHA-512 digest outputs on each of two private assignments per fixture. These counts cover the hash circuit. The recovery proof still needs serialization, independent verification, and a payment-authorization check. SIT-BIP-0501 remains under review.', END])
    block = '\n'.join(section)
    require(source.count(START) == source.count(END) <= 1, 'archival markers')
    if START in source:
        before, rest = source.split(START, 1)
        _, after = rest.split(END, 1)
        candidate = before + block + after
    else:
        candidate = source.rstrip('\r\n') + '\n\n' + block + '\n'
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as preview:
        target = Path(preview.name)
    try:
        target.write_bytes(candidate.encode('utf-8'))
        shutil.copymode(path, target)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(target), str(Path(tmp) / 'preview.pdf')], cwd=ROOT, check=True, timeout=90)
        require(path.read_bytes() == original, 'archival draft changed during private compile')
        if candidate != source:
            os.replace(target, path)
    finally:
        target.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    certify()
    receipts = replay()
    rows = []
    for number in range(2):
        direct = fixture(number, False)
        adaptive = fixture(number, True)
        rows.append({'fixture': number, 'direct': direct, 'adaptive': adaptive, 'saved_live_ands': direct['live_ands'] - adaptive['live_ands']})
    if args.record:
        archive(rows)
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'replays': receipts, 'r9_fixture_3_ands': 203885, 'paired_fixtures': rows, 'archival_draft_recorded': args.record, 'serialized_proof_bytes': None, 'public_release_requested': False}, sort_keys=True))


if __name__ == '__main__':
    main()

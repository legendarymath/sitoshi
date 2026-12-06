"""Count reusable Boolean gates between the two BIP-32 HMAC key pads."""
import argparse
from array import array
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
MASK64 = (1 << 64) - 1
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
LIMIT = 212870
INDEX = 0x80000000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prove_cells():
    a, b, c, p, q = z3.Bools('a b c p q')
    xor, conjunction = z3.Xor, z3.And
    product = xor(xor(conjunction(a, b), conjunction(p, b)), xor(conjunction(q, a), conjunction(p, q)))
    carry = xor(a, conjunction(xor(a, b), xor(a, c)))
    choose = xor(c, conjunction(a, xor(b, c)))
    cases = {
        'product_with_complemented_inputs': (conjunction(xor(a, p), xor(b, q)), product),
        'one_product_full_adder_carry': (z3.Or(conjunction(a, b), conjunction(a, c), conjunction(b, c)), carry),
        'one_product_choose': (z3.If(a, b, c), choose),
    }
    answers = {}
    for label, (left, right) in cases.items():
        solver = z3.Solver()
        solver.add(left != right)
        answers[label] = str(solver.check())
        require(answers[label] == 'unsat', label)
        solver = z3.Solver()
        solver.add(left != xor(right, a))
        require(solver.check() == z3.sat, 'mutation control ' + label)
    return answers


class Circuit:
    """A literal is twice its node index plus a public complement bit."""

    def __init__(self, samples):
        self.all_lanes = (1 << samples) - 1
        self.kind = bytearray([0])
        self.left = array('I', [0])
        self.right = array('I', [0])
        self.values = array('I', [0])
        self.memo = {}
        self.private_inputs = 0

    def value(self, literal):
        return self.values[literal >> 1] ^ (self.all_lanes if literal & 1 else 0)

    def node(self, kind, left, right, value):
        literal = len(self.kind) << 1
        self.kind.append(kind)
        self.left.append(left)
        self.right.append(right)
        self.values.append(value)
        return literal

    def private(self, values):
        self.private_inputs += 1
        # Even a bit that agrees across every fixture gets a fresh private wire.
        return self.node(1, 0, 0, sum(bit << lane for lane, bit in enumerate(values)))

    def binary(self, kind, left, right):
        if left > right:
            left, right = right, left
        key = (kind, left, right)
        result = self.memo.get(key)
        if result is None:
            a, b = self.value(left), self.value(right)
            result = self.node(kind, left, right, a ^ b if kind == 2 else a & b)
            self.memo[key] = result
        return result

    def xor(self, left, right):
        phase = (left ^ right) & 1
        a, b = left & ~1, right & ~1
        if a == b:
            return phase
        if not a or not b:
            return (a | b) ^ phase
        return self.binary(2, a, b) ^ phase

    def product(self, left, right):
        if left < 2:
            return right if left else 0
        if right < 2:
            return left if right else 0
        if left >> 1 == right >> 1:
            return left if left == right else 0
        a, b = left & ~1, right & ~1
        out = self.binary(3, a, b)
        if left & 1:
            out = self.xor(out, b)
        if right & 1:
            out = self.xor(out, a)
        return out ^ (left & right & 1)

    def live(self, words):
        stack = [literal >> 1 for word in words for literal in word]
        seen = bytearray(len(self.kind))
        products = set()
        linear = inputs = 0
        while stack:
            index = stack.pop()
            if seen[index]:
                continue
            seen[index] = 1
            kind = self.kind[index]
            if kind == 1:
                inputs += 1
            if kind < 2:
                continue
            if kind == 3:
                products.add(index)
            else:
                linear += 1
            stack.extend((self.left[index] >> 1, self.right[index] >> 1))
        return products, linear, inputs


def bits(value, width):
    return tuple((value >> bit) & 1 for bit in range(width))


def cube_root(value):
    low, high = 0, 1 << ((value.bit_length() + 2) // 3)
    while high - low > 1:
        mid = (low + high) // 2
        if mid ** 3 <= value:
            low = mid
        else:
            high = mid
    return low


def sha_constants():
    primes = []
    candidate = 2
    while len(primes) < 80:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    iv = [math.isqrt(p << 128) & MASK64 for p in primes[:8]]
    constants = [cube_root(p << 192) & MASK64 for p in primes]
    require(iv[0] == 0x6A09E667F3BCC908 and constants[-1] == 0x6C44198C4A475817, 'SHA-512 constants')
    return [bits(x, 64) for x in iv], [bits(x, 64) for x in constants]


def rotate(word, count):
    return word[count:] + word[:count]


def sigma(net, word, first, second, third, shift=False):
    final = word[third:] + (0,) * third if shift else rotate(word, third)
    return tuple(net.xor(net.xor(a, b), c) for a, b, c in zip(rotate(word, first), rotate(word, second), final))


def majority(net, a, b, c):
    return net.xor(a, net.product(net.xor(a, b), net.xor(a, c)))


def add(net, *words):
    result = words[0]
    for word in words[1:]:
        carry = 0
        output = []
        for bit, (a, b) in enumerate(zip(result, word)):
            output.append(net.xor(net.xor(a, b), carry))
            if bit < 63:
                carry = majority(net, a, b, carry)
        result = tuple(output)
    return result


def compress(net, initial, block, constants):
    require(len(block) == 128, 'SHA-512 block length')
    schedule = [tuple(bit for byte in reversed(block[i:i + 8]) for bit in byte) for i in range(0, 128, 8)]
    a, b, c, d, e, f, g, h = initial
    for t in range(80):
        if t >= 16:
            schedule.append(add(net, schedule[t - 16], sigma(net, schedule[t - 15], 1, 8, 7, True), schedule[t - 7], sigma(net, schedule[t - 2], 19, 61, 6, True)))
        choose = tuple(net.xor(z, net.product(x, net.xor(y, z))) for x, y, z in zip(e, f, g))
        maj = tuple(majority(net, x, y, z) for x, y, z in zip(a, b, c))
        first = add(net, h, sigma(net, e, 14, 18, 41), choose, constants[t], schedule[t])
        second = add(net, sigma(net, a, 28, 34, 39), maj)
        a, b, c, d, e, f, g, h = add(net, first, second), a, b, c, add(net, d, first), e, f, g
    return [add(net, old, new) for old, new in zip(initial, (a, b, c, d, e, f, g, h))]


def public_bytes(data):
    return [bits(byte, 8) for byte in data]


def private_bytes(net, records):
    return [tuple(net.private([(byte >> bit) & 1 for byte in column]) for bit in range(8)) for column in zip(*records)]


def pad_key(key, pad):
    mask = bits(pad, 8)
    head = [tuple(x ^ y for x, y in zip(byte, mask)) for byte in key]
    return head + [mask] * (128 - len(key))


def final_block(data):
    require(len(data) <= 111, 'one tail block expected')
    length = ((128 + len(data)) * 8).to_bytes(16, 'big')
    return data + public_bytes(b'\x80' + bytes(111 - len(data)) + length)


def digest_bytes(words):
    return [word[offset:offset + 8] for word in words for offset in range(56, -1, -8)]


def read_digest(net, words, lane):
    return bytes(sum(((net.value(literal) >> lane) & 1) << i for i, literal in enumerate(byte)) for byte in digest_bytes(words))


def measure():
    chains = [hashlib.sha256(f'pad/chain/{i}'.encode()).digest() for i in range(16)]
    chains[:2] = [bytes(32), bytes([255]) * 32]
    scalars = [1 + int.from_bytes(hashlib.sha256(f'pad/scalar/{i}'.encode()).digest(), 'big') % (ORDER - 1) for i in range(16)]
    scalars[:2] = [1, ORDER - 1]
    scalar_bytes = [x.to_bytes(32, 'big') for x in scalars]
    net = Circuit(len(chains))
    key, scalar = private_bytes(net, chains), private_bytes(net, scalar_bytes)
    iv, constants = sha_constants()
    inner_pad = compress(net, iv, pad_key(key, 0x36), constants)
    outer_pad = compress(net, iv, pad_key(key, 0x5c), constants)
    suffix = INDEX.to_bytes(4, 'big')
    message = public_bytes(b'\x00') + scalar + public_bytes(suffix)
    inner = compress(net, inner_pad, final_block(message), constants)
    output = compress(net, outer_pad, final_block(digest_bytes(inner)), constants)
    for lane, (chain, raw_scalar) in enumerate(zip(chains, scalar_bytes)):
        msg = b'\x00' + raw_scalar + suffix
        ipad = bytes(x ^ 0x36 for x in chain.ljust(128, b'\x00'))
        require(read_digest(net, inner, lane) == hashlib.sha512(ipad + msg).digest(), f'inner digest lane {lane}')
        require(read_digest(net, output, lane) == hmac.digest(chain, msg, 'sha512'), f'HMAC lane {lane}')
    inner_gates, _, inner_inputs = net.live(inner_pad)
    outer_gates, _, outer_inputs = net.live(outer_pad)
    full_gates, full_xor, full_inputs = net.live(output)
    shared = len(inner_gates & outer_gates)
    combined = len(inner_gates | outer_gates)
    require(net.private_inputs == full_inputs == 512 and inner_inputs == outer_inputs == 256, 'private-input accounting')
    require(combined + shared == len(inner_gates) + len(outer_gates), 'gate census')
    width = len(full_gates) + full_inputs
    return {'fixtures': len(chains), 'hardened_index': INDEX, 'inner_pad_and': len(inner_gates), 'outer_pad_and': len(outer_gates), 'shared_pad_and': shared, 'combined_pad_and': combined, 'full_live_and': len(full_gates), 'full_live_xor': full_xor, 'private_input_bits': full_inputs, 'modeled_witness_bits': width, 'turn_1712_margin_bits': LIMIT - width}


def replay(path, expected_digest):
    target = ROOT / path
    digest = hashlib.sha256(target.read_bytes()).hexdigest()
    require(digest == expected_digest, 'repository replay source changed: ' + path)
    run = subprocess.run([sys.executable, str(target)], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
    require(run.returncode == 0, path + '\n' + run.stdout[-3000:].decode(errors='replace'))
    return {'path': path, 'sha256': digest, 'exit': run.returncode}


def archive(row):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    heading = '== Shared SHA-512 key-pad gates in hardened BIP-32 recovery'
    section = (f'\n\n{heading}\n\n'
               f'The two SHA-512 key-pad computations use the same private 32-byte parent chain code. Compiled separately under the same gate rules, the inner pad uses {row["inner_pad_and"]:,} live AND gates and the outer pad uses {row["outer_pad_and"]:,}. Their joint computation uses {row["combined_pad_and"]:,}, with {row["shared_pad_and"]:,} distinct AND gates used by both outputs.\n\n'
               f'For hardened child index 2147483648, the complete four-compression HMAC uses {row["full_live_and"]:,} live AND gates, {row["full_live_xor"]:,} live XOR gates and 512 private input bits. The inner digest stays private. Charging one witness bit per AND and per private input gives {row["modeled_witness_bits"]:,} bits. The Turn 1712 budget of 212,870 bits minus this width equals {row["turn_1712_margin_bits"]:,} bits. This comparison applies to this circuit and the cited opening-cost model.\n\n'
               'Z3 verified the complemented-product, carry and choice identities. All 16 synthetic derivations matched the reference inner digest and the complete HMAC. Turn 1736 supersedes the 204,406-bit estimate for R9.5 from Turn 1727. F36 and F40 remain open pending review of the complete recovery proof, including its serialized bytes and native verifier time.\n').encode('utf-8')
    if heading.encode() in original:
        require(section in original, 'archival section exists with different results')
        return 'verified existing section'
    with tempfile.TemporaryDirectory() as temp_dir:
        fd, filename = tempfile.mkstemp(suffix='.typ', dir=draft.parent)
        candidate = Path(filename)
        try:
            with os.fdopen(fd, 'wb') as out:
                out.write(original + section)
            private_pdf = Path(temp_dir) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(private_pdf)], cwd=ROOT, check=True, timeout=240)
            require(private_pdf.read_bytes().startswith(b'%PDF-'), 'private PDF build')
            require(draft.read_bytes() == original, 'draft changed during verification')
            shutil.copymode(draft, candidate)
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'added after private Typst build'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proofs = prove_cells()
    row = measure()
    replays = [replay('implementation/formal/release_mldsa44_hint_reference_crossover_z3.py', '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c'), replay('implementation/formal/release_sr1h_scalar_range_prefix_deficits_z3.py', '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb')]
    archival = archive(row) if args.archive else 'measurement only'
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'cell_disagreements': proofs, 'measurements': row, 'repository_replays': replays, 'archive': archival, 'serialized_proof_bytes': None, 'full_native_verifier_ms': None, 'public_release_requested': False}, sort_keys=True))


if __name__ == '__main__':
    main()

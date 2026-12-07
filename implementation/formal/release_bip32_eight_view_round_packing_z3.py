"""Measure round-local packing across eight BIP-32 master HMAC evaluations.

All seeds and mask-generator seeds are public test fixtures. Each secret AND
produces one masked bit per directed link per evaluation. Both encodings use
exactly those messages, the same gate order, and an agreed circuit schedule.
Run from the repository root. Pass --archive to update the private draft.
"""
import argparse
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import random
import shutil
import struct
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
MASK = (1 << 64) - 1
SEEDS = tuple(hashlib.sha512(f'Sitoshi eight-view fixture {i}'.encode()).digest() for i in range(8))
MARKER = '// release-bip32-eight-view-round-packing-v1'


def require(test, message):
    if not test:
        raise ValueError(message)


def exclude(statement):
    solver = z3.Solver()
    solver.add(statement)
    require(solver.check() == z3.unsat, 'Z3 failed to exclude a counterexample')


def prove():
    width = z3.Int('live_gates_in_round')
    saved = 8 * ((width + 7) / 8) - width
    exclude(z3.And(width >= 0, z3.Or(saved != (8 - width % 8) % 8, saved < 0, saved > 7)))
    a, b, c, x, y, z, r, s, t = z3.BitVecs('a b c x y z r s t', 8)
    def message(u, v, p, q, mask, next_mask):
        return (u & p) ^ (u & q) ^ (v & p) ^ mask ^ next_mask
    m0 = message(a, b, x, y, r, s)
    m1 = message(b, c, y, z, s, t)
    m2 = message(c, a, z, x, t, r)
    exclude((m0 ^ m1 ^ m2) != ((a ^ b ^ c) & (x ^ y ^ z)))
    octet = z3.BitVec('link_octet', 8)
    bits = [z3.Extract(i, i, octet) for i in range(8)]
    exclude(z3.Concat(*reversed(bits)) != octet)


def replay_prior():
    path = ROOT / 'implementation/formal/release_bip32_sha512_round_sum_z3.py'
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    for line in run.stdout.splitlines():
        if not line.lstrip().startswith('{'):
            continue
        row = json.loads(line)
        if 'fused_round_sum' in row:
            require(row.get('status') == 'passed', 'T2700 status')
            require(row['prefix_pair'] == {'secret_ANDs': 548072, 'AND_depth': 2901}, 'T2700 baseline drift')
            require(row['fused_round_sum'] == {'secret_ANDs': 499085, 'AND_depth': 2903}, 'T2700 fused circuit drift')
            require(row['HMAC_fixtures_per_circuit'] == 8, 'T2700 fixture count')
            return row['ANDs_saved'], row['depth_change']
    raise ValueError('Missing T2700 replay result')


# Public wires are the integer 0 or 255. A private wire carries its depth and
# three XOR shares. Bit i of every share belongs to evaluation i.
def xor(a, b):
    if isinstance(a, int):
        if isinstance(b, int):
            return a ^ b
        return b[0], b[1] ^ a, b[2], b[3]
    if isinstance(b, int):
        return xor(b, a)
    return max(a[0], b[0]), a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]


class Circuit:
    def __init__(self):
        self.rng = random.Random(27000501)
        self.rounds = {}

    def private(self, byte):
        a, b = self.rng.randbytes(2)
        return 0, a, b, byte ^ a ^ b

    def product(self, left, right):
        if isinstance(left, int):
            return right if left else 0
        if isinstance(right, int):
            return left if right else 0
        depth = 1 + max(left[0], right[0])
        a, b, c = left[1:]
        x, y, z = right[1:]
        r, s, t = self.rng.randbytes(3)
        out = ((a & x) ^ (a & y) ^ (b & x) ^ r ^ s,
               (b & y) ^ (b & z) ^ (c & y) ^ s ^ t,
               (c & z) ^ (c & x) ^ (a & z) ^ t ^ r)
        if depth not in self.rounds:
            self.rounds[depth] = (bytearray(), bytearray(), bytearray())
        for link, byte in zip(self.rounds[depth], out):
            link.append(byte)
        return (depth, *out)

    def add(self, a, b):
        carry = 0
        word = []
        for i, (x, y) in enumerate(zip(a, b)):
            partial = xor(x, y)
            word.append(xor(partial, carry))
            if i < 63:
                carry = xor(self.product(x, y), self.product(partial, carry))
        return tuple(word)


def const(value):
    return tuple(255 * ((value >> i) & 1) for i in range(64))


def integer_root(n, power):
    low, high = 0, 1 << ((n.bit_length() + power - 1) // power)
    while high - low > 1:
        mid = (low + high) // 2
        if mid ** power <= n:
            low = mid
        else:
            high = mid
    return low


def parameters():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    iv = [const(math.isqrt(p << 128) & MASK) for p in primes[:8]]
    constants = [const(integer_root(p << 192, 3) & MASK) for p in primes]
    return iv, constants


def sigma(word, a, b, c, shift=False):
    z = word[c:] + ((0,) * c if shift else word[:c])
    return tuple(xor(xor(x, y), w) for x, y, w in zip(word[a:] + word[:a], word[b:] + word[:b], z))


def compress(circuit, state, block, constants):
    add, product = circuit.add, circuit.product
    words = list(block)
    require(len(words) == 16, 'SHA-512 input block length')
    for i in range(16, 80):
        small0 = sigma(words[i - 15], 1, 8, 7, True)
        small1 = sigma(words[i - 2], 19, 61, 6, True)
        words.append(add(add(words[i - 16], small0), add(words[i - 7], small1)))
    a, b, c, d, e, f, g, h = state
    for k, word in zip(constants, words):
        choose = tuple(xor(z, product(x, xor(y, z))) for x, y, z in zip(e, f, g))
        majority = tuple(xor(x, product(xor(x, y), xor(x, z))) for x, y, z in zip(a, b, c))
        t1 = add(add(add(h, sigma(e, 14, 18, 41)), choose), add(k, word))
        t2 = add(sigma(a, 28, 34, 39), majority)
        a, b, c, d, e, f, g, h = add(t1, t2), a, b, c, add(d, t1), e, f, g
    return [add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]


def public_words(data):
    require(len(data) % 8 == 0, 'partial SHA-512 word')
    return [const(int.from_bytes(data[i:i + 8], 'big')) for i in range(0, len(data), 8)]


def evaluate():
    circuit = Circuit()
    iv, constants = parameters()
    key = b'Bitcoin seed'.ljust(128, b'\x00')
    inner, outer = [compress(circuit, iv, public_words(bytes(x ^ pad for x in key)), constants) for pad in (0x36, 0x5c)]
    require(not circuit.rounds, 'public pad generated secret traffic')
    seeds = [struct.unpack('>8Q', seed) for seed in SEEDS]
    secret = []
    for col in zip(*seeds):
        secret.append(tuple(circuit.private(sum(((w >> bit) & 1) << i for i, w in enumerate(col))) for bit in range(64)))
    tail = public_words(b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big'))
    inner_digest = compress(circuit, inner, secret + tail, constants)
    result = compress(circuit, outer, inner_digest + tail, constants)
    for lane, seed in enumerate(SEEDS):
        output = bytearray()
        for word in result:
            value = 0
            for bit, wire in enumerate(word):
                plain = wire if isinstance(wire, int) else wire[1] ^ wire[2] ^ wire[3]
                value |= ((plain >> lane) & 1) << bit
            output.extend(value.to_bytes(8, 'big'))
        require(output == hmac.digest(b'Bitcoin seed', seed, 'sha512'), f'HMAC mismatch in lane {lane}')
    return circuit.rounds


def scalar_frames(link):
    frames = [bytearray((len(link) + 7) // 8) for _ in range(8)]
    for gate, octet in enumerate(link):
        offset, bit = divmod(gate, 8)
        for lane, frame in enumerate(frames):
            frame[offset] |= ((octet >> lane) & 1) << bit
    return frames


def decode_frames(frames, width):
    require(len(frames) == 8 and all(len(f) == (width + 7) // 8 for f in frames), 'scalar frame extent')
    rem = width % 8
    if rem:
        require(all(f[-1] >> rem == 0 for f in frames), 'nonzero scalar padding')
    result = bytearray()
    for group in zip(*frames):
        for bit in range(min(8, width - len(result))):
            result.append(sum(((byte >> bit) & 1) << lane for lane, byte in enumerate(group)))
    return result


def measure(rounds):
    dense = conventional = gates = partial_layers = 0
    receipt = hashlib.sha256()
    require(sorted(rounds) == list(range(1, max(rounds) + 1)), 'missing circuit layer')
    for depth, links in sorted(rounds.items()):
        width = len(links[0])
        require(width > 0 and all(len(link) == width for link in links), 'link width mismatch')
        gates += width
        partial_layers += int(width % 8 != 0)
        receipt.update(struct.pack('>II', depth, width))
        for link in links:
            packed = bytes(link)
            frames = scalar_frames(packed)
            require(decode_frames(frames, width) == packed, 'round-local message mismatch')
            dense += len(packed)
            conventional += sum(map(len, frames))
            receipt.update(packed)
    require(dense == 3 * gates and dense < conventional, 'strict payload improvement gate')
    saved = conventional - dense
    require(3 * partial_layers <= saved <= 21 * partial_layers, 'padding conservation')
    return {'evaluations': 8, 'dependent_AND_layers': len(rounds), 'partially_filled_layers': partial_layers,
            'secret_ANDs_per_evaluation': gates, 'separate_payload_B': conventional,
            'packed_payload_B': dense, 'saved_B_per_eight': saved, 'layered_messages_sha256': receipt.hexdigest()}


def check_public_files():
    folder = ROOT / 'specs/releases'
    seen = set()
    for line in (folder / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        expected, name = line.split(None, 1)
        path = folder / Path(name.strip().lstrip('*')).name
        require(path.suffix == '.pdf' and path.name not in seen, 'invalid release manifest entry')
        require(hashlib.sha256(path.read_bytes()).hexdigest() == expected.lower(), f'release hash mismatch for {path.name}')
        seen.add(path.name)
    require(seen == {p.name for p in folder.glob('*.pdf')} and 'Sitoshi-PQ-BTC-v1.3.pdf' in seen, 'release manifest coverage')
    return len(seen)


def archive(row):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = path.read_bytes()
    section = (f'\n\n{MARKER}\n== Eight BIP-32 master HMAC evaluations in one round-local stream\n\n'
               'Turn 2700 reproduced 548,072 secret AND gates at depth 2,901 for its prefix pair and 499,085 at depth 2,903 for its fused sum. '
               'A separate ripple-carry circuit measured the cost of aligning eight concurrent evaluations to byte boundaries. '
               f'Each evaluation used {row["secret_ANDs_per_evaluation"]:,} secret AND gates across {row["dependent_AND_layers"]:,} layers. '
               f'Packing each evaluation separately used {row["separate_payload_B"]:,} payload bytes across three links. '
               f'Putting the eight bits for each gate and link into one byte used {row["packed_payload_B"]:,} bytes, saving {row["saved_B_per_eight"]:,} bytes across the batch. '
               'Both encodings transmitted the same bits within the same layers. The replay recovered every link message and matched the full HMAC for each of eight public 64-byte seeds. '
               'The count assumes eight simultaneous evaluations of a known circuit and excludes framing, commitments, selective openings and the rest of the SR-1 recovery proof. '
               'The adopted SR-1 proof size and verification charge require a complete proof measurement.\n')
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and section.strip().encode() in original.replace(b'\r\n', b'\n'), 'existing archive disagrees with replay')
        return 'already archived'
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', prefix='.eight-hmac-', delete=False) as source:
        temp = Path(source.name)
    try:
        temp.write_bytes(original + section.encode())
        shutil.copymode(path, temp)
        with tempfile.TemporaryDirectory() as work:
            pdf = Path(work) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private draft compile failed')
        require(path.read_bytes() == original, 'archival draft changed during compilation')
        os.replace(temp, path)
    finally:
        temp.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    prove()
    past = replay_prior()
    require(past == (48987, 2), 'T2700 reported delta')
    row = measure(evaluate())
    require(row == measure(evaluate()), 'fresh deterministic replay disagrees')
    row['public_PDF_hashes_checked'] = check_public_files()
    row['T2700_reproduced'] = True
    row['archive'] = archive(row) if args.archive else 'verification only'
    row['status'] = 'passed'
    print(json.dumps(row, sort_keys=True))


if __name__ == '__main__':
    main()

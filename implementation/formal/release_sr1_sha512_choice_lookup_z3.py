"""Check a carry-free SHA-512 Ch lookup for the SIT-BIP-0501 R4 relation.

Run from any directory. --update-archive installs the verified Typst paragraph
only after historical replay, release hash checks and a private compile succeed.
"""
import argparse
import hashlib
import hmac
import itertools
import json
import math
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MASK = (1 << 64) - 1
WIDTH = 6
TRIPLES = list(itertools.product(range(2), repeat=3))
TITLE = '== SHA-512 choice lookup for the SR-1 master-HMAC circuit'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def choice(e, f, g):
    return g ^ (e & (f ^ g))


def affine_bound():
    # An additive index has an arbitrary constant plus a*e+b*f+c*g.
    # Its inclusive span on the Boolean cube is 1+|a|+|b|+|c|.
    # A shared index may alias two inputs exactly when their output agrees.
    weights = z3.Ints('weight_e weight_f weight_g')
    scores = [sum(w * v for w, v in zip(weights, t)) for t in TRIPLES]
    solver = z3.Solver()
    for i, j in itertools.combinations(range(8), 2):
        if choice(*TRIPLES[i]) != choice(*TRIPLES[j]):
            solver.add(scores[i] != scores[j])
    span = 1 + sum(z3.If(w >= 0, w, -w) for w in weights)
    solver.push()
    solver.add(span <= 6)
    lower = solver.check()
    solver.pop()
    solver.add(*(w == v for w, v in zip(weights, (1, 2, 3))), span == 7)
    witness = solver.check()
    check(lower == z3.unsat and witness == z3.sat, 'affine index span')
    return {'span_at_most_six': str(lower), 'specified_span_seven': str(witness)}


class ChoiceTable:
    def __init__(self, radix, g_weight):
        digits = [None] * radix
        for e, f, g in TRIPLES:
            i = e + 2 * f + g_weight * g
            value = choice(e, f, g)
            check(0 <= i < radix and digits[i] in (None, value), 'choice alias')
            digits[i] = value
        check(None not in digits, 'unpopulated digit')
        self.g_weight = g_weight
        self.spread = [sum(((v >> j) & 1) * radix**j for j in range(WIDTH)) for v in range(1 << WIDTH)]
        table = bytes([0])
        for j in range(WIDTH):
            table = b''.join(bytes(x | (bit << j) for x in table) for bit in digits)
        self.table = table

    def chunk(self, e, f, g):
        key = self.spread[e] + 2 * self.spread[f] + self.g_weight * self.spread[g]
        return self.table[key]

    def word(self, e, f, g):
        result = 0
        for shift in range(0, 64, WIDTH):
            parts = [(value >> shift) & 63 for value in (e, f, g)]
            result |= self.chunk(*parts) << shift
        return result

    def receipt(self):
        length = len(self.table)
        return {'rows': length, 'padded_rows': 1 << (length - 1).bit_length(),
                'serialized_u8_output_bytes': length, 'output_column_sha256': hashlib.sha256(self.table).hexdigest()}


def sha_constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    iv = [math.isqrt(p << 128) & MASK for p in primes[:8]]
    constants = []
    for p in primes:
        target = p << 192
        lo, hi = 0, 1 << ((target.bit_length() + 2) // 3)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid**3 <= target:
                lo = mid
            else:
                hi = mid
        constants.append(lo & MASK)
    return iv, constants


def rotate(value, shift):
    return ((value >> shift) | (value << (64 - shift))) & MASK


def compress(state, block, constants, choose):
    check(len(block) == 128, 'invalid SHA-512 block')
    words = [int.from_bytes(block[i:i+8], 'big') for i in range(0, 128, 8)]
    for i in range(16, 80):
        x, y = words[i-15], words[i-2]
        s0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
        s1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
        words.append((s0 + words[i-16] + s1 + words[i-7]) & MASK)
    a, b, c, d, e, f, g, h = state
    for k, word in zip(constants, words):
        ch = choose(e, f, g)
        check(ch == choice(e, f, g), 'round choice mismatch')
        t1 = (h + (rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)) + ch + k + word) & MASK
        t2 = (rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)) + ((a & b) ^ (a & c) ^ (b & c))
        a, b, c, d, e, f, g, h = (t1+t2) & MASK, a, b, c, (d+t1) & MASK, e, f, g
    return [(u + v) & MASK for u, v in zip(state, (a, b, c, d, e, f, g, h))]


def master_digest_replay(tables):
    iv, constants = sha_constants()
    key = b'Bitcoin seed'.ljust(128, b'\0')
    inner, outer = [compress(iv, bytes(b ^ pad for b in key), constants, choice) for pad in (0x36, 0x5c)]
    # Each tail follows one 128-byte pad block and contains a 64-byte payload.
    suffix = b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big')
    seeds = [bytes(64), bytes([255])*64, bytes(range(64))]
    seeds += [hashlib.sha512(b'Sitoshi SR1 choice fixture' + bytes([i])).digest() for i in range(29)]
    for seed in seeds:
        expected = hmac.digest(b'Bitcoin seed', seed, 'sha512')
        for table in tables:
            value = seed
            for midstate in (inner, outer):
                result = compress(midstate, value + suffix, constants, table.word)
                value = b''.join(word.to_bytes(8, 'big') for word in result)
            check(value == expected, 'BIP-32 master HMAC mismatch')
    return len(seeds)


def historical_replay():
    path = ROOT / 'implementation/formal/release_pq_frame_overhead_z3.py'
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True)
    # Find the published metric in the JSON output even if a tool emits a preamble.
    decoder = json.JSONDecoder()
    for i, char in enumerate(run.stdout):
        if char != '{':
            continue
        try:
            obj, _ = decoder.raw_decode(run.stdout[i:])
        except ValueError:
            continue
        row = obj.get('SQIsign-p324-3')
        if isinstance(row, dict):
            check((row['verified_frame_bytes'], row['turn_938_count'], row['turn_938_unused_bytes']) == (286, 28, 184), 'SQIsign frame replay drift')
            return {'verified_frame_bytes': 286, 'turn_938_count': 28, 'turn_938_unused_bytes': 184}
    raise ValueError('historical frame result missing')


def check_release():
    folder = ROOT / 'specs/releases'
    name = 'Sitoshi-PQ-BTC-v0.7.pdf'
    digest = hashlib.sha256((folder / name).read_bytes()).hexdigest()
    expected = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
    check(digest == expected, 'public v0.7 digest changed')
    entries = [line.split() for line in (folder / 'SHA256SUMS.txt').read_text().splitlines()]
    check(any(len(p) == 2 and p[0] == digest and Path(p[1].lstrip('*')).name == name for p in entries), 'missing v0.7 manifest entry')
    return digest


def archive(report):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    small, plain = report['radix7'], report['radix8']
    section = f'''{TITLE}

SHA-512 selects each output bit from $f$ or $g$ using selector $e$. The per-bit index $e + 2 f + 3 g$ takes seven values. Its only shared index, 3, selects output 1 in both cases. Packing six such indices in base seven gives {small['rows']:,} fixed rows, or {small['padded_rows']:,} after power-of-two padding. Direct base-eight indexing gives {plain['rows']:,} rows. Both tables take eleven chunk lookups per 64-bit choice word. The comparison assumes Boolean input bits and a separately padded choice table. It excludes input spreading, lookup arguments and other SHA-512 operations.

Z3 ruled out an integer affine digit index spanning six or fewer consecutive values. Exhaustive comparison covered {report['chunk_triples']:,} chunk triples, and both tables reproduced the BIP-32 master HMAC on {report['seed_count']} public 64-byte seeds. An integrated prover must still measure whether this table reduces proof bytes or verification time. Turn 1093 measured 3,069,318 bytes and 298.068285 ms median verification for the master-HMAC proof with a public payment context. Turn 1074 measured 3,272,776 bytes for the funded-spend proof.

For SIT-BIP-0304, Turn 1094 measured 17.818662 microseconds per cached Falcon reference and 37.730209 microseconds for stock verification on replay, after key lookup. Turn 1095 proved preservation of the older validator's disclosure table across every accepted input under shared 0xc2 validation. Whole-block work and independent Red-Team clearance remain open at Turn 1095.
'''
    normalized = text.replace('\r\n', '\n')
    if TITLE in normalized:
        check(normalized.count(TITLE) == 1 and section in normalized, 'different archival entry already present')
        candidate = original
    else:
        addition = '\n\n' + section
        if b'\r\n' in original:
            addition = addition.replace('\n', '\r\n')
        candidate = original + addition.encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as fh:
        tmp = Path(fh.name)
        fh.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as out:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(tmp), str(Path(out) / 'check.pdf')], cwd=ROOT, check=True)
        check(DRAFT.read_bytes() == original, 'draft changed during compile')
        if candidate != original:
            os.chmod(tmp, stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(tmp, DRAFT)
    finally:
        tmp.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    result = {'affine_index': affine_bound(), 'z3_version': z3.get_version_string()}
    small, plain = ChoiceTable(7, 3), ChoiceTable(8, 4)
    for e, f, g in itertools.product(range(64), repeat=3):
        check(small.chunk(e, f, g) == plain.chunk(e, f, g) == choice(e, f, g), 'chunk disagreement')
    result.update(radix7=small.receipt(), radix8=plain.receipt(), chunk_triples=64**3,
                  seed_count=master_digest_replay((small, plain)))
    check(result['radix7']['padded_rows'] * 2 == result['radix8']['padded_rows'], 'padded height target')
    result['historical_sqisign_frame'] = historical_replay()
    result['public_v07_sha256'] = check_release()
    if args.update_archive:
        result['compile_checked_draft_sha256'] = archive(result)
    result['scope'] = 'Standalone fixed choice table and exact HMAC replay. Integrated lookup costs, proof size and soundness remain open.'
    print(json.dumps(dict(result, status='PASS'), sort_keys=True))


if __name__ == '__main__':
    main()

"""Count private AND gates for a fixed public BIP-32 HMAC statement; certify its tail check."""
import argparse
import hashlib
import hmac
import json
import math
import os
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
MASK = (1 << 64) - 1
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARK = '// release-sr1h-public-digest-tail-v1'
REPLAYS = (
    'implementation/formal/release_mldsa44_hint_reference_crossover_z3.py',
    'implementation/formal/release_sr1h_scalar_range_prefix_deficits_z3.py',
)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def tail_certificate():
    word = z3.BitVecSort(64)
    start = [z3.BitVec('start_%d' % i, 64) for i in range(8)]
    target = [z3.BitVec('target_%d' % i, 64) for i in range(8)]
    direct, cut = start, start
    guards = []
    for i in range(4):
        # The same round and schedule word apply on both sides. Allow arbitrary
        # word functions, so the certificate also covers every SHA-512 instance.
        fa = z3.Function('a_%d' % i, *([word] * 9))
        fe = z3.Function('e_%d' % i, *([word] * 9))
        a, e = target[3 - i], target[7 - i]
        guards.extend([fa(*cut) == a, fe(*cut) == e])
        direct = [fa(*direct), *direct[:3], fe(*direct), *direct[4:7]]
        cut = [a, *cut[:3], e, *cut[4:7]]
    ordinary = z3.And(*[x == y for x, y in zip(direct, target)])
    solver = z3.Solver()
    solver.add(z3.Xor(ordinary, z3.And(*guards)))
    require(solver.check() == z3.unsat, 'tail equivalence failed')
    for i in range(len(guards)):
        solver = z3.Solver()
        solver.add(z3.Not(ordinary), *(guards[:i] + guards[i + 1:]))
        require(solver.check() == z3.sat, 'missing guard was redundant in round model')
    return {'acceptance_disagreement': 'unsat', 'single_guard_omissions_sat': 8,
            'solver': z3.get_version_string()}


# A wire carries its fixture value in bit 0. Bit 1 marks a private wire.
# Constant folding consults a wire value only when the wire is public.
# Count the emitted gates before any common-subexpression optimization.
def xor(x, y):
    return ((x ^ y) & 1) | ((x | y) & 2)


class Circuit:
    def __init__(self):
        self.ands = 0

    def product(self, x, y):
        if x < 2:
            return y if x else 0
        if y < 2:
            return x if y else 0
        self.ands += 1
        return 2 | (x & y & 1)

    def add(self, left, right):
        carry, result = 0, []
        for i, (x, y) in enumerate(zip(left, right)):
            p = xor(x, y)
            result.append(xor(p, carry))
            if i < 63:
                carry = xor(x, self.product(p, xor(x, carry)))
        return result

    def total(self, first, *others):
        for item in others:
            first = self.add(first, item)
        return first

    def choose(self, e, f, g):
        return [xor(z, self.product(x, xor(y, z))) for x, y, z in zip(e, f, g)]

    def majority(self, a, b, c):
        return [xor(x, self.product(xor(x, y), xor(x, z))) for x, y, z in zip(a, b, c)]


def bits(value, private_mask=0):
    return [((value >> i) & 1) | (((private_mask >> i) & 1) << 1) for i in range(64)]


def value(word):
    return sum((b & 1) << i for i, b in enumerate(word))


def sigma(word, p, q, r, shift=False):
    return [xor(xor(word[(i + p) % 64], word[(i + q) % 64]),
                0 if shift and i + r >= 64 else word[(i + r) % 64]) for i in range(64)]


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


PRIMES = [p for p in range(2, 410) if all(p % d for d in range(2, math.isqrt(p) + 1))][:80]
IV = [bits(math.isqrt(p << 128) & MASK) for p in PRIMES[:8]]
K = [bits(cube_root(p << 192) & MASK) for p in PRIMES]


def block_words(data, private=None):
    private = bytes(128) if private is None else private
    require(len(data) == len(private) == 128, 'bad block size')
    return [bits(int.from_bytes(data[i:i + 8], 'big'), int.from_bytes(private[i:i + 8], 'big'))
            for i in range(0, 128, 8)]


def rounds(circuit, initial, block, target=None):
    schedule = list(block)
    for i in range(16, 80):
        schedule.append(circuit.total(schedule[i - 16], sigma(schedule[i - 15], 1, 8, 7, True),
                                      schedule[i - 7], sigma(schedule[i - 2], 19, 61, 6, True)))
    state, guards = initial, []
    for i, (k, w) in enumerate(zip(K, schedule)):
        a, b, c, d, e, f, g, h = state
        t1 = circuit.total(h, sigma(e, 14, 18, 41), circuit.choose(e, f, g), k, w)
        t2 = circuit.add(sigma(a, 28, 34, 39), circuit.majority(a, b, c))
        na, ne = circuit.add(t1, t2), circuit.add(d, t1)
        if target is not None and i >= 76:
            expected_a, expected_e = target[79 - i], target[83 - i]
            # Each comparison represents 64 bitwise affine public-output constraints.
            # Evaluate every guard before deciding acceptance.
            guards.extend([value(na) == expected_a, value(ne) == expected_e])
            na, ne = bits(expected_a), bits(expected_e)
        state = [na, a, b, c, ne, e, f, g]
    return state, guards


def compress(circuit, initial, block):
    state, _ = rounds(circuit, initial, block)
    return [circuit.add(x, y) for x, y in zip(initial, state)]


def suffix(message):
    require(len(message) <= 111, 'unexpected second-block length')
    return message + b'\x80' + bytes(111 - len(message)) + (8 * (128 + len(message))).to_bytes(16, 'big')


def check_fixture(index):
    label = b'Sitoshi SR1H public-digest tail/' + index.to_bytes(4, 'big')
    key = hashlib.sha256(label + b'/chain').digest()
    order = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
    scalar = 1 + int.from_bytes(hashlib.sha256(label + b'/scalar').digest(), 'big') % (order - 1)
    msg = b'\x00' + scalar.to_bytes(32, 'big') + (0x80000000 + index).to_bytes(4, 'big')
    digest = hmac.digest(key, msg, 'sha512')
    common = Circuit()
    padded_key = key.ljust(128, b'\x00')
    inner_iv, outer_iv = [compress(common, IV, block_words(bytes(x ^ pad for x in padded_key)))
                          for pad in (0x36, 0x5c)]
    require(common.ands == 0, 'public setup incurred private work')
    inner = compress(common, inner_iv, block_words(suffix(msg), b'\x00' + b'\xff' * 32 + bytes(95)))
    block = inner + block_words(suffix(bytes(64)))[8:]
    output = [int.from_bytes(digest[i:i + 8], 'big') for i in range(0, 64, 8)]
    target = [(y - value(iv)) & MASK for y, iv in zip(output, outer_iv)]
    direct, cut = Circuit(), Circuit()
    final, _ = rounds(direct, outer_iv, block)
    actual = [value(w) for w in final]
    require(actual == target, 'forward circuit disagrees with Python HMAC')
    _, guards = rounds(cut, outer_iv, block, target)
    require(len(guards) == 8 and all(guards), 'guarded circuit rejected a valid HMAC')
    wrong = list(output)
    wrong[index] ^= 1 << ((index * 9) % 64)
    wrong_target = [(y - value(iv)) & MASK for y, iv in zip(wrong, outer_iv)]
    _, bad_guards = rounds(Circuit(), outer_iv, block, wrong_target)
    require(actual != wrong_target and not all(bad_guards), 'altered digest accepted')
    return {'fixture': index, 'forward_private_and': common.ands + direct.ands,
            'guarded_private_and': common.ands + cut.ands, 'saved': direct.ands - cut.ands}


def replay(relative):
    path = ROOT / relative
    proc = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, timeout=150)
    require(proc.returncode == 0, relative + ' failed: ' + (proc.stdout + proc.stderr)[-1800:].decode(errors='replace'))
    return {'path': relative, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'exit': 0}


def stage_draft(rows):
    def span(key):
        vals = [r[key] for r in rows]
        return f'{min(vals):,} to {max(vals):,}' if min(vals) != max(vals) else f'{vals[0]:,}'
    section = (f'{MARK}\n== SR-1H with an independently bound public parent chain code\n\n'
               'For eight synthetic hardened BIP-32 derivations, the parent scalar and inner HMAC digest stayed private. '
               f'The forward circuit used {span("forward_private_and")} private AND gates. '
               f'Checking the eight public output words during the final four SHA-512 rounds used {span("guarded_private_and")} gates. '
               f'The paired saving was {span("saved")} gates per derivation. Both counts use the same ripple adders, treat XOR as free, and exclude 512 affine output-bit comparisons. '
               'The independent HMAC implementation agreed on all eight digests. Both circuits rejected a changed bit in each of the eight digest-word positions. '
               'Z3 proved that the eight guarded equalities accept exactly the conventional final state for arbitrary starting words and shared round functions. '
               'This specialization requires a verifier that derives the circuit from the public statement and independently authenticates the parent chain code. '
               'R9.5 keeps that chain code private. Serialized proof size, soundness of the complete payment proof and full-verifier CPU remain open.\n')
    before = DRAFT.read_bytes()
    newline = b'\r\n' if b'\r\n' in before else b'\n'
    addition = section.encode().replace(b'\n', newline)
    if MARK.encode() in before:
        require(before.count(MARK.encode()) == 1 and addition in before, 'existing draft section differs')
        candidate = before
    else:
        candidate = before + newline * 2 + addition
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as work:
        # Keep the source beside the archival Typst file for relative imports.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            staged = Path(out.name)
        try:
            staged.write_bytes(candidate)
            pdf = Path(work) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], cwd=ROOT, check=True, timeout=120)
            with pdf.open('rb') as rendered:
                require(rendered.read(5) == b'%PDF-', 'private Typst output missing PDF header')
            require(DRAFT.read_bytes() == before, 'archival draft changed during build')
            if candidate != before:
                staged.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
                os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return {'private_typst_build': 'PASS', 'section': 'added' if candidate != before else 'already present'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    formal = tail_certificate()
    rows = [check_fixture(i) for i in range(8)]
    require(all(r['saved'] > 0 for r in rows), 'no consistent private AND saving: ' + json.dumps(rows))
    result = {'certificate': formal, 'rows': rows, 'hmac_matches': 8, 'rejected_digest_mutations': 8,
              'output_bit_equalities_per_circuit': 512, 'repository_replays': [replay(p) for p in REPLAYS],
              'serialized_proof_bytes': None, 'full_verifier_ms': None, 'public_release_requested': False}
    if args.update_draft:
        result['archive'] = stage_draft(rows)
    print(json.dumps(dict(result, status='PASS'), sort_keys=True))


if __name__ == '__main__':
    main()

"""Compare two serialized carry corrections with deterministic authenticated-wire fixtures.

Run from any directory. Pass --archive to update the release-editor draft after
both repository replays and a private Typst build. The fixture supplies correlated
masks directly. It does not implement VOLE, a Fiat-Shamir proof, or wallet recovery.
"""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
REPLAYS = (
    'implementation/formal/release_mldsa44_hint_reference_crossover_z3.py',
    'implementation/formal/release_sr1h_scalar_range_prefix_deficits_z3.py',
)
MASK = (1 << 128) - 1
MOD = (1 << 128) | 0x87
START = '// BEGIN SR1H SERIALIZED CARRY CORRECTION'
END = '// END SR1H SERIALIZED CARRY CORRECTION'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def field_sample(label):
    return int.from_bytes(hashlib.shake_256(label.encode('ascii')).digest(16), 'little')


def mul(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        b >>= 1
        a = ((a << 1) & MASK) ^ (0x87 if a >> 127 else 0)
    return product


def vmul(a, b):
    # Independent verifier implementation: multiply first, then divide by MOD.
    product = 0
    while b:
        low = b & -b
        product ^= a << (low.bit_length() - 1)
        b ^= low
    while product.bit_length() > 128:
        product ^= MOD << (product.bit_length() - 129)
    return product


def vpower(a, n):
    out = 1
    while n:
        if n & 1:
            out = vmul(out, a)
        a = vmul(a, a)
        n >>= 1
    return out


# Wire numbers 0..7 are operands, 8..10 the incoming carry (little endian),
# and 11..14 the four claimed sum bits. A literal is (wire, complement, weight).
def sides(degree):
    if degree == 8:
        return ([(i, 0, 1) for i in range(8)] + [(8 + i, 0, 1 << i) for i in range(3)],
                [(11 + i, 0, 1 << i) for i in range(4)])
    # Moving complemented bits across the equality puts at most 15 on either side.
    # Expanding both integer sums cancels six on each side.
    return ([(i, 0, 1) for i in range(3)] + [(9, 0, 2), (12, 1, 2), (10, 0, 4), (13, 1, 4)],
            [(i, 1, 1) for i in range(3, 8)] + [(8, 1, 1), (11, 0, 1), (14, 0, 8)])


def residual_terms(degree):
    # In characteristic two, bit j of a Boolean weighted sum is the
    # coefficient of t^(2^j) in the product of (1 + literal * t^weight).
    terms = [[] for _ in range(4)]
    for side in sides(degree):
        for size in range(1, len(side) + 1):
            for group in itertools.combinations(side, size):
                weight = sum(item[2] for item in group)
                if weight in (1, 2, 4, 8):
                    terms[weight.bit_length() - 1].append(tuple((i, c) for i, c, _ in group))
    require(max(len(term) for row in terms for term in row) == degree, 'unexpected polynomial degree')
    return terms


def certify(terms):
    bits = [z3.Bool('carry_wire_%d' % i) for i in range(15)]
    def word(start, count):
        return sum(z3.If(bits[start + i], 1 << i, 0) for i in range(count))
    expected = sum(z3.If(x, 1, 0) for x in bits[:8]) + word(8, 3) == word(11, 4)
    residuals = []
    for row in terms:
        parts = [z3.And(*[z3.Not(bits[i]) if c else bits[i] for i, c in term]) for term in row]
        while len(parts) > 1:
            parts = [z3.Xor(parts[i], parts[i + 1]) if i + 1 < len(parts) else parts[i]
                     for i in range(0, len(parts), 2)]
        residuals.append(parts[0])
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(z3.And(*[z3.Not(x) for x in residuals]) != expected)
    result = solver.check()
    require(result == z3.unsat, 'carry equivalence: ' + str(result))
    return str(result)


def fixture(arity, bad=False):
    prefix = 'sitoshi/carry-fold/fixture/%d/' % arity
    src = field_sample(prefix + 'inputs')
    operands = [(src >> i) & 1 if i < arity else 0 for i in range(8)]
    incoming = (src >> 8) % arity
    total = sum(operands) + incoming
    bits = operands + [(incoming >> i) & 1 for i in range(3)] + [(total >> i) & 1 for i in range(4)]
    if bad:
        bits[12] ^= 1
    active_carry_bits = (arity - 1).bit_length()
    public_zero = set(range(arity, 8)) | set(range(8 + active_carry_bits, 11)) | set(range(12 + active_carry_bits, 15))
    require(all(bits[i] == 0 for i in public_zero), 'invalid zero extension')
    tags = [0 if i in public_zero else field_sample(prefix + 'tag/%d' % i) for i in range(15)]
    return bits, tags


def coefficients(degree, terms, rows, statement):
    # Substitute tag + X * bit, and homogenize every term to the profile degree.
    # The coefficient of X^degree is the weighted Boolean residual.
    accum = [0] * (degree + 1)
    for index, (bits, tags) in enumerate(rows):
        products = {(): (1,)}
        def expand(term):
            if term not in products:
                prev = expand(term[:-1])
                wire, complement = term[-1]
                poly = [mul(x, tags[wire]) for x in prev] + [0]
                if bits[wire] ^ complement:
                    for j, value in enumerate(prev):
                        poly[j + 1] ^= value
                products[term] = tuple(poly)
            return products[term]
        for j, monomials in enumerate(terms):
            poly = [0] * (degree + 1)
            for term in monomials:
                for k, value in enumerate(expand(term), degree - len(term)):
                    poly[k] ^= value
            weight = field_sample('%s/%d/%d/%d' % (statement, degree, index, j))
            for k, value in enumerate(poly):
                accum[k] ^= mul(weight, value)
    return accum


def verifier_digits(side, wires):
    # Evaluate by a generating-function recurrence. The verifier never loads the
    # prover's enumerated monomials, Boolean inputs, tags, or mask coefficients.
    coeff = [1] + [0] * 8
    for i, complement, weight in side:
        literal = wires[i] ^ complement
        for pos in range(8, weight - 1, -1):
            coeff[pos] ^= vmul(coeff[pos - weight], literal)
    return [coeff[i] for i in (1, 2, 4, 8)]


def verify(wire, degree, opened_rows, statement, delta, mask_at_delta):
    if len(wire) != 16 * degree or not delta:
        return False
    inv = vpower(delta, (1 << 128) - 2)
    require(vmul(delta, inv) == 1, 'field inversion failed')
    total = 0
    left, right = sides(degree)
    for index, row in enumerate(opened_rows):
        normalized = [vmul(q, inv) for q in row]
        lhs, rhs = verifier_digits(left, normalized), verifier_digits(right, normalized)
        for j in range(4):
            weight = field_sample('%s/%d/%d/%d' % (statement, degree, index, j))
            total ^= vmul(weight, lhs[j] ^ rhs[j])
    evaluation = 0
    for offset in range(len(wire) - 16, -1, -16):
        evaluation = vmul(evaluation, delta) ^ int.from_bytes(wire[offset:offset + 16], 'little')
    return evaluation == mask_at_delta ^ vmul(total, vpower(delta, degree))


def exercise(degree):
    terms = residual_terms(degree)
    certificate = certify(terms)
    statement = 'synthetic-payment-A'
    delta = field_sample('sitoshi/carry-fold/verifier-challenge')
    require(delta > 1, 'degenerate fixture challenge')
    def prepare(false_claim):
        rows = [fixture(k, bad=false_claim and k == 7) for k in range(2, 9)]
        coeff = coefficients(degree, terms, rows, statement)
        require(bool(coeff[-1]) == false_claim, 'unexpected leading coefficient')
        # Fresh deterministic pads for each fixture. A production implementation
        # would need to realize this correlation and authenticate all wires.
        pads = [field_sample('pad/%d/%d/%d' % (degree, false_claim, i)) for i in range(degree)]
        mask_at_delta = 0
        for pad in reversed(pads):
            mask_at_delta = vmul(mask_at_delta, delta) ^ pad
        payload = b''.join((coeff[i] ^ pads[i]).to_bytes(16, 'little') for i in range(degree))
        opened = [[tag ^ (delta if bit else 0) for tag, bit in zip(tags, bits)] for bits, tags in rows]
        return payload, opened, mask_at_delta
    wire, rows, mask = prepare(False)
    require(verify(wire, degree, rows, statement, delta, mask), 'valid batch rejected')
    require(not verify(wire, degree, rows, 'synthetic-payment-B', delta, mask), 'changed statement accepted')
    for pos in range(0, len(wire), 16):
        corrupt = bytearray(wire)
        corrupt[pos] ^= 1
        require(not verify(corrupt, degree, rows, statement, delta, mask), 'damaged field element accepted')
    for malformed in (wire[:-1], wire + bytes(1)):
        require(not verify(malformed, degree, rows, statement, delta, mask), 'invalid length accepted')
    false_wire, false_rows, false_mask = prepare(True)
    require(not verify(false_wire, degree, false_rows, statement, delta, false_mask), 'fresh false carry accepted')
    return {'degree': degree, 'equivalence_disagreement': certificate, 'correction_bytes': len(wire),
            'wire_sha256': hashlib.sha256(wire).hexdigest(), 'damaged_elements_rejected': degree,
            'fresh_false_carry_rejected': True, 'changed_fixture_statement_rejected': True}


def replay():
    records = []
    for rel in REPLAYS:
        digest = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
        proc = subprocess.run([sys.executable, rel], cwd=ROOT, capture_output=True, timeout=90)
        if proc.returncode:
            sys.stderr.buffer.write((proc.stdout + proc.stderr)[-4000:])
            raise RuntimeError('repository replay failed: ' + rel)
        records.append({'path': rel, 'sha256': digest, 'exit': proc.returncode})
    return records


def archive(results):
    small, large = [row['correction_bytes'] for row in results]
    section = '\n'.join([START, '== Serialized correction for SR-1H carry checks',
        f'One batch covering addition arities 2 through 8 used {small} correction bytes with degree-four equations and {large} with degree-eight equations. Both used 128-bit field elements. The byte counts cover only the masked polynomial coefficients sent for the batch.',
        'Z3 checked both Boolean relations against integer addition. An independent field evaluator accepted both valid encodings. Each profile rejected a fresh correction for a false carry and a replay under a different synthetic statement.',
        'The test supplies authenticated-wire correlations and one-time masks as deterministic fixtures. F36 remains open for their construction, the complete serialized payment proof and native verification time.', END])
    old = DRAFT.read_bytes()
    src = old.decode('utf-8')
    if START in src or END in src:
        require(src.count(START) == src.count(END) == 1 and section in src, 'archive entry differs; reconcile before editing')
        return 'existing identical entry'
    updated = old + ('\n\n' + section + '\n').encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
        handle.write(updated)
    try:
        with tempfile.TemporaryDirectory() as work:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(work) / 'private.pdf')], cwd=ROOT, check=True, timeout=120)
        shutil.copymode(DRAFT, candidate)
        require(DRAFT.read_bytes() == old, 'draft changed during private compile')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'added after private compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    results = [exercise(d) for d in (4, 8)]
    records = replay()
    publication = archive(results) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'arities': list(range(2, 9)),
                      'profiles': results, 'repository_replays': records, 'archive': publication,
                      'serialized_payment_proof_bytes': None, 'full_native_verifier_ms': None,
                      'public_release_requested': False}, sort_keys=True))


if __name__ == '__main__':
    main()

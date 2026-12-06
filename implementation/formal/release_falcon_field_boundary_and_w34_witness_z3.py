"""Check the Falcon encoding boundary and the integer witness for the W3.4 receipt."""
import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARKER = '// release-editor: falcon-field-boundary-and-w34-witness-v1'


def check(label, constraints, expected):
    solver = z3.Solver()
    solver.set(timeout=60000)
    solver.add(*constraints)
    actual = solver.check()
    if actual != expected:
        detail = solver.model() if actual == z3.sat else solver.reason_unknown() if actual == z3.unknown else actual
        raise RuntimeError(f'{label}: expected {expected}, got {actual}: {detail}')
    return str(actual)


def shortest_payload(coefficients):
    if len(coefficients) != 512 or any(abs(c) > 2047 for c in coefficients):
        raise ValueError('Invalid coefficient vector for the Falcon-512 compressed format')
    bits = []
    for coefficient in coefficients:
        magnitude = abs(coefficient)
        first_octet = (128 if coefficient < 0 else 0) | (magnitude & 127)
        bits.extend((format(first_octet, '08b'), '0' * (magnitude >> 7), '1'))
    stream = ''.join(bits)
    stream += '0' * (-len(stream) % 8)
    return bytes(int(stream[i:i + 8], 2) for i in range(0, len(stream), 8))


def falcon_boundary():
    # The shortest form includes one header byte and a 40-byte nonce.
    # Every coefficient adds eight sign/low bits, a unary terminator and q zeros.
    zeros = z3.Int('total_unary_zeros')
    domain = [zeros >= 0, zeros <= 512 * (2047 // 128)]
    field_bytes = 41 + (512 * 9 + zeros + 7) / 8
    results = {}
    for label, by_length, by_count in (
        ('short', field_bytes < 666, zeros <= 384),
        ('exact', field_bytes == 666, z3.And(zeros >= 385, zeros <= 392)),
        ('over', field_bytes > 666, zeros >= 393),
    ):
        results[label] = check(label, domain + [by_length != by_count], z3.unsat)
    controls = {}
    for count, expected in ((384, 665), (385, 666), (392, 666), (393, 667)):
        # Construct a byte stream independently of the solver's length expression.
        coefficients = [-128 if i % 2 else 128 for i in range(count)] + [0] * (512 - count)
        actual = 41 + len(shortest_payload(coefficients))
        if actual != expected:
            raise RuntimeError(f'{count} unary zeros encoded in {actual} field bytes')
        controls[count] = actual
    return {'classification_counterexamples': results, 'field_bytes_by_zero_count': controls,
            'scope': 'Synthetic coefficient encodings check serialization boundaries. Turn 1949 supplies the signed-payment observations.'}


def w34_witness():
    charges = (3256, 1446, 7859)
    references = (1024, 2306, 496)
    budget = 810000
    counts = z3.Ints('mldsa falcon slh')
    witness = (239, 22, 0)
    reported_max = Fraction(286831, 1180672)
    spent = sum(n * c for n, c in zip(witness, charges))
    def score(row):
        return sum(Fraction(n, h) for n, h in zip(row, references))
    earlier_mix = (248, 1, 0)
    if spent != 809996 or score(witness) != reported_max or score(earlier_mix) >= reported_max:
        raise RuntimeError('The proposed editorial correction disagrees with the exact receipt')
    # Integer cross multiplication keeps every query independent of rounded ratios.
    from math import lcm
    scale = lcm(*references)
    target = reported_max * scale
    if target.denominator != 1:
        raise RuntimeError('Work scale does not represent the receipt exactly')
    work = sum(n * (scale // h) for n, h in zip(counts, references))
    allowed = [n >= 0 for n in counts] + [sum(n * c for n, c in zip(counts, charges)) <= budget]
    same = [n == v for n, v in zip(counts, witness)]
    checks = {
        'stated_mix_attains_receipt': check('attainment', allowed + same + [work == int(target)], z3.sat),
        'strictly_better_mix': check('maximum', allowed + [work > int(target)], z3.unsat),
        'different_mix_at_maximum': check('uniqueness', allowed + [work == int(target), z3.Not(z3.And(*same))], z3.unsat),
    }
    return {'counts_mldsa_falcon_slh': witness, 'charged_wu': spent, 'unused_wu': budget - spent,
            'reference_blocks': str(reported_max), 'earlier_mix_reference_blocks': str(score(earlier_mix)),
            'checks': checks, 'scope': 'Additive W3.3 signature charges and archived reference counts. Transaction framing and elapsed CPU time are outside this model.'}


def record(falcon, work):
    sizes = falcon['field_bytes_by_zero_count']
    ml, fn, slh = work['counts_mldsa_falcon_slh']
    section = f'''{MARKER}
== Falcon payment encoding and the W3.4 work certificate

Turn 1949 converted 256 stock Falcon-512 payments in each direction. All 512 converted signatures verified under the original receiving keys and all 512 changed payment digests failed verification. The sample contained no oversize signature. Falcon remains under review.

For a compressed Falcon-512 coefficient vector, count the unary zero bits across all 512 coefficients. Each coefficient also uses eight sign and low-magnitude bits and one unary terminator. Including the header and 40-byte nonce, the shortest encoding occupies {sizes[384]} bytes at 384 unary zeros, {sizes[385]} bytes at 385, {sizes[392]} bytes at 392, and {sizes[393]} bytes at 393. Thus a public conversion to the 666-byte padded field fits exactly when the count is at most 392. The boundary controls use constructed coefficient vectors. The frequency of oversize signatures in wallet use remains unmeasured by those controls.

For the 810,000 WU in T-005 shard 460, the unique maximizing mix under W3.3 is {ml} ML-DSA-44 checks, {fn} Falcon checks and {slh} SLH-DSA checks. It consumes {work['charged_wu']:,} WU and buys exactly {work['reference_blocks']} reference blocks of signature work. The 248 ML-DSA plus one Falcon mix cited in the Turn 1950 summary buys only {work['earlier_mix_reference_blocks']} reference blocks. This correction preserves the Core disposition on modeled signature work. The source of the community ratio and its denominator remains a separate Benchmarker review.
'''
    original = ARCHIVE.read_bytes()
    marker = MARKER.encode()
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    entry = section.encode('utf-8').replace(b'\n', newline)
    if marker in original:
        if original.count(marker) != 1 or entry not in original:
            raise RuntimeError('Existing archive entry differs from verified text')
        return 'already recorded'
    candidate = original + newline * 2 + entry
    with tempfile.NamedTemporaryFile(dir=ARCHIVE.parent, suffix='.typ', delete=False) as out:
        draft = Path(out.name)
        out.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as scratch:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(draft), str(Path(scratch) / 'proof.pdf')], check=True)
        shutil.copymode(ARCHIVE, draft)
        if ARCHIVE.read_bytes() != original:
            raise RuntimeError('Archive changed during the build. Rerun against the latest draft.')
        os.replace(draft, ARCHIVE)
    finally:
        draft.unlink(missing_ok=True)
    return 'recorded'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true', help='Compile-check and append the verified text to the archival draft')
    args = parser.parse_args()
    falcon = falcon_boundary()
    work = w34_witness()
    archive = record(falcon, work) if args.record else 'check only'
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'falcon': falcon, 'w34': work, 'archive': archive}, sort_keys=True))


if __name__ == '__main__':
    main()

'''Verify the sparse-prime coordinate range certificate used in the SR-1 product study.

Run from any directory. Pass --archive to preview and append the checked result.
The 256 input bits must already be Boolean. Coordinates may be zero. This is
for the secp256k1 base-field prime, not the BIP-32 scalar group order.
'''
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
F = 2013265921
K = (1 << 256) - (1 << 32) - 977
LIMIT = 1 << 256
PRODUCT = 'implementation/crypto/sr1_babybear_secp_product.py'
SLH = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
PRODUCT_HASH = '9edec2728652e4178010bac752527ef1f3a22789d4f3657600acb810bf192221'
SLH_HASH = 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
MARKER = '// release-sr1-secp-coordinate-range-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


# Linear combinations are lists of (wire, signed coefficient). Wire 0 is one.
def var(wire):
    return [(wire, 1)]


def deficit(first, last):
    return [(0, last - first + 1)] + [(1 + bit, -1) for bit in range(first, last + 1)]


LOW, PERMIT, LOWER, UPPER, INV = range(257, 262)
ROWS = [
    (deficit(4, 4), deficit(0, 3), var(LOW)),
    (var(PERMIT), [(1 + bit, 1) for bit in range(6, 10)], []),
    (var(PERMIT), deficit(5, 5) + var(LOW), var(LOWER)),
    (deficit(32, 32), deficit(10, 31) + var(LOWER), var(UPPER)),
    (deficit(33, 255) + var(UPPER), var(INV), var(0)),
]


def evaluate(lc, witness):
    return sum(witness[wire] * coefficient for wire, coefficient in lc) % F


def accepts(witness):
    return all((evaluate(a, witness) * evaluate(b, witness) - evaluate(c, witness)) % F == 0 for a, b, c in ROWS)


def make_witness(word, choice):
    bits = [(word >> bit) & 1 for bit in range(256)]
    low = (1 - bits[4]) * (4 - sum(bits[:4]))
    permit = choice if sum(bits[6:10]) == 0 else 0
    lower = permit * (1 - bits[5] + low) % F
    upper = (1 - bits[32]) * (22 - sum(bits[10:32]) + lower) % F
    final = (223 - sum(bits[33:]) + upper) % F
    inverse = pow(final, F - 2, F) if final else 0
    return [1] + bits + [low, permit, lower, upper, inverse]


def fixtures():
    words = {0, 1, K - 1, K, K + 1, LIMIT - 1}
    for bit in range(256):
        # Preserve the prefix, reverse the selected bit, take both suffix extremes.
        pivot = ((K >> bit) ^ 1) << bit
        words.update((pivot, pivot + (1 << bit) - 1))
    rng = random.Random(0xB1F086)
    words.update(rng.getrandbits(256) for _ in range(256))
    words.update(rng.randrange(K, LIMIT) for _ in range(256))
    changed = 0
    for word in sorted(words):
        witness = make_witness(word, 1)
        require(accepts(witness) == (word < K), 'honest certificate mismatch')
        if word >= K:
            for choice in (0, 2, F - 1):
                require(not accepts(make_witness(word, choice)), 'out-of-range certificate')
        else:
            for wire in (LOW, LOWER, UPPER, INV):
                mutant = witness.copy()
                mutant[wire] = (mutant[wire] + 1) % F
                require(not accepts(mutant), 'changed derived wire passed')
                changed += 1
    return {'distinct_words': len(words), 'in_range': sum(w < K for w in words), 'out_of_range': sum(w >= K for w in words), 'derived_wire_changes_rejected': changed}


def check(name, conditions, expected):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*conditions)
    result = solver.check()
    require(result == expected, name + ' returned ' + str(result))
    return str(result)


def formal():
    # Split the unsigned word at every transition between runs of zeros and ones
    # in K. A deficit counts zero bits. It is zero exactly for an all-ones run.
    # Allow arbitrary positive deficits on other runs, a superset of real bits.
    lo, b4, b5, bad, mid, b32, hi = z3.Ints('lo b4 b5 bad mid b32 hi')
    widths = (4, 1, 1, 4, 22, 1, 223)
    chunks = (lo, b4, b5, bad, mid, b32, hi)
    bounds = []
    word = 0
    shift = 0
    for chunk, width in zip(chunks, widths):
        bounds.extend([chunk >= 0, chunk < 1 << width])
        word += chunk * (1 << shift)
        shift += width
    require(shift == 256, 'word width')
    dl, dm, dh = z3.Ints('dl dm dh')
    for chunk, width, count in ((lo, 4, dl), (mid, 22, dm), (hi, 223, dh)):
        bounds.extend([count >= 0, count <= width, (count == 0) == (chunk == (1 << width) - 1)])
    inner = 1 - b5 + z3.If(b4 == 0, dl, 0)
    # Eliminate PERMIT exactly. A nonzero nibble has nonzero popcount in F,
    # forcing PERMIT=0. Otherwise PERMIT is free, so PERMIT*inner ranges over
    # all of F when inner is nonzero, and only zero when inner is zero.
    lower = z3.Int('arbitrary_lower_residue')
    unrestricted = [lower >= 0, lower < F, z3.Implies(z3.Or(bad != 0, inner == 0), lower == 0)]
    total = dh + z3.If(b32 == 0, dm + lower, 0)
    # With PERMIT chosen as one whenever legal, no honest partial sum wraps.
    honest = dh + z3.If(b32 == 0, dm + z3.If(bad == 0, inner, 0), 0)
    return {
        'out_of_range_with_any_accepting_certificate': check('soundness', bounds + unrestricted + [word >= K, total % F != 0], z3.unsat),
        'in_range_without_honest_inverse': check('completeness', bounds + [word < K, z3.Or(honest <= 0, honest >= F)], z3.unsat),
        'largest_coordinate_admitted': check('K-1', bounds + [word == K - 1, honest > 0, honest < F], z3.sat),
        'modulus_representable_and_rejected': check('K', bounds + [word == K, honest == 0], z3.sat),
    }


def replay(relative, expected_hash):
    source = ROOT / relative
    require(digest(source.read_bytes()) == expected_hash, 'replay source changed: ' + relative)
    result = subprocess.run([sys.executable, str(source)], cwd=ROOT, text=True, capture_output=True, timeout=150)
    require(result.returncode == 0, relative + ' failed: ' + (result.stdout + result.stderr)[-1800:])
    return result.stdout


def product_profile(output):
    decoder = json.JSONDecoder()
    def nodes(obj):
        if isinstance(obj, dict):
            yield obj
            for value in obj.values():
                yield from nodes(value)
        elif isinstance(obj, list):
            for value in obj:
                yield from nodes(value)
    for offset in range(len(output)):
        if output[offset] != '{':
            continue
        try:
            record, _ = decoder.raw_decode(output, offset)
        except ValueError:
            continue
        if record.get('status') != 'PASS' or record.get('source_sha256') != PRODUCT_HASH:
            continue
        for node in nodes(record):
            counts = node.get('row_counts', {})
            if node.get('rows') == 2724 and counts.get('canonical/multiplication') == 768 and counts.get('canonical/linear') == 3 and counts.get('word_bits/multiplication') == 1024:
                return {'rows': 2724, 'canonical_multiplication': 768, 'canonical_linear': 3, 'word_bit_multiplication': 1024}
    raise RuntimeError('Turn 1237 product profile did not reproduce')


def archive(report):
    target = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    old = target.read_bytes()
    isolated = len(ROWS)
    panel = report['fixtures']
    section = f'''{MARKER}
== SR-1 coordinate ranges over BabyBear

Turn 1237's replay counted 2,724 rows for one secp256k1 modular product. Three canonical-coordinate checks used 768 multiplication rows and three linear rows. The circuit charged another 1,024 multiplication rows for the input bits of its four words.

Given Boolean input bits, a strict comparison with the secp256k1 field prime takes {isolated} multiplication rows in the separate coordinate checker. Reading from the most significant end, the verifier counts missing one bits in each run of ones in the prime. A lower run can establish a strict decrease only when every higher zero bit of the prime matches. A final field inverse certifies a nonzero decrease. Zero is a valid coordinate. Wallet scalar validity uses the separate secp256k1 group order.

Z3 ruled out an accepting certificate from the prime through the largest 256-bit word and checked that every smaller word has a certificate. The emitted rows agreed with integer comparison on {panel['distinct_words']} distinct words. Three instances would use {3 * isolated} multiplication rows for the range checks. The measured 2,724-row product still uses its original checks. Integration, private proof bytes and verification time remain open.

For the release decision, Turn 1235 measured 79,424 bytes for the quartic Booleanity component. Turn 1234 leaves its challenge budget below the council target. Turn 1218 measured 5,526,352 WU for the separate folded master-HMAC carrier alone. The coordinate result closes neither blocker.
'''
    marker = MARKER.encode()
    if marker in old:
        require(old.count(marker) == 1 and section.encode() in old, 'archive marker has different content')
        return 'matching section already present'
    draft_path = None
    try:
        with tempfile.NamedTemporaryFile(dir=target.parent, suffix='.typ', delete=False) as draft:
            draft_path = Path(draft.name)
            draft.write(old + b'\n\n' + section.encode())
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(draft_path), str(Path(tmp) / 'preview.pdf')], cwd=ROOT, check=True, timeout=120)
        shutil.copymode(target, draft_path)
        require(target.read_bytes() == old, 'archival draft changed during preview')
        os.replace(draft_path, target)
        return 'appended after successful Typst preview'
    finally:
        if draft_path is not None and draft_path.exists():
            draft_path.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(all(F % divisor for divisor in range(2, math.isqrt(F) + 1)), 'BabyBear modulus must be prime')
    require([bit for bit in range(256) if not ((K >> bit) & 1)] == [4, 6, 7, 8, 9, 32], 'prime shape')
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(digest(public.read_bytes()) == PUBLIC_HASH, 'public archive digest mismatch')
    report = {'z3': z3.get_version_string(), 'formal': formal(), 'fixtures': fixtures(), 'range_rows': len(ROWS), 'supplied_boolean_bits': 256, 'auxiliary_wires': 5, 'row_sha256': digest(json.dumps(ROWS, separators=(',', ':')).encode()), 'public_v07_sha256': PUBLIC_HASH}
    report['product_replay'] = product_profile(replay(PRODUCT, PRODUCT_HASH))
    report['product_source_sha256'] = PRODUCT_HASH
    replay(SLH, SLH_HASH)
    report['external_slh_replay'] = {'exit': 0, 'source_sha256': SLH_HASH}
    report['archive'] = archive(report) if args.archive else 'verification only'
    report['scope'] = 'Standalone coordinate range relation over BabyBear. Full product integration and proof measurements are open.'
    report['status'] = 'PASS'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()

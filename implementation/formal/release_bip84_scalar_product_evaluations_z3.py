"""Exact arithmetic for the weighted key comparison in SIT-BIP-0501.

Run with Python 3 and z3-solver. --archive also compiles the candidate
archival source and installs it after the checks. No public PDF is written.
"""
import argparse
import hashlib
import itertools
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
ORDER = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
FIELD = 2**64 - 2**32 + 1
BASE = 2**16
MASK = BASE - 1
WIDTH = 16
POINTS = tuple(range(2 * WIDTH - 1))
PANELS = (1, 16, 64, 256)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def exclude(label, *constraints):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*constraints)
    result = solver.check()
    require(result == z3.unsat, f'{label}: {result}')
    return label


def limbs(value, width):
    require(0 <= value < BASE**width, 'integer outside limb range')
    return [(value >> (16 * i)) & MASK for i in range(width)]


def evaluate(coeffs, point, prime):
    value = 0
    for coeff in reversed(coeffs):
        value = (value * point + coeff) % prime
    return value


def carry_bound(size):
    return (WIDTH * size + WIDTH + 1) * MASK


def formal_checks():
    checks = []
    left, right, incoming, outgoing, multiple = z3.Ints('left right incoming outgoing multiple')
    for size in PANELS:
        limit = carry_bound(size)
        bounds = [left >= 0, left <= size * WIDTH * MASK**2,
                  right >= 0, right <= WIDTH * MASK**2 + MASK,
                  incoming >= -limit, incoming <= limit]
        difference = left - right + incoming - BASE * outgoing
        checks.append(exclude(f'{size} pairs: honest integral carry stays in range',
                              *bounds, difference == 0, z3.Or(outgoing < -limit, outgoing > limit)))
        checks.append(exclude(f'{size} pairs: field equality lifts to integer equality',
                              *bounds, outgoing >= -limit, outgoing <= limit,
                              difference == FIELD * multiple, multiple != 0))
    total, quotient, remainder = z3.Ints('total quotient remainder')
    checks.append(exclude('17 quotient limbs suffice for every panel', total >= 0,
                          total <= max(PANELS) * (ORDER - 1)**2, remainder >= 0,
                          remainder < ORDER, total == ORDER * quotient + remainder,
                          z3.Or(quotient < 0, quotient >= BASE**17)))
    carries = [0] + [z3.Int(f'carry_{i}') for i in range(1, 32)] + [0]
    checks.append(exclude('integer column carries cancel at radix 65536',
                          z3.Sum([(BASE * carries[i + 1] - carries[i]) * BASE**i
                                  for i in range(32)]) != 0))
    # A unit Vandermonde determinant gives injectivity through degree 30.
    # Degree 31 is checked separately because the quotient has a 17th limb.
    det = math.prod(b - a for a, b in itertools.combinations(POINTS, 2)) % FIELD
    require(det * pow(det, -1, FIELD) % FIELD == 1, 'non-invertible evaluation map')
    lo, hi = z3.Ints('low_coefficient high_coefficient')
    q = 8380417
    checks.append(exclude('ML-DSA negacyclic coefficient fold',
                          (lo + (q - 1) * hi) % q != (lo - hi) % q))
    return checks


def mldsa_control():
    # ML-DSA already uses an NTT. This control checks the algebra over the
    # standard ML-DSA ring. It makes no claim of a faster signature verifier.
    q = 8380417
    roots = [pow(1753, 2 * i + 1, q) for i in range(256)]
    require(len(set(roots)) == 256 and all(pow(x, 256, q) == q - 1 for x in roots),
            'ML-DSA root set')
    panels = []
    for label in (b'dense', b'wrap'):
        if label == b'wrap':
            a = [0] * 255 + [1]
            b = [0, 1] + [0] * 254
        else:
            data = hashlib.shake_256(b'Sitoshi ML-DSA product control').digest(4 * 512)
            words = [int.from_bytes(data[i:i+4], 'little') % q for i in range(0, len(data), 4)]
            a, b = words[:256], words[256:]
        folded = [0] * 256
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                k = i + j
                folded[k % 256] += ai * bj if k < 256 else -ai * bj
        folded = [v % q for v in folded]
        if label == b'wrap':
            require(folded == [q - 1] + [0] * 255, 'X^256 fold')
        for x in roots:
            require(evaluate(a, x, q) * evaluate(b, x, q) % q == evaluate(folded, x, q),
                    'ML-DSA coefficient/evaluation mismatch')
        panels.append(label.decode())
    return {'ring_degree': 256, 'roots_checked_per_panel': len(roots), 'panels': panels}


def product_columns(pairs):
    cols = [0] * 32
    products = 0
    for a, b in pairs:
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                cols[i + j] += ai * bj
                products += 1
    return cols, products


def make_witness(columns, quot, rem):
    modulus = limbs(ORDER, WIDTH)
    rhs = limbs(rem, WIDTH) + [0] * 16
    for i, ni in enumerate(modulus):
        for j, qj in enumerate(limbs(quot, 17)):
            rhs[i + j] += ni * qj
    carries = [0]
    for left, right in zip(columns, rhs):
        outgoing, residual = divmod(left - right + carries[-1], BASE)
        require(residual == 0, 'inexact honest carry')
        carries.append(outgoing)
    require(carries[-1] == 0, 'nonzero final carry')
    return carries[1:-1]


def evaluation_check(pairs, quot, rem, carries):
    if not (0 <= rem < ORDER and 0 <= quot < BASE**17 and len(carries) == 31):
        return False, 0
    if any(abs(v) > carry_bound(len(pairs)) for v in carries):
        return False, 0
    # The caller supplies canonical 16-limb scalars and weights. A proof
    # circuit must enforce the private ranges and bind public weights to the
    # transcript. The operation counts below exclude these common costs.
    n, q, r = limbs(ORDER, WIDTH), limbs(quot, 17), limbs(rem, WIDTH)
    # L(X) = N(X)Q(X) + R(X) + (BASE-X)C(X). L has degree <= 30.
    if (n[-1] * q[-1] - carries[-1]) % FIELD:
        return False, 0
    products = 0
    for x in POINTS:
        left = 0
        for a, b in pairs:
            left += evaluate(a, x, FIELD) * evaluate(b, x, FIELD)
            products += 1
        right = evaluate(n, x, FIELD) * evaluate(q, x, FIELD) + evaluate(r, x, FIELD)
        right += (BASE - x) * evaluate(carries, x, FIELD)
        if (left - right) % FIELD:
            return False, products
    return True, products


def fixture(size, mode):
    if mode == 'maximum':
        return [(ORDER - 1, ORDER - 1)] * size
    if mode == 'zero':
        return [(0, 0)] * size
    raw = hashlib.shake_256(f'Sitoshi scalar products/{size}'.encode()).digest(64 * size)
    return [(int.from_bytes(raw[i:i+32], 'big') % ORDER,
             int.from_bytes(raw[i+32:i+64], 'big') % ORDER) for i in range(0, len(raw), 64)]


def scalar_panel(size):
    peak = 0
    for mode in ('dense', 'maximum', 'zero'):
        values = fixture(size, mode)
        quot, rem = divmod(sum(a * b for a, b in values), ORDER)
        pairs = [(limbs(a, WIDTH), limbs(b, WIDTH)) for a, b in values]
        columns, schoolbook = product_columns(pairs)
        carries = make_witness(columns, quot, rem)
        peak = max(peak, max(map(abs, carries)))
        ok, projected = evaluation_check(pairs, quot, rem, carries)
        require(ok, 'valid scalar witness rejected')
        require((schoolbook, projected) == (256 * size, 31 * size), 'product count')
        for index in (0, 15, 30):
            changed = carries.copy()
            changed[index] += 1
            require(not evaluation_check(pairs, quot, rem, changed)[0], 'changed carry accepted')
        require(not evaluation_check(pairs, quot, (rem + 1) % ORDER, carries)[0], 'changed residue accepted')
        require(not evaluation_check(pairs, quot + 1, rem, carries)[0], 'changed quotient accepted')
    return {'pairs': size, 'schoolbook_products': schoolbook, 'evaluation_products': projected,
            'maximum_observed_absolute_carry': peak, 'carry_bound': carry_bound(size)}


def replay_master():
    reference = ROOT / 'specs/drafts/sit_bip_0501_master_commitment_openings.py'
    run = subprocess.run([sys.executable, str(reference), 'selftest'], cwd=ROOT,
                         capture_output=True, text=True, timeout=200)
    require(run.returncode == 0, 'T2709 selftest failed: ' + (run.stderr or run.stdout)[-1400:])
    # Accept compact or indented JSON with ordinary progress lines around it.
    decoder = json.JSONDecoder()
    reports = []
    for match in re.finditer(r'\{', run.stdout):
        try:
            data, _ = decoder.raw_decode(run.stdout, match.start())
        except ValueError:
            continue
        if isinstance(data, dict) and isinstance(data.get('compact'), dict):
            reports.append(data['compact'].get('serialized_B'))
    require(4627476 in reports, 'archived compact.serialized_B did not reproduce')
    payload = 4627476
    prefix = b'\xfe' + payload.to_bytes(4, 'little')
    require(len(prefix) + payload == 4627481, 'SegWit item size')
    return {'compact_serialized_B': payload, 'one_item_WU': payload + len(prefix)}


def release_hashes():
    directory = ROOT / 'specs/releases'
    expected = {}
    for line in (directory / 'SHA256SUMS.txt').read_text().splitlines():
        names = re.findall(r'Sitoshi-PQ-BTC-v[0-9.]+\.pdf', line)
        hashes = re.findall(r'(?i)\b[0-9a-f]{64}\b', line)
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        require(len(names) == len(hashes) == 1 and names[0] not in expected, 'invalid release manifest')
        expected[names[0]] = hashes[0].lower()
    observed = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in directory.glob('Sitoshi-PQ-BTC-v*.pdf')}
    require(expected == observed and 'Sitoshi-PQ-BTC-v1.3.pdf' in expected, 'public PDF hash mismatch')
    return observed


def archive(panels, replay, hashes):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    marker = '// release-bip84-scalar-product-evaluations-v1'
    rows = '\n'.join(f"  [{p['pairs']}], [{p['schoolbook_products']:,}], [{p['evaluation_products']:,}]," for p in panels)
    section = f'''\n\n{marker}
== Private scalar arithmetic for BIP84 recovery

SIT-BIP-0501 compares seed-derived spending keys with the keys in the payment witness. T2731 measured 14.725–14.764 ms for public preparation at 256 distinct keys on its warm native fixture. The table counts scalar-limb products in a separate fixed-circuit model where the public challenge weights vary between payments.

#table(columns: 3, table.header([Scalar pairs], [Schoolbook products], [Evaluation products]),
{rows}
)

Each scalar has sixteen 16-bit limbs. Its product polynomial has degree at most 30, so 31 evaluations determine its coefficients over the Goldilocks field. The quotient of the combined sum can occupy a seventeenth limb. The checker therefore also enforces the degree-31 coefficient and bounds the signed carries before lifting the field equalities to the integers. Both schedules share one final reduction modulo the secp256k1 group order.

The counts cover multiplication between a scalar-dependent form and a challenge-dependent form. Linear transformations, range checks, transcript binding and curve operations require separate accounting. A circuit specialized to fixed challenge weights has a different cost model. Full proof bytes, prover time, verification time and quantum soundness remain open. The ML-DSA-44 control checks the evaluation method on dense polynomials and on a product that wraps at degree 256.

The T2709 master-commitment replay produced {replay['compact_serialized_B']:,} bytes. Its witness item alone occupies {replay['one_item_WU']:,} WU. The scalar comparison is downstream of that master computation. The R6.5 veto remains open on T-005 shards 73, 89, 91, 93 and 94.
'''.encode()
    if marker.encode() in original:
        require(original.count(marker.encode()) == 1 and section.strip() in original, 'archival section differs')
        return 'already archived'
    fd, path = tempfile.mkstemp(prefix='.scalar-evaluation-', suffix='.typ', dir=draft.parent)
    candidate = Path(path)
    try:
        with os.fdopen(fd, 'wb') as out:
            out.write(original + section)
        shutil.copymode(draft, candidate)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'draft.pdf')],
                           cwd=ROOT, check=True, timeout=120)
        require(release_hashes() == hashes and draft.read_bytes() == original, 'archive changed during compilation')
        os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    checks = formal_checks()
    external = mldsa_control()
    panels = [scalar_panel(size) for size in PANELS]
    replay = replay_master()
    hashes = release_hashes()
    disposition = archive(panels, replay, hashes) if args.archive else 'selftest only'
    print(json.dumps({'status': 'verified', 'z3_unsat': checks, 'ml_dsa_44_ring': external,
                      'scalar_panels': panels, 'T2709_replay': replay, 'public_pdf_hashes_checked': len(hashes),
                      'archive': disposition, 'scope': 'Arithmetic kernel with variable public weights. Counts exclude linear forms, range checks and proof-system costs.'}))


if __name__ == '__main__':
    main()

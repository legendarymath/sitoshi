"""Compare two arithmetic circuits for the public-table lookup in SR-1.

Both consume the same private, already Boolean-constrained digit bits. The direct
circuit builds all subset monomials. The factored circuit builds monomials on
low and high bits separately, evaluates public linear forms on the low half,
and multiplies the results by the high monomials. No private table indexing is
used by either evaluator. Python/NumPy timings are research harness timings.
"""
import hashlib
import hmac
import json
import os
import platform
import statistics
import tempfile
import time
from pathlib import Path

import numpy as np

FIELD = 2013265921
CURVE = 2**256 - 2**32 - 977
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks' / 'sr1_factored_account_lookup.json'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % CURVE == 0:
        return None
    num, den = (3*x*x, 2*y) if a == b else (v-y, u-x)
    slope = num * pow(den % CURVE, CURVE-2, CURVE) % CURVE
    out = (slope*slope-x-u) % CURVE
    return out, (slope*(x-out)-y) % CURVE


def scalar_mul(k):
    acc = None
    for bit in bin(k)[2:]:
        acc = add(acc, acc)
        if bit == '1':
            acc = add(acc, G)
    return acc


def account(seed):
    node = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    k = int.from_bytes(node[:32], 'big')
    require(0 < k < ORDER, 'invalid fixture master')
    for child in (86, 0, 0):
        msg = b'\x00' + k.to_bytes(32, 'big') + (2**31 + child).to_bytes(4, 'big')
        node = hmac.digest(node[32:], msg, 'sha512')
        delta = int.from_bytes(node[:32], 'big')
        k = (k + delta) % ORDER
        require(delta < ORDER and k != 0, 'invalid fixture child')
    return k


def windows(width):
    # Shift each public table by its own base to give digit zero a finite entry.
    # One fixed public subtraction restores the scalar multiplication result.
    # This fixture uses complete group addition for reconstruction. It does not
    # require the exception-free addition-tree schedule of the prior experiment.
    result = []
    offset = None
    base = G
    for start in range(0, 256, width):
        bits = min(width, 256-start)
        entries = [base]
        for _ in range(1, 1 << bits):
            entries.append(add(entries[-1], base))
        require(all(p is not None for p in entries), 'unexpected infinity in table')
        result.append((start, bits, entries))
        offset = add(offset, base)
        for _ in range(bits):
            base = add(base, base)
    require(offset is not None, 'fixture offset')
    return result, (offset[0], -offset[1] % CURVE)


def limbs(point, limb_bits):
    count = (256 + limb_bits - 1) // limb_bits
    mask = (1 << limb_bits) - 1
    return [(coord >> (i*limb_bits)) & mask for coord in point for i in range(count)]


def point_from_limbs(values, limb_bits):
    half = len(values)//2
    return tuple(sum(int(v) << (i*limb_bits) for i, v in enumerate(group))
                 for group in (values[:half], values[half:]))


def coefficients(table, bits):
    # Boolean-cube Mobius transform, independently checked against raw points.
    coeff = table.copy()
    for b in range(bits):
        step = 1 << b
        view = coeff.reshape(-1, 2, step, coeff.shape[1])
        view[:, 1] = (view[:, 1] - view[:, 0]) % FIELD
    return coeff


def monomials(bits, dtype):
    values = [1] * (1 << len(bits))
    products = 0
    for mask in range(1, len(values)):
        bit = mask & -mask
        rest = mask ^ bit
        v = bits[bit.bit_length()-1]
        if rest:
            v = (values[rest] * v) % FIELD
            products += 1
        values[mask] = v
    return np.asarray(values, dtype=dtype), products


def evaluate(coeff, inputs, low_bits, *, wide=False):
    # int64 is exact for Boolean inputs: each public linear form sums at most
    # 256 coefficients below FIELD and each high selector is zero or one.
    # Arbitrary field-point validation uses Python integers throughout.
    dtype = object if wide else np.int64
    lo, lo_count = monomials(inputs[:low_bits], dtype)
    hi, hi_count = monomials(inputs[low_bits:], dtype)
    chunks = coeff.reshape(len(hi), len(lo), coeff.shape[1])
    forms = (lo @ chunks) % FIELD
    if len(hi) == 1:
        return forms[0], lo_count
    extra = hi[1:, None] * forms[1:]
    return (forms[0] + extra.sum(axis=0)) % FIELD, lo_count + hi_count + extra.size


def bit_vector(value, width):
    return [(value >> i) & 1 for i in range(width)]


def select_split(coeff, bits):
    # Count products issued by each executable schedule. Ties favor fewer
    # high-part linear forms. The direct schedule is itself a candidate.
    inputs = bit_vector(0, bits)
    candidates = {k: evaluate(coeff, inputs, k)[1] for k in range(bits+1)}
    chosen = min(candidates, key=lambda k: (candidates[k], -k))
    return chosen, candidates


def lookup_all(plans, scalar, factored):
    values = []
    products = 0
    for start, bits, split, coeff in plans:
        out, count = evaluate(coeff, bit_vector(scalar >> start, bits), split if factored else bits)
        values.append(out)
        products += count
    return values, int(products)


def inspect_panel(width, raw, offset, limb_bits, scalars, expected, cpu):
    plans = []
    schedules = {}
    exhaustive = 0
    field_controls = 0
    changed_coordinate_controls = 0
    dense_terms = 0
    for start, bits, points in raw:
        table = np.asarray([limbs(p, limb_bits) for p in points], dtype=np.int64)
        coeff = coefficients(table, bits)
        split, candidates = select_split(coeff, bits)
        schedules[bits] = {'low_bits': split, 'products_by_low_bits': candidates}
        dense_terms += coeff.size
        for d, reference in enumerate(table):
            inputs = bit_vector(d, bits)
            for k in {bits, split}:
                out, _ = evaluate(coeff, inputs, k)
                require(np.array_equal(out, reference), 'digit lookup mismatch')
            exhaustive += 1
        if start == 0:
            # Factorization should preserve the polynomial even off the cube.
            extension_point = [FIELD-7-i*i for i in range(bits)]
            exact_coeff = coeff.astype(object)
            reference, _ = evaluate(exact_coeff, extension_point, bits, wide=True)
            for k in candidates:
                out, _ = evaluate(exact_coeff, extension_point, k, wide=True)
                require(np.array_equal(out, reference), 'off-cube polynomial mismatch')
                field_controls += 1
            for coordinate in (0, coeff.shape[1]//2):
                bad = coeff.copy()
                bad[0, coordinate] = (bad[0, coordinate]+1) % FIELD
                corrupt, _ = evaluate(bad, bit_vector(0, bits), split)
                require(not np.array_equal(corrupt, table[0]), 'corruption missed')
                changed_coordinate_controls += 1
        plans.append((start, bits, split, coeff))

    counts = []
    for style in (False, True):
        observed = set()
        for scalar, target in zip(scalars, expected):
            values, n = lookup_all(plans, scalar, style)
            point = offset
            for v in values:
                point = add(point, point_from_limbs(v, limb_bits))
            require(point == target, 'account-key reconstruction mismatch')
            observed.add(n)
        require(len(observed) == 1, 'input-dependent product count')
        counts.append(observed.pop())
    require(counts[1] <= counts[0], 'split selection regression')
    if width in (4, 7, 8):
        require(counts[0] == {4: 704, 7: 4331, 8: 7904}[width], 'Turn 1284 baseline mismatch')

    # Untimed exhaustive checks warm both paths. Alternate order on each pair.
    # Each pair uses the same derived scalar and excludes point accumulation.
    samples = []
    for i in range(12):
        scalar = scalars[3 + i % (len(scalars)-3)]
        pair = {}
        for style in (bool(i % 2), not bool(i % 2)):
            t = time.thread_time_ns()
            values, n = lookup_all(plans, scalar, style)
            elapsed = time.thread_time_ns()-t
            require(n == counts[int(style)] and len(values) == len(plans), 'timed lookup')
            pair['factored' if style else 'direct'] = elapsed
        samples.append(pair)
    return {'width': width, 'limb_bits': limb_bits, 'limbs_per_point': plans[0][3].shape[1],
            'windows': len(plans), 'schedules': schedules, 'exhaustive_entries': exhaustive,
            'public_xy_bytes': sum(64*len(entries) for _, _, entries in raw),
            'dense_public_coefficient_terms_both_layouts': dense_terms,
            'off_cube_split_checks': field_controls, 'changed_coordinate_controls': changed_coordinate_controls,
            'checked_account_and_edge_scalars': len(scalars), 'direct_products': counts[0],
            'factored_products': counts[1], 'secret_products_saved': counts[0]-counts[1],
            'paired_thread_cpu_ns': samples, 'pinned_cpu': cpu,
            'median_paired_direct_minus_factored_ns': statistics.median(p['direct']-p['factored'] for p in samples)}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(scalar_mul(2)[0] == 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5, '2G fixture')
    require(scalar_mul(ORDER) is None, 'group order')
    seeds = [hashlib.sha512(('SR1/factored-lookup/%d' % i).encode()).digest() for i in range(6)]
    scalars = [1, ORDER-1, 1 << 255] + [account(s) for s in seeds]
    expected = [scalar_mul(k) for k in scalars]
    panels = []
    for width in range(4, 9):
        raw, offset = windows(width)
        for limb_bits in (15, 16):
            panels.append(inspect_panel(width, raw, offset, limb_bits, scalars, expected, cpu))
    require(all(p['secret_products_saved'] > 0 for p in panels if p['width'] == 8), 'eight-bit improvement gate')
    payload = {'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
               'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'python': platform.python_version(), 'numpy': np.__version__, 'machine': platform.machine(),
               'field': FIELD, 'public_fixture': 'digit d in window i maps to (d+1)*2^start*G; subtract the public offsets once',
               'scope': 'Per-scalar private products for coordinate lookup given Boolean bits. Dense public linear forms, Boolean checks, curve joins, and proof commitments are distinct costs. CPU samples cover lookup evaluation and output-array construction only. The shifted tables are benchmark fixtures. A compiled recovery AIR, proof bytes, and verifier latency remain unmeasured.',
               'panels': panels}
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent, delete=False) as f:
        tmp = Path(f.name)
        try:
            json.dump(payload, f, indent=2, allow_nan=False)
            f.write('\n')
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        require(len(json.loads(tmp.read_text())['panels']) == 10, 'dataset round trip')
        os.replace(tmp, DEST)
    finally:
        if tmp.exists():
            tmp.unlink()
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST.relative_to(ROOT)),
                      'panels': [{k: p[k] for k in ('width', 'limb_bits', 'direct_products', 'factored_products', 'median_paired_direct_minus_factored_ns')} for p in panels]}))


if __name__ == '__main__':
    main()

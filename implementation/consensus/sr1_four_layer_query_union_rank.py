"""Measure the exact base-field rank of four layers of linear SR-1 trace openings.

Usage from repository root: python3 implementation/consensus/sr1_four_layer_query_union_rank.py
Requires numpy and python-flint. Uses public deterministic fixtures throughout.
"""
import hashlib
import json
import os
import platform
import sys
from collections import Counter, defaultdict
from pathlib import Path

import flint
import numpy as np
from flint import nmod_mat

P = 2013265921
GEN = 31
TRACE = 32768
DOMAIN = 16 * TRACE
MASK = 8192
QUERIES = 121
LAYERS = 4
WIDTH = 4 ** LAYERS
STRIDE = DOMAIN // WIDTH
OMEGA = pow(GEN, (P - 1) // DOMAIN, P)
SHIFT = GEN
ONE = (1,) + (0,) * 9
DEST = Path(__file__).resolve().parents[2] / 'benchmarks/sr1_four_layer_query_union_rank.json'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def mul(a, b):
    product = [0] * 19
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            product[i + j] += x * y
    for i in range(10, 19):
        product[i - 10] += 11 * product[i]
    return tuple(x % P for x in product[:10])


def challenges(seed):
    out = []
    for r in range(LAYERS - 1):
        attempt = 0
        while True:
            tag = f'Sitoshi/rank-fixture/field/{seed}/{r}/{attempt}'.encode()
            data = hashlib.shake_256(tag).digest(80)
            c = tuple(int.from_bytes(data[i:i+8], 'little') % P for i in range(0, 80, 8))
            # A degree-10 element lies outside both the quadratic and quintic subfields.
            if any(c[i] for i in (1, 3, 7, 9)) or (c[5] and any(c[i] for i in (2, 4, 6, 8))):
                out.append(c)
                break
            attempt += 1
    return out


def query_fixture(seed):
    data = hashlib.shake_256(f'Sitoshi/rank-fixture/queries/{seed}'.encode()).digest(4 * QUERIES)
    return [int.from_bytes(data[i:i+4], 'little') % DOMAIN for i in range(0, len(data), 4)]


def point(r, index):
    power = 4 ** r
    return pow(SHIFT, power, P) * pow(OMEGA, power * index, P) % P


def digit_products(betas):
    # Folding X^k once gives beta^(k mod 4) * Y^(k // 4), where Y = X^4.
    products = [ONE] * WIDTH
    result = [np.array(products, dtype=np.int64)]
    for r, beta in enumerate(betas):
        powers = [ONE, beta, mul(beta, beta)]
        powers.append(mul(powers[-1], beta))
        products = [mul(v, powers[(k // (4 ** r)) % 4]) for k, v in enumerate(products)]
        result.append(np.array(products, dtype=np.int64))
    return result


def rows_at(products, r, index):
    divisor = 4 ** r
    y = point(r, index)
    powers = [1]
    for _ in range(1, WIDTH // divisor):
        powers.append(powers[-1] * y % P)
    scale = np.repeat(np.asarray(powers, dtype=np.int64), divisor)
    # Each factor is < P, so each individual product fits a signed 64-bit word.
    return ((products[r] * scale[:, None]) % P).T


def lagrange_fold(values, x, beta):
    # Independent evaluation in the value basis on four distinct base-field nodes.
    root4 = pow(OMEGA, DOMAIN // 4, P)
    nodes = [x * pow(root4, j, P) % P for j in range(4)]
    answer = [0] * 10
    for j, v in enumerate(values):
        numerator = ONE
        denominator = 1
        for m, node in enumerate(nodes):
            if m != j:
                numerator = mul(numerator, ((beta[0] - node) % P,) + beta[1:])
                denominator = denominator * (nodes[j] - node) % P
        term = mul(numerator, v)
        inv = pow(denominator, P - 2, P)
        answer = [(a + b * inv) % P for a, b in zip(answer, term)]
    return tuple(answer)


def direct_check(betas, products, outer):
    coeffs = [(i ** 3 + 31 * i + 17) % P for i in range(WIDTH)]
    values = []
    for j in range(WIDTH):
        x = point(0, outer + j * STRIDE)
        acc = 0
        for c in reversed(coeffs):
            acc = (acc * x + c) % P
        values.append((acc,) + (0,) * 9)
    checked = 0
    for r in range(LAYERS):
        for j, value in enumerate(values):
            matrix = rows_at(products, r, outer + j * STRIDE)
            predicted = tuple(sum(int(z) * c for z, c in zip(row, coeffs)) % P for row in matrix)
            require(predicted == value, f'direct fold disagreement at layer {r}, site {j}')
            checked += 1
        if r < len(betas):
            quarter = len(values) // 4
            values = [lagrange_fold([values[j + h * quarter] for h in range(4)],
                                    point(r, outer + j * STRIDE), betas[r]) for j in range(quarter)]
    return checked


def analyze(queries, products):
    # Each component uses exactly 256 original evaluations. Components with different
    # residues modulo STRIDE have disjoint support. Since total support <= TRACE,
    # interpolation gives independent assignments on all components simultaneously.
    groups = defaultdict(list)
    for q in queries:
        require(0 <= q < DOMAIN, 'query outside domain')
        groups[q % STRIDE].append(q)
    support = WIDTH * len(groups)
    require(support <= TRACE, 'global polynomial cannot freely interpolate this union')
    ranks = [0] * LAYERS
    site_counts = [0] * LAYERS
    component_rows = []
    for outer, paths in sorted(groups.items()):
        accumulated = []
        local = []
        for r in range(LAYERS):
            period = DOMAIN // (4 ** (r + 1))
            bases = sorted({q % period for q in paths})
            sites = [base + j * period for base in bases for j in range(4)]
            site_counts[r] += len(sites)
            for idx in sites:
                require(idx % STRIDE == outer, 'component support mismatch')
                matrix = rows_at(products, r, idx)
                accumulated.extend(matrix[np.any(matrix != 0, axis=1)].tolist())
            rank = int(nmod_mat(accumulated, P).rank())
            require((not local or rank >= local[-1]) and rank <= WIDTH, 'invalid prefix rank')
            local.append(rank)
            ranks[r] += rank
        component_rows.append({'outer': outer, 'queries': len(paths), 'prefix_rank': local})
    require(ranks[0] == site_counts[0], 'independent base openings must have full rank')
    return {'queries': list(queries), 'support_points': support,
            'queries_per_component_histogram': dict(sorted(Counter(map(len, groups.values())).items())),
            'distinct_opened_sites_by_layer': site_counts, 'joint_rank_through_layer': ranks,
            'joint_four_layer_rank_minus_mask_dimension': ranks[-1] - MASK,
            'component_ranks': component_rows}


def main():
    require(pow(OMEGA, DOMAIN, P) == 1 and pow(OMEGA, DOMAIN // 2, P) != 1, 'domain order')
    require(pow(SHIFT, DOMAIN, P) != 1 and DOMAIN % TRACE == 0, 'coset intersects trace domain')
    require(QUERIES * WIDTH <= TRACE, 'interpolation precondition')
    profiles = []
    for seed in (2601, 2602):
        betas = challenges(seed)
        products = digit_products(betas)
        queries = query_fixture(seed)
        checks = direct_check(betas, products, queries[0] % STRIDE)
        measured = analyze(queries, products)
        q = queries[0]
        one = analyze([q], products)
        repeated = analyze([q] * QUERIES, products)
        require(one['joint_rank_through_layer'] == repeated['joint_rank_through_layer'], 'duplicate rank')
        same_parent = analyze([q, (q + DOMAIN // 4) % DOMAIN], products)
        require(same_parent['joint_rank_through_layer'] == one['joint_rank_through_layer'], 'orbit alias')
        shared = analyze([q, (q + STRIDE) % DOMAIN], products)
        require(shared['support_points'] == WIDTH and shared['distinct_opened_sites_by_layer'] == [8, 8, 8, 4], 'shared ancestor geometry')
        separate = analyze([q, (q + 1) % DOMAIN], products)
        other = analyze([(q + 1) % DOMAIN], products)
        require(separate['joint_rank_through_layer'] == [a+b for a,b in zip(one['joint_rank_through_layer'], other['joint_rank_through_layer'])], 'disjoint additivity')
        measured.update(seed=seed, challenges=betas, direct_fold_values_checked=checks,
                        single_path_rank=one['joint_rank_through_layer'],
                        shared_ancestor_pair_rank=shared['joint_rank_through_layer'])
        profiles.append(measured)
    result = {'schema': 1, 'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'machine': platform.machine(), 'python': platform.python_version(),
              'python_flint': flint.__version__, 'numpy': np.__version__,
              'domain': DOMAIN, 'trace_dimension': TRACE, 'mask_dimension': MASK,
              'field_modulus': P, 'extension_relation': 'w^10 = 11', 'coset_shift': SHIFT,
              'query_sampling': 'Public SHAKE fixtures with replacement, independent of challenges and commitments.',
              'scope': 'Exact rank over F_p for the linear map from arbitrary degree < 32768 trace polynomials to the union of trace-only fold openings at layers 0 through 3. The signed difference compares that rank to the dimension of a linear mask. This does not compute the actual mask image, model the nonlinear virtual quotient, or establish full-transcript privacy or leakage for the recovery proof.',
              'fixtures': profiles}
    DEST.parent.mkdir(parents=True, exist_ok=True)
    temp = DEST.with_name(f'.{DEST.name}.{os.getpid()}.tmp')
    try:
        temp.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
        require(json.loads(temp.read_text(encoding='utf-8'))['status'] == 'PASS', 'dataset round trip')
        os.replace(temp, DEST)
    finally:
        if temp.exists():
            temp.unlink()
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + DEST.name,
                      'columns': ['seed', 'support_points', 'joint_prefix_ranks', 'four_layer_rank_minus_8192'],
                      'rows': [[p['seed'], p['support_points'], p['joint_rank_through_layer'],
                                p['joint_four_layer_rank_minus_mask_dimension']] for p in profiles]}))


if __name__ == '__main__':
    main()

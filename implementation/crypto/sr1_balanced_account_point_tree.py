"""Compare balanced and serial fixed-base account-point relations for SR-1.

Each node covers consecutive radix-16 digits. Its point is
16**start * (local_scalar + offset) * G. The root offset is zero.
Inputs are canonical private scalar bits supplied by the surrounding circuit.
The verifier below is a clear-witness relation checker for synthetic fixtures.
"""

import hashlib
import json
import os
import platform
import statistics
import time
from pathlib import Path
from typing import NamedTuple


P = 2**256 - 2**32 - 977
N = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
G = (int('79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798', 16),
     int('483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8', 16))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def affine_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    rx = (slope * slope - x - u) % P
    return rx, (slope * (x - rx) - y) % P


def table_scalar_mul(k):
    point = None
    power = G
    while k:
        if k & 1:
            point = affine_add(point, power)
        power = affine_add(power, power)
        k >>= 1
    return point


def oracle(k):
    # Independent left-to-right Jacobian multiplication with mixed addition of G.
    x, y, z = 0, 1, 0
    gx, gy = G
    for bit in bin(k)[2:]:
        if z:
            yy = y * y % P
            m = 3 * x * x % P
            s = 4 * x * yy % P
            nx = (m * m - 2 * s) % P
            x, y, z = nx, (m * (s - nx) - 8 * yy * yy) % P, 2 * y * z % P
        if bit == '1':
            if z == 0:
                x, y, z = gx, gy, 1
                continue
            zz = z * z % P
            h = (gx * zz - x) % P
            r = (gy * zz * z - y) % P
            # A nonzero proper prefix followed by a one gives 2*prefix+1 <= k < N.
            # Its doubled point can equal neither G nor -G here.
            require(h != 0, 'unexpected oracle addition')
            hh = h * h % P
            hhh = h * hh % P
            v = x * hh % P
            nx = (r * r - hhh - 2 * v) % P
            x, y, z = nx, (r * (v - nx) - y * hhh) % P, z * h % P
    zi = pow(z, -1, P)
    return x * zi**2 % P, y * zi**3 % P


class Node(NamedTuple):
    start: int
    digits: int
    offset: int
    left: int
    right: int


def residues_in_interval(residue, low, high):
    first = low + (residue - low) % N
    return range(first, high + 1, N)


def equal_point_scalars(c, left_offset, b, v_count, root):
    # A = u+L, B = b*v+C-L in units of the node's base point.
    # A=B iff d=b*v-u is congruent to 2L-C. Every integer d in the
    # interval decodes uniquely since 0 <= u < b. Keep the root's scalar bound.
    hits = []
    for d in residues_in_interval(2 * left_offset - c, 1 - b, b * (v_count - 1)):
        u = (-d) % b
        v = (d + u) // b
        require(0 <= v < v_count, 'difference decoding')
        s = b * v + u
        if not root or 0 < s < N:
            hits.append(s)
    return hits


def valid_split(c, left_offset, b, v_count, root):
    right_offset = (c - left_offset) * pow(b, -1, N) % N
    children_finite = (-left_offset) % N >= b and (-right_offset) % N >= v_count
    return children_finite and not equal_point_scalars(c, left_offset, b, v_count, root)


def choose_split(c, start, digits, left_digits, root):
    b = 16**left_digits
    v_count = 16**(digits - left_digits)
    if root:
        # Choose a possible equality only in the unused tail of the 256-bit encoding.
        # The interval certificate checks every congruent representative, including wraps.
        d = b * (N // b) - (b - 2)
        require(d % 2 == 0, 'root parity')
        left = d // 2
        require(valid_split(c, left, b, v_count, True), 'root certificate')
    else:
        # The digest selects public constants. The interval test certifies each choice.
        for attempt in range(4096):
            label = f'SR1/account-tree/v1/{start}/{digits}/{left_digits}/{c}/{attempt}'
            left = int.from_bytes(hashlib.sha256(label.encode('ascii')).digest(), 'big') % N
            if valid_split(c, left, b, v_count, False):
                break
        else:
            raise ValueError('offset search exhausted')
    return left, (c - left) * pow(b, -1, N) % N


def build(shape):
    nodes = []

    def visit(start, digits, c):
        left = right = -1
        if digits > 1:
            width = digits // 2 if shape == 'balanced' else digits - 1
            lc, rc = choose_split(c, start, digits, width, digits == 64)
            left = visit(start, width, lc)
            right = visit(start + width, digits - width, rc)
        nodes.append(Node(start, digits, c, left, right))
        return len(nodes) - 1

    visit(0, 64, 0)
    return nodes


def certify(nodes):
    # A+B is infinity iff local_scalar+C is zero modulo N. Child intervals
    # establish finite inputs. For finite points on secp256k1, equal x means
    # equality or opposition. These are precisely the two cases tested here.
    depths = []
    parents = [0] * len(nodes)
    for i, node in enumerate(nodes):
        root = i == len(nodes) - 1
        c = node.offset
        require(0 <= c < N, 'offset encoding')
        low, high = (1, N - 1) if root else (0, 16**node.digits - 1)
        require(not residues_in_interval(-c, low, high), 'infinite node or opposite operands')
        if node.digits == 1:
            require(node.left == node.right == -1, 'leaf')
            depths.append(0)
            continue
        require(0 <= node.left < node.right < i, 'postorder')
        a, bnode = nodes[node.left], nodes[node.right]
        parents[node.left] += 1
        parents[node.right] += 1
        require((a.start, bnode.start, a.digits + bnode.digits) ==
                (node.start, node.start + a.digits, node.digits), 'digit coverage')
        b = 16**a.digits
        require((a.offset + b * bnode.offset - c) % N == 0, 'offset conservation')
        require(not equal_point_scalars(c, a.offset, b, 16**bnode.digits, root), 'doubling reachable')
        depths.append(1 + max(depths[node.left], depths[node.right]))
    require(parents == [1] * (len(nodes) - 1) + [0], 'tree coverage')
    require(nodes[-1][:3] == (0, 64, 0), 'root statement')
    return depths[-1]


def tables_for(nodes):
    tables = {}
    digest = hashlib.sha256()
    for i, node in enumerate(nodes):
        if node.digits != 1:
            continue
        scale = 16**node.start
        step = table_scalar_mul(scale)
        first = node.offset * scale % N
        point = table_scalar_mul(first)
        table = []
        for digit in range(16):
            require(point is not None, 'infinite table entry')
            x, y = point
            require((y*y - x*x*x - 7) % P == 0, 'off-curve table entry')
            require(point == oracle((first + digit * scale) % N), 'independent table mismatch')
            digest.update(x.to_bytes(32, 'big') + y.to_bytes(32, 'big'))
            table.append(point)
            point = affine_add(point, step)
        tables[i] = table
    return tables, digest.hexdigest()


def make_witness(scalar, nodes, tables):
    points, trace = [], []
    for i, node in enumerate(nodes):
        if node.digits == 1:
            points.append(tables[i][(scalar >> (4 * node.start)) & 15])
            continue
        x, y = points[node.left]
        u, v = points[node.right]
        slope = (v - y) * pow((u - x) % P, -1, P) % P
        rx = (slope * slope - x - u) % P
        ry = (slope * (x - rx) - y) % P
        trace.append((slope, rx, ry))
        points.append((rx, ry))
    return trace


def verify(scalar, target, trace, nodes, tables):
    if not 0 < scalar < N or len(trace) != len(nodes) - len(tables):
        return False
    points = []
    cursor = 0
    for i, node in enumerate(nodes):
        if node.digits == 1:
            points.append(tables[i][(scalar >> (4 * node.start)) & 15])
            continue
        x, y = points[node.left]
        u, v = points[node.right]
        slope, rx, ry = trace[cursor]
        cursor += 1
        if not all(0 <= word < P for word in (slope, rx, ry)):
            return False
        if ((slope * (u - x) - (v - y)) % P or
                (slope * slope - x - u - rx) % P or
                (slope * (x - rx) - y - ry) % P):
            return False
        points.append((rx, ry))
    return points[-1] == target


def fixtures():
    values = {1, 2, N - 2, N - 1}
    for i in range(1, 64):
        boundary = 16**i
        values.update((boundary - 1, boundary, boundary + 1))
    for i in range(24):
        digest = hashlib.sha256(f'SR1/account-tree/fixture/{i}'.encode()).digest()
        values.add(1 + int.from_bytes(digest, 'big') % (N - 1))
    return sorted(values)


def controls(nodes, tables, trace, target):
    root = nodes[-1]
    left = nodes[root.left]
    right = nodes[root.right]
    b = 16**left.digits
    # L=1 plants equality at u=b-2, v=1. Dropping its guard would be unsound.
    require(2*b - 2 in equal_point_scalars(0, 1, b, 16**right.digits, True), 'missed equality control')
    require(not valid_split(0, 0, b, 16**right.digits, True), 'missed infinity control')
    altered = list(nodes)
    altered[root.left] = left._replace(offset=(left.offset + 1) % N)
    try:
        certify(altered)
    except ValueError:
        pass
    else:
        raise ValueError('accepted changed offset')
    for column in range(3):
        bad = trace.copy()
        row = list(bad[0])
        row[column] = (row[column] + 1) % P
        bad[0] = tuple(row)
        require(not verify(1, target, bad, nodes, tables), 'accepted changed relation word')
    alias = trace.copy()
    m, x, y = alias[0]
    alias[0] = (m + P, x, y)
    for s, public, witness in [(1, target, alias), (1, target, trace[:-1]),
                               (1, target, trace + trace[:1]), (2, target, trace),
                               (1, (G[0], -G[1] % P), trace), (0, target, trace), (N, target, trace)]:
        require(not verify(s, public, witness, nodes, tables), 'accepted invalid witness or statement')


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    samples = fixtures()
    targets = {s: oracle(s) for s in samples}
    require(targets[1] == G and targets[N-1] == (G[0], -G[1] % P), 'oracle anchors')
    profiles, plans = {}, {}
    for name in ('serial', 'balanced'):
        nodes = build(name)
        depth = certify(nodes)
        tables, table_hash = tables_for(nodes)
        joins = len(nodes) - len(tables)
        require(len(tables) == 64 and joins == 63, 'schedule size')
        require(depth == {'serial': 63, 'balanced': 6}[name], 'schedule depth')
        corpus = []
        for s in samples:
            trace = make_witness(s, nodes, tables)
            require(verify(s, targets[s], trace, nodes, tables), 'account key mismatch')
            corpus.append((s, targets[s], trace))
        controls(nodes, tables, corpus[0][2], targets[1])
        plans[name] = (nodes, tables, corpus)
        profiles[name] = {'affine_joins': joins, 'dependent_affine_joins': depth,
                          'affine_multiplication_equations': 3 * joins,
                          'table_bytes_xy': sum(map(len, tables.values())) * 64,
                          'table_sha256': table_hash, 'corpus_check_thread_ns': []}
    for repeat in range(9):
        order = ('serial', 'balanced') if repeat % 2 == 0 else ('balanced', 'serial')
        for name in order:
            nodes, tables, corpus = plans[name]
            start = time.thread_time_ns()
            for s, target, trace in corpus:
                require(verify(s, target, trace, nodes, tables), 'timed replay mismatch')
            profiles[name]['corpus_check_thread_ns'].append(time.thread_time_ns() - start)
    delta = [a-b for a, b in zip(profiles['serial']['corpus_check_thread_ns'],
                                profiles['balanced']['corpus_check_thread_ns'])]
    print(json.dumps({'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
                      'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'machine': platform.machine(), 'python': platform.python_version(), 'cpu': cpu,
                      'scalar_fixtures': len(samples), 'profiles': profiles,
                      'median_paired_serial_minus_balanced_ns_per_corpus': statistics.median(delta),
                      'scope': 'Affine relations over secp256k1 with canonical scalar and fixed public digit tables. Depth counts dependencies between affine joins. CPU samples cover clear-witness relation checks. Scalar range and private lookup circuit costs, BabyBear lowering, HMAC linkage, proof bytes and proof verification time are outside this comparison.'}, sort_keys=True))


if __name__ == '__main__':
    main()

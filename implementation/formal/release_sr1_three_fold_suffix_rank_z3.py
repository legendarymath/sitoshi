"""Compare two encodings of a public FRI suffix with identical verifier inputs.

The prefix supplies authenticated evaluations of the first polynomial. In this
component test those inputs come from the fixture. Roots and final coefficients
are common to both encodings. No intermediate evaluation is credited as a
free input. Run as a script on the Core pod to replay the release gates.
"""
import hashlib
import json
import os
import re
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
FIELD = 2**64 - 2**32 + 1
N = 2048
DEGREE_BOUND = 128
ROUNDS = 3
QUERIES = 81
W = pow(7, (FIELD - 1) // N, FIELD)
DOMAIN = [pow(W, i, FIELD) for i in range(N)]
BEGIN = '// BEGIN release-sr1-three-fold-suffix-rank'
END = '// END release-sr1-three-fold-suffix-rank'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def scalar(x):
    return struct.pack('<Q', x)


def evaluate(coeff, x):
    value = 0
    for a in reversed(coeff):
        value = (value * x + a) % FIELD
    return value


def fold_coeff(coeff, beta):
    return [(a + beta * b) % FIELD for a, b in zip(coeff[::2], coeff[1::2])]


def challenge(state, root):
    state = digest(b'fold' + state + root)
    return state, int.from_bytes(state, 'little') % FIELD


def pair_hash(a, b):
    return digest(b'L' + scalar(a) + scalar(b))


def parent(a, b):
    return digest(b'N' + a + b)


def tree(values):
    half = len(values) // 2
    nodes = [pair_hash(a, b) for a, b in zip(values[:half], values[half:])]
    levels = [nodes]
    while len(nodes) > 1:
        nodes = [parent(a, b) for a, b in zip(nodes[::2], nodes[1::2])]
        levels.append(nodes)
    return levels


def fixture(panel):
    initial = digest(b'Sitoshi/public-three-fold/v1' + scalar(panel))
    state = initial
    coeff = [int.from_bytes(digest(b'coefficient' + initial + scalar(i)), 'little') % FIELD for i in range(DEGREE_BOUND)]
    current = coeff
    layers = []
    roots = []
    for layer in range(ROUNDS):
        values = [evaluate(current, x) for x in DOMAIN[::2**layer]]
        levels = tree(values)
        root = levels[-1][0]
        layers.append((values, levels))
        roots.append(root)
        state, beta = challenge(state, root)
        current = fold_coeff(current, beta)
    return initial, coeff, layers, roots, current


def betas_for(initial, roots):
    state = initial
    betas = []
    for root in roots:
        state, beta = challenge(state, root)
        betas.append(beta)
    return state, betas


def positions(state, terminal, clustered):
    seed = digest(b'queries' + state + b''.join(map(scalar, terminal)))
    modulus, target = (N // 8, 11) if clustered else (N, QUERIES)
    chosen = []
    counter = 0
    while len(chosen) < target:
        word = digest(seed + scalar(counter))
        counter += 1
        i = int.from_bytes(word[:4], 'little') % modulus
        if i not in chosen:
            chosen.append(i)
    if clustered:
        return sorted([j + t * modulus for j in chosen[:10] for t in range(8)] + chosen[10:])
    return sorted(chosen)


class Reader:
    def __init__(self, wire):
        self.wire = wire
        self.offset = 0

    def take(self, n):
        end = self.offset + n
        require(end <= len(self.wire), 'short opening')
        result = self.wire[self.offset:end]
        self.offset = end
        return result

    def field(self):
        value = int.from_bytes(self.take(8), 'little')
        require(value < FIELD, 'noncanonical scalar')
        return value

    def finish(self):
        require(self.offset == len(self.wire), 'trailing opening data')


def path_wire(layers, indices):
    out = bytearray()
    known = set(indices)
    for values, levels in layers:
        half = len(values) // 2
        pairs = sorted({i % half for i in known})
        for i in pairs:
            for pos in (i, i + half):
                if pos not in known:
                    out.extend(scalar(values[pos]))
        active = set(pairs)
        for nodes in levels[:-1]:
            for i in sorted(active):
                if (i ^ 1) not in active:
                    out.extend(nodes[i ^ 1])
            active = {i // 2 for i in active}
        known = set(pairs)
    return bytes(out)


def check_paths(initial, roots, terminal, incoming, wire):
    reader = Reader(wire)
    state = initial
    known = dict(incoming)
    inverse_two = (FIELD + 1) // 2
    for layer, root in enumerate(roots):
        state, beta = challenge(state, root)
        stride = 2**layer
        half = N // (2 * stride)
        pairs = sorted({i % half for i in known})
        nodes = {}
        folded = {}
        for i in pairs:
            a = known[i] if i in known else reader.field()
            b = known[i + half] if i + half in known else reader.field()
            nodes[i] = pair_hash(a, b)
            inverse_x = DOMAIN[(-i * stride) % N]
            folded[i] = ((a + b) + beta * (a - b) * inverse_x) * inverse_two % FIELD
        width = half
        while width > 1:
            for i in sorted(nodes):
                if (i ^ 1) not in nodes:
                    nodes[i ^ 1] = reader.take(32)
            nodes = {i // 2: parent(h, nodes[i + 1]) for i, h in nodes.items() if i % 2 == 0}
            width //= 2
        require(nodes[0] == root, 'Merkle path root')
        known = folded
    reader.finish()
    for i, value in known.items():
        require(value == evaluate(terminal, DOMAIN[i * 2**ROUNDS]), 'terminal evaluation')


def terminal_weights(betas):
    weights = [1]
    for beta in betas:
        weights += [w * beta % FIELD for w in weights]
    return weights


def reduced_system(betas, terminal, incoming):
    matrix = []
    for i, y in sorted(incoming.items()):
        x = DOMAIN[i]
        powers = [1]
        for _ in range(1, DEGREE_BOUND):
            powers.append(powers[-1] * x % FIELD)
        matrix.append(powers + [y])
    weights = terminal_weights(betas)
    for j, value in enumerate(terminal):
        row = [0] * DEGREE_BOUND
        row[8*j:8*j+8] = weights
        matrix.append(row + [value])
    pivots = []
    for col in range(DEGREE_BOUND):
        k = len(pivots)
        pivot = next((r for r in range(k, len(matrix)) if matrix[r][col]), None)
        if pivot is None:
            continue
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        inverse = pow(matrix[k][col], -1, FIELD)
        normalized = [a * inverse % FIELD for a in matrix[k]]
        matrix[k] = normalized
        for r, row in enumerate(matrix):
            factor = row[col]
            if r != k and factor:
                matrix[r] = [(a - factor*b) % FIELD for a, b in zip(row, normalized)]
        pivots.append(col)
        if len(pivots) == len(matrix):
            break
    require(all(not any(row) for row in matrix[len(pivots):]), 'inconsistent public inputs')
    pivot_set = set(pivots)
    free = [i for i in range(DEGREE_BOUND) if i not in pivot_set]
    return matrix[:len(pivots)], pivots, free


def check_rebuild(initial, roots, terminal, incoming, wire):
    _, betas = betas_for(initial, roots)
    rows, pivots, free = reduced_system(betas, terminal, incoming)
    reader = Reader(wire)
    coeff = [0] * DEGREE_BOUND
    for j in free:
        coeff[j] = reader.field()
    reader.finish()
    for col, row in zip(pivots, rows):
        coeff[col] = (row[-1] - sum(row[j] * coeff[j] for j in free)) % FIELD
    for layer, (root, beta) in enumerate(zip(roots, betas)):
        values = [evaluate(coeff, x) for x in DOMAIN[::2**layer]]
        require(tree(values)[-1][0] == root, 'rebuilt root')
        coeff = fold_coeff(coeff, beta)
    require(coeff == terminal, 'terminal coefficients')


def z3_fold_identity():
    a = z3.Ints('a0 a1 a2 a3 a4 a5 a6 a7')
    b = z3.Ints('b0 b1 b2')
    folded = a
    for beta in b:
        folded = [x + beta*y for x, y in zip(folded[::2], folded[1::2])]
    direct = sum(a[i] * (b[0] if i & 1 else 1) * (b[1] if i & 2 else 1) * (b[2] if i & 4 else 1) for i in range(8))
    solver = z3.Solver()
    solver.add(z3.simplify(folded[0] - direct, som=True) != 0)
    require(solver.check() == z3.unsat, 'three-fold coefficient identity')


def rejected(check, args, wire):
    try:
        check(*args, wire)
    except ValueError:
        return
    raise RuntimeError('invalid opening accepted')


def measure(panel, clustered):
    initial, coeff, layers, roots, terminal = fixture(panel)
    state, betas = betas_for(initial, roots)
    indices = positions(state, terminal, clustered)
    incoming = {i: layers[0][0][i] for i in indices}
    require(len(incoming) == QUERIES, 'query count')
    _, pivots, free = reduced_system(betas, terminal, incoming)
    paths = path_wire(layers, indices)
    residual = b''.join(scalar(coeff[i]) for i in free)
    require(len(residual) >= (328 if clustered else 248), 'rank bound')
    args = (initial, roots, terminal, incoming)
    methods = [(check_paths, paths), (check_rebuild, residual)]
    times = [[], []]
    for check, wire in methods:
        check(*args, wire)
        rejected(check, args, wire[:-1])
        rejected(check, args, wire + bytes(1))
        rejected(check, args, bytes([wire[0] ^ 1]) + wire[1:])
        changed_terminal = terminal.copy()
        changed_terminal[0] = (changed_terminal[0] + 1) % FIELD
        rejected(check, (initial, roots, changed_terminal, incoming), wire)
    rejected(check_rebuild, args, scalar(FIELD) + residual[8:])
    for repeat in range(4):
        for m in ((0, 1) if repeat % 2 == 0 else (1, 0)):
            check, wire = methods[m]
            start = time.process_time_ns()
            check(*args, wire)
            times[m].append(time.process_time_ns() - start)
    return dict(panel=panel, schedule='clustered-control' if clustered else 'transcript', rank=len(pivots), path_B=len(paths), residual_B=len(residual), path_cpu_ns=times[0], rebuild_cpu_ns=times[1], residual_sha256=digest(residual).hex())


def replay_1505():
    script = Path('implementation/formal/release_independent_signer_witness_frontier_z3.py')
    with tempfile.TemporaryDirectory(prefix='sitoshi-release-replay-') as tmp:
        mirror = Path(tmp)
        for directory in ('specs', 'implementation', 'benchmarks'):
            shutil.copytree(ROOT / directory, mirror / directory, ignore=shutil.ignore_patterns('__pycache__'))
        run = subprocess.run([sys.executable, str(mirror / script)], cwd=mirror, stdout=subprocess.PIPE, text=True, check=True)
        for observed in ('49896', '51650'):
            require(re.search(r'(?<![0-9])' + observed + r'(?![0-9])', run.stdout.replace(',', '')) is not None, 'missing Turn 1505 boundary ' + observed)


def release_hashes():
    folder = ROOT / 'specs/releases'
    manifest = (folder / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    out = {}
    for minor in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        lines = [line for line in manifest.splitlines() if name in line]
        require(len(lines) == 1, 'release manifest entry ' + name)
        actual = digest((folder / name).read_bytes()).hex()
        require(actual in lines[0].lower().split(), 'release checksum ' + name)
        out[name] = actual
    return out


def archive(rows):
    target = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    ordinary = [r for r in rows if r['schedule'] == 'transcript']
    control = [r for r in rows if r['schedule'] == 'clustered-control']
    text = [BEGIN, '= Reconstructing three public FRI layers', '', 'The verifier starts with 81 evaluations of a polynomial of degree below 128 on a 2,048-point Goldilocks domain. A full proof must authenticate those evaluations in its prefix. Both encodings receive the same three Merkle roots and the same 16 terminal coefficients. All fixture leaves are public and unsalted.', '', 'Three binary folds give 16 linear constraints on the original coefficients. The verifier also has one equation per distinct incoming position. It reduces the combined system and reads one canonical eight-byte field element per free coefficient in ascending coefficient order. It checks every rebuilt root and the terminal polynomial. This rank accounts for linear side information only.', '']
    for name, group in [('Transcript-derived schedules', ordinary), ('Clustered controls', control)]:
        a = [r['path_B'] for r in group]
        b = [r['residual_B'] for r in group]
        p = statistics.median(t for r in group for t in r['path_cpu_ns']) / 1e6
        q = statistics.median(t for r in group for t in r['rebuild_cpu_ns']) / 1e6
        text.append(f'{name} used {min(a):,} to {max(a):,} additional bytes for Merkle paths and sibling values, and {min(b):,} to {max(b):,} for free coefficients. Median Python verification CPU times on one pinned Core pod thread were {p:.3f} ms and {q:.3f} ms respectively across {4*len(group)} timed reads per encoding.\n')
    text += ['Ten complete eight-point groups make at least ten equations redundant. The serialized residual therefore depends on query placement. The component supplies no seed-recovery proof or wallet privacy guarantee.', '', 'Turn 1505 independently remains reproducible for the 49,896-byte and 51,650-byte mixed Falcon and ML-DSA witness panels and the SIT-BIP-0413 adoption replay. At Turn 1508, public v0.7 had seven archived release checksums through v0.7. The next release had one of five approvals and the SIT-BIP-0501 privacy veto remained open.', END]
    block = '\n'.join(text)
    before = target.read_bytes()
    original = before.decode('utf-8')
    require(original.count(BEGIN) == original.count(END) <= 1, 'ambiguous archive markers')
    if BEGIN in original:
        start = original.index(BEGIN)
        stop = original.index(END, start) + len(END)
        updated = original[:start] + block + original[stop:]
    else:
        updated = original + '\n\n' + block + '\n'
    with tempfile.NamedTemporaryFile(dir=target.parent, suffix='.typ', delete=False) as stream:
        staged = Path(stream.name)
        stream.write(updated.encode('utf-8'))
    try:
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True)
        require(target.read_bytes() == before, 'archive changed during verification')
        shutil.copymode(target, staged)
        os.replace(staged, target)
    finally:
        staged.unlink(missing_ok=True)


def main():
    require(pow(W, N // 2, FIELD) == FIELD - 1, 'domain order')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    z3_fold_identity()
    rows = [measure(panel, clustered) for panel in range(3) for clustered in (False, True)]
    replay_1505()
    hashes = release_hashes()
    archive(rows)
    print(json.dumps(dict(status='PASS', cpu=cpu, z3=z3.get_version_string(), three_fold_identity='unsat', panels=rows, turn_1505='replayed', release_sha256=hashes, archive='compiled and recorded')))


if __name__ == '__main__':
    main()

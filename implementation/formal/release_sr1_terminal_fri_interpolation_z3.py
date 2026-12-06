"""Verify a public binary FRI terminal round using incoming evaluations.

The preceding round must authenticate the incoming values. The terminal
polynomial and current root are common verifier inputs. Leaves are unsalted.
Run from any directory with python3, z3, oqs and typst on the Core pod.
"""
import argparse
import hashlib
import json
import os
import platform
import random
import re
import statistics
import struct
import subprocess
import tempfile
import time
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2**64 - 2**32 + 1
N = 512
D = 16
OMEGA = pow(7, (P - 1) // N, P)
X = [pow(OMEGA, i, P) for i in range(N // 2)]
U64 = struct.Struct('<Q')
COUNTS = (1, 8, 15, 16, 17, 81)
MARK = '// release-sr1-public-terminal-interpolation-v1'


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(b):
    return hashlib.sha256(b).digest()


def field_bytes(values):
    return b''.join(U64.pack(v) for v in values)


def evaluate(coeff, x):
    result = 0
    for c in reversed(coeff):
        result = (result * x + c) % P
    return result


def inverse(v):
    require(v % P != 0, 'singular interpolation point')
    return pow(v, -1, P)


def leaf(i, positive, negative):
    return digest(b'L' + struct.pack('<HQQ', i, positive, negative))


def parent(a, b):
    return digest(b'I' + a + b)


def tree_of(leaves):
    levels = [leaves]
    while len(levels[-1]) > 1:
        level = levels[-1]
        levels.append([parent(level[i], level[i + 1]) for i in range(0, len(level), 2)])
    return levels


def challenge(root):
    for counter in range(1024):
        b = int.from_bytes(digest(b'beta' + root + struct.pack('<I', counter)), 'little') % P
        if pow(b, N, P) != 1:
            return b
    raise ValueError('fixture challenge exhausted')


def observed_odd(i, side, value, beta, folded):
    x = X[i] if side == 0 else -X[i]
    y = x * x % P
    g = evaluate(folded, y)
    return y, (value - g) * inverse(x - beta) % P


def interpolate(points):
    # Incremental interpolation in the monomial basis. basis vanishes at
    # every previous abscissa, leaving the previous evaluations unchanged.
    coeff = [0] * len(points)
    basis = [1]
    for y, target in points:
        factor = (target - evaluate(coeff, y)) * inverse(evaluate(basis, y)) % P
        for j, b in enumerate(basis):
            coeff[j] = (coeff[j] + factor * b) % P
        expanded = [0] * (len(basis) + 1)
        for j, b in enumerate(basis):
            expanded[j] = (expanded[j] - y * b) % P
            expanded[j + 1] = (expanded[j + 1] + b) % P
        basis = expanded
    return coeff


def complete_pair(i, odd_at_y, beta, folded):
    x = X[i]
    g = evaluate(folded, x * x % P)
    return (g + (x - beta) * odd_at_y) % P, (g + (-x - beta) * odd_at_y) % P


def validate_context(obs, folded):
    require(len(folded) == D and all(0 <= x < P for x in folded), 'terminal polynomial')
    require(len({i for i, _, _ in obs}) == len(obs), 'duplicate pair')
    require(all(0 <= i < N // 2 and s in (0, 1) and 0 <= v < P for i, s, v in obs), 'incoming value')


def rebuild(wire, obs, beta, folded, root):
    validate_context(obs, folded)
    k = min(len(obs), D)
    require(len(wire) == 8 * (D - k), 'residual length')
    high = [v for (v,) in struct.iter_unpack('<Q', wire)]
    require(all(v < P for v in high), 'noncanonical field element')
    points = []
    for i, side, value in obs[:k]:
        y, o = observed_odd(i, side, value, beta, folded)
        points.append((y, (o - pow(y, k, P) * evaluate(high, y)) % P))
    odd = interpolate(points) + high
    pairs = [complete_pair(i, evaluate(odd, x * x % P), beta, folded) for i, x in enumerate(X)]
    require(all(pairs[i][side] == value for i, side, value in obs), 'incoming value disagrees')
    computed = tree_of([leaf(i, *pair) for i, pair in enumerate(pairs)])[-1][0]
    require(computed == root, 'rebuilt root')


def encode_paths(levels, obs):
    indices = {i for i, _, _ in obs}
    siblings = []
    for level in levels[:-1]:
        siblings.extend(level[i ^ 1] for i in sorted(indices) if (i ^ 1) not in indices)
        indices = {i // 2 for i in indices}
    return b''.join(siblings)


def verify_paths(wire, obs, beta, folded, root):
    # A strong comparison: both readers may derive the other member of a
    # pair from a known incoming evaluation and the terminal polynomial.
    validate_context(obs, folded)
    nodes = {}
    for i, side, value in obs:
        _, o = observed_odd(i, side, value, beta, folded)
        nodes[i] = leaf(i, *complete_pair(i, o, beta, folded))
    pos = 0
    for _ in range((N // 2).bit_length() - 1):
        current = dict(nodes)
        for i in sorted(nodes):
            if (i ^ 1) not in nodes:
                require(pos + 32 <= len(wire), 'short path')
                current[i ^ 1] = wire[pos:pos + 32]
                pos += 32
        nodes = {j: parent(current[2*j], current[2*j+1]) for j in {i // 2 for i in nodes}}
    require(pos == len(wire) and nodes.get(0) == root, 'path framing or root')


def rejects(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError('negative control accepted')


def algebra_gate():
    require(pow(OMEGA, N // 2, P) == P - 1 and len({x*x % P for x in X}) == N // 2, 'domain')
    x, b, e, o = z3.Ints('x b even odd')
    folded = e + b * o
    identity = z3.simplify(folded + (x - b) * o - (e + x * o), som=True)
    solver = z3.Solver()
    solver.add(identity != 0)
    require(solver.check() == z3.unsat, 'polynomial reconstruction identity')
    # In F_17 ask whether two degree-below-three odd polynomials can
    # disagree after matching t distinct squared positions. A difference
    # polynomial represents every possible pair of candidate polynomials.
    coeff = z3.Ints('a0 a1 a2')
    checks = {}
    for t in range(5):
        s = z3.Solver()
        s.add(*[z3.And(c >= 0, c < 17) for c in coeff], z3.Or(*[c != 0 for c in coeff]))
        for y in (1, 4, 9, 16)[:t]:
            s.add(sum(c * y**j for j, c in enumerate(coeff)) % 17 == 0)
        result = s.check()
        require(result == (z3.sat if t < 3 else z3.unsat), 'toy field rank')
        checks[t] = str(result)
    return {'integer_polynomial_identity_counterexample': 'unsat', 'F17_nonunique_by_point_count': checks}


def witness_replay():
    lengths = []
    for name in ('Falcon-padded-512', 'ML-DSA-44'):
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            msg = b'Sitoshi release framing check'
            sig = signer.sign(msg)
            stack = b'\x01\xfd' + struct.pack('<H', len(sig)) + sig
            require(253 <= len(sig) <= 65535 and struct.unpack_from('<H', stack, 2)[0] == len(stack) - 4, 'wire length')
            with oqs.Signature(name) as verifier:
                require(verifier.verify(msg, stack[4:], pk), 'signature verification')
            lengths.append(len(stack))
    f, m = lengths
    totals = [f * (64 - n) + m * n for n in (4, 5)]
    n = z3.Int('ml_signers')
    s = z3.Solver()
    s.add(n >= 5, n <= 64, (64 - n) * f + n * m < 50000)
    require(totals == [49896, 51650] and s.check() == z3.unsat, 'Turn 1505 boundary')
    return {'representative_stack_B': lengths, 'four_five_ml_total_B': totals, 'five_or_more_below_50000': 'unsat'}


def fixtures():
    measurements = {t: [] for t in COUNTS}
    for seed in range(5):
        rng = random.Random(751600 + seed)
        f = [rng.randrange(P) for _ in range(2 * D)]
        pairs = [(evaluate(f, x), evaluate(f, -x)) for x in X]
        levels = tree_of([leaf(i, *pair) for i, pair in enumerate(pairs)])
        root = levels[-1][0]
        beta = challenge(root)
        odd = f[1::2]
        folded = [(e + beta * o) % P for e, o in zip(f[::2], odd)]
        qrng = random.Random(digest(b'queries' + root + field_bytes(folded)))
        indices = qrng.sample(range(len(X)), max(COUNTS))
        sides = [qrng.randrange(2) for _ in indices]
        for t in COUNTS:
            obs = [(i, s, pairs[i][s]) for i, s in zip(indices[:t], sides[:t])]
            paths = encode_paths(levels, obs)
            residual = field_bytes(odd[min(D, t):])
            args = (obs, beta, folded, root)
            bad_obs = list(obs)
            i, side, v = bad_obs[-1]
            bad_obs[-1] = (i, side, (v + 1) % P)
            wrong_fold = list(folded)
            wrong_fold[0] = (wrong_fold[0] + 1) % P
            for fn, wire in ((verify_paths, paths), (rebuild, residual)):
                fn(wire, *args)
                rejects(fn, wire + b'\x00', *args)
                rejects(fn, wire, bad_obs, beta, folded, root)
                rejects(fn, wire, obs, beta, wrong_fold, root)
                rejects(fn, wire, obs, beta, folded, bytes(32))
                if wire:
                    rejects(fn, wire[:-1], *args)
                    rejects(fn, bytes([wire[0] ^ 1]) + wire[1:], *args)
            if residual:
                rejects(rebuild, U64.pack(P) + residual[8:], *args)
            rejects(rebuild, residual, obs + [obs[0]], beta, folded, root)
            clocks = [[], []]
            modes = [(verify_paths, paths), (rebuild, residual)]
            for rep in range(4):
                for ix in ((0, 1) if (seed + rep) % 2 == 0 else (1, 0)):
                    fn, wire = modes[ix]
                    start = time.thread_time_ns()
                    fn(wire, *args)
                    clocks[ix].append(time.thread_time_ns() - start)
            measurements[t].append({'path_B': len(paths), 'residual_B': len(residual), 'path_ns': clocks[0], 'rebuild_ns': clocks[1], 'root': root.hex()})
    rows = {}
    for t, samples in measurements.items():
        rows[t] = {'median_path_B': statistics.median(s['path_B'] for s in samples), 'residual_B': samples[0]['residual_B'], 'median_path_cpu_ns': statistics.median(v for s in samples for v in s['path_ns']), 'median_rebuild_cpu_ns': statistics.median(v for s in samples for v in s['rebuild_ns'])}
    require(rows[15]['residual_B'] == 8 and rows[16]['residual_B'] == 0 and all(rows[t]['median_path_B'] > rows[t]['residual_B'] for t in COUNTS), 'fixture byte gate')
    return rows, measurements


def public_hashes():
    directory = ROOT / 'specs/releases'
    entries = {}
    for line in (directory / 'SHA256SUMS.txt').read_text().splitlines():
        h = re.search(r'\b[0-9a-fA-F]{64}\b', line)
        n = re.search(r'Sitoshi-PQ-BTC-v0\.[1-7]\.pdf\b', line)
        require(h and n and n[0] not in entries, 'release manifest entry')
        actual = hashlib.sha256((directory / n[0]).read_bytes()).hexdigest()
        require(actual == h[0].lower(), 'public release checksum')
        entries[n[0]] = actual
    require(len(entries) == 7 and entries['Sitoshi-PQ-BTC-v0.7.pdf'] == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334', 'release inventory')
    return entries


def archive(rows):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    old = path.read_bytes()
    if MARK.encode() in old:
        return 'previously recorded'
    row = rows[16]
    note = f'''\n\n{MARK}
== Rebuilding a public FRI terminal round

Turn 1504 measured 2,845,804 bytes for the direct encoding and 2,768,452 bytes for the compact encoding across 12 public transcripts. A separate terminal-round experiment used 512 rows, 256 unsalted pair leaves and a polynomial of degree below 32. Both readers received the same root, terminal polynomial and previously authenticated incoming values. At 15 distinct pair positions the new reader needed 8 more bytes. At 16 it needed zero. The path reader at 16 positions used a median {row['median_path_B']:g} sibling bytes across five fixtures. The median single-core Python verification times at 16 positions were {row['median_path_cpu_ns']/1e6:.3f} ms for paths and {row['median_rebuild_cpu_ns']/1e6:.3f} ms for reconstruction.

Write the original polynomial as an even part plus the evaluation point times an odd part, both evaluated at the squared point. The terminal fold supplies the even part plus the folding challenge times the odd part. Subtraction therefore determines one odd-part evaluation at each distinct incoming pair when the incoming point differs from the challenge. Sixteen distinct evaluations determine the odd-part polynomial. The verifier reconstructs every leaf, checks all incoming values and compares the resulting root with the commitment. Each incoming value must already be bound by the preceding round.

The experiment measures extra data and verification work for one public round. Unrevealed leaf salts would require a separate reconstruction argument. Applying this codec to Turn 1504 requires a matched full-wire replay. Seed privacy and the complete recovery proof remain under review.
'''
    with tempfile.TemporaryDirectory(dir=path.parent) as scratch:
        candidate = Path(scratch) / 'archive.typ'
        candidate.write_bytes(old + note.encode('utf-8'))
        # Keep the input adjacent to the real source for relative imports.
        fd, name = tempfile.mkstemp(dir=path.parent, suffix='.typ')
        os.close(fd)
        staged = Path(name)
        try:
            staged.write_bytes(candidate.read_bytes())
            staged.chmod(path.stat().st_mode & 0o777)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(scratch) / 'private.pdf')], cwd=ROOT, check=True)
            require(path.read_bytes() == old, 'archive changed during verification')
            os.replace(staged, path)
        finally:
            staged.unlink(missing_ok=True)
    return 'compiled and recorded'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    options = parser.parse_args()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    algebra = algebra_gate()
    baseline = witness_replay()
    rows, raw = fixtures()
    hashes = public_hashes()
    result = {'status': 'PASS', 'arch': platform.machine(), 'core': core, 'z3': z3.get_version_string(), 'field': P, 'domain_rows': N, 'odd_coefficients': D, 'algebra': algebra, 'turn1505_framing_replay': baseline, 'rows': rows, 'samples': raw, 'release_sha256': hashes}
    result['archive'] = archive(rows) if options.record else 'check only'
    print(json.dumps(result, separators=(',', ':')))


if __name__ == '__main__':
    main()

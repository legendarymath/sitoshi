"""Independent R-T1 reference for a public 512-row binary FRI terminal layer.

The caller supplies the authenticated root, fold challenge, folded coefficients,
and verifier-derived ordered query schedule. Each incoming value belongs to one
entry of that schedule. The residual is a suffix of the odd-part coefficients.
This module defines its fixture's Merkle encoding explicitly. It measures no
private recovery proof and does not establish production wire compatibility.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import shutil
import struct
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2**64 - 2**32 + 1
N = 512
K = 16
OMEGA = pow(7, (P - 1) // N, P)
DOMAIN = tuple(pow(OMEGA, i, P) for i in range(N))
MARKER = '// release-sr1-rt1-pair-rank-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def scalar(value):
    return type(value) is int and 0 <= value < P


def evaluate(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value * x + coefficient) % P
    return value


def commitment(rows):
    require(len(rows) == N, 'wrong Merkle layer length')
    nodes = [hashlib.sha256(struct.pack('<Q', value)).digest() for value in rows]
    while len(nodes) > 1:
        nodes = [hashlib.sha256(nodes[i] + nodes[i + 1]).digest()
                 for i in range(0, len(nodes), 2)]
    return nodes[0]


def check_schedule(indices, beta):
    require(scalar(beta), 'noncanonical fold challenge')
    require(len(indices) > 0, 'empty schedule')
    require(all(type(i) is int and 0 <= i < N for i in indices), 'bad row index')


def residual(coefficients, indices, beta):
    check_schedule(indices, beta)
    require(len(coefficients) == 2 * K and all(map(scalar, coefficients)), 'bad source')
    pairs = {i % (N // 2) for i in indices if DOMAIN[i] != beta}
    rank = min(K, len(pairs))
    return b''.join(struct.pack('<Q', v) for v in coefficients[1::2][rank:])


def interpolate(points):
    # Return exactly len(points) coefficients, including leading zeros.
    coefficients = []
    basis = [1]
    for x, target in points:
        divisor = evaluate(basis, x)
        require(divisor != 0, 'duplicate interpolation coordinate')
        scale = (target - evaluate(coefficients, x)) * pow(divisor, -1, P) % P
        coefficients.append(0)
        coefficients = [(a + scale * b) % P for a, b in zip(coefficients, basis)]
        higher = [0] + basis
        lower = basis + [0]
        basis = [(a - x * b) % P for a, b in zip(higher, lower)]
    return coefficients


def verify_terminal(root, folded, beta, indices, incoming, wire):
    check_schedule(indices, beta)
    require(len(folded) == K and all(map(scalar, folded)), 'bad folded coefficients')
    require(len(incoming) == len(indices) and all(map(scalar, incoming)), 'bad incoming vector')
    require(isinstance(root, bytes) and len(root) == 32, 'bad root encoding')
    require(isinstance(wire, bytes), 'bad residual encoding')
    # F(x) = G(x²) + (x-beta) B(x²). A row at x=beta still needs checking.
    observations = {}
    for i, value in zip(indices, incoming):
        x = DOMAIN[i]
        y = x * x % P
        if x != beta and y not in observations:
            observations[y] = (value - evaluate(folded, y)) * pow((x - beta) % P, -1, P) % P
    basis = sorted(observations.items())[:K]
    rank = len(basis)
    require(len(wire) == 8 * (K - rank), 'wrong residual length')
    high = [v for (v,) in struct.iter_unpack('<Q', wire)]
    require(all(map(scalar, high)), 'noncanonical residual word')
    low_points = [(y, (v - pow(y, rank, P) * evaluate(high, y)) % P) for y, v in basis]
    odd = interpolate(low_points) + high
    rows = []
    for x in DOMAIN:
        y = x * x % P
        rows.append((evaluate(folded, y) + (x - beta) * evaluate(odd, y)) % P)
    require(all(rows[i] == v for i, v in zip(indices, incoming)), 'incoming value mismatch')
    require(commitment(rows) == root, 'rebuilt terminal root mismatch')
    return rank


def matrix_rank(indices, beta):
    # Independent oracle. Form one raw equation per observation and eliminate it.
    # There is no pair grouping or distinct-coordinate formula in this calculation.
    pivots = {}
    for i in indices:
        x = DOMAIN[i]
        row = [(x - beta) * pow(x, 2 * j, P) % P for j in range(K)]
        for j in range(K):
            if row[j] == 0:
                continue
            if j not in pivots:
                inverse = pow(row[j], -1, P)
                pivots[j] = [entry * inverse % P for entry in row]
                break
            factor = row[j]
            row = [(a - factor * b) % P for a, b in zip(row, pivots[j])]
    return len(pivots)


def fold_lemmas():
    # At the fixture pair +1/-1, test uniqueness of its odd-part value under
    # each single-row constraint. beta=1 includes the zero multiplier case.
    result = {}
    for beta in (0, 1, 3):
        for x in (1, -1):
            a, b = z3.Ints('odd_a odd_b')
            solver = z3.Solver()
            solver.set(timeout=10000)
            solver.add(a >= 0, a < P, b >= 0, b < P, a != b)
            solver.add(((x - beta) * (a - b)) % P == 0)
            answer = solver.check()
            require(answer == (z3.sat if x == beta else z3.unsat), 'pair uniqueness lemma')
            result[f'x={x},beta={beta}'] = str(answer)
    return result


def must_refuse(*args):
    try:
        verify_terminal(*args)
    except ValueError:
        return
    raise AssertionError('invalid terminal input accepted')


def fixtures():
    require(len(set(DOMAIN)) == N and DOMAIN[N // 2] == P - 1, 'wrong domain')
    rng = random.Random(0x525431)
    totals = {}

    def run(indices, beta, expected=None, controls=False):
        coefficients = [rng.randrange(P) for _ in range(2 * K)]
        folded = [(a + beta * b) % P for a, b in zip(coefficients[::2], coefficients[1::2])]
        source = [evaluate(coefficients, x) for x in DOMAIN]
        root = commitment(source)
        incoming = [source[i] for i in indices]
        wire = residual(coefficients, indices, beta)
        rank = verify_terminal(root, folded, beta, indices, incoming, wire)
        require(rank == matrix_rank(indices, beta), 'independent rank mismatch')
        require(len(wire) == 8 * (K - rank), 'serialized length mismatch')
        if expected is not None:
            require(rank == expected, 'boundary rank mismatch')
        if controls:
            verify_terminal(root, folded, beta, indices[::-1], incoming[::-1], wire)
            for j in range(len(incoming)):
                changed = incoming.copy()
                changed[j] = (changed[j] + 1) % P
                must_refuse(root, folded, beta, indices, changed, wire)
            must_refuse(root, folded, beta, indices, incoming[:-1], wire)
            must_refuse(root, folded, beta, indices, incoming, wire + bytes(8))
            must_refuse(bytes(a ^ 1 for a in root), folded, beta, indices, incoming, wire)
            if wire:
                must_refuse(root, folded, beta, indices, incoming, wire[:-1])
                must_refuse(root, folded, beta, indices, incoming, struct.pack('<Q', P) + wire[8:])
        return rank, len(wire)

    # Repeated identical rows, opposite members of one pair, and saturation.
    for count in (1, 15, 16, 17):
        schedule = list(range(count)) + [0, N // 2, N // 2]
        run(schedule, 0, min(count, K), controls=True)
    require(run([0, 0], DOMAIN[0], 0, True)[1] == 128, 'zero-rank boundary')
    require(run([0, 0, N // 2], DOMAIN[0], 1, True)[1] == 120, 'opposite-row boundary')
    for q in (16, 81):
        sizes = []
        repeated = 0
        for _ in range(64):
            indices = [rng.randrange(N) for _ in range(q)]
            repeated += len({i % (N // 2) for i in indices}) < q
            _, size = run(indices, 0)
            sizes.append(size)
        totals[q] = {'accepted': len(sizes), 'with_repeated_pair': repeated,
                     'residual_min_B': min(sizes), 'residual_max_B': max(sizes)}
    return totals


def existing_witness_replay():
    # The historical verifier can update its archival draft. Give it its own copy.
    previous = Path('implementation/formal/release_independent_signer_witness_frontier_z3.py')
    with tempfile.TemporaryDirectory(prefix='sitoshi-witness-replay-') as tmp:
        replay = Path(tmp)
        for name in ('implementation', 'benchmarks', 'specs', 'site/data'):
            shutil.copytree(ROOT / name, replay / name, ignore=shutil.ignore_patterns('__pycache__'))
        subprocess.run([sys.executable, str(replay / previous)], cwd=replay, check=True)
    return str(previous)


def release_checksums():
    directory = ROOT / 'specs/releases'
    checked = {}
    for line in (directory / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, recorded = line.split(maxsplit=1)
        name = Path(recorded.lstrip('*')).name
        require(name not in checked, 'duplicate release entry')
        actual = hashlib.sha256((directory / name).read_bytes()).hexdigest()
        require(actual == digest.lower(), f'checksum mismatch for {name}')
        checked[name] = actual
    require(checked.get('Sitoshi-PQ-BTC-v0.7.pdf') == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334', 'v0.7 digest mismatch')
    for minor in range(1, 8):
        require(f'Sitoshi-PQ-BTC-v0.{minor}.pdf' in checked, 'missing release checksum')
    return checked


def archive(panel):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    note = f'''{MARKER}
== SR-1 public FRI terminal openings with repeated queries

Turn 1516 supersedes the distinct-pair sampling assumption in Turn 1508. The earlier reader rejected 152 of 400 honest transcripts at 16 queries and 200 of 200 at 81 queries. Its published byte counts apply to the distinct-pair fixtures it measured.

The R-T1 reference reader rebuilds a public layer of 512 rows from 16 folded coefficients, incoming values in verifier query order, and a residual. For a row at coordinate x, the incoming value equals the folded value at x squared plus the odd-part value there times the difference between x and the fold challenge. A row whose coordinate equals the challenge supplies a consistency check. Its opposite can still supply an independent equation. The reader checks every observation and the rebuilt Merkle root.

Let r be the rank of the incoming equations for the 16 odd-part coefficients. The reference wire carries 8 times (16 minus r) bytes. The fixtures reached 8 bytes at rank 15 and zero bytes at rank 16. Independent field elimination matched the reader on {panel[16]['accepted'] + panel[81]['accepted']} seeded transcripts. Of these, {panel[16]['with_repeated_pair']} of 64 at 16 queries and {panel[81]['with_repeated_pair']} of 64 at 81 queries contained a repeated pair.

These results cover the public, unsalted terminal layer and the coefficient-suffix encoding defined by the reference. Production codec interoperability and wallet recovery privacy require separate evidence. The SIT-BIP-0501 privacy veto remains open at this checkpoint.
'''
    if MARKER.encode() in before:
        require(note.encode() in before, 'archival entry disagrees with replay')
        return 'matched existing entry'
    with tempfile.TemporaryDirectory() as tmp:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as stream:
            candidate = Path(stream.name)
        try:
            candidate.write_bytes(before.rstrip(b'\r\n') + b'\n\n' + note.encode())
            preview = Path(tmp) / 'candidate.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], cwd=ROOT, check=True)
            require(preview.read_bytes().startswith(b'%PDF-'), 'missing compiled draft')
            require(draft.read_bytes() == before, 'archival draft changed during compile')
            shutil.copymode(draft, candidate)
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'recorded after Typst compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    lemmas = fold_lemmas()
    panel = fixtures()
    previous = existing_witness_replay()
    releases = release_checksums()
    entry = archive(panel) if args.record else 'verification only'
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'pair_lemmas': lemmas,
                      'public_fri_panel': panel, 'witness_replay': previous,
                      'release_sha256': releases, 'archive': entry}, sort_keys=True))


if __name__ == '__main__':
    main()

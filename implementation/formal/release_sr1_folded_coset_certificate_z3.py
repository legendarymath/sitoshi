"""Check SR-1's shifted FRI geometry and archive the evidence after a successful replay.

Run from any directory with python3 implementation/formal/release_sr1_folded_coset_certificate_z3.py.
The polynomial fixture checks opening and folding arithmetic. It contains no wallet secrets.
"""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2013265921
M = P - 1
GEN = 31
N = 1 << 19
H = 1 << 15
FOLDS = 7
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
TABLE = '64bb4702415a32d12e16efdd3736f6c19690146d6da5baff949032615e4e2309'
MARK = '// BEGIN release-sr1-folded-coset-certificate'
END = '// END release-sr1-folded-coset-certificate'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def replay_repository(work):
    # The prior verifier also exercises its archival path. Give it a private copy.
    tree = work / 'repo'
    for name in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / name, tree / name,
                        ignore=shutil.ignore_patterns('__pycache__', 'target', '.git', '.venv'))
    script = tree / 'implementation/formal/release_sr1_coordinate_mixed_radix_air_z3.py'
    run = subprocess.run([sys.executable, str(script)], cwd=tree, capture_output=True,
                         text=True, timeout=180)
    require(run.returncode == 0, 'Turn 1317 replay failed\n' + (run.stdout + run.stderr)[-3000:])
    decoder = json.JSONDecoder()
    for start in re.finditer(r'(?m)^\s*(?=\{)', run.stdout):
        try:
            obj, _ = decoder.raw_decode(run.stdout[start.end():])
        except ValueError:
            continue
        if not isinstance(obj, dict) or 'gadget' not in obj:
            continue
        gadget = obj['gadget']
        require(obj.get('status') == 'PASS', 'prior status')
        require((gadget['points'], gadget['table_bytes'], gadget['table_sha256']) ==
                (256, 17408, TABLE), 'coordinate table reproduction')
        require((gadget['linear'], gadget['quadratic']) == (18, 14), 'constraint counts')
        require(obj['replay']['external_slh_formal_exit'] == 0, 'external SLH formal replay')
        return {'table_bytes': gadget['table_bytes'], 'table_sha256': TABLE,
                'linear': 18, 'quadratic': 14, 'external_slh_formal_exit': 0}
    raise RuntimeError('No Turn 1317 result record in stdout\n' + run.stdout[-2000:])


def in_disjoint_coset(shift, size):
    # Each folded trace subgroup divides the evaluation subgroup at the same layer.
    return 0 < shift < P and pow(shift, size, P) != 1


def prove_domains():
    require(M == 2**27 * 3 * 5 and pow(GEN, M, P) == 1, 'field geometry')
    require(all(pow(GEN, M // factor, P) != 1 for factor in (2, 3, 5)), 'generator order')
    root = pow(GEN, M // N, P)
    require(pow(root, H, P) != 1 and not in_disjoint_coset(root, N),
            'an evaluation root outside the trace subgroup must still be excluded')
    require(not in_disjoint_coset(0, N) and not in_disjoint_coset(1, N), 'shift controls')
    certificate = []
    for layer in range(FOLDS + 1):
        power = 4 ** layer
        size, trace = N // power, H // power
        shift = pow(GEN, power, P)
        require(size % trace == 0 and in_disjoint_coset(shift, size), 'folded domain')
        require(pow(shift, size, P) == pow(GEN, N, P), 'fold-invariant membership test')
        # Equality of field points is congruence of exponents modulo M because GEN is primitive.
        i, j, wraps = z3.Ints('i j wraps')
        solver = z3.Solver()
        solver.set(timeout=5000)
        solver.add(i >= 0, i < size, j >= 0, j < trace)
        solver.add(power + (M // size) * i == (M // trace) * j + M * wraps)
        result = solver.check()
        require(result == z3.unsat, f'layer {layer} coset intersection: {result}')
        certificate.append({'layer': layer, 'evaluation_size': size, 'trace_size': trace,
                            'shift': shift, 'intersection': str(result)})
    return certificate


def evaluate(poly, point):
    return sum(value * pow(point, degree, P) for degree, value in poly.items()) % P


def fixture_queries():
    indices = set()
    counter = 0
    while len(indices) < 121:
        digest = hashlib.sha256(f'SR1 folded coset fixture {counter}'.encode()).digest()
        indices.add(int.from_bytes(digest, 'big') % N)
        counter += 1
    return sorted(indices)


def fold_fixture():
    # Sparse coefficients let the reference evaluate directly even at the full trace degree.
    degrees = {0, 1, H - 1}
    for layer in range(FOLDS):
        for digit in range(4):
            degrees.add(digit * 4**layer)
    poly = {degree: degree + 11 for degree in sorted(degrees)}
    queries = fixture_queries()
    size, shift = N, GEN
    inv4 = pow(4, P - 2, P)
    reports = []
    for layer in range(FOLDS):
        omega = pow(GEN, M // size, P)
        width = size // 4
        zeta = pow(omega, width, P)
        require(pow(zeta, 2, P) == P - 1, 'quartet order')
        groups = [{d // 4: v for d, v in poly.items() if d % 4 == r} for r in range(4)]
        beta = 19 + layer
        folded = {}
        for r, group in enumerate(groups):
            for d, v in group.items():
                folded[d] = (folded.get(d, 0) + v * pow(beta, r, P)) % P
        positions = sorted({q % width for q in queries})
        for i in positions:
            x = shift * pow(omega, i, P) % P
            y = pow(x, 4, P)
            require(y == pow(shift, 4, P) * pow(GEN, (M // width) * i, P) % P,
                    'row index changed on folding')
            values = [evaluate(poly, x * pow(zeta, j, P) % P) for j in range(4)]
            inv_x = pow(x, P - 2, P)
            components = []
            for r in range(4):
                coefficient = sum(v * pow(zeta, (-j*r) % 4, P) for j, v in enumerate(values))
                component = coefficient * inv4 * pow(inv_x, r, P) % P
                require(component == evaluate(groups[r], y), 'interpolation component mismatch')
                components.append(component)
            require(sum(v * pow(beta, r, P) for r, v in enumerate(components)) % P ==
                    evaluate(folded, y), 'fold value mismatch')
        reports.append({'layer': layer, 'distinct_quartets': len(positions),
                        'checked_components': 4 * len(positions)})
        poly, shift, size = folded, pow(shift, 4, P), width
    require(max(poly) == 1 and size == 32, 'terminal degree or domain')
    return reports


def archive(work):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    section = '\n'.join((MARK,
        '= SR-1 batch recovery: evaluation-domain certificate',
        'The seven-fold transport fixture at Turn 1310 used 121 query positions. At 16 statements it serialized 352,208 bytes, or 22,013 bytes per statement. Turn 1315 fitted a window of 10 through 21 statements under its transaction framing. At ten statements the largest observed shared component left 184 bytes before the per-statement target was exceeded. Wallet constraints and mask openings still need an integrated measurement.',
        '',
        'Turn 1316 rejected all nine F19/F20 descriptor controls and agreed with the proposed strict gate on 24,000 descriptors. Its six-layer lower-bound ledger gave 188,603 bytes for one statement. The seven-layer transport figure above comes from a different fixture. Independent Red-Team clearance remains pending.',
        '',
        'The folded-coset certificate tests the BabyBear field with generator 31, a 524,288-point evaluation subgroup and a 32,768-row trace subgroup. For a nonzero shift, disjointness requires its 524,288th power to differ from one. An element of the evaluation subgroup can lie outside the trace subgroup and still select an overlapping domain. Raising the shift to the fourth power at each fold preserves the membership test as the domain shrinks by four.',
        '',
        'Z3 excluded an intersection at each of eight layers for the candidate shift 31. A sparse polynomial fixture checked the four interpolation components against coefficient evaluation for seven folds starting from 121 deterministic query indices. This certifies the candidate geometry. Integration into the descriptor, the masked prover and the independent wire verifier remains open. The public release remains v0.7.',
        '',
        'The external Falcon-padded-512 host tests also advanced. At Turn 1313 both library builds verified all 16 archived-key signing cases. At Turn 1318 the integer preflight checked four fixture keys with 3,072 bytes of explicit checker workspace. Across the four fixtures the median thread CPU time ranged from 1,808,713 to 1,814,171 ns. Physical signer peak memory and leakage remain open.', END))
    directory = os.open(str(draft.parent), os.O_RDONLY)
    try:
        fcntl.flock(directory, fcntl.LOCK_EX)
        old = draft.read_bytes()
        body = section.encode()
        if MARK.encode() in old or END.encode() in old:
            require(old.count(MARK.encode()) == old.count(END.encode()) == 1 and body in old,
                    'existing certificate section differs')
            return 'already verified'
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
        try:
            candidate.write_bytes(old + b'\n\n' + body + b'\n')
            shutil.copymode(draft, candidate)
            pdf = work / 'archive-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True, timeout=90)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compilation')
            require(draft.read_bytes() == old, 'draft changed during compilation')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    finally:
        os.close(directory)
    return 'updated and compiled privately'


def main():
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(hashlib.sha256(public.read_bytes()).hexdigest() == V07, 'public v0.7 digest')
    domains = prove_domains()
    folds = fold_fixture()
    with tempfile.TemporaryDirectory(prefix='sr1-folded-coset-') as name:
        work = Path(name)
        replay = replay_repository(work)
        archived = archive(work)
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(),
                      'domains': domains, 'fold_fixture': folds, 'prior_replay': replay,
                      'archive': archived, 'public_v07_sha256': V07,
                      'scope': 'Candidate coset and base-field polynomial fixture. Wallet proof integration remains open.'},
                     sort_keys=True))


if __name__ == '__main__':
    main()

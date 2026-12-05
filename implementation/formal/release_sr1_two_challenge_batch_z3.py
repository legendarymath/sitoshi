"""Count bad challenge pairs for a fixed list of bounded SR-1 residuals."""
import argparse
import hashlib
import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import z3
from sympy import isprime

ROOT = Path(__file__).resolve().parents[2]
P = 18446742974197923841
Q = P ** 4
TARGET = 1 << 224
OWNERS = 1024
ROWS = 435760
MASK = 2048
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
FORS = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
FE1 = 'specs/drafts/sit_bip_0304_r6_1_gate_d_x86_close.py'
DATA = 'benchmarks/fe1_r6_slot_insertion.json'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def unsat(*constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    result = solver.check()
    require(result == z3.unsat, f'expected unsat, got {result}')
    return str(result)


def exhaustive_fixture():
    # Every nonzero polynomial a+bX+cY+dXY over F_5, on the entire grid.
    p = 5
    histogram = {}
    for a, b, c, d in itertools.product(range(p), repeat=4):
        if not any((a, b, c, d)):
            continue
        roots = sum((a + b*x + c*y + d*x*y) % p == 0
                    for x, y in itertools.product(range(p), repeat=2))
        histogram[roots] = histogram.get(roots, 0) + 1
    require(sum(histogram.values()) == 624 and max(histogram) == 9,
            'small-field rectangular root bound or equality fixture failed')
    # Reusing X for Y would make the nonzero polynomial Y-X vanish everywhere.
    grid = list(itertools.product(range(p), repeat=2))
    require(sum((y-x) % p == 0 for x, y in grid) == p, 'independence control')
    return {'field': p, 'nonzero_polynomials_by_number_of_roots': histogram,
            'Y_minus_X_roots_on_diagonal': p, 'diagonal_size': p}


def count_pairs():
    require(isprime(P), 'field characteristic')
    padded = 1 << (ROWS - 1).bit_length()
    degree = 2 * (padded + MASK - 1)
    require(degree == 1052670, 'Turn 1201 residual degree')
    old_capacity = (Q // TARGET + 1) // ((degree + 1) * OWNERS)
    require(old_capacity == 3, 'Turn 1201 exact-spacing baseline')
    # F(X,Y) = sum_i R_i(X) Y^i. Select any nonzero coefficient R_j.
    # At most degree values of X are roots of R_j. Outside them F(x,Y)
    # is nonzero and has at most m-1 roots. No independence of R_i is needed.
    max_equations = 1 + (Q*Q // TARGET - degree*Q) // (Q-degree)
    require(0 < max_equations < Q, 'degree range for the univariate root bound')
    max_per_owner = max_equations // OWNERS
    def rectangle(m):
        return degree*Q + (Q-degree)*(m-1)
    def profile(m):
        require(1 <= m <= Q, 'equation count')
        exceptions, bad = z3.Ints('exceptions bad_pairs')
        cap = rectangle(m)
        certificate = unsat(exceptions >= 0, exceptions <= degree, bad > cap,
                            bad <= exceptions*Q + (Q-exceptions)*(m-1))
        return {'equations': m, 'bad_pairs_upper_bound': str(cap),
                'meets_target': cap*TARGET <= Q*Q, 'count_overflow': certificate}
    boundary = profile(max_equations)
    outside = profile(max_equations + 1)
    stress = profile(OWNERS * ROWS)
    require(boundary['meets_target'] and not outside['meets_target'], 'boundary')
    require(stress['meets_target'], 'one hypothetical residual per modeled row')
    # Products of distinct linear factors in X and Y attain the rectangle
    # count. This makes the integer boundary sharp for the unrestricted class.
    return {'degree_per_residual': degree, 'field_order': str(Q),
            'old_exact_spacing_checks_per_owner': old_capacity,
            'max_equal_checks_per_owner': max_per_owner, 'last_passing': boundary,
            'first_excluded': outside, 'one_residual_per_row_stress_case': stress}


def replay(stage, rel):
    proc = subprocess.run([sys.executable, '-B', rel], cwd=stage, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          timeout=300, env={**os.environ, 'PYTHONDONTWRITEBYTECODE': '1'})
    require(proc.returncode == 0, f'{rel} failed\n{proc.stdout[-2400:]}')
    return proc.stdout


def replay_repository():
    # Earlier release drivers can update a working draft. Give the replays
    # their own repository-shaped directory, including the stored raw data.
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for name in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT/name, stage/name, ignore=shutil.ignore_patterns('__pycache__'))
        require(digest(stage/FORS) == 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186', 'external SLH-DSA replay source changed')
        replay(stage, FORS)
        data_hash = digest(stage/DATA)
        output = replay(stage, FE1)
        line = next((s for s in output.splitlines() if s.startswith('PASS: R6.1 x86 gate')), '')
        require('bench file True' in output, 'FE-1 did not report loading its stored benchmark')
        require(all(s in line for s in ('0.988557', '1.100957', '1.1991xH')), f'FE-1 replay differs from Turn 1198: {line}')
        require(digest(stage/DATA) == data_hash, 'benchmark input changed during replay')
        return {'external_fors_exit': 0, 'external_source_sha256': digest(stage/FORS),
                'fe1_source_sha256': digest(stage/FE1), 'insertion_data_sha256': data_hash,
                'fe1_model_replay': line, 'fresh_native_timing': False}


def update_draft(count, replays):
    draft = ROOT/'specs/drafts/SIT-BIP-0001.typ'
    title = '== Independent challenges for the SR-1 batch equation'
    block = '\n\n' + title + '\n\n' + (
        f'Turn 1201 obtained three checks per owner with exact coefficient spacing for 1,024 owners. '
        f'For the same residual degree limit of {count["degree_per_residual"]:,}, the two-coordinate calculation permits {count["max_equal_checks_per_owner"]:,} checks per owner at a root probability of at most 2^(-224) under independent uniform sampling.\n\n'
        'The prover must bind every residual, its index, its degree bound and its claimed quotient before either draw. The first draw evaluates each residual. The second supplies successive powers as weights. For a list of m residuals with at least one nonzero member of degree at most d, that member has at most d exceptional first coordinates. At each remaining coordinate the weighted sum has at most m minus one roots in the second coordinate. The bound assumes every residual has degree at most d. The calculation uses the quartic field from Turn 1196. A verifier still needs a sound way to authenticate the evaluations and enforce those degrees. Verifier work, transcript privacy and Fiat–Shamir soundness remain open.\n\n'
        'Turn 1195 measured 118,472 bytes and 20.72 ms for one spend-bound masked Booleanity proof. Turn 1200 measured 5,729,728 bytes and a median 190.898323 ms for the native packed-carry HMAC fixture at 383 repetitions. The fixtures verify different relations. The funded-wallet link and independent privacy clearance remain open.\n\n'
        'The Falcon R6.1 replay loaded the stored x86 insertion benchmark and reproduced a worst modeled block of 1.1991 times honest work. ARM64 and matched disclosure-plus-insertion timing remain open. '
        f'Insertion dataset SHA-256: `{replays["insertion_data_sha256"]}`.\n')
    # Compile a sibling preview before replacing the source. Preserve other
    # authors' work if the draft changes during the preview compilation.
    original = draft.read_bytes()
    addition = block.encode('utf-8')
    if title.encode() in original:
        require(addition in original, 'existing archival entry differs; review required')
        return 'already present'
    with tempfile.TemporaryDirectory() as tmp:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            candidate.write_bytes(original + addition)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(tmp)/'preview.pdf')], cwd=ROOT, check=True, timeout=300)
            shutil.copymode(draft, candidate)
            require(draft.read_bytes() == original, 'draft changed during preview; retry with latest source')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'preview compiled and archival source updated'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public_hash = digest(ROOT/'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf')
    require(public_hash == V07, 'public v0.7 checksum mismatch')
    fixture = exhaustive_fixture()
    counts = count_pairs()
    replays = replay_repository()
    archive = update_draft(counts, replays) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(),
                      'fixture': fixture, 'counts': counts, 'replays': replays,
                      'public_v07_sha256': public_hash, 'archive': archive,
                      'scope': 'Fixed residuals and two independent uniform field draws. The row stress case is hypothetical. Native proof size, verifier cost and quantum transcript security remain unmeasured.'}, sort_keys=True))

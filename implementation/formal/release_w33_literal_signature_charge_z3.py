"""Verify the proposed W3.3 charge transition at the R6.8 per-input boundary."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_SHA = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = (
    ('release_mldsa44_hint_reference_crossover_z3.py',
     '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
     'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    ('release_sr1h_scalar_range_prefix_deficits_z3.py',
     '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
     '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
)
SLH_OLD, ML_FLOOR, FALCON_FLOOR = 6721, 3256, 1446
MARKER = '// release-w33-literal-signature-charge-v1'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def signature_field(size):
    # The three stock sizes use the uint16 form of Bitcoin CompactSize.
    require(253 <= size <= 65535, 'fixture outside uint16 CompactSize')
    return len(b'\xfd' + size.to_bytes(2, 'little') + bytes(size))


def larger(a, b):
    return z3.If(a >= b, a, b)


def smaller(a, b):
    return z3.If(a <= b, a, b)


def check_accounting():
    slh, ml, falcon = map(signature_field, (7856, 2420, 666))
    step = slh - SLH_OLD
    ml_gap, falcon_gap = ML_FLOOR - ml, FALCON_FLOOR - falcon
    require((slh, step, ml_gap, falcon_gap) == (7859, 1138, 833, 777), 'field or floor drift')
    proved = []

    def prove(name, domain, statement):
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(*domain)
        require(solver.check() == z3.sat, name + ' has an empty or unresolved domain')
        solver.add(z3.Not(statement))
        result = solver.check()
        if result != z3.unsat:
            detail = solver.model() if result == z3.sat else solver.reason_unknown()
            raise RuntimeError(f'{name}: {result} {detail}')
        proved.append(name)

    s, b, w = z3.Ints('slh_checks other_floor_sum input_weight')
    domain = [s >= 0, b >= 0, w >= 0]
    before = larger(w, b + SLH_OLD * s)
    after = larger(w, b + slh * s)
    gain = after - before
    prove('exact_per_input_delta', domain,
          gain == smaller(step * s, larger(0, b + slh * s - w)))
    prove('unchanged_iff', domain,
          (gain == 0) == z3.Or(s == 0, w >= b + slh * s))
    prove('pure_slh_full_fields', domain + [b == 0, w >= slh * s], gain == 0)

    m, f, r = z3.Ints('ml_checks falcon_checks residual_weight')
    # One distinct, fully serialized field per check. Residual includes all
    # other weight attributed to this input, including keys and script bytes.
    mixed = domain + [m >= 0, f >= 0, r >= 0,
                      b == ML_FLOOR * m + FALCON_FLOOR * f,
                      w == slh * s + ml * m + falcon * f + r]
    prove('literal_mixed_delta', mixed,
          gain == smaller(step * s, larger(0, ml_gap * m + falcon_gap * f - r)))
    prove('single_ml_boundary_below', mixed + [s == 1, m == 1, f == 0, r == ml_gap - 1], gain == 1)
    prove('single_ml_boundary_at', mixed + [s == 1, m == 1, f == 0, r == ml_gap], gain == 0)
    prove('single_falcon_boundary_below', mixed + [s == 1, m == 0, f == 1, r == falcon_gap - 1], gain == 1)
    prove('single_falcon_boundary_at', mixed + [s == 1, m == 0, f == 1, r == falcon_gap], gain == 0)

    # Independent integer evaluation at both transitions of max(W, sum(C)).
    controls = 0
    for ns in (0, 1, 2, 7):
        for nm in (0, 1, 3):
            for nf in (0, 1, 3):
                gap = ml_gap * nm + falcon_gap * nf
                for rest in sorted({0, 1, gap, gap + 1, max(0, gap - 1),
                                    max(0, gap - step * ns - 1), max(0, gap - step * ns),
                                    max(0, gap - step * ns + 1)}):
                    weight = slh * ns + ml * nm + falcon * nf + rest
                    other = ML_FLOOR * nm + FALCON_FLOOR * nf
                    actual = max(weight, other + slh * ns) - max(weight, other + SLH_OLD * ns)
                    require(actual == min(step * ns, max(0, gap - rest)), 'integer control failed')
                    controls += 1
    return {'z3_unsat_negations': proved, 'integer_controls': controls,
            'signature_field_wu': {'slh': slh, 'ml': ml, 'falcon': falcon},
            'ml_gap': ml_gap, 'falcon_gap': falcon_gap, 'slh_step': step}


def replay():
    results = {}
    for name, source_digest, output_digest in REPLAYS:
        path = FORMAL / name
        require(sha(path.read_bytes()) == source_digest, name + ' source digest mismatch')
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, timeout=180)
        require(run.returncode == 0, name + ' replay failed: ' + run.stderr[-1500:].decode(errors='replace'))
        actual = sha(run.stdout)
        require(actual == output_digest, f'{name} stdout digest {actual}, expected {output_digest}')
        results[name] = {'source_sha256': source_digest, 'stdout_sha256': actual}
    return results


def archive(result):
    section = f'''{MARKER}
== Proposed W3.3 floor and the charge for one input

R6.8 charges the greater of an input's weight and the sum of its check floors. Turn 1889 proposed raising the SLH-DSA floor from 6,721 to 7,859 WU, the size of its 7,856-byte signature plus its three-byte length. A pure SLH-DSA input carrying a full field for each check already covers that floor. Its charge stays the same.

For an input containing the three stock algorithms, suppose each check carries a separate full signature field. Let `s`, `m` and `f` count SLH-DSA, ML-DSA and Falcon checks. Let `r` be the input weight left after subtracting those fields. The increase in charged WU is exactly `min({result['slh_step']}s, max(0, {result['ml_gap']}m + {result['falcon_gap']}f - r))`. For one SLH-DSA check and one ML-DSA check, 832 residual WU leaves a one-WU increase. At 833 residual WU the increase reaches zero. Apply the formula separately to each input. These boundary values are accounting examples. Establishing that a particular script reaches one requires a serialized spend accepted by the reference verifier.

Turn 1885 reported a worst upper metric of 1.005936 at the old floor on one server core, using six replays per layout. The proposed host gate requires at least eight replays and an upper bound at or below one. The charge proof supplies no additional timing samples. The Red-Team veto remains open in the Turn 1889 record.
'''.encode('utf-8')
    original = DRAFT.read_bytes()
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and section in original, 'archive section differs')
        candidate = original
    else:
        candidate = original.rstrip(b'\r\n') + b'\n\n' + section
    with tempfile.TemporaryDirectory() as output_dir:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='w33-check-', suffix='.typ', delete=False) as stream:
            source = Path(stream.name)
        try:
            source.write_bytes(candidate)
            pdf = Path(output_dir) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], cwd=ROOT, check=True, timeout=240)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Typst output missing PDF header')
            require(DRAFT.read_bytes() == original, 'draft changed during compilation, rerun on latest text')
            if candidate != original:
                shutil.copymode(DRAFT, source)
                os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return {'section': 'present' if candidate == original else 'added', 'draft_sha256': sha(candidate)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(sha(PUBLIC.read_bytes()) == PUBLIC_SHA, 'public v0.9 digest mismatch')
    result = check_accounting()
    report = {'accounting': result, 'replays': replay(), 'public_v09_sha256': PUBLIC_SHA,
              'z3_version': z3.get_version_string(), 'vote': 'WORKING'}
    if args.archive:
        report['archive'] = archive(result)
    report['status'] = 'PASS'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()

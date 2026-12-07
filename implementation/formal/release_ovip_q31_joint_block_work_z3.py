"""Reproduce A2 and compute the exact two-row timing envelope in its block model."""
import argparse
import ast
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
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
A2 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_a2_cross_cpu_safety_envelope.py'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PDF_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
BLOCK = 4_000_000
HEADROOM = BLOCK // 5
OV = 'OV-Ip'
QR = 'QRUOV-1q31L3-aes'
EXPECTED = {
    'REF': {OV: 1375, 'MAYO-2': 1249, 'MAYO-1': 2396, 'OV-Ip-pkc': 2923,
            'QRUOV-1q127L3-aes': 4108, 'MAYO-3': 5554, QR: 6259},
    'FIRST': {OV: 385729, 'MAYO-2': 3805, 'MAYO-1': 2396, 'OV-Ip-pkc': 56076,
              'QRUOV-1q127L3-aes': 29352, 'MAYO-3': 5554, QR: 28562},
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def replay_a2():
    run = subprocess.run([sys.executable, str(A2)], cwd=ROOT, text=True,
                         capture_output=True, timeout=240)
    if run.returncode:
        raise RuntimeError('A2 failed\n' + (run.stdout + run.stderr)[-4500:])
    lines = run.stdout.splitlines()
    reports = []
    for i, line in enumerate(lines):
        if line.strip() != '{':
            continue
        try:
            obj, _ = json.JSONDecoder().raw_decode('\n'.join(lines[i:]).lstrip())
        except ValueError:
            continue
        if isinstance(obj, dict) and obj.get('token') == 'A2_XCPU_ENVELOPE_READY':
            reports.append(obj)
    require(len(reports) == 1, 'Expected one complete A2 receipt')
    report = reports[0]
    require(report.get('checks_passed') == report.get('checks_total') == 30
            and report.get('failures') == [], 'A2 replay did not reproduce 30/30')
    charges = {}
    for kind, expected in EXPECTED.items():
        label = 'A2_SAFE_CEILING_' + kind
        values = [line.split('=', 1)[1].strip() for line in lines
                  if '=' in line and line.split('=', 1)[0].strip() == label]
        require(len(values) == 1, 'Missing or duplicate ' + label)
        ceilings = ast.literal_eval(values[0])
        require(ceilings == expected, 'Published A2 ceilings changed for ' + kind)
        for name, ceiling in ceilings.items():
            charge = (5 * ceiling + 5) // 6
            require(6 * charge // 5 == ceiling, 'Ceiling has no integer charge')
            charges[kind, name] = charge
    require(charges['FIRST', OV] == 321441 and charges['FIRST', QR] == 23802,
            'Recovered charges disagree with the published first-spend weights')
    return charges


def check_solver(solver, expected, label):
    solver.set(timeout=20000)
    result = solver.check()
    require(result == expected, f'{label}: expected {expected}, got {result}')


def verify_a2_block_bound(charges):
    # A proof over real multiplicities also covers every integral block mix.
    counts = [z3.Real(f'row_{i}') for i in range(len(charges))]
    other = z3.Real('ordinary_weight')
    solver = z3.Solver()
    solver.add(other >= 0, *[count >= 0 for count in counts])
    weight = other + z3.Sum([count * charge for count, charge in zip(counts, charges.values())])
    work = other + z3.Sum([count * EXPECTED[kind][name]
                           for count, (kind, name) in zip(counts, charges)])
    solver.add(weight <= BLOCK, work > BLOCK + HEADROOM)
    check_solver(solver, z3.unsat, 'All 14 A2 ceilings together')


def boundary_by_ov_count(ov_charge, qr_charge, qr_extra):
    # For a fixed positive OV count, maximal QR count maximizes nonnegative excess work.
    return min((HEADROOM - ((BLOCK - n * ov_charge) // qr_charge) * qr_extra) // n
               for n in range(1, BLOCK // ov_charge + 1))


def boundary_by_qr_count(ov_charge, qr_charge, qr_extra):
    # Independent enumeration in the opposite direction. The pure QR case is separate.
    limits = []
    for n in range(BLOCK // qr_charge + 1):
        remaining = HEADROOM - n * qr_extra
        require(remaining >= 0, 'Pure QR block exceeds the work limit')
        ov_count = (BLOCK - n * qr_charge) // ov_charge
        if ov_count:
            limits.append(remaining // ov_count)
    return min(limits)


def solver_boundary(ov_charge, qr_charge, ov_extra, qr_extra, expected):
    x, y = z3.Ints('ov_count qr_count')
    solver = z3.Solver()
    solver.add(x >= 0, y >= 0, x * ov_charge + y * qr_charge <= BLOCK)
    solver.add(x * ov_extra + y * qr_extra > HEADROOM)
    check_solver(solver, expected, 'Joint timing boundary')
    if expected == z3.unsat:
        return None
    model = solver.model()
    nx, ny = model.eval(x).as_long(), model.eval(y).as_long()
    return {'ov_count': nx, 'qr_count': ny,
            'ordinary_fill_WU': BLOCK - nx * ov_charge - ny * qr_charge,
            'normalized_work_with_fill': BLOCK + nx * ov_extra + ny * qr_extra}


def joint_frontier(charges):
    a, b = charges['FIRST', OV], charges['FIRST', QR]
    pure_ov_extra = HEADROOM // (BLOCK // a)
    pure_qr_extra = HEADROOM // (BLOCK // b)
    sample = {0, 1, pure_qr_extra // 2, EXPECTED['FIRST'][QR] - b, pure_qr_extra}
    rows = []
    previous = pure_ov_extra
    for qr_extra in range(pure_qr_extra + 1):
        limit = boundary_by_ov_count(a, b, qr_extra)
        require(limit == boundary_by_qr_count(a, b, qr_extra), 'Enumerator disagreement')
        require(0 <= limit <= previous, 'Frontier must decrease weakly')
        previous = limit
        if qr_extra in sample:
            solver_boundary(a, b, limit, qr_extra, z3.unsat)
            witness = solver_boundary(a, b, limit + 1, qr_extra, z3.sat)
            rows.append({'qr_work': b + qr_extra, 'max_ov_work': a + limit,
                         'first_excluded_ov_work': a + limit + 1, 'example': witness})
    require(rows[0]['max_ov_work'] == a + pure_ov_extra, 'Pure OV endpoint')
    solver_boundary(a, b, 0, pure_qr_extra, z3.unsat)
    witness = solver_boundary(a, b, pure_ov_extra, pure_qr_extra, z3.sat)
    require(witness['ov_count'] > 0 and witness['qr_count'] > 0, 'Expected a mixed witness')
    # Also check a fixed, reproducible mix without assigning any work to the slack.
    used = 12 * a + 5 * b
    work = 12 * (a + pure_ov_extra) + 5 * (b + pure_qr_extra)
    require(used <= BLOCK and work > BLOCK + HEADROOM, 'Fixed mixed control')
    return {'qr_work_values_checked': pure_qr_extra + 1, 'pure_ov_work': a + pure_ov_extra,
            'pure_qr_work': b + pure_qr_extra, 'fixed_mix_weight_WU': used,
            'fixed_mix_work_before_fill': work, 'samples': rows}


def archive(result):
    marker = '// release-ovip-q31-joint-block-work-v1'
    section = '\n'.join([
        marker, '= Mixed-block verification time for OV-Ip and QRUOV', '',
        'The R6.5-A2 replay reproduced all 30 checks and all 14 published timing ceilings. '
        'Z3 also verified their simultaneous use under the A2 assumption that ordinary block weight '
        'costs one normalized work unit per WU.', '',
        'A separate sensitivity calculation varies the work of OV-Ip and QRUOV-q31-AES first spends. '
        'Every other operation costs its listed weight. Unused capacity may be filled with ordinary work. '
        f"Across {result['qr_work_values_checked']:,} integer QRUOV work values, two enumerations agreed on the largest safe OV-Ip work value.", '',
        f"Consider {result['pure_ov_work']:,} work units for OV-Ip and {result['pure_qr_work']:,} for QRUOV. "
        'Each value fits when only that verifier exceeds its listed weight. Together, 12 OV-Ip and five QRUOV '
        f"first-spend charges occupy {result['fixed_mix_weight_WU']:,} WU in the model. Their checks alone consume "
        f"{result['fixed_mix_work_before_fill']:,} work units against a 4,800,000-unit budget.", '',
        'These are modeled host costs. The counts omit compulsory transaction framing. The calculation '
        'supplies a joint timing test for incoming host measurements. Activation still requires independent '
        'cross-CPU evidence and closure of the X1 intake veto.', marker + '-end', ''])
    original = DRAFT.read_bytes()
    payload = section.encode('utf-8')
    if marker.encode() in original:
        require(payload in original, 'Existing archive section differs from verified text')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as directory:
        directory = Path(directory)
        candidate = directory / DRAFT.name
        # Keep relative includes and images relative to the original source directory.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
            source = Path(stream.name)
        try:
            source.write_bytes(original + b'\n\n' + payload)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source),
                            str(directory / 'preview.pdf')], cwd=ROOT, check=True, timeout=180)
            shutil.copymode(DRAFT, source)
            source.replace(candidate)
            require(DRAFT.read_bytes() == original, 'Draft changed during verification')
            os.replace(candidate, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    digest = hashlib.sha256(PDF.read_bytes()).hexdigest()
    require(digest == PDF_HASH, 'Public v1.3 checksum mismatch')
    charges = replay_a2()
    verify_a2_block_bound(charges)
    result = joint_frontier(charges)
    draft_status = archive(result) if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'a2_replay': '30/30', 'a2_ceilings_replayed': len(charges),
                      'a2_joint_violation': 'unsat', 'joint_frontier': result,
                      'scope': 'Normalized integer work model. No host timings or serialized mixed block.',
                      'public_v13_sha256': digest, 'draft': draft_status,
                      'z3': z3.get_version_string()}, sort_keys=True))


if __name__ == '__main__':
    main()

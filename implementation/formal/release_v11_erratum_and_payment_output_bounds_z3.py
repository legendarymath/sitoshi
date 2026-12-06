from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
PDF = 'Sitoshi-PQ-BTC-v1.1.pdf'
BUILD_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
BUILD_BYTES = 1112479
PROOFS = {
    'release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
    'release_sr1h_scalar_range_prefix_deficits_z3.py': '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
}
PANEL = 'sqisign_falcon_equal_block_payment_panel'
PANEL_SHA = '8958fbe0334917459c061f47d44f41f51b31da64c605b0b6b3ca2b1ab33c8b7d'
MINED = {'falcon': 8732, 'sqi_fit': 8244, 'sqi_next': 8908}
COUNTS = {'falcon': 4, 'sqi_fit': 11, 'sqi_next': 12}
BEGIN = '// BEGIN release editor v1.1 distinct-operand erratum and output bounds'
END = '// END release editor v1.1 distinct-operand erratum and output bounds'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def public_identity():
    pdf_path = RELEASES / PDF
    pdf = pdf_path.read_bytes() if pdf_path.is_file() else None
    actual = sha(pdf) if pdf is not None else None
    manifest = RELEASES / 'SHA256SUMS.txt'
    rows = []
    if manifest.is_file():
        name = re.compile(r'(?<![\w.-])' + re.escape(PDF) + r'(?![\w.-])')
        rows = [line for line in manifest.read_text(encoding='utf-8-sig').splitlines() if name.search(line)]
    digests = [re.findall(r'(?i)(?<![0-9a-f])[0-9a-f]{64}(?![0-9a-f])', row) for row in rows]
    tokens = [[token.lower() for token in row] for row in digests]
    if not manifest.is_file():
        status = 'MANIFEST_MISSING'
    elif not rows:
        status = 'ENTRY_MISSING'
    elif len(rows) != 1 or len(tokens[0]) != 1 or len(re.findall(r'(?i)\.pdf\b', rows[0])) != 1:
        status = 'AMBIGUOUS_ENTRY'
    elif pdf is None:
        status = 'PDF_MISSING'
    elif tokens[0][0] != actual:
        status = 'DIGEST_MISMATCH'
    else:
        status = 'MATCH'
    return {'file': PDF, 'actual_bytes': len(pdf) if pdf is not None else None,
            'actual_sha256': actual, 'matches_turn_1962': pdf is not None and len(pdf) == BUILD_BYTES and actual == BUILD_SHA,
            'manifest_status': status, 'matching_manifest_rows': rows}


def replay_proofs():
    completed = {}
    for filename, expected in PROOFS.items():
        path = Path(__file__).parent / filename
        require(sha(path.read_bytes()) == expected, f'Formal source differs from Turn 1962: {filename}')
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=100)
        require(run.returncode == 0, f'{filename} exited {run.returncode}: {(run.stderr or run.stdout)[-1500:]}')
        completed[filename] = {'source_sha256': expected, 'exit': run.returncode}
    return completed


def replay_mined_panel():
    dataset = ROOT / 'benchmarks' / (PANEL + '.json')
    script = ROOT / 'implementation/regtest' / (PANEL + '.py')
    if not dataset.is_file():
        return {'status': 'DATASET_ABSENT', 'basis': 'Turn 1963 printed Core replay'}
    help_run = subprocess.run([sys.executable, str(script), '--help'], cwd=ROOT, capture_output=True, text=True, timeout=20)
    usage = help_run.stdout
    if help_run.returncode != 0:
        return {'status': 'REPLAY_HELP_FAILED', 'detail': help_run.stderr[-500:]}
    if re.search(r'--mode[ =]+\{[^}]*\breplay\b[^}]*\}', usage):
        args = ['--mode', 'replay']
    elif re.search(r'--replay\b', usage):
        args = ['--replay']
        if re.search(r'--replay[ =]+[A-Z][A-Z_0-9-]*\b', usage):
            args.append(str(dataset))
    elif re.search(r'(?<![=\w])\{(?:replay,measure|measure,replay)\}', usage):
        args = ['replay']
    else:
        return {'status': 'REPLAY_INTERFACE_UNRESOLVED', 'usage': usage[:600]}
    if '--dataset' in usage and str(dataset) not in args:
        args.extend(['--dataset', str(dataset)])
    run = subprocess.run([sys.executable, str(script), *args], cwd=ROOT, capture_output=True, text=True, timeout=60)
    if run.returncode:
        return {'status': 'REPLAY_FAILED', 'detail': (run.stderr or run.stdout)[-700:]}
    for line in reversed(run.stdout.splitlines()):
        try:
            result = json.loads(line)
        except ValueError:
            continue
        if not isinstance(result, dict) or result.get('mode') != 'replay':
            continue
        checks = {'receipt': result.get('dataset_sha256') == PANEL_SHA,
                  'passed': result.get('status') == 'PASS',
                  'weights': result.get('mined_block_wu') == MINED,
                  'counts': result.get('payments') == COUNTS,
                  'overhead': result.get('common_block_overhead_wu') == 940,
                  'group_medians': result.get('median_group_verify_ms') == {'falcon': 0.159910, 'sqi_fit': 43.359509}}
        return {'status': 'MATCH' if all(checks.values()) else 'REPLAY_DISAGREEMENT', 'checks': checks}
    return {'status': 'REPLAY_RECEIPT_UNREADABLE'}


def payment_bounds():
    sqi = MINED['sqi_next'] - MINED['sqi_fit']
    overhead = MINED['sqi_fit'] - COUNTS['sqi_fit'] * sqi
    falcon, remainder = divmod(MINED['falcon'] - overhead, COUNTS['falcon'])
    require((overhead, sqi, falcon, remainder) == (940, 664, 1948, 0), 'Mined weights do not recover the payment template')
    added = z3.Int('extra_stripped_bytes_per_payment')
    checks = {}

    def check(name, expected, *constraints):
        solver = z3.Solver()
        solver.add(added >= 0, *constraints)
        result = solver.check()
        require(result == expected, f'{name}: {result}, expected {expected}')
        checks[name] = str(result)

    def gap(count, extra):
        return COUNTS['falcon'] * (falcon + 4 * extra) - count * (sqi + 4 * extra)

    check('twelve_fit_anywhere', z3.unsat, gap(12, added) >= 0)
    for count, last in [(11, 17), (10, 48)]:
        fits = gap(count, added) >= 0
        check(f'{count}_threshold_disagreement', z3.unsat, fits != (added <= last))
        check(f'{count}_fits_at_{last}', z3.sat, added == last, fits)
        check(f'{count}_exceeds_at_{last + 1}', z3.sat, added == last + 1, z3.Not(fits))
    require([gap(11, 17), gap(11, 18), gap(10, 48), gap(10, 49)] == [12, -16, 0, -24], 'Boundary margins changed')
    return {'common_wu': overhead, 'sqi_payment_wu': sqi, 'falcon_payment_wu': falcon,
            'eleven_last_extra_B': 17, 'ten_last_extra_B': 48, 'checks': checks}


def archive(identity, panel):
    provenance = ('The repository PDF matches the Turn 1962 build digest and size.' if identity['matches_turn_1962']
                  else 'The repository PDF could not be reconciled with the Turn 1962 build digest and size.')
    manifest = {'MATCH': 'Its SHA-256 manifest entry matches the PDF.', 'MANIFEST_MISSING': 'The repository manifest was unavailable.',
                'ENTRY_MISSING': 'The manifest contains no entry naming this PDF.', 'AMBIGUOUS_ENTRY': 'The manifest entry requires reconciliation.',
                'PDF_MISSING': 'The named PDF was unavailable for comparison.', 'DIGEST_MISMATCH': 'The digest in the manifest differs from the repository PDF.'}
    replay = ('The archived benchmark replay reproduced the three weights, payment counts and group medians.' if panel['status'] == 'MATCH'
              else 'The formal calculation uses the printed Turn 1963 receipt. Independent dataset replay is unresolved in this run.')
    entry = '\n'.join([BEGIN, '= Erratum to v1.1 and payment-weight verification', '',
        'The x86 clearance for the 1,602 WU FE-1 base charge is withdrawn. Turn 1964 established a 251.21 ns mixed-block allowance at 685 bytes. In Turn 1970, the first round over 2,048 distinct geometric operands took 8,383 ns per decode against 3,730 ns for the equal-footprint even baseline. The 4,653 ns difference exceeds the allowance. The earlier 1,990 WU estimate belongs to the Turn 1965 panel and its pricing assumptions. The visible Turn 1970 receipt supplies no final replacement price. SIT-BIP-0304 remains under review.', '',
        'Turn 1963 mined four Falcon payments at 8,732 WU, eleven SQIsign payments at 8,244 WU and twelve at 8,908 WU. The common block overhead was 940 WU. The corresponding one-core group verification medians were 0.159910 ms for four Falcon payments and 43.359509 ms for eleven SQIsign payments. ' + replay, '',
        'On this template each Falcon payment contributes 1,948 WU and each SQIsign payment contributes 664 WU. Give every payment in both groups the same additional serialized output size, with witness and block overhead fixed. Each extra stripped byte costs four WU per payment. At 17 extra bytes, eleven SQIsign payments fit with 12 WU to spare. At 18 they exceed the four-Falcon budget by 16 WU. Ten SQIsign payments fit exactly at 48 extra bytes and exceed the budget by 24 WU at 49. Z3 checked both cutoffs for every nonnegative integer byte increment. Only the original template was mined.', '',
        'Turn 1967 independently timed signature verification on one Core host. In each of twelve paired rounds, 27 SQIsign checks fit within 1.2 times the 2,306-check Falcon reference time, and five fit within 1.2 times the 1,024-check ML-DSA-44 reference time. Each next check exceeded its respective budget. These counts depend on the chosen reference workload.', '',
        'Turn 1968 measured a corrected SR-1 receiver ratio of 0.61061 at the median and 0.62130 under stress against a cap of 0.384. The run selected the R9.25-d repricing rule. SIT-BIP-0501 remains under review. Turn 1971 passed Falcon signing interoperability on 64 host payment digests. Target-device signing and physical leakage qualification remain open.', '',
        'The pinned ML-DSA-44 reference-crossover and SIT-BIP-0501 scalar-range formal scripts both passed on replay. ' + provenance + ' ' + manifest[identity['manifest_status']], END])
    original = DRAFT.read_bytes()
    before = original.decode('utf-8')
    newline = '\r\n' if '\r\n' in before else '\n'
    entry = entry.replace('\n', newline)
    require(before.count(BEGIN) == before.count(END) and before.count(BEGIN) <= 1, 'Ambiguous archival markers')
    if BEGIN in before:
        start = before.index(BEGIN)
        stop = before.index(END, start) + len(END)
        after = before[:start] + entry + before[stop:]
    else:
        after = before + newline * 2 + entry + newline
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
        candidate = Path(tmp.name)
    try:
        candidate.write_bytes(after.encode('utf-8'))
        candidate.chmod(DRAFT.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as out:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(out) / 'draft.pdf')], cwd=ROOT, check=True, timeout=90)
        require(DRAFT.read_bytes() == original, 'Draft changed during compilation. Retry on the current source.')
        if before != after:
            os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return {'draft_sha256': sha(after.encode('utf-8')), 'draft_compile': 'PASS', 'changed': before != after}


def main():
    identity = public_identity()
    print(json.dumps({'v11_identity': identity}), flush=True)
    bounds = payment_bounds()
    proofs = replay_proofs()
    panel = replay_mined_panel()
    result = archive(identity, panel)
    print(json.dumps({'formal_status': 'PASS', 'z3': z3.get_version_string(), 'payment_bounds': bounds,
                      'formal_replays': proofs, 'mined_panel_replay': panel, 'v11_identity': identity,
                      'archive': result, 'release_gate': 'HOLD', 'public_release_created': False}, sort_keys=True))


if __name__ == '__main__':
    main()

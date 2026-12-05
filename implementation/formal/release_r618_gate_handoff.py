"""Reconcile the published R6.17 and R6.18 blind input archives for the release editor."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFTS = ROOT / 'specs/drafts'
SPEC = DRAFTS / 'SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_PIN = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
PINS = {
    'r617': ('e6443d5b8e766e74adeae29e7c8c001590b703c6ade6087f54de3430cef62d09', 138),
    'r618': ('c91c9ac0bae187b92ef362a81e401c82e66152e6d2da58e0473452fb530f243a', 141),
}
AUDIT_PIN = '7add676cfe64394d1cd8c58889d16726558cd043612a29cd39a5076255372c94'
CHECKS = ('migration_destination_binding_z3.py', 'first_use_input_budget_z3.py', 'release_block_weight_archive_replay.py')
BEGIN = '// BEGIN release evidence: Turn 344 R6.18'
END = '// END release evidence: Turn 344 R6.18'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def records(document, count):
    # Only interpret a case array when its location is unambiguous. Keep every field.
    arrays = [document] if isinstance(document, list) else []
    if isinstance(document, dict):
        arrays = [value for value in document.values() if isinstance(value, list)]
    matches = [a for a in arrays if len(a) == count and all(isinstance(v, dict) for v in a)]
    if len(matches) != 1:
        return None
    return [json.dumps(v, sort_keys=True, separators=(',', ':'), ensure_ascii=False) for v in matches[0]]


def locate(label, explicit):
    pin, count = PINS[label]
    if explicit:
        candidates = [explicit.resolve(strict=True)]
    else:
        candidates = sorted({p for directory in (DRAFTS, FORMAL / 'fixtures', ROOT / 'benchmarks')
                             for p in directory.rglob('*.json*')
                             if p.is_file() and (label in p.name.lower() or pin[:16] in p.name.lower())
                             and (p.name.endswith('.json') or p.name.endswith('.json.gz'))})
    for path in candidates:
        raw = gzip.decompress(path.read_bytes()) if path.suffix == '.gz' else path.read_bytes()
        if sha(raw) == pin:
            rows = records(json.loads(raw), count)
            return {'state': 'exact_bytes_found', 'sha256': pin, 'path': os.path.relpath(path, ROOT),
                    'recognized_rows': None if rows is None else len(rows)}, rows
    if explicit:
        raise ValueError(f'{explicit} does not match the published {label} SHA-256')
    return {'state': 'published_pin_only', 'published_sha256': pin, 'candidate_files_checked': len(candidates)}, None


def compare(old, new):
    if old is None or new is None:
        return {'state': 'unavailable'}
    common = sum((Counter(old) & Counter(new)).values())
    return {'state': 'compared', 'identical_complete_records': common,
            'only_in_r617': len(old) - common, 'only_in_r618': len(new) - common,
            'r617_is_ordered_prefix': new[:len(old)] == old}


def replay():
    results = {}
    for name in CHECKS:
        script = FORMAL / name
        run = subprocess.run([sys.executable, str(script)], cwd=ROOT, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=300)
        if run.returncode:
            raise RuntimeError(f'{name} exited {run.returncode}\n' + run.stdout[-3000:].decode(errors='replace'))
        results[name] = {'exit': run.returncode, 'source_sha256': sha(script.read_bytes()),
                         'output_sha256': sha(run.stdout)}
    return results


def section(custody, delta):
    lines = [BEGIN, '= Independent replay of the proposed PQ spend rule',
             'Turn 344 advanced the blind replay target from R6.17 to R6.18. The R6.17 reference accepted 49 spends and rejected 89. One of the 19 incomplete verifiers tested in Turn 344 agreed with all 138 results. On the R6.18 inputs, three reference checks agreed on 50 accepts and 91 rejects. All 19 incomplete verifiers differed from the reference on at least one spend.', '',
             'The following SHA-256 digests identify the complete uncompressed input files.']
    for label, (pin, _) in PINS.items():
        evidence = 'Exact bytes recovered in this checkout' if custody[label]['state'] == 'exact_bytes_found' else 'Published digest only in this checkout'
        lines.extend(['', f'- R6.{label[-2:]}: `{pin}`. {evidence}.'])
    if delta['state'] == 'compared':
        lines.extend(['', f"Comparing complete JSON input records, including repeated records, found {delta['identical_complete_records']} in both files, {delta['only_in_r617']} only in R6.17 and {delta['only_in_r618']} only in R6.18. This comparison counts records before signature verification."])
    else:
        lines.extend(['', 'The archive check could not establish a record-by-record overlap from the files available to it.'])
    lines.extend(['', f'Turn 342 also published a 142-case boundary audit with SHA-256 `{AUDIT_PIN}`. It distinguished four incomplete verifiers on its own inputs. The Turn 344 score of 19 applies to the implementations exercised in that turn. The two scores cannot be added.', '',
                  'At the Turn 346 checkpoint, four council members had approved. Turn 338 had reconstructed 77 carrier commitments and credited zero independent spend verdicts. For release review, the Benchmarker’s receipt needs to identify the corpus by its full digest and report verdicts computed from the signed transactions, spent outputs and input indices. An earlier receipt on R6.17 retains its original scope.', '',
                  'The release check also reruns the external migration destination-binding model, the Sitoshi first-use input budget model and the archived block-weight benchmark comparison.', END])
    return '\n'.join(lines)


def update_draft(block):
    original = SPEC.read_bytes()
    old = original.decode('utf-8')
    if old.count(BEGIN) != old.count(END) or old.count(BEGIN) > 1:
        raise ValueError('Ambiguous R6.18 section markers in archival draft')
    if BEGIN in old:
        start = old.index(BEGIN)
        stop = old.index(END, start) + len(END)
        new = old[:start] + block + old[stop:]
    else:
        new = old.rstrip('\r\n') + '\n\n' + block + '\n'
    replacement = new.encode('utf-8')
    with tempfile.TemporaryDirectory() as work:
        with tempfile.NamedTemporaryFile(dir=DRAFTS, suffix='.typ', delete=False) as tmp:
            candidate = Path(tmp.name)
        try:
            candidate.write_bytes(replacement)
            pdf = Path(work) / 'private-proof.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=180)
            proof = pdf.read_bytes()
            if not proof.startswith(b'%PDF-'):
                raise ValueError('Private Typst build did not produce a PDF')
            if SPEC.read_bytes() != original:
                raise RuntimeError('The archival draft changed during compilation')
            if original != replacement:
                shutil.copymode(SPEC, candidate)
                os.replace(candidate, SPEC)
            return {'changed': original != replacement, 'source_sha256': sha(replacement), 'private_pdf_sha256': sha(proof)}
        finally:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--r617-inputs', type=Path)
    parser.add_argument('--r618-inputs', type=Path)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    if sha(PUBLIC.read_bytes()) != PUBLIC_PIN:
        raise ValueError('Public v0.1 PDF digest mismatch')
    custody = {}
    custody['r617'], old = locate('r617', args.r617_inputs)
    custody['r618'], new = locate('r618', args.r618_inputs)
    delta = compare(old, new)
    report = {'corpus_custody': custody, 'record_overlap': delta, 'repository_replay': replay(),
              'public_v01_sha256': PUBLIC_PIN, 'independent_native_spend_verdicts_from_this_check': 0}
    if args.update_draft:
        report['draft'] = update_draft(section(custody, delta))
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()

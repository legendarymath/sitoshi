"""Check which child fee distinguishes the archived R7 allowances. Run from the repo root."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
R7 = 'specs/drafts/sit_bip_0103_r7_liveness_gate.py'
CORE = 'benchmarks/sweep_equal_share_sign_restore.json'
PINS = {
    R7: '89a28f71dac624e70960e93e025f1f9152cf9c8f534fc9b32eb4a5bf79fd9dd6',
    CORE: 'cd851c9784a823de24e21111a37c0848f7c7ce1a048e334e5291891202045ff6',
}
PROOFS = {
    'migration_destination_binding_z3.py': (
        'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
        '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'),
    'release_0103_replacement_fee_z3.py': (
        '52c392c75d092210c5888b5a6e4db0284e40a095e7370cf6e25484ac3b00a2ff',
        'b2dc9b5ab880358541d18b097e292308b351185073bb45b02da88147e03fa903'),
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def pinned_bytes(path, expected):
    data = path.read_bytes()
    check(digest(data) == expected, f'SHA-256 mismatch for {path.name}')
    return data


def replay_proofs():
    results = {}
    for name, (source_pin, stdout_pin) in PROOFS.items():
        script = Path(__file__).with_name(name)
        pinned_bytes(script, source_pin)
        run = subprocess.run([sys.executable, str(script)], cwd=ROOT, stdout=subprocess.PIPE,
                             check=True, timeout=120)
        actual = digest(run.stdout)
        check(actual == stdout_pin, f'Archived stdout mismatch for {name}: {actual}')
        results[name] = {'source_sha256': source_pin, 'stdout_sha256': actual}
    return results


def child_fee_checks():
    # This models only the fee-cap decision. Each child is reviewed independently
    # from the same restored parent, with sufficient value and other checks passing.
    prelude = '''(set-logic QF_LIA)
(declare-const low Int)
(declare-const fee Int)
(assert (>= low 0))
(assert (>= fee 0))
(define-fun high () Int (+ low 1))
(define-fun low_ok () Bool (<= fee low))
(define-fun high_ok () Bool (<= fee high))'''
    cases = [
        ('any_other_distinguishing_fee', '(and (distinct low_ok high_ok) (distinct fee high))', 'unsat'),
        ('high_endpoint_fails_to_distinguish', '(and (= fee high) (= low_ok high_ok))', 'unsat'),
        ('inverted_decision', '(and low_ok (not high_ok))', 'unsat'),
        ('fixture_both_allow_5103', '(and (= low 5103) (= fee 5103) low_ok high_ok)', 'sat'),
        ('fixture_only_second_allows_5104', '(and (= low 5103) (= fee 5104) (not low_ok) high_ok)', 'sat'),
        ('fixture_neither_allows_5105', '(and (= low 5103) (= fee 5105) (not low_ok) (not high_ok))', 'sat'),
    ]
    queries = [prelude]
    for _, formula, _ in cases:
        queries.extend(['(push 1)', f'(assert {formula})', '(check-sat)', '(pop 1)'])
    run = subprocess.run(['z3', '-in', '-smt2'], input='\n'.join(queries) + '\n',
                         text=True, stdout=subprocess.PIPE, check=True, timeout=30)
    answers = run.stdout.split()
    check(answers == [expected for _, _, expected in cases], f'Unexpected Z3 results: {answers}')
    return dict(zip((name for name, _, _ in cases), answers))


def core_receipt():
    report = json.loads(pinned_bytes(ROOT / CORE, PINS[CORE]))
    # Locate the two settlement txids given in the verified Turn 474 stdout.
    # The full archive can contain additional wallet and restoration records.
    txids = (
        'c0ac4a624cc710c262eebfa3ce98db7b59b8c05b79a25bdd90a06e9263bbb246',
        '5145bfb2227adef9d47117823530f17cdea110d11891e473db40e1f3cc80e692',
    )
    def objects(value):
        if isinstance(value, dict):
            yield value
            for item in value.values():
                yield from objects(item)
        elif isinstance(value, list):
            for item in value:
                yield from objects(item)
    rows = list(objects(report))
    children = []
    for txid in txids:
        matches = [row for row in rows if row.get('txid') == txid
                   and 'fee_sat' in row and 'weight_wu' in row]
        check(bool(matches), f'Missing child settlement record {txid}')
        check(all((row['fee_sat'], row['weight_wu']) == (4140, 444) for row in matches),
              f'Unexpected child settlement values for {txid}')
        children.append({'txid': txid, 'fee_sat': matches[0]['fee_sat'],
                         'weight_wu': matches[0]['weight_wu']})
    return children


BEGIN = '// BEGIN release_r7_restored_child_fee_receipt'
END = '// END release_r7_restored_child_fee_receipt'
SECTION = '''== Restoring the fee allowance of each change output

In the Turn 473 R7 fixture, the parent paid 73 sat from a 10,280 sat allowance. Restoration assigned the remaining 10,207 sat to the two change outputs in amounts of 5,103 and 5,104 sat. Either ordering of those amounts gives the same family total. An integration test must therefore identify each change output by its parent transaction ID and output index.

Review each child separately from the same restored state, with enough input value to pay the proposed fee and all other signing conditions satisfied. At 5,103 sat both allowances cover the fee. At 5,104 sat only the output assigned the larger allowance covers it. At 5,105 sat neither does. The Z3 check establishes that the middle fee is the unique distinguishing integer whenever the two allowances differ by one satoshi.

Turn 474 confirmed the equal-share Taproot case on Bitcoin Core 28. Each child paid 4,140 sat and weighed 444 WU. The family paid 10,280 sat. The odd-share result comes from the R7 host ML-DSA fixture. Settlement of that fixture through the integrated signer and independent Red-Team clearance remain open.'''


def update_private_draft():
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    nl = '\r\n' if '\r\n' in text else '\n'
    block = (BEGIN + '\n' + SECTION + '\n' + END).replace('\n', nl)
    if BEGIN in text or END in text:
        check(text.count(BEGIN) == text.count(END) == 1, 'Ambiguous draft section markers')
        start, end = text.index(BEGIN), text.index(END)
        check(start < end, 'Draft section markers out of order')
        candidate = text[:start] + block + text[end + len(END):]
    else:
        candidate = text + nl + nl + block + nl
    # Keep the source beside the real draft so relative Typst includes still resolve.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
        tmp_path = Path(tmp.name)
    try:
        tmp_path.write_bytes(candidate.encode('utf-8'))
        with tempfile.TemporaryDirectory() as preview:
            pdf = Path(preview) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(tmp_path), str(pdf)],
                           cwd=ROOT, check=True, timeout=120)
            with pdf.open('rb') as stream:
                check(stream.read(5) == b'%PDF-', 'Private Typst build produced no PDF header')
        if candidate == text:
            return 'already current'
        shutil.copymode(DRAFT, tmp_path)
        check(DRAFT.read_bytes() == original, 'Draft changed during verification')
        os.replace(tmp_path, DRAFT)
        return 'updated'
    finally:
        tmp_path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    pinned_bytes(ROOT / R7, PINS[R7])
    children = core_receipt()
    results = {'schema': 'sitoshi/release/r7-restored-child-fee/1', 'source_and_archive_pins': PINS,
               'core_children': children, 'archived_proof_replays': replay_proofs(),
               'z3_fee_checks': child_fee_checks(), 'r7_fixture_source': 'Turn 473 verified output',
               'public_release_requested': False}
    results['private_draft'] = update_private_draft() if args.update_draft else 'check only'
    print(json.dumps(results, sort_keys=True))


if __name__ == '__main__':
    main()

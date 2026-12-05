"""Check the block-weight implications of the Turn 454 and 458 wire measurements."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BLOCK_WU = 4_000_000
STANDARD_TX_WU = 400_000
PROOF_CEILING = 399_279
# Each wire occupies the same witness field in the tested two-input carrier.
# These are complete wire sizes, including each codec's own header.
WIRES = {'raw': 578_212, 'references': 431_631, 'references_deflate': 427_865,
         'references_xz': 427_789}
PROOFS = {
    'migration_destination_binding_z3.py': 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
    'release_0103_replacement_fee_z3.py': '52c392c75d092210c5888b5a6e4db0284e40a095e7370cf6e25484ac3b00a2ff',
}
ARCHIVED_STDOUT = {
    'migration_destination_binding_z3.py': '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d',
    'release_0103_replacement_fee_z3.py': 'b2dc9b5ab880358541d18b097e292308b351185073bb45b02da88147e03fa903',
}
BEGIN = '// BEGIN release-editor: two-input STARK block budget'
END = '// END release-editor: two-input STARK block budget'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay_proofs():
    result = {}
    for name, expected_source in PROOFS.items():
        path = ROOT / 'implementation/formal' / name
        require(digest(path.read_bytes()) == expected_source, f'Archived source changed: {name}')
        run = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT, check=True,
                             stdout=subprocess.PIPE, timeout=120)
        # Older receipts may hash captured text with or without its final newline.
        normalized = run.stdout.replace(b'\r\n', b'\n')
        forms = {'raw': run.stdout, 'lf': normalized, 'trim_final_lf': normalized.rstrip(b'\n')}
        matches = [label for label, data in forms.items() if digest(data) == ARCHIVED_STDOUT[name]]
        require(bool(matches), f'Proof transcript differs from Turn 461: {name}')
        result[name] = {'source_sha256': expected_source, 'archived_stdout_sha256': ARCHIVED_STDOUT[name],
                        'matching_serialization': matches[0]}
    return result


def compact_size_width(n):
    if n < 253:
        return 1
    if n <= 65535:
        return 3
    if n <= 4294967295:
        return 5
    return 9


def block_budget():
    overhead = STANDARD_TX_WU - PROOF_CEILING
    rows = {}
    queries = ['(set-logic QF_LIA)', '(declare-const count Int)', '(declare-const block_overhead Int)',
               '(assert (>= count 0))', '(assert (>= block_overhead 0))']
    expected = []
    for name, size in WIRES.items():
        require(compact_size_width(size) == compact_size_width(PROOF_CEILING), 'Witness framing changed')
        weight = size + overhead
        count, slack = divmod(BLOCK_WU, weight)
        fits = f'(<= (+ (* count {weight}) block_overhead) {BLOCK_WU})'
        for assertions, answer in [([fits, f'(> count {count})'], 'unsat'),
                                   ([fits, f'(= count {count})', f'(= block_overhead {slack})'], 'sat'),
                                   ([fits, f'(= count {count})', f'(> block_overhead {slack})'], 'unsat')]:
            queries.extend(['(push 1)', *[f'(assert {a})' for a in assertions], '(check-sat)', '(pop 1)'])
            expected.append(answer)
        rows[name] = {'proof_bytes': size, 'modeled_tx_wu': weight, 'standard_tx_excess_wu': weight - STANDARD_TX_WU,
                      'tx_upper_bound': count, 'input_upper_bound': 2 * count,
                      'remaining_block_wu_at_upper_bound': slack}
    run = subprocess.run(['z3', '-in'], input='\n'.join(queries), text=True, capture_output=True,
                         check=True, timeout=30)
    require(run.stdout.split() == expected, f'Unexpected Z3 answers: {run.stdout} {run.stderr}')
    require(rows['references_xz']['standard_tx_excess_wu'] == 28_510, 'Turn 458 relay comparison differs')
    return rows


def archive_section(rows):
    lines = [BEGIN, '= Two-input STARK sweeps under the block weight limit', '',
             'The prototype verifies a HORS/FRI proof for two inputs. Turn 454 reconstructed the original proof from backward references and verified it against the original public inputs. Turn 458 measured the complete outer encodings. The following calculation keeps the tested transaction framing fixed. Each encoding uses a five-byte witness item length.', '',
             '#table(columns: (auto, auto, auto, auto), align: (left, right, right, right),',
             '  [Encoding], [Proof bytes], [Sweeps at most], [WU left in block],']
    names = {'raw': 'Raw', 'references': 'References', 'references_deflate': 'References + DEFLATE',
             'references_xz': 'References + XZ'}
    for key, row in rows.items():
        lines.append('  [{}], [{:,}], [{}], [{:,}],'.format(names[key], row['proof_bytes'], row['tx_upper_bound'], row['remaining_block_wu_at_upper_bound']))
    lines.extend([')', '',
        'The table uses the tested 399,279-byte proof ceiling at 400,000 WU per standard transaction. This leaves 721 WU per transaction for all other fields, including the proof length prefix. The last column gives the total weight available for the block header, transaction count, coinbase and any other transactions when the indicated number of sweeps is present. These are conditional packing bounds. No compressed carrier was mined in this check.', '',
        'All four encodings exceed the tested relay ceiling. Turn 454 measured 92.46 ms of median thread CPU time to decode the reference encoding and verify the proof. Turn 458 measured 18.17 ms for the XZ outer decode alone. A combined XZ-to-verdict latency remains unmeasured by these receipts. The council retains its rejection of this two-input construction.', END, ''])
    return '\n'.join(lines)


def update_draft(section):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    newline = '\r\n' if '\r\n' in text else '\n'
    section = section.replace('\n', newline)
    if BEGIN in text or END in text:
        require(text.count(BEGIN) == text.count(END) == 1, 'Ambiguous archive markers')
        start, end = text.index(BEGIN), text.index(END)
        require(start < end, 'Invalid archive marker order')
        updated = text[:start] + section.rstrip('\r\n') + text[end + len(END):]
    else:
        updated = text + newline * 2 + section
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.block-budget-', suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(updated.encode('utf-8'))
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True, timeout=120)
            with pdf.open('rb') as stream:
                require(stream.read(5) == b'%PDF-', 'Private compile did not produce a PDF')
        require(DRAFT.read_bytes() == original, 'Draft changed during private compile')
        if candidate.read_bytes() != original:
            candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(candidate, DRAFT)
            return 'updated'
        return 'already current'
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    survey = ROOT / 'implementation/crypto/stark_backreference_compression.py'
    require(digest(survey.read_bytes()) == '92523b41caa0b1e94d12bb1c843d3068c6781105aacf09c641b369867494808b',
            'Turn 458 measurement source changed')
    replays = replay_proofs()
    rows = block_budget()
    draft = update_draft(archive_section(rows)) if args.update_draft else 'unchecked'
    print(json.dumps({'schema': 'sitoshi/release/stark-block-packing/1', 'rows': rows,
                      'archived_proof_replays': replays, 'private_draft': draft,
                      'wire_measurement_turns': [454, 458], 'public_release_requested': False,
                      'scope': 'One two-input fixture, fixed carrier, one encoding per modeled block. Wire lengths and timings are archived measurements. Z3 checks the packing bounds.'}, sort_keys=True))


if __name__ == '__main__':
    main()

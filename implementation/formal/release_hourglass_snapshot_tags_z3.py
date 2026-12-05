"""Check the tag information a history-free R2 snapshot reader must recover."""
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
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MARKER = '// release-editor-hourglass-snapshot-tags-v1'
WIDTH = 8
ACT = 100
CAP = 100_000_000
PARENT_VALUE = 2 * CAP
FEE = 1000
SIGNER_VECTORS = [
    ('5e1e0a44c0292768a9b2eccbf2b5d337b8fd83d00e115aac363bb0b076bfd982',
     'ec722230817c06a82ea8ab283a2c93abdfa197e5000b75e71125a9c682a87e60'),
    ('935859f21c49d703fa08ff51ec4f444836be919d7488f8ef7fd5007234296aa6',
     '062fbfeb7e6f37d501b7d8a398c3e3dcb7ab6eaa35d41b7a6db719951370dfc5'),
]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(args, cwd, data=None):
    result = subprocess.run(args, cwd=cwd, input=data, text=True, capture_output=True, timeout=180)
    if result.returncode:
        raise RuntimeError(f'{args[0]} exited {result.returncode}\n{result.stderr[-3000:]}\n{result.stdout[-3000:]}')
    return result.stdout


def snapshot_proof():
    # Each parent pays a distinct eligible bare P2PK script from untagged funds.
    # Move its confirmation across activation without changing its transaction.
    # Each fixed child returns change to the identical script. Separate child
    # heights ensure that no two of these tagged spends compete in one block.
    # Outpoints below are symbolic transaction identities. No signatures or
    # Bitcoin blocks are constructed. Block hashes and ancestors are not inputs
    # to the decoder whose information requirement we measure.
    ordinary = tuple((f'child-{i}:0', PARENT_VALUE - FEE, f'P2PK-{i}', ACT + 2 + i, False)
                     for i in range(WIDTH))
    clauses = ['(set-logic QF_LIA)']
    for i, (_, value, _, child_height, _) in enumerate(ordinary):
        clauses.extend([
            f'(declare-const h{i} Int)',
            f'(assert (or (= h{i} {ACT - 1}) (= h{i} {ACT + 1})))',
            f'(assert (< h{i} {child_height}))',
            f'(define-fun parent_tag{i} () Bool (< h{i} {ACT}))',
            f'(define-fun child_tag{i} () Bool parent_tag{i})',
            f'(assert (=> parent_tag{i} (<= (- {PARENT_VALUE} {value}) {CAP})))',
        ])
    base = '\n'.join(clauses)
    queries = []
    assignments = []
    for mask in range(1 << WIDTH):
        wanted = tuple(bool(mask & (1 << i)) for i in range(WIDTH))
        assignments.append(wanted)
        literals = [f'child_tag{i}' if bit else f'(not child_tag{i})' for i, bit in enumerate(wanted)]
        queries.extend(['(push 1)', '(assert (and ' + ' '.join(literals) + '))', '(check-sat)', '(pop 1)'])
    # Negative control. Once every parent is confirmed after activation, a
    # fresh untagged funding source cannot produce any tagged child here.
    late = ' '.join(f'(= h{i} {ACT + 1})' for i in range(WIDTH))
    any_tag = ' '.join(f'child_tag{i}' for i in range(WIDTH))
    queries.extend([f'(assert (and {late}))', f'(assert (or {any_tag}))', '(check-sat)'])
    statuses = run(['z3', '-in', '-smt2'], ROOT, base + '\n' + '\n'.join(queries) + '\n').split()
    require(statuses == ['sat'] * len(assignments) + ['unsat'], 'Unexpected tag reachability or negative control')
    # Decoder inputs are the same ordinary records in every history. Counting
    # distinct required outputs bounds any fixed-width auxiliary encoding.
    distinct = len(set(assignments))
    bits = (distinct - 1).bit_length()
    require(1 << (bits - 1) < distinct <= 1 << bits, 'Incorrect fixed-width bound')
    for tags in assignments:
        packed = sum(int(bit) << i for i, bit in enumerate(tags)).to_bytes(1, 'little')
        recovered = tuple(bool(packed[0] & (1 << i)) for i in range(WIDTH))
        require(recovered == tags, 'Packed tag decode failed')
    return {'ordinary_coin_records': len(ordinary), 'common_snapshot_height': ordinary[-1][3],
            'reachable_tag_vectors': distinct, 'minimum_fixed_width_auxiliary_bits': bits,
            'all_late_with_tag': statuses[-1], 'z3_version': run(['z3', '-version'], ROOT).strip()}


def json_report(stdout, required_key):
    decoder = json.JSONDecoder()
    for i, ch in enumerate(stdout):
        if ch == '{':
            try:
                obj, _ = decoder.raw_decode(stdout[i:])
            except ValueError:
                continue
            if isinstance(obj, dict) and required_key in obj:
                return obj
    raise RuntimeError(f'Receipt missing JSON field {required_key}')


def replay_repositories(scratch):
    # Some repository entry points emit benchmark files. Stage their inputs
    # so replaying them does not replace another lane's tracked receipts.
    for name in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / name, scratch / name, ignore=shutil.ignore_patterns('__pycache__'))
    def replay(relative):
        return run([sys.executable, str(scratch / relative)], scratch)
    migration = replay('implementation/formal/migration_destination_binding_z3.py')
    require(bool(migration.strip()), 'External destination-binding replay emitted no receipt')
    r2 = json_report(replay('specs/drafts/sit_bip_0401_r2_tagged_scope.py'), 'fuzz')
    require(r2['failures'] == [] and r2['fuzz']['scripts'] == 30000 and
            r2['fuzz']['parser_mismatches'] == 0, 'R2 parser receipt differs from Turn 86')
    require(r2['z3']['tag_at_ACT_minus_1_reachable'] == 'sat' and
            r2['z3']['tag_at_or_after_ACT_without_tagged_parent'] == 'unsat', 'R2 activation results differ')
    signer = json_report(replay('implementation/crypto/mldsa44_recovered_signer_interop.py'), 'signatures')
    signatures = signer['signatures']
    require([(s['message_hex'], s['signature_sha256']) for s in signatures] == SIGNER_VECTORS,
            'Turn 91 deterministic message or signature digest differs')
    require([s['signature_B'] for s in signatures] == [2420, 2420], 'Turn 91 signature width differs')
    matrix = signer['liboqs_accepts_rows_signatures_cols_messages']
    require(matrix == [[True, False], [False, True]], 'Turn 91 verification matrix differs')
    return {'migration_destination_binding_stdout_sha256': digest(migration.encode()),
            'r2_parser_cases': r2['fuzz']['scripts'], 'r2_parser_disagreements': r2['fuzz']['parser_mismatches'],
            'signer_vectors_reproduced': len(signatures), 'liboqs_verification_matrix': matrix}


def record_draft(proof, scratch):
    before = DRAFT.read_bytes()
    text = before.decode('utf-8')
    section = (MARKER + '\n== Hourglass snapshot recovery\n'
               f"At modeled snapshot height {proof['common_snapshot_height']}, the same {WIDTH} ordinary change-output records admit "
               f"{proof['reachable_tag_vectors']} distinct assignments of the R2 Hourglass tag. Each eligible parent can confirm "
               'on either side of activation. Its child always confirms at its assigned height and returns change to the same script. '
               f"A decoder given only these coin records needs at least {proof['minimum_fixed_width_auxiliary_bits']} auxiliary bits "
               'in a fixed-width representation to distinguish every tested history. A packed byte recovered every assignment. '
               'The result concerns tag information. Measuring Bitcoin Core chainstate or snapshot file growth requires an implementation.\n\n'
               'Turn 86 reproduced agreement between both exposure parsers on 30,000 scripts. The external migration '
               'destination-binding proof also ran successfully. Ownership before registration remains under review.\n\n'
               '== Wallet recovery and validation costs\n'
               'The Turn 91 independent ML-DSA-44 signer reproduced both recorded 2,420-byte signatures. '
               'Liboqs accepted each signature for its own message and rejected both crossed pairs. '
               'The fixture covers host signing from the enrolled seed. Device signing and mnemonic interoperability remain open. '
               'Turn 90 reverted before it produced a paired BIP342 timing receipt. Council sign-off stands at 0/5 with an open Red-Team veto.\n')
    if MARKER in text:
        require(text.count(MARKER) == 1 and section in text, 'Existing snapshot section differs from verified text')
        candidate_bytes = before
    else:
        candidate_bytes = before + b'\n' + section.encode('utf-8')
    fd, filename = tempfile.mkstemp(prefix='release-snapshot-', suffix='.typ', dir=DRAFT.parent)
    candidate = Path(filename)
    try:
        with os.fdopen(fd, 'wb') as handle:
            handle.write(candidate_bytes)
        preview = scratch / 'archival-preview.pdf'
        if shutil.which('typst'):
            run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], ROOT)
        else:
            import typst
            typst.compile(str(candidate), output=str(preview), root=str(ROOT))
        rendered = preview.read_bytes()
        require(rendered.startswith(b'%PDF-') and b'%%EOF' in rendered[-1024:], 'Incomplete archival PDF render')
        require(DRAFT.read_bytes() == before, 'Archival source changed during verification')
        if candidate_bytes != before:
            shutil.copymode(DRAFT, candidate)
            os.replace(candidate, DRAFT)
        return digest(candidate_bytes)
    finally:
        candidate.unlink(missing_ok=True)


def main():
    require(digest(PUBLIC.read_bytes()) == PUBLIC_SHA, 'Public v0.1 PDF checksum differs')
    proof = snapshot_proof()
    with tempfile.TemporaryDirectory(prefix='sitoshi-snapshot-') as folder:
        scratch = Path(folder)
        receipts = replay_repositories(scratch)
        archive_sha = record_draft(proof, scratch)
    print(json.dumps({'snapshot_model': proof, 'repository_replays': receipts,
                      'archival_typst_sha256': archive_sha, 'public_v01_sha256': PUBLIC_SHA}, indent=2))
    print('PASS snapshot tag bound, R2 and migration proofs, independent signer vectors and archival render')


if __name__ == '__main__':
    main()

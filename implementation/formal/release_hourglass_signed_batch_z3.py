import argparse
import hashlib
import itertools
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
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIGRATION_HASH = '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'
CAP = 100_000_000


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def smt_sum(terms):
    return '(+ 0 ' + ' '.join(terms) + ')' if terms else '0'


def two_block_formula(names):
    alternatives = []
    for labels in itertools.product(range(2), repeat=len(names)):
        totals = [smt_sum([name for name, label in zip(names, labels) if label == block]) for block in range(2)]
        alternatives.append(f'(and (<= {totals[0]} cap) (<= {totals[1]} cap))')
    return '(or ' + ' '.join(alternatives) + ')'


def packing_proof():
    names = ('a', 'b', 'c', 'd')
    program = ['(set-logic QF_LIA)']
    program.extend(f'(declare-const {name} Int)' for name in (*names, 'cap'))
    program += ['(assert (> cap 0))', '(assert (and (<= a b) (<= b c) (<= c d) (<= d cap) (> (* 3 a) cap)))', '(define-fun paired () Bool (and (<= (+ a d) cap) (<= (+ b c) cap)))', f'(define-fun fits () Bool {two_block_formula(names)})']
    queries = {
        'feasible_without_pair_conditions': ('(and fits (not paired))', 'unsat'),
        'pair_conditions_without_schedule': ('(and paired (not fits))', 'unsat'),
        'equal_two_block_schedule': ('(and (= cap 100000000) (= a 50000000) (= b a) (= c a) (= d a) fits)', 'sat'),
        'unequal_two_block_schedule': ('(and (= cap 100000000) (= a 40000000) (= b 51000000) (= c 54000000) (= d 55000000) fits)', 'unsat')}
    for expression, _ in queries.values():
        program.extend(['(push 1)', f'(assert {expression})', '(check-sat)', '(pop 1)'])
    result = subprocess.run(['z3', '-in'], input='\n'.join(program) + '\n', capture_output=True, text=True, timeout=30, check=True)
    answers = result.stdout.split()
    require(answers == [expected for _, expected in queries.values()], f'Unexpected Z3 results: {result.stdout} {result.stderr}')
    return dict(zip(queries, answers))


def first_schedule(debits):
    for count in range(1, len(debits) + 1):
        for labels in itertools.product(range(count), repeat=len(debits)):
            groups = [[value for value, label in zip(debits, labels) if label == block] for block in range(count)]
            if all(group and sum(group) <= CAP for group in groups):
                return groups
    raise RuntimeError('Fixture contains a transaction that cannot fit')


def replay(work, rel_path):
    process = subprocess.run([sys.executable, str(work / rel_path)], cwd=work, capture_output=True, timeout=300)
    if process.returncode:
        raise RuntimeError(f'{rel_path} exited {process.returncode}: {process.stderr[-2000:]!r}')
    return process.stdout


def records(node):
    if isinstance(node, dict):
        yield node
        for value in node.values():
            yield from records(value)
    elif isinstance(node, list):
        for value in node:
            yield from records(value)


def signer_receipt(output):
    lines = output.decode().splitlines(keepends=True)
    for index, line in enumerate(lines):
        if not line.lstrip().startswith('{'):
            continue
        try:
            obj, _ = json.JSONDecoder().raw_decode(''.join(lines[index:]).lstrip())
        except ValueError:
            continue
        if isinstance(obj, dict) and obj.get('fips205_pure_backend_verified') is True:
            break
    else:
        raise RuntimeError('Missing positive FIPS 205 pure-backend receipt')
    rows = [row for row in records(obj) if 'native_accepts_rows_signatures_cols_messages' in row]
    require(rows, 'Missing native verification matrix')
    expected_damage = {'randomizer', 'FORS secret', 'first WOTS+ chain', 'top authentication path'}
    for row in rows:
        require(row['native_accepts_rows_signatures_cols_messages'] == [[True, False], [False, True]], 'Wrong message verification matrix')
        damage = row.get('native_accepts_single_bit_changes', {})
        require(set(damage) == expected_damage and all(value is False for value in damage.values()), 'Incomplete signature corruption controls')
    return {'fips205_pure_backend_verified': True, 'backend_rows_checked': len(rows), 'native_accepts': [[True, False], [False, True]], 'rejected_changes_per_row': sorted(expected_damage)}


def repository_replays():
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for name in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / name, work / name, ignore=shutil.ignore_patterns('__pycache__'))
        raw = replay(work, 'implementation/formal/migration_destination_binding_z3.py')
        encodings = {'raw': raw, 'trimmed': raw.strip()}
        match = next((key for key, data in encodings.items() if digest(data) == MIGRATION_HASH), None)
        require(match is not None, f'Migration receipt mismatch, raw SHA-256 {digest(raw)}')
        signer = signer_receipt(replay(work, 'implementation/crypto/sha2_128s_recovered_signer_interop.py'))
    return {'destination_binding_stdout_sha256': MIGRATION_HASH, 'stdout_hash_convention': match, 'sha2_128s_fresh_enrollment': signer}


SECTION = '''
// BEGIN release-hourglass-signed-batch
= Scheduling signed Hourglass payments

SIT-BIP-0401 R3/R4 charges each transaction the positive part of tagged input value minus tagged output value. An output earns credit when it pays the byte-identical script of a tagged input in the same transaction. The block allowance is 100,000,000 sat. Turn 98 independently checked the bound on tagged supply loss. Turn 99 showed that a 1 BTC payment with a 1,000 sat fee fits an otherwise empty allowance when an untagged sponsor contributes 1,000 sat after change. A 999 sat contribution leaves the debit one sat over the cap.

For a wallet holding already signed transactions, add up the debits to get a lower bound on block count. Four transactions that each debit 50 million sat can settle in two blocks, two per block. Debits of 40, 51, 54 and 55 million sat have the same total and need three blocks. The 40 and 55 million sat payments can share one block. The 51 and 54 million sat payments each need a separate block because neither can share with another payment above 50 million sat.

For four independent debits sorted smallest to largest, suppose each exceeds one third of the block allowance and each fits alone. At most two payments fit per block. Two blocks suffice exactly when the smallest and largest fit together and the middle two fit together. The release check compares those inequalities with every assignment to two blocks in integer satoshis. The result assumes fixed transaction boundaries, available inputs, sufficient block weight and the full allowance in each block. Miners determine actual inclusion times.

= Recovered SHA2-128s signer

Turn 97 verified independent signing from a 48-byte backup against a fresh native enrollment, including the FIPS 205 pure backend with an empty context. The release replay checks both intended-message accepts, both cross-message rejections and native rejection of changes in the randomizer, FORS secret, first WOTS+ chain and top authentication path. Hardware signing and mnemonic derivation remain open. Turn 95 produced no paired BIP342 timing receipt. The council still has an open Red-Team veto.
// END release-hourglass-signed-batch
'''


def archival_draft(record):
    before = DRAFT.read_bytes()
    section = SECTION.encode()
    marker = b'// BEGIN release-hourglass-signed-batch'
    if marker in before:
        require(before.count(marker) == 1 and section in before, 'Existing section differs, review the draft before updating')
        candidate = before
    else:
        candidate = before + b'\n' + section
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as directory:
        preview = Path(directory) / 'preview.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            source = Path(handle.name)
        try:
            source.write_bytes(candidate)
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(preview)], cwd=ROOT, check=True, timeout=90)
            else:
                import typst
                typst.compile(str(source), output=str(preview), root=str(ROOT))
            require(preview.read_bytes().startswith(b'%PDF-'), 'Archival render did not produce a PDF')
            if record and candidate != before:
                require(DRAFT.read_bytes() == before, 'Archival draft changed during verification')
                shutil.copymode(DRAFT, source)
                os.replace(source, DRAFT)
            if record:
                require(DRAFT.read_bytes() == candidate, 'Archival source verification failed')
        finally:
            if source.exists():
                source.unlink()
    return digest(candidate)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC.read_bytes()) == PUBLIC_HASH, 'Public v0.1 SHA-256 mismatch')
    proof = packing_proof()
    equal = first_schedule([50_000_000] * 4)
    unequal = first_schedule([40_000_000, 51_000_000, 54_000_000, 55_000_000])
    require(len(equal) == 2 and len(unequal) == 3, 'Exhaustive fixture schedules disagree')
    require(sum(map(sum, equal)) == sum(map(sum, unequal)) == 2 * CAP, 'Fixture total differs')
    replays = repository_replays()
    source_hash = archival_draft(args.record)
    print(json.dumps({'z3_version': subprocess.check_output(['z3', '-version'], text=True).strip(), 'z3': proof, 'minimum_schedules_sat': {'equal': equal, 'unequal': unequal}, 'replays': replays, 'archival_typst_sha256': source_hash, 'archival_recorded': args.record, 'public_v01_sha256': PUBLIC_HASH}, indent=2))
    print('PASS signed transaction packing, migration and signer replays, archival render')


if __name__ == '__main__':
    main()

"""Check R2 tag recovery across activation and single-spend UTXO undo.

Run without arguments to verify. --record also updates the archival draft
once the repository replays, public checksum and Typst render pass.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
R2 = Path('specs/drafts/sit_bip_0401_r2_tagged_scope.py')
MIGRATION = Path('implementation/formal/migration_destination_binding_z3.py')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(args, cwd, data=None):
    result = subprocess.run(args, cwd=cwd, input=data, capture_output=True,
                            text=True, timeout=180, check=False)
    require(result.returncode == 0, f'{args[0]} failed\n{result.stderr[-4000:]}\n{result.stdout[-4000:]}')
    return result.stdout


# Both funding transactions spend the same mature, untagged witness coin.
# Their identical bytes give the same funding outpoint on the two branches.
# They pay an eligible legacy script. One funding confirmation moves by one
# block. The identical, non-coinbase child returns change to that script.
# Outpoint, amount, script, height and coinbase status describe the child.
BRANCHES = '''
(set-logic QF_UFLIA)
(declare-const activation Int)
(assert (> activation 1))
(define-fun fund-a () Int (- activation 1))
(define-fun fund-b () Int activation)
(define-fun child-height () Int (+ activation 1))
(declare-const child-outpoint Int)
(declare-const legacy-script Int)
(define-fun eligible-at-activation ((fund-height Int)) Bool (< fund-height activation))
(define-fun retained ((parent-tag Bool) (source Int) (destination Int)) Bool
  (and parent-tag (= source destination)))
(define-fun tag-a () Bool (retained (eligible-at-activation fund-a) legacy-script legacy-script))
(define-fun tag-b () Bool (retained (eligible-at-activation fund-b) legacy-script legacy-script))
; The child spends 2 BTC, returns 1 BTC to the source, and pays the fee
; out of the remaining 1 BTC. Its entire tagged net decrease fits the cap.
(define-fun parent-sat () Int 200000000)
(define-fun change-sat () Int 100000000)
(define-fun fee-sat () Int 1000)
(define-fun payment-sat () Int (- parent-sat change-sat fee-sat))
(assert (> payment-sat 0))
(assert (<= (- parent-sat change-sat) 100000000))
(assert (and (< fund-a child-height) (< fund-b child-height)))
(declare-fun recover (Int Int Int Int Bool) Bool)
(define-fun recovered () Bool
  (recover child-outpoint change-sat legacy-script child-height false))
'''

# This array models only the tag portion of chainstate. -1 denotes absence.
# Query an arbitrary outpoint after disconnect to include unrelated coins.
UNDO = '''
(set-logic QF_AUFLIA)
(declare-const before (Array Int Int))
(declare-const spent Int)
(declare-const created Int)
(declare-const probe Int)
(assert (distinct spent created))
(assert (= (select before created) (- 1)))
(define-fun saved () Int (select before spent))
(assert (or (= saved 0) (= saved 1)))
(define-fun connected () (Array Int Int) (store (store before spent (- 1)) created saved))
(define-fun disconnected () (Array Int Int) (store (store connected created (- 1)) spent saved))
'''


def solver_checks():
    cases = [
        ('two_valid_branch_states', BRANCHES, '(and tag-a (not tag-b))', 'sat'),
        ('same_tag_on_both_branches', BRANCHES, '(= tag-a tag-b)', 'unsat'),
        ('ordinary_coin_fields_recover_both', BRANCHES,
         '(and (= recovered tag-a) (= recovered tag-b))', 'unsat'),
        ('connected_coin_present', UNDO, '(= (select connected created) 1)', 'sat'),
        ('connected_untagged_coin_present', UNDO, '(= (select connected created) 0)', 'sat'),
        ('saved_tag_undo_differs_at_any_outpoint', UNDO,
         '(distinct (select before probe) (select disconnected probe))', 'unsat'),
    ]
    results = {}
    for name, model, claim, expected in cases:
        query = model + '\n(assert ' + claim + ')\n(check-sat)\n'
        answer = run(['z3', '-in', '-smt2'], ROOT, query).strip()
        require(answer == expected, f'{name} expected {expected}, got {answer}')
        results[name] = answer
    return results


def r2_receipt(output):
    for match in re.finditer(r'(?m)^[ \t]*\{', output):
        try:
            data, _ = json.JSONDecoder().raw_decode(output[match.start():].lstrip())
        except ValueError:
            continue
        if isinstance(data, dict) and 'fuzz' in data and 'z3' in data:
            return data
    raise RuntimeError('R2 did not emit its structured receipt')


def replay(work):
    # Preserve checkout-relative imports and isolate any generated datasets.
    for folder in ('implementation/formal', 'implementation/crypto', 'specs/drafts'):
        target = work / folder
        target.mkdir(parents=True, exist_ok=True)
        for source in (ROOT / folder).glob('*.py'):
            shutil.copy2(source, target / source.name)
    (work / 'benchmarks').mkdir()
    for fixture in (ROOT / 'benchmarks').glob('*.json'):
        shutil.copy2(fixture, work / 'benchmarks' / fixture.name)
    migration = run([sys.executable, str(work / MIGRATION)], work)
    require(re.search(r'\bunsat\b', migration, re.I), 'Missing external destination-binding solver result')
    output = run([sys.executable, str(work / R2)], work)
    r2 = r2_receipt(output)
    require('PASS' in output and r2['failures'] == [], 'R2 self-check failed')
    fuzz = r2['fuzz']
    require((fuzz['scripts'], fuzz['parser_mismatches']) == (30000, 0), 'R2 parser replay differs')
    require(r2['z3']['tag_at_ACT_minus_1_reachable'] == 'sat', 'R2 pre-activation control failed')
    require(r2['z3']['tag_at_or_after_ACT_without_tagged_parent'] == 'unsat', 'R2 fresh-coin control failed')
    return {'R2_parser_cases': fuzz['scripts'], 'R2_parser_disagreements': fuzz['parser_mismatches'],
            'migration_stdout_sha256': hashlib.sha256(migration.encode()).hexdigest()}


START = '// BEGIN release-hourglass-tag-undo'
END = '// END release-hourglass-tag-undo'
SECTION = '''= Hourglass change across a chain reorganization

SIT-BIP-0401 R2 gives a node a historical fact to preserve. Consider the same funding transaction confirmed immediately before activation on one branch and at activation on another. It spends an untagged witness coin and creates a 2 BTC output at an eligible legacy script. On both branches the same child confirms one block after activation, returns 1 BTC to that script, pays 0.99999 BTC to the recipient and pays a 1,000 sat fee.

The change has the same outpoint, amount, script, confirmation height and coinbase status on both branches. It inherits a tag only on the first branch. Z3 found both branch states and ruled out a function of those five fields that returns the correct tag for both. An implementation can preserve the distinction in chainstate or recover it from the applicable branch history. The physical storage cost depends on the implementation.

For a modeled spend with one same-script change output, restoring the saved input tag and removing the created output recovered the previous tag map at every outpoint. This proof covers the tag transition. Bitcoin Core chainstate serialization, block disconnection and replay still need an implementation test.

== Evidence and council decisions

Turn 85 closed the SIT-BIP-0102 layout blocker after independent checks of the canonical opening rule. Its two readings of the earlier Hourglass rule allowed 1 versus 8,770 BTC per block in the tested comparison. Turn 81's wallet schedules used the one-input reading. Turn 86 superseded that draft with tagged legacy coins, same-script change inheritance and a witness-program exemption. Its two parsers agreed on all 30,000 scripts in the release replay. The external migration model also reproduced the destination-binding check after registration.

Turn 87 verified key-fragment commitments and native signature controls. A verifier taking one ordinary stack item still has a 520-byte operand limit. Turn 88 compared two binary PSBTs for the same four-input Taproot payment with a 1,000 sat fee. Sending spent outputs saved 376 bytes over sending the four funding transactions. Bitcoin Core signed both requests on an isolated host and confirmed the spent-output version. This measures the classical signer transport in SIT-BIP-0103. Shared ML-DSA authorization and hardware signing remain open.
'''


def archive(record):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    require(source.count(START) == source.count(END) <= 1, 'Ambiguous archival markers')
    block = START + '\n' + SECTION.rstrip() + '\n' + END
    if START in source:
        head, rest = source.split(START, 1)
        require(END in rest, 'Archival markers out of order')
        candidate = head + block + rest.split(END, 1)[1]
    else:
        candidate = source.rstrip() + '\n\n' + block + '\n'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        # Place the candidate beside the source so Typst resolves relative assets.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as file:
            stage = Path(file.name)
        try:
            stage.write_bytes(candidate.encode('utf-8'))
            pdf = Path(tmp) / 'preview.pdf'
            if shutil.which('typst'):
                run(['typst', 'compile', '--root', str(ROOT), str(stage), str(pdf)], ROOT)
            else:
                import typst
                pdf.write_bytes(typst.compile(str(stage), root=str(ROOT)))
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Typst preview missing')
            digest = hashlib.sha256(stage.read_bytes()).hexdigest()
            if record and original != stage.read_bytes():
                require(DRAFT.read_bytes() == original, 'Draft changed during verification')
                shutil.copymode(DRAFT, stage)
                os.replace(stage, DRAFT)
            return digest
        finally:
            stage.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    public_hash = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(public_hash == PUBLIC_HASH, 'Public v0.1 checksum differs')
    manifest = (PUBLIC.parent / 'SHA256SUMS.txt').read_text()
    require(any(public_hash in row and PUBLIC.name in row for row in manifest.splitlines()), 'Manifest mismatch')
    checks = solver_checks()
    with tempfile.TemporaryDirectory() as tmp:
        receipts = replay(Path(tmp))
    digest = archive(args.record)
    print(json.dumps({'z3_version': run(['z3', '-version'], ROOT).strip(), 'queries': checks,
                      'replays': receipts, 'public_v01_sha256': public_hash,
                      'archival_candidate_sha256': digest, 'archival_recorded': args.record,
                      'scope': 'Independent R2 transition model and tag-map undo. No Bitcoin Core reorg was executed.'}, indent=2))
    print('PASS branch-dependent tag recovery, tag undo, repository replays and archival render')


if __name__ == '__main__':
    main()

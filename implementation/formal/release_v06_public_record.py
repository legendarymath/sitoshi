"""Prepare the v0.6 archival record. Use --check-published to verify the public PDF."""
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
RELEASES = ROOT / 'specs/releases'
V05 = 'a2b4eecabc563b9d50d2738589db2390c55da209c84bac4a76f4d4de0c53ec85'
MARK = '// BEGIN SIT-BIP-0001 v0.6 public decision record'
END = '// END SIT-BIP-0001 v0.6 public decision record'
NOTE = '''#pagebreak(weak: true)
= SIT-BIP-0001 v0.6 | Sweep fee approval and mined-witness evidence

All five council members approved this edition. Turn 767 closed the sweep-fee veto. The change concerns wallet fee display and submission under SIT-BIP-0102. The consensus spending rules retain their previous meaning.

== When a signer can display a replacement fee

Use the frozen Turn 759 rules for the quote, receiver reads and exact-fee check. The signer computes the displayed amount, Q(J), from its own signed-child journal. It checks the original sweep and child identities against the receiving node. If two journal entries spend the same outpoint, an honest mempool cannot contain both. RB7c then withholds the quote because at least one journaled transaction ID is missing.

In the Turn 759 Core 28 fixture, the two replacement sizes gave quotes of 636 and 1,326 sat with no child, or 3,442 and 4,862 sat with the journaled child. At a 3,442 sat cap, the submission check accepted 3,442 sat and refused 3,443 sat. The signer computes the actual fee from the reviewed input values and signed outputs. An unknown input value, a repeated input or a negative fee stops submission.

== Resolution of the conflicting-child finding

The 47,194 sat shortfall reported in Turn 758 came from a checker that treated any child spending the outpoint as the journaled child. Turn 762 replayed all three honest receiver states against the frozen rule. It withheld the quote in each. Red-Team withdrew the finding in Turn 767.

The seeded closure run displayed 22,487 of 120,000 replies and withheld 97,513. Every displayed amount equaled Q(J). All 30,000 exact-journal replies displayed a quote that covered the modeled Core 28 minimum with a mempool fee floor at or below the tested bound, `s_lo + incr`. Above that bound, 19,206 of 30,000 trials fell below the modeled minimum. The separate submission run checked 20,000 transactions, including 9,502 boundary pairs, and recorded zero cap violations. A displayed quote can still fail admission. Superseded journal entries, children signed by another party and higher receiver fee floors remain open for v0.7.

== What a restored wallet can establish

Turn 765 exercised both mining orders for two Taproot witnesses sharing one transaction ID. Turn 769 reconciled their sizes at 444 and 445 weight units, or 111 and 112 virtual bytes. A detached approval over the witness transaction ID identifies the signed version. To establish that this version confirmed, compare the approved witness transaction ID with authenticated evidence from the confirming block on the selected chain. A wallet cache can hold either version.

Turn 768 tested two finalized-PSBT archive layouts against independently trusted historical enrollment. In the SLH-DSA-SHA2-128s fixture, a 32-byte reference saved zero bytes over the 32-byte public key. The reference layout added 7,918 bytes to the PSBT and required the historical enrollment record after rotation. These software results leave the physical Falcon signer measurements open under T-69301.
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def manifest_digest(version):
    pdf = RELEASES / f'Sitoshi-PQ-BTC-{version}.pdf'
    data = pdf.read_bytes()
    require(data.startswith(b'%PDF-') and data.rstrip().endswith(b'%%EOF'), f'Incomplete PDF: {pdf.name}')
    digest = hashlib.sha256(data).hexdigest()
    lines = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    rows = [line for line in lines if re.search(r'(?<![\w.-])' + re.escape(pdf.name) + r'(?![\w.-])', line)]
    require(len(rows) == 1, f'Expected one manifest entry for {pdf.name}')
    require(re.findall(r'\b[0-9a-f]{64}\b', rows[0].lower()) == [digest], f'SHA-256 mismatch: {pdf.name}')
    return digest


def replay(relative):
    result = subprocess.run([sys.executable, '-B', str(ROOT / relative)], cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    return result.stdout


def check_proofs():
    output = replay('implementation/formal/migration_destination_binding_z3.py')
    # Read the emitted result array even if the verifier also prints a banner.
    decoder = json.JSONDecoder()
    rows = []
    for start in re.finditer(r'\[', output):
        try:
            candidate, _ = decoder.raw_decode(output[start.start():])
        except ValueError:
            continue
        if isinstance(candidate, list) and any(isinstance(row, dict) and 'bind_every_spend' in row for row in candidate):
            rows = candidate
            break
    results = {(r.get('bind_every_spend'), r.get('query'), r.get('result')) for r in rows if isinstance(r, dict) and r.get('wait_blocks') == 12 and r.get('key_recovery_delay_blocks') == 0}
    for bound in (False, True):
        require((bound, 'committed_destination', 'sat') in results, 'Missing migration liveness control')
        require((bound, 'different_destination', 'unsat' if bound else 'sat') in results, 'Migration destination result changed')
    output = replay('specs/drafts/sit_bip_0102_v06_rt758_alternatives_replay.py')
    for expected in ('PASS SIT-BIP-0102', 'RB7 11/11', 'AC 6/6', 'alternatives 6/6', 'grid 2592 states'):
        require(expected in output, f'Frozen SIT-BIP-0102 replay missing {expected!r}')
    # Parse the independent Red-Team receipt from the executable's own successful run.
    output = replay('implementation/redteam/sweep_0102_v06_frozen_stack_closure_audit.py')
    for expected in ('PASS Red-Team v0.6 frozen-stack closure', 'shown 22487, withheld 97513, other amount 0', 'shown 30000/30000, under Core within label 0', 'floor above label under 19206/30000', 'AC 20000 txs', 'boundary pairs 9502, violations 0'):
        require(expected in output, f'Turn 767 release figure changed: {expected}')


def prepare():
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    section = MARK + '\n' + NOTE + END
    if MARK in text or END in text:
        require(text.count(MARK) == text.count(END) == 1 and section in text, 'Existing v0.6 decision record differs')
        updated = original
    else:
        updated = original + b'\n\n' + section.encode('utf-8') + b'\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.v06-public-', suffix='.typ', delete=False) as stream:
        staged = Path(stream.name)
        stream.write(updated)
    try:
        with tempfile.TemporaryDirectory() as temp:
            preview = Path(temp) / 'candidate.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(preview)], cwd=ROOT, check=True)
            require(preview.read_bytes().rstrip().endswith(b'%%EOF'), 'Candidate PDF incomplete')
        require(DRAFT.read_bytes() == original, 'Draft changed during compilation')
        if updated != original:
            shutil.copymode(DRAFT, staged)
            os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return hashlib.sha256(updated).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-published', action='store_true')
    args = parser.parse_args()
    require(manifest_digest('v0.5') == V05, 'Previous public release changed')
    if args.check_published:
        print(json.dumps({'result': 'PASS', 'version': 'v0.6', 'public_pdf_sha256': manifest_digest('v0.6')}))
        return
    check_proofs()
    print(json.dumps({'result': 'PASS', 'stage': 'ready for release compiler', 'version': 'v0.6', 'draft_sha256': prepare(), 'previous_public_pdf_sha256': V05}))


if __name__ == '__main__':
    main()

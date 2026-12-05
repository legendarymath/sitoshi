import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import Int, Or, Solver, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
BASE_SHA = 'cba7612e003ea4fedc7da3f34c5911076534605436f19caed98ed90750c334d5'
PREVIOUS_PDF_SHA = '92ff43db6ed435bfe60f13a49f2dab1429bfe84aa342d172c8c651183bb51173'
NOTE = '''

= v0.7 release record: recovering a sponsored commitment

A restoring wallet has three separate tasks. It must find the commitment, establish that its digest appeared on the active chain, and open that digest with the original nonce and signed transfer. The following measurements cover the first two tasks. A wallet that needs an exact opening should preserve the nonce and the signed transfer bytes together.

*Finding the commitment.* Turn 837 found a change-paying commitment using the sponsor's saved 34-byte change script. Turn 844 also found a commitment with no change by searching for the script of an output the sponsor spent. The test checked the result against a full block scan and included a decoy spend carrying a different digest. The no-change transaction measured 162 bytes and 444 WU. The change-paying transaction measured 205 bytes and 616 WU. Both paid 1,200 sat in that fixture. The wallet must inspect the candidate transaction and match the expected commitment digest.

*Checking inclusion.* Turn 843 verified a 137-byte stripped transaction with a 151-byte inclusion proof for the plain commitment. Adding the owner marker brought the stripped transaction to 168 bytes. The corresponding receipts were 288 and 319 bytes. They establish the digest output and its active-chain txid inclusion. They omit the funding witness. Turn 844 measured transaction sizes for its no-change case; the 288-byte receipt belongs to Turn 843's plain transaction.

*Choosing a fee input.* In Turn 834, paying from a second coin locked to the protected key left the original transfer spendable and exposed that key in the funding witness. Turn 842 showed why that distinction matters. Under the modeled CR-F1 rule, competing commitments mined at the same height can both become eligible to open. A sponsor or an independently keyed fee coin avoids disclosing the protected key through that input. Prior disclosure and safety during reveal still require separate checks. These observations give no basis for freezing classical spends by dormant owners who never enrolled.
'''.encode('utf-8')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def release_hash(version):
    name = f'Sitoshi-PQ-BTC-{version}.pdf'
    entries = []
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        fields = line.split(maxsplit=1)
        if len(fields) == 2 and Path(fields[1].lstrip('*')).name == name:
            entries.append(fields[0].lower())
    pdf = (RELEASES / name).read_bytes()
    digest = sha(pdf)
    if entries != [digest] or not pdf.startswith(b'%PDF-'):
        raise ValueError(f'PDF or manifest mismatch for {name}')
    return digest


def verify_framing():
    # Historical observations are (total serialized bytes, weight). Solve for
    # stripped bytes without importing either benchmark's transaction builder.
    observations = [(162, 444), (205, 616), (246, 657), (277, 781)]
    stripped = [Int(f'stripped_{i}') for i in range(len(observations))]
    solver = Solver()
    for size, (total, weight) in zip(stripped, observations):
        solver.add(size > 0, size <= total, weight == 3 * size + total)
    if solver.check() != sat:
        raise ValueError('Recorded transaction weights are inconsistent')
    solver.add(Or(stripped[0] != 94, stripped[1] - stripped[0] != 43,
                  stripped[2] + 151 != 288, stripped[3] + 151 != 319))
    if solver.check() != unsat:
        raise ValueError('Recorded weights do not establish the archival figures')


def stage():
    before = DRAFT.read_bytes()
    if sha(before) == BASE_SHA:
        candidate = before + NOTE
    elif before.endswith(NOTE) and sha(before[:-len(NOTE)]) == BASE_SHA:
        candidate = before
    else:
        raise ValueError('Draft differs from the verified Turn 843 source and the expected addendum')
    with tempfile.TemporaryDirectory() as work:
        pdf = Path(work) / 'preview.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
            source = Path(tmp.name)
        try:
            source.write_bytes(candidate)
            subprocess.run(['typst', 'compile', str(source), str(pdf)], cwd=ROOT, check=True)
            preview = pdf.read_bytes()
            if not preview.startswith(b'%PDF-') or not preview.rstrip().endswith(b'%%EOF'):
                raise ValueError('Incomplete Typst preview')
            if DRAFT.read_bytes() != before:
                raise ValueError('Archival draft changed during verification')
            if before != candidate:
                shutil.copymode(DRAFT, source)
                os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return sha(candidate)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--published', action='store_true', help='Verify the distributed v0.7 PDF against its manifest')
    args = parser.parse_args()
    if release_hash('v0.6') != PREVIOUS_PDF_SHA:
        raise ValueError('Previous public release digest changed')
    if args.published:
        digest = release_hash('v0.7')
        if digest == PREVIOUS_PDF_SHA:
            raise ValueError('v0.7 duplicates the v0.6 PDF')
        print(json.dumps({'version': 'v0.7', 'public_pdf_sha256': digest, 'manifest_verified': True}))
        return
    verify_framing()
    subprocess.run([sys.executable, 'implementation/formal/release_confirmation_depth_retention_z3.py'], cwd=ROOT, check=True)
    print(json.dumps({'result': 'PASS', 'draft_sha256': stage(), 'turn_843_receipt_bytes': [288, 319], 'turn_844_stripped_bytes': [94, 137], 'sit_bip_0102_retention_replay': 'PASS', 'public_pdf_verification': 'python3 implementation/formal/release_v07_public_milestone.py --published'}))


if __name__ == '__main__':
    main()

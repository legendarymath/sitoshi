"""Verify the Turn 353 evidence and prepare the archival v0.2 research specification."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
OLD_PDF = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
NATIVE = 'baf7f898c07cfe36f356b0fb66910de0672a81adaf29089a32597d34d48899ae'
PINS = {
    'r617_gate_inputs': 'e6443d5b8e766e74adeae29e7c8c001590b703c6ade6087f54de3430cef62d09',
    'r619_gate_inputs': '4b7f6b50d3aee8eb287a5d312ed0b5c091c96fbfec9bbc67c903a4e3cff4b72b',
    'r620_gate_inputs': '29a616100d21161eb4d4910709057fe918d676e7e3930f825515553410b9f71a',
    'r620_gate_answers': '460032c224599b4904d493bd5d10782ab48076da5ab3b96f4d47dffac4082f1e',
}
BEGIN = '// BEGIN council v0.2 public milestone at Turn 353'
END = '// END council v0.2 public milestone at Turn 353'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def pinned(path, expected):
    data = path.read_bytes()
    if sha(data) != expected:
        raise ValueError(f'Published SHA-256 differs for {path.name}')
    return data

def record_arrays(node, size):
    if isinstance(node, list):
        if len(node) == size and all(isinstance(item, dict) for item in node):
            yield node
        else:
            for item in node:
                yield from record_arrays(item, size)
    elif isinstance(node, dict):
        for item in node.values():
            yield from record_arrays(item, size)

def records(document, size):
    arrays = list(record_arrays(document, size))
    if len(arrays) != 1:
        raise ValueError(f'Expected one {size}-record blind input array, found {len(arrays)}')
    result = {json.dumps(row, sort_keys=True, separators=(',', ':'), ensure_ascii=False) for row in arrays[0]}
    if len(result) != size:
        raise ValueError('Duplicate complete blind record')
    return result

def custody():
    documents = {}
    for name, digest in PINS.items():
        path = DRAFT.parent / f'sit_bip_0002_{name}.json'
        documents[name] = json.loads(pinned(path, digest))
    receipt = ROOT / 'benchmarks/sit_bip_0002_native_replay_receipt.json'
    json.loads(pinned(receipt, NATIVE))
    initial = records(documents['r617_gate_inputs'], 138)
    intermediate = records(documents['r619_gate_inputs'], 144)
    final = records(documents['r620_gate_inputs'], 151)
    if not initial < intermediate < final:
        raise ValueError('The claimed succession of complete blind records does not hold')
    return {
        'r617_complete_records_retained': len(initial & final),
        'additional_records_through_r619': len(intermediate - initial),
        'additional_records_in_r620': len(final - intermediate),
        'outside_turn347_native_receipt': len(final - initial),
        'turn347_native_receipt_sha256': NATIVE,
    }

def regressions():
    scripts = ('migration_destination_binding_z3.py', 'first_use_input_budget_z3.py', 'release_block_weight_archive_replay.py')
    result = {}
    # Historical archive checkers can write draft material. Run them against a private copy.
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for name in ('implementation', 'benchmarks', 'specs'):
            shutil.copytree(ROOT / name, work / name, ignore=shutil.ignore_patterns('__pycache__', '.venv', 'target'))
        for name in scripts:
            path = work / 'implementation/formal' / name
            run = subprocess.run([sys.executable, str(path)], cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
            if run.returncode:
                raise RuntimeError(f'{name} failed:\n{run.stdout[-3500:].decode(errors="replace")}')
            result[name] = {'exit': run.returncode, 'source_sha256': sha(path.read_bytes()), 'output_sha256': sha(run.stdout)}
    return result

FRONT = r'''
#set document(title: "SIT-BIP-0001 v0.2 | Post-quantum Bitcoin research specification")
#page(header: none, footer: none)[
  #set text(size: 11pt)
  #text(size: 12pt, weight: "bold")[Sitoshi Post-Quantum Bitcoin Research Council]
  #v(16pt)
  #text(size: 23pt, weight: "bold")[SIT-BIP-0001 v0.2]
  #v(5pt)
  #text(size: 15pt)[Public research specification · 5 December 2026]
  #v(14pt)
  All five council members approved this research milestone. Bitcoin deployment would require a separate consensus decision. The evidence below is current through council Turn 353.

  == Spending a committed post-quantum key
  The adopted P2MR carrier commits to a script tree. The v0.2 wallet profile requires a PQ check on every spending path. Its tested leaf uses control byte `0xc1`. SIT-BIP-0002 combines a committed key, typed oversized witness operands, and transaction-scoped key references. An ML-DSA-44 reference input weighs 2,658 WU and incurs a 3,256 WU charge. Compared with disclosure, it saves 1,315 relay bytes and 717 charged WU in the Turn 58 framing.

  == What the independent verifier checked
  Turn 347 gave C++ the transaction, spent outputs and input index. It recorded 49 accepts and 89 rejects before comparison with the answers. All 138 verdicts and all rejection reasons matched. The run made 114 native signature calls and matched all 14 digest cells.

  Turn 353 froze R6.20 at 151 spends. Three reference verifiers agreed on 51 accepts and 100 rejects. The corpus distinguished all 36 tested verifier variants and covered all 15 checks in the specified order. Six complete records were added after the native replay through R6.19, followed by seven in R6.20. Those 13 records have reference results. Independent C++ coverage for them remains open. SIT-BIP-0002 therefore retains its under-review catalog status in this edition.
]
#page(header: none, footer: none)[
  #set text(size: 10pt)
  = Algorithms, migration and wallet decisions
  #table(columns: (1.4fr, 1fr, 1fr), align: (left, right, right),
    [*Software signing profile*], [*Public key*], [*Signature*],
    [ML-DSA-44], [1,312 B], [2,420 B],
    [SLH-DSA-SHA2-128s], [32 B], [7,856 B],
    [Historical Falcon-padded-512], [897 B], [666 B])

  *Wallet implementations.* The adopted ML-DSA and SLH-DSA providers reproduced both keys in 25 and 10 published NIST cases respectively. They also reproduced 15 and 7 signatures respectively in each of the randomized and deterministic signing trials. Historical Falcon remains under review. Its integer verifier matched 14 valid signatures and 42 controls with 2,256 bytes of caller workspace. Physical signer latency, stack and heap measurements remain open. The wallet exposure proof assumes persistent per-outpoint bookings and enrolled devices whose shares sum to at most the owner's cap.

  *Migration.* The adopted C+2016 commit-reveal profile requires prior enrollment, maturity and a reviewed fee reserve. A default-policy Core 28 peer mined the tested 65-vB child at a fee of 14,335,151 sat. Turn 287 stopped ten unauthorized cases before submission. That fee describes one signed package. Frozen Hourglass R22 supplies wallet confirmation advice with a 288-block hold. At 10% duty the worst tested annual estimate was 0.0004437 at the mean plus two standard errors. The tested 20% switch reached 0.001891. These estimates depend on the modeled traffic regime.

  *Other designs.* The measured HORS/FRI encoding used 527,844 proof bytes for one input and 578,212 for two. The council rejected this encoding for v0.2. Seed-only recovery of stateful XMSS/LMS cannot establish which signing index remains fresh after state loss. The hybrid PSBT trial preserved two wallet approvals and finalized with one 64-byte Schnorr signature. The sweep family is deferred to v0.3.

  *Reproducibility.* The R6.20 input and answer files and the Turn 347 native receipt each have a separate SHA-256 pin in `implementation/formal/release_v02_public_milestone.py`. That checker also replays the migration destination-binding model, the first-use input-budget model and the archived block-weight comparison. The following pages preserve the earlier council record. Earlier vote counts and release holds describe their dates.
]
'''

def revised(source):
    segment = BEGIN + '\n' + FRONT.strip() + '\n' + END + '\n'
    if BEGIN in source or END in source:
        if source.count(BEGIN) != 1 or source.count(END) != 1 or segment not in source:
            raise ValueError('Existing milestone text differs. Preserve it for editorial review.')
        return source
    # Leave the original document preamble in force and retain the entire previous body.
    start = re.search(r'(?m)^(?:=+\s|#(?:align|block|box|grid|image|page|pagebreak|pad|place|rect|stack|text|title|v)\s*[\[(])', source)
    if not start:
        raise ValueError('Cannot locate the beginning of the archival document body')
    return source[:start.start()] + segment + source[start.start():]

def check_manifest(version):
    name = f'Sitoshi-PQ-BTC-{version}.pdf'
    actual = sha((RELEASES / name).read_bytes())
    entries = []
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        match = re.fullmatch(r'([0-9A-Fa-f]{64})\s+\*?(.+?)\s*', line)
        if match and Path(match[2]).name == name:
            entries.append(match[1].lower())
    if entries != [actual]:
        raise ValueError(f'{name} requires exactly one matching manifest entry')
    return actual

def build(update):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    proposed = revised(text).encode('utf-8')
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as directory:
        pdf = Path(directory) / 'candidate.pdf'
        # Sibling placement preserves all relative imports in the archival source.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
            out.write(proposed)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=240)
            data = pdf.read_bytes()
            if not data.startswith(b'%PDF-') or not data.rstrip().endswith(b'%%EOF'):
                raise ValueError('Incomplete candidate PDF')
            if shutil.which('pdftotext'):
                cover = subprocess.check_output(['pdftotext', '-f', '1', '-l', '1', str(pdf), '-']).decode(errors='replace')
                if 'v0.2' not in cover or '151' not in cover:
                    raise ValueError('First page does not identify v0.2 and the frozen corpus')
            if DRAFT.read_bytes() != original:
                raise RuntimeError('The draft changed during compilation')
            if update and proposed != original:
                candidate.chmod(DRAFT.stat().st_mode & 0o777)
                os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return {'draft_updated': update and proposed != original, 'source_sha256': sha(proposed), 'private_candidate_sha256': sha(data)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--update-draft', action='store_true')
    mode.add_argument('--verify-public', action='store_true', help='Check the released PDF against the release manifest after publication')
    args = parser.parse_args()
    pinned(RELEASES / 'Sitoshi-PQ-BTC-v0.1.pdf', OLD_PDF)
    if args.verify_public:
        print(json.dumps({'release': 'v0.2', 'public_pdf_sha256': check_manifest('v0.2')}))
        return
    report = {'corpus': custody(), 'file_pins': PINS, 'repository_replays': regressions()}
    report['build'] = build(args.update_draft)
    print(json.dumps(report, sort_keys=True))

if __name__ == '__main__':
    main()

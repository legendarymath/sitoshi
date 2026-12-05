"""Replay the Turn 293 editorial snapshot and compile the archival draft privately."""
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
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
CELLS = 'implementation/redteam/r610_cell_coverage_mutants.py'
DOMAIN = 'implementation/formal/redteam_r610_digest_domain_z3.py'
FREEZE = 'specs/drafts/sit_commit_reveal_v02_freeze.py'
WEIGHT = 'implementation/formal/release_block_weight_archive_replay.py'
PINS = {
    CELLS: 'a5f59cb9ec7a7ed4a1213b681d8b5ed3c1fde0648072e802de0c0ce743b1d440',
    DOMAIN: 'fecde7591d6a1c312ff71836b18423fe1bda5c5f78c71ed5f53479c709418736',
    WEIGHT: '31fa8672f4541dc6d7d7d2ab798d80d18b0bf91ebac48f8874c519661c4ca476',
}
SUPPLEMENT = '15864f3f6a8e60df39554cb223d1e97412b82e285a2ed4583381df20391cf27c'
MARK = '// Council evidence checkpoint, Turn 293'
SECTION = '''// Council evidence checkpoint, Turn 293
= Candidate v0.2 evidence through Turn 293

The council recorded four approvals and one active reviewer. ML-DSA-44 is the primary signature and SLH-DSA-SHA2-128s is the stateless hash-based alternative. The profile adopts CR-F migration under its enrollment, maturity, reserve and relay assumptions. It adopts frozen SIT-BIP-0401 R22 as wallet confirmation advice. The canonical SIT-BIP-0002 tapleaf remains under review.

== What the tapleaf checks establish

R6.10 uses the BIP-341 signing message with extension flag 2 and a 70-byte PQ extension. Turn 289 compared 96 modeled layouts. Length separated 4,476 pairs and Z3 excluded equal preimages for the remaining 84 pairs. Both deliberately broken controls were satisfiable. The result concerns the serialized messages before hashing. The same run checked 287 field commitments across seven hash types with and without an annex.

Turn 282 produced 30 transaction vectors, including four valid signed spends. Turn 292 supplied an expected digest in each of the 14 supported cells. Each cell detected the modeled verifier fault confined to that cell. Four valid spends can exercise at most four distinct cells. Invalid-signature cases can also test digest construction when the implementation reports its computed digest before rejecting the signature.

For release, the independent native verifier must derive the digest from the transaction and spent outputs, compare it byte for byte in every supported cell, and reproduce the expected spend verdicts. A structural rejection may occur before a digest exists. Turn 282's seven successful Bitcoin Core controls exercise the classical Taproot signing message. Native PQ spend verification remains open at this checkpoint.

== Frozen migration and wallet authorization

CR-F combines the opaque commitment, the 144-block minimum age, the 2,016-block opening deadline, the committed reserve and the exact-fee broadcast rule. Turn 290 exercised 15 wallet vectors. At a protected value of 100 BTC and a fee fraction parameter of 0.99, the 65 vB child spends a reserve of 14,335,151 sat. Turn 286 observed a default-policy Core 28 peer relay and mine that fee. Turn 287 observed ten altered or unauthorized packages stop before submission, including a changed parent witness that retained the reviewed transaction ID.

Turn 293 classified the fee assurance a wallet can attribute to one R6.10 signature over authenticated spent outputs. DEFAULT and ALL without ANYONECANPAY bind the exact fee. NONE without ANYONECANPAY bounds it by the sum of the inputs. SINGLE without ANYONECANPAY also deducts the matched output from that bound. For the three ANYONECANPAY modes, the wallet can display the fee of the transaction it reviewed. The signature alone leaves other inputs mutable.
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(args, cwd, timeout=300):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', SOURCE_DATE_EPOCH='0', TZ='UTC')
    result = subprocess.run(args, cwd=str(cwd), env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=timeout)
    if result.returncode:
        raise RuntimeError((result.stdout + result.stderr)[-5000:].decode(errors='replace'))
    return result.stdout


def report_with(output, key):
    text = output.decode('utf-8')
    decoder = json.JSONDecoder()
    for pos, char in enumerate(text):
        if char == '{':
            try:
                value, _ = decoder.raw_decode(text, pos)
            except ValueError:
                continue
            if isinstance(value, dict) and key in value:
                return value
    raise RuntimeError('Missing structured result for ' + key)


def verify(snapshot):
    receipts = {}
    for path in (DOMAIN, CELLS, FREEZE, WEIGHT):
        source = digest((snapshot / path).read_bytes())
        if path in PINS:
            require(source == PINS[path], 'Source differs from council receipt: ' + path)
        output = run([sys.executable, path], snapshot)
        receipts[path] = {'source_sha256': source, 'stdout_sha256': digest(output)}
        if path == DOMAIN:
            require(b'PASS R6.10 domain:' in output and b'287 checks over 14 cells' in output,
                    'Domain or field-commitment replay did not match Turn 289')
        elif path == CELLS:
            record = report_with(output, 'supplement_sha256')
            expected = {f'0x{mode:02x}/annex={annex}' for mode in (0, 1, 2, 3, 129, 130, 131)
                        for annex in (0, 1)}
            require(set(record['sigmsg_lengths']) == expected, 'Missing or unknown digest cell')
            require(record['gated_mutants'] == len(expected), 'Cell-specific control count changed')
            require(record['supplement_sha256'] == SUPPLEMENT, 'Digest supplement changed')
            require(b'14/14 gated mutants killed only in-cell' in output, 'Cell isolation replay failed')
        elif path == FREEZE:
            results = report_with(output, 'z3')['z3']
            require(results == {'positive_cap_route_100btc': 'unsat',
                                'standard_child_range_negation': 'unsat',
                                'vmax143_plus_one_exceeds': 'sat',
                                'vmax143_uncovered_below': 'unsat'}, 'Migration boundary changed')
            require(b'PASS CR-F: R_min=14335151;' in output and b'vectors=15;' in output,
                    'Frozen migration reserve or wallet corpus changed')
    return receipts


def append_section(original):
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    block = SECTION.rstrip('\n').encode().replace(b'\n', newline) + newline
    if MARK.encode() in original:
        require(original.count(MARK.encode()) == 1 and block in original,
                'Existing checkpoint differs. Preserve the edited draft for review.')
        return original
    return original + newline * 2 + block


def install(path, original, candidate):
    if candidate == original:
        return
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as staged:
        name = Path(staged.name)
    try:
        name.write_bytes(candidate)
        shutil.copymode(path, name)
        require(path.read_bytes() == original, 'Archival source changed during verification')
        os.replace(name, path)
    finally:
        if name.exists():
            name.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    path = ROOT / DRAFT
    original = path.read_bytes()
    candidate = append_section(original)
    require(append_section(candidate) == candidate, 'Checkpoint is not idempotent')
    with tempfile.TemporaryDirectory(prefix='sitoshi-editor-') as directory:
        snapshot = Path(directory) / 'repo'
        snapshot.mkdir()
        for folder in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / folder, snapshot / folder,
                            ignore=shutil.ignore_patterns('__pycache__', 'target'))
        receipts = verify(snapshot)
        (snapshot / DRAFT).write_bytes(candidate)
        pdf = Path(directory) / 'private.pdf'
        run(['typst', 'compile', '--root', str(snapshot), str(snapshot / DRAFT), str(pdf)], snapshot)
        pdf_bytes = pdf.read_bytes()
        require(pdf_bytes.startswith(b'%PDF-') and pdf_bytes.rstrip().endswith(b'%%EOF'),
                'Incomplete private PDF')
        receipt = {'replays': receipts, 'draft_sha256': digest(candidate),
                   'digest_supplement_reported_sha256': SUPPLEMENT,
                   'private_pdf_sha256': digest(pdf_bytes), 'private_pdf_bytes': len(pdf_bytes),
                   'draft_update_requested': args.update_draft, 'public_release_requested': False}
    if args.update_draft:
        install(path, original, candidate)
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()

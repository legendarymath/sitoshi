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
PUBLIC = RELEASES / 'Sitoshi-PQ-BTC-v0.1.pdf'
CHECKS = (
    'implementation/formal/migration_destination_binding_z3.py',
    'implementation/formal/first_use_input_budget_z3.py',
    'implementation/formal/release_block_weight_archive_replay.py',
)
EVIDENCE = (
    'implementation/crypto/acvp_randomized_signer_replay.py',
    'implementation/redteam/p2mr_carrier_audit.py',
    'implementation/consensus/r611_archive_byte_receipt.py',
)
MARK = b'// release-editor: turns 316, 317 and 319\n'
NOTE = '''= Native spend evidence and wallet requirements

*Native spend verification.* Turn 319 examined 77 R6.11 archive rows. A generated liboqs control passed. The reader made zero native calls on those rows and credited zero independent spend verdicts. Its lookup required all operands to be bound within a row. A shared fixture may still supply an operand if the archive identifies its relationship to the row. The Benchmarker should identify the original public key and signature for one case, verify the key commitment, and derive the signing digest from the serialized transaction, spent outputs and spend context. Each verdict in the full replay needs the same provenance. If original bytes cannot be recovered, any replacement fixtures need their own corpus identity. The frozen gate calls for 77 spend verdicts (32 accepts and 45 rejects), 14 digest cells and 23 mutation checks. Turn 299 separately matched 12 held-out digests and used two fixture anchors.

*P2MR carrier and receiving wallets.* The v0.2 research verifier requires bit 0 of the P2MR control byte to equal 1. Turn 317 found that permitting both values gave the same signing digest and weight with different witness transaction identifiers. A wallet may label a receiving tree quantum-resistant only when it can establish that every satisfying path in every leaf requires a successful PQ signature check. A Schnorr-and-PQ path qualifies when both checks are mandatory. A spending node sees the disclosed branch. The receiving wallet therefore needs the complete tree policy to make a claim about all branches. Across control depths 0 through 128, the measured and modeled saving relative to Taproot was 32 WU at 128 depths and 34 WU at depth 7.

*Signer interoperability.* In Turn 316 the native pure SLH-DSA-SHA2-128s signer reproduced all seven selected randomized NIST signatures byte for byte, at 7,856 bytes per signature. Changing the supplied randomness changed the signature in the control case. Both algorithm workers exited successfully. The seven-case count belongs to SLH-DSA-SHA2-128s. These fixtures exercise signature generation with specified keys, messages, contexts and randomness. Transaction parsing and Bitcoin spend validation have separate evidence requirements.

*Wallet approval policy.* Turn 312 remains the verified evidence for the conditions on reorganization depth, device budget shares and seed restoration. The Turn 315 R6.13 implementation timed out and was reverted. Its proposed six-confirmation threshold and 24 signer vectors await a passing implementation receipt.
'''.encode('utf-8')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def public_checksum():
    actual = digest(PUBLIC.read_bytes())
    lines = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    hashes = [h.lower() for line in lines if PUBLIC.name in line
              for h in re.findall(r'\b[0-9a-fA-F]{64}\b', line)]
    if hashes != [actual] or not actual.startswith('3781941e89ac'):
        raise ValueError('Public v0.1 checksum disagrees with its release record')
    return actual


def run(args, env):
    proc = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=90)
    if proc.returncode:
        raise RuntimeError(proc.stdout[-4000:].decode(errors='replace'))
    return proc.stdout


def main():
    original = DRAFT.read_bytes()
    entry = MARK + NOTE
    if MARK in original and (original.count(MARK) != 1 or entry not in original):
        raise ValueError('Archive entry already exists with different content')
    candidate = original if MARK in original else original + b'\n\n' + entry
    public_hash = public_checksum()
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', SOURCE_DATE_EPOCH='0', TZ='UTC')
    evidence_hashes = {name: digest((ROOT / name).read_bytes()) for name in EVIDENCE}
    replays = {}
    for name in CHECKS:
        source_hash = digest((ROOT / name).read_bytes())
        output = run([sys.executable, name], env)
        if not output.strip():
            raise ValueError(f'Empty replay output from {name}')
        replays[name] = {'source_sha256': source_hash, 'stdout_sha256': digest(output)}

    with tempfile.TemporaryDirectory() as temp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-review-',
                                         suffix='.typ', delete=False) as staged:
            staged_path = Path(staged.name)
        try:
            staged_path.write_bytes(candidate)
            output_path = Path(temp) / 'private.pdf'
            builds = []
            for _ in range(2):
                run(['typst', 'compile', '--root', str(ROOT), str(staged_path), str(output_path)], env)
                pdf = output_path.read_bytes()
                if not pdf.startswith(b'%PDF-'):
                    raise ValueError('Private build produced no PDF')
                builds.append(digest(pdf))
                output_path.unlink()
            if builds[0] != builds[1]:
                raise ValueError('Private PDF builds differ')
            if public_checksum() != public_hash or DRAFT.read_bytes() != original:
                raise RuntimeError('Release inputs changed during verification')
            if candidate != original:
                shutil.copymode(DRAFT, staged_path)
                os.replace(staged_path, DRAFT)
        finally:
            staged_path.unlink(missing_ok=True)
    print(json.dumps({'draft_sha256': digest(candidate), 'private_pdf_sha256': builds,
                      'public_v01_sha256': public_hash, 'checks_replayed': replays,
                      'archived_evidence_source_sha256': evidence_hashes,
                      'turn319_native_spend_verdicts_credited': 0}, sort_keys=True))


if __name__ == '__main__':
    main()

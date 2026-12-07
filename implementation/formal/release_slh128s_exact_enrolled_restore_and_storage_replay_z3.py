"""Verify exact SLH wallet recovery and replay the published key-reference storage measurements."""
import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
SUITE = 'SLH_DSA_PURE_SHA2_128S'
DOMAIN = b'Sitoshi/SLH-DSA-SHA2-128s/exact-enrollment/v1\x00'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MARKER = '// release-receipt: slh128s-exact-enrolled-restore-and-storage-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(command):
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError(f'{Path(command[0]).name} exited {result.returncode}\n{result.stdout[-2500:]}\n{result.stderr[-2500:]}')
    return result.stdout


def enrollment_checksum(payload, public_key):
    return hashlib.sha256(DOMAIN + payload + public_key).digest()


def restore(payload, public_key, checksum):
    if (len(payload), len(public_key), len(checksum)) != (32, 32, 32):
        raise ValueError('Invalid recovery field width')
    if not hmac.compare_digest(enrollment_checksum(payload, public_key), checksum):
        raise ValueError('Recovery fields differ from the enrolled descriptor')
    return payload + public_key


def rejected(payload, public_key, checksum):
    try:
        restore(payload, public_key, checksum)
    except ValueError:
        return True
    return False


def prove_layout():
    secret = z3.BitVec('serialized_secret', 512)
    payload = z3.Extract(511, 256, secret)
    public = z3.Extract(255, 0, secret)
    solver = z3.Solver()
    solver.add(z3.Concat(payload, public) != secret)
    require(solver.check() == z3.unsat, 'The two byte slices failed to reconstruct the key')
    # Fix the seed and public descriptor, and vary only the independent SK.prf field.
    # This projection is the 16-byte raw-seed profile before any auxiliary checksum.
    seed, left, right = z3.BitVecs('seed left_prf right_prf', 128)
    pk = z3.BitVec('fixed_pk', 256)
    keys = [z3.Concat(seed, prf, pk) for prf in (left, right)]
    solver = z3.Solver()
    solver.add(left != right, keys[0] != keys[1], z3.Extract(511, 384, keys[0]) == z3.Extract(511, 384, keys[1]))
    require(solver.check() == z3.sat, 'Expected a lost PRF distinction in the raw-seed projection')


def check_stock():
    public_keys = set()
    bit_edits = 0
    for index in range(4):
        with oqs.Signature(SUITE) as enrolled:
            pk = bytes(enrolled.generate_keypair())
            original = bytes(enrolled.export_secret_key())
        require(len(pk) == 32 and len(original) == 64 and original[32:] == pk, 'Unexpected stock SLH key layout')
        require(pk not in public_keys, 'Duplicate enrollment')
        public_keys.add(pk)
        payload = original[:32]
        checksum = enrollment_checksum(payload, pk)
        recovered = restore(payload, pk, checksum)
        require(hmac.compare_digest(original, recovered), 'Exact signing key differs')
        for bit in range(256):
            damaged = bytearray(payload)
            damaged[bit // 8] ^= 1 << (bit % 8)
            require(rejected(bytes(damaged), pk, checksum), 'Accepted a damaged backup')
            bit_edits += 1
        require(rejected(payload, bytes([pk[0] ^ 1]) + pk[1:], checksum), 'Accepted changed enrolled public key')
        require(rejected(payload, pk, checksum[:-1] + bytes([checksum[-1] ^ 1])), 'Accepted changed checksum')
        for field in range(3):
            for delta in (-1, 1):
                fields = [payload, pk, checksum]
                fields[field] = fields[field][:-1] if delta == -1 else fields[field] + b'\x00'
                require(rejected(*fields), 'Accepted wrong field width')
        digest = hashlib.sha256(b'Sitoshi/exact-restore/payment/v1' + pk + bytes([index])).digest()
        with oqs.Signature(SUITE, secret_key=recovered) as signer:
            signature = signer.sign(digest)
        with oqs.Signature(SUITE) as verifier:
            require(len(signature) == 7856 and verifier.verify(digest, signature, pk), 'Fresh signature failed')
            changed = bytes([digest[0] ^ 1]) + digest[1:]
            require(not verifier.verify(changed, signature, pk), 'Changed payment verified')
    return {'enrollments': len(public_keys), 'exact_key_bytes': 64, 'rejected_single_bit_edits': bit_edits, 'fresh_signatures': 4, 'changed_payments_rejected': 4}


def objects(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from objects(child)
    elif isinstance(value, list):
        for child in value:
            yield from objects(child)


def replay_storage():
    path = ROOT / 'implementation/regtest/mldsa44_key_reference_block_undo_records.py'
    output = run([sys.executable, str(path)])
    decoder = json.JSONDecoder()
    rows = {}
    # The native libraries may print an initialization line before the JSON receipt.
    for start in re.finditer(r'(?m)^\s*(?=[{\[])', output):
        try:
            report, _ = decoder.raw_decode(output, start.end())
        except ValueError:
            continue
        for row in objects(report):
            if 'restored_outputs_per_variant' not in row or 'block_record_bytes_saved' not in row:
                continue
            n = row['inputs']
            if n in rows:
                require(rows[n] == row, 'Conflicting regtest measurements for the same input count')
            rows[n] = row
    require(set(rows) == {2, 8, 16}, 'Missing or unexpected Core sibling-block pair')
    slope, offset = z3.Ints('bytes_per_input fixed_offset')
    solver = z3.Solver()
    measured = []
    for n in sorted(rows):
        row = rows[n]
        saved = row['block_record_bytes_saved']
        require(saved == row['tx_bytes_saved'] == row['block_wu_saved'], 'Transaction, block file and BIP-141 deltas disagree')
        require(row['other_block_bytes_delta'] == 0, 'Sibling blocks differ outside the measured transaction')
        require(row['undo_record_bytes_saved'] == 0 and row['full_undo_record_bytes'] == row['reference_undo_record_bytes'] > 0, 'Undo records differ or were absent')
        require(row['restored_outputs_per_variant'] == n, 'Disconnect failed to restore all funding outputs')
        solver.add(slope * n + offset == saved)
        measured.append({'inputs': n, 'block_bytes_saved': saved, 'undo_bytes_saved': 0, 'restored_per_variant': n})
    require(solver.check() == z3.sat, 'No common affine fit to the three observations')
    solver.add(z3.Or(slope != 1315, offset != -1315))
    require(solver.check() == z3.unsat, 'The observed storage slope differs from Turn 2475')
    return measured


def verify_manifest():
    expected = {f'Sitoshi-PQ-BTC-v0.{n}.pdf' for n in range(1, 10)} | {f'Sitoshi-PQ-BTC-v1.{n}.pdf' for n in range(4)}
    seen = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, filename = line.split(maxsplit=1)
        name = Path(filename.lstrip('*')).name
        require(name in expected and name not in seen and re.fullmatch('[0-9a-f]{64}', digest), 'Unexpected manifest entry')
        seen[name] = hashlib.sha256((RELEASES / name).read_bytes()).hexdigest()
        require(seen[name] == digest, f'Checksum differs for {name}')
    require(set(seen) == expected == {p.name for p in RELEASES.glob('*.pdf')}, 'Archive inventory differs')
    require(seen['Sitoshi-PQ-BTC-v1.3.pdf'] == V13, 'Public v1.3 pin differs')
    return len(seen)


def update_draft(stock, storage):
    deltas = ', '.join(f"{r['block_bytes_saved']:,}" for r in storage)
    section = f'''{MARKER}
== Restoring the exact enrolled SLH-DSA signing key

A wallet can retain `SK.seed` and `SK.prf` together as a 32-byte secret backup. Its authenticated enrollment descriptor supplies the 32-byte public key and a 32-byte SHA-256 checksum over a version tag, the backup and the public key. The complete recovery set occupies 96 bytes before framing. The original 64-byte stock secret key is the concatenation of the backup and public key. Restoration needs no replacement `SK.prf` or fresh entropy. Signing still uses the stock library.

All {stock['enrollments']} independent SHA2-128s enrollments restored byte for byte. Each restored key signed a fresh payment digest that verified under the enrolled public key. Changing the payment invalidated each signature. The enrollment checksum rejected all {stock['rejected_single_bit_edits']:,} tested single-bit backup edits before signing. An independently authenticated copy of the descriptor is required. The checksum adds an offline check on guesses of the secret fields. These receipts use uniformly generated stock keys. They cover host interoperability. Physical signer leakage remains open.

Turn 2473's 16-byte backup retains `SK.seed` and replaces `SK.prf`. The public key is independent of that randomizer key. With the raw seed and public key fixed, two distinct randomizer keys give the same recovery inputs. Exact recovery of the original randomizer therefore needs additional enrollment information. The 32-byte profile supplies that information directly.

== Reproduction of transaction key-reference storage

Replaying Turn 2475 on sibling regtest blocks with 2, 8 and 16 inputs saved {deltas} block-file bytes, respectively. Transaction bytes and BIP-141 weight fell by the same numerical amount at each size. Undo-record lengths matched in every pair, and each disconnect restored every funding output. Z3 checked that the unique affine fit through these three observations saves 1,315 bytes per omitted disclosure. Core checked the experimental Taproot commitments. The harness resolved the references and checked ML-DSA. The frozen v1.2 pricing table separately credits 66 charged WU per reference.

RT-HCF.1 passed 19 of 19 checks at Turn 2478. Archive R7.2 as the relay reference at 2,393 bytes worst case. The separate-field counting floor is 2,387 bytes, and the joint counting floor is 2,386 bytes. These relay encodings change charged weight by zero. The R6.5 veto remains open on physical CPU reports, peer measurement agreement and V2 provenance.
'''
    original = DRAFT.read_bytes()
    entry = section.encode()
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and entry in original, 'Conflicting existing archive receipt')
        return 'already recorded'
    with tempfile.TemporaryDirectory() as tmp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            candidate.write_bytes(original.rstrip(b'\r\n') + b'\n\n' + entry)
            run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'draft.pdf')])
            shutil.copymode(DRAFT, candidate)
            require(DRAFT.read_bytes() == original, 'Draft changed during private compilation')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    prove_layout()
    stock = check_stock()
    storage = replay_storage()
    archives = verify_manifest()
    draft = update_draft(stock, storage)
    print(json.dumps({'status': 'PASS', 'stock': stock, 'core_replay': storage, 'archive_hashes_verified': archives, 'v13_sha256': V13, 'draft': draft}, sort_keys=True))


if __name__ == '__main__':
    main()

"""Check the release draft's PQ witness widths and replay first-use field savings."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
PROFILES = {
    'ML-DSA-44': (1312, 2420),
    'Falcon-padded-512': (897, 666),
    'SLH-DSA-SHA2-128s': (32, 7856),
}
MARKER = '// Release editor: witness widths and relay field accounting, after turn 32.'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def widths_match(profile, key_size, sig_size):
    key_width, sig_width = PROFILES[profile]
    return (key_size == key_width) & (sig_size == sig_width)


def verify_operand(profile, message, signature, resolved_key, backend):
    # The caller has selected the committed profile and authenticated the key.
    if profile not in PROFILES or not widths_match(profile, len(resolved_key), len(signature)):
        return False
    return backend(message, signature, resolved_key)


def check_dispatch():
    key_size, sig_size = z3.Ints('key_size sig_size')
    answers = {}
    for profile, (key_width, sig_width) in PROFILES.items():
        guard = widths_match(profile, key_size, sig_size)
        queries = {
            'registered_pair_reaches_backend': (guard, z3.sat),
            'different_width_reaches_backend': (
                z3.And(guard, z3.Or(key_size != key_width, sig_size != sig_width)), z3.unsat),
        }
        answers[profile] = {}
        for label, (condition, expected) in queries.items():
            solver = z3.Solver()
            solver.add(key_size >= 0, sig_size >= 0, condition)
            result = solver.check()
            require(result == expected, f'{profile} {label}: {result}')
            answers[profile][label] = str(result)

        def unexpected_call(*args):
            raise RuntimeError(f'{profile}: backend called on a malformed width')

        for k, s in [(0, sig_width), (key_width - 1, sig_width), (key_width + 1, sig_width),
                     (key_width, 0), (key_width, sig_width - 1), (key_width, sig_width + 1)]:
            require(not verify_operand(profile, b'm', bytes(s), bytes(k), unexpected_call), profile)
    require(not verify_operand('unregistered', b'm', b'', b'', unexpected_call), 'unknown profile')
    return answers


def check_native_falcon():
    profile = 'Falcon-padded-512'
    message = b'SIT-BIP-0002 release width control'
    with oqs.Signature(profile) as signer:
        key = signer.generate_keypair()
        signature = signer.sign(message)
        require(verify_operand(profile, message, signature, key, signer.verify), 'valid Falcon control failed')
        require(not verify_operand(profile, message + b'.', signature, key, signer.verify), 'changed message accepted')
    return {'key_B': len(key), 'signature_B': len(signature), 'valid_message': True, 'changed_message': False}


def compact_size(value):
    if value < 253:
        return bytes([value])
    if value <= 65535:
        return b'\xfd' + struct.pack('<H', value)
    if value <= 4294967295:
        return b'\xfe' + struct.pack('<I', value)
    return b'\xff' + struct.pack('<Q', value)


def witness(items):
    return compact_size(len(items)) + b''.join(compact_size(len(item)) + item for item in items)


def relay_replay():
    # The other fields are identical. All three item counts have a one-byte prefix.
    key_width, sig_width = PROFILES['ML-DSA-44']
    key, sig = bytes(key_width), bytes(sig_width)
    inline = len(witness([sig, key]))
    removed = inline - len(witness([sig]))
    empty = inline - len(witness([sig, b'']))
    # Each cohort has 32 transactions of eight inputs, respectively using 1, 4 or 8 keys.
    layouts = {'only_shared': 7, 'only_interleaved': 4, 'only_distinct': 0}
    receipt = {'only_shared': 294560, 'only_interleaved': 168320, 'only_distinct': 0, 'mixed_96': 462880}
    def savings(per_reference):
        rows = {case: 32 * refs * per_reference for case, refs in layouts.items()}
        rows['mixed_96'] = sum(rows.values())
        return rows
    removed_rows, empty_rows = savings(removed), savings(empty)
    require(removed_rows == receipt, 'field-removal replay differs from Turn 26')
    require(removed - empty == len(compact_size(0)), 'empty item framing')
    return {'removed_field_B': removed, 'empty_slot_B': empty,
            'removed_field_savings_B': removed_rows, 'empty_slot_savings_B': empty_rows}


def draft_section(relay):
    removed = relay['removed_field_savings_B']['mixed_96']
    empty = relay['empty_slot_savings_B']['mixed_96']
    return f'''{MARKER}
= Witness encoding and release evidence

The proposed SIT-BIP-0002 verification boundary reads the algorithm from the authenticated spend policy. For Falcon-padded-512 it requires a resolved 897-byte key and an exactly 666-byte signature before calling the verifier. ML-DSA-44 uses 1,312 and 2,420 bytes respectively. SLH-DSA-SHA2-128s uses 32 and 7,856. Key resolution, permission to reference a key, signature-message construction and disclosure placement each require their own consensus checks.

Turn 27 recorded zero acceptances in 12,304 signature mutations across three profiles. Turn 32 exercised padding removal specifically. Its installed Falcon verifier accepted all 64 shortened signatures, and the combined Red-Team run failed. The release width check uses a fresh full-width Falcon signature, checks rejection of a changed message, and tests rejection of wrong operand widths before dispatch. Z3 establishes exact widths at the modeled boundary. Integration into the executable spend path remains open. The interoperable encoding tested here is Falcon-padded-512.

== What a missing key saves on the wire

Turn 26 reported {removed:,} bytes saved when a peer requested all 96 missing transactions. Serializing the witness fields independently reproduces that difference when each repeated key field is removed. If R6 retains an empty item in the corresponding position, CompactSize encodes its zero length in one byte. With the same input groups and all other fields held fixed, this gives {empty:,} bytes of savings before any floor payment. Turn 31 separately reported 228,448 bytes retained with its 666-byte serialized annex and its original first-use layout. An R6 relay claim needs the chosen layout and debit applied to the same transactions.

== Status of the release evidence

Turn 29 observed 49,920 bytes of native signing stack for Falcon-padded-512 in run 2 and 9,428 bytes for SLH-DSA-SHA2-128s in both displayed runs. These are host stack observations. Device peak RAM remains open. Turn 28 supplied a normalized verification-count bound for SIT-BIP-0302. Turn 30's mixed timing submission reverted during verification, so mixed elapsed time remains open. Turn 32 printed an unsatisfiable above-limit query for its ceiling-floor model, but its combined run failed. Record a passing independent floor check and the adopted R6 disclosure and debit text before closing the veto. At this editorial checkpoint the council reports 0/5 sign-off and v0.1 remains public.
'''


def update_private_draft(section):
    initial = DRAFT.read_bytes()
    addition = section.encode('utf-8')
    if MARKER.encode() in initial:
        require(addition in initial, 'existing editorial section differs; review before updating')
        candidate = initial
    else:
        candidate = initial + b'\n\n' + addition
    # Put the source next to the original so relative Typst imports resolve identically.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as temp_dir:
            pdf = Path(temp_dir) / 'private-proof.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], check=True)
            else:
                import typst
                typst.compile(str(staged), output=str(pdf), root=str(ROOT))
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private Typst compile failed')
        require(DRAFT.read_bytes() == initial, 'archival draft changed during verification')
        if initial != candidate:
            shutil.copymode(DRAFT, staged)
            os.replace(staged, DRAFT)
        return hashlib.sha256(candidate).hexdigest()
    finally:
        if staged.exists():
            staged.unlink()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-private-draft', action='store_true')
    args = parser.parse_args()
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_HASH, 'public v0.1 PDF digest differs from Turn 31')
    report = {'public_v01_sha256': digest, 'z3_version': z3.get_version_string(),
              'dispatch': check_dispatch(), 'native_falcon': check_native_falcon(), 'relay': relay_replay()}
    if args.update_private_draft:
        report['private_typst_source_sha256'] = update_private_draft(draft_section(report['relay']))
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()

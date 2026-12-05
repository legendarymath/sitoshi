"""Minimum prior raw key material for the Turn 1142 packed-size allowance.

Run with --archive to update the Typst draft after all checks pass.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAYS = {
    'release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'release_fe1_reference_prefix_induction_z3.py': 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98',
}
# RunPod sizes from Turn 1138. Check against the installed library before use.
SIZES = {
    'OV-Is-pkc': (66576, 96),
    'QRUOV-1q31L3-aes': (23641, 157),
    'QRUOV-1q31L3-shake': (23641, 157),
    'SQIsign-p324-3': (83, 200),
    'MAYO-2': (2928, 239),
    'Falcon-padded-512': (897, 666),
    'ML-DSA-44': (1312, 2420),
}
OWNERS = 256
WIRE_CAP = 49999
T1142_PACKED = 49475
FIXED_BYTES = T1142_PACKED - OWNERS * SIZES['OV-Is-pkc'][1]
ROSTER = ['OV-Is-pkc'] * 249 + ['QRUOV-1q31L3-aes'] * 5 + ['SQIsign-p324-3'] * 2
BEGIN = '// BEGIN release_packed_sweep_key_storage_z3'
END = '// END release_packed_sweep_key_storage_z3'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay_formal_scripts():
    receipts = {}
    # Earlier release scripts can edit a draft. Give the replays a private copy.
    with tempfile.TemporaryDirectory() as directory:
        stage = Path(directory)
        for name in ('implementation', 'specs', 'benchmarks', 'site/data'):
            source = ROOT / name
            if source.is_dir():
                shutil.copytree(source, stage / name, ignore=shutil.ignore_patterns('__pycache__'))
        for name, expected_hash in REPLAYS.items():
            script = stage / 'implementation/formal' / name
            require(sha(script) == expected_hash, 'Replay source changed: ' + name)
            run = subprocess.run([sys.executable, str(script)], cwd=stage, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
            require(run.returncode == 0 and 'PASS' in run.stdout,
                    name + ' did not pass: ' + run.stdout[-3000:])
            receipts[name] = {'status': 'PASS', 'sha256': expected_hash}
    return receipts


def check_suite_sizes():
    for name, expected in SIZES.items():
        with oqs.Signature(name) as suite:
            actual = (suite.details['length_public_key'], suite.details['length_signature'])
            require(actual == expected, f'{name}: expected {expected}, got {actual}')


def verify_roster():
    # Fixed positions determine the suite. The receiver already knows this profile.
    # This is a new detached-signature stream. Bitcoin carriage is the T1142 receipt.
    message = hashlib.sha256(b'Sitoshi packed sweep key storage, fixture 1').digest()
    public_keys = []
    stream = bytearray()
    for name in ROSTER:
        with oqs.Signature(name) as signer:
            key = bytes(signer.generate_keypair())
            signature = bytes(signer.sign(message))
        require((len(key), len(signature)) == SIZES[name], 'Wire length changed: ' + name)
        public_keys.append(key)
        stream.extend(signature)
    require(len(set(public_keys)) == OWNERS == len(ROSTER), 'Expected 256 distinct public keys')
    cursor = 0
    checked_negative = set()
    for name, key in zip(ROSTER, public_keys):
        end = cursor + SIZES[name][1]
        signature = bytes(stream[cursor:end])
        with oqs.Signature(name) as verifier:
            require(verifier.verify(message, signature, key), 'Readback failed: ' + name)
            if name not in checked_negative:
                require(not verifier.verify(message + b'x', signature, key), 'Wrong message accepted: ' + name)
                checked_negative.add(name)
        cursor = end
    require(cursor == len(stream) and len(checked_negative) == 3, 'Incomplete readback')
    return {'signature_bytes': cursor, 'valid_approvals': len(public_keys),
            'wrong_message_rejections': len(checked_negative),
            'modeled_wire_bytes': FIXED_BYTES + cursor,
            'prior_raw_key_bytes': sum(map(len, public_keys)),
            'signature_stream_sha256': hashlib.sha256(stream).hexdigest()}


def prove_minimum(allow_key_fragments, target):
    solver = z3.Solver()
    solver.set(timeout=60000)
    counts = [z3.Int(f'owners_{i}') for i in range(len(SIZES))]
    keys = [size[0] for size in SIZES.values()]
    signatures = [size[1] for size in SIZES.values()]
    solver.add(z3.Sum(counts) == OWNERS)
    for count in counts:
        solver.add(count >= 0)
    key_bytes = z3.Sum([count * size for count, size in zip(counts, keys)])
    sig_bytes = z3.Sum([count * size for count, size in zip(counts, signatures)])
    if allow_key_fragments:
        inline = z3.Int('inline_key_bytes')
        solver.add(inline >= 0, inline <= key_bytes)
    else:
        sent = [z3.Int(f'inline_owners_{i}') for i in range(len(keys))]
        for sent_count, count in zip(sent, counts):
            solver.add(sent_count >= 0, sent_count <= count)
        inline = z3.Sum([count * size for count, size in zip(sent, keys)])
    prior = key_bytes - inline
    solver.add(FIXED_BYTES + sig_bytes + inline <= WIRE_CAP)
    solver.push()
    solver.add(prior == target)
    at_limit = solver.check()
    require(at_limit == z3.sat, f'Storage boundary {target}: {at_limit}')
    solver.pop()
    solver.add(prior < target)
    below = solver.check()
    require(below == z3.unsat, f'Query below {target}: {below}')
    return {'minimum_prior_raw_key_bytes': target, 'at_minimum': str(at_limit),
            'strictly_below_minimum': str(below)}


def update_archive(section):
    before = DRAFT.read_bytes()
    source = before.decode('utf-8')
    require(source.count(BEGIN) == source.count(END) <= 1, 'Ambiguous archive markers')
    block = BEGIN + '\n' + section.rstrip() + '\n' + END
    if BEGIN in source:
        start = source.index(BEGIN)
        stop = source.index(END, start) + len(END)
        updated = source[:start] + block + source[stop:]
    else:
        updated = source.rstrip() + '\n\n' + block + '\n'
    with tempfile.TemporaryDirectory() as directory:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as file:
            candidate = Path(file.name)
        try:
            candidate.write_bytes(updated.encode('utf-8'))
            shutil.copymode(DRAFT, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(directory) / 'draft-check.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == before, 'The archival draft changed during verification')
            if before == candidate.read_bytes():
                return 'already current'
            os.replace(candidate, DRAFT)
            return 'updated'
        finally:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(sha(PUBLIC) == PUBLIC_HASH, 'Public v0.7 digest mismatch')
    replays = replay_formal_scripts()
    check_suite_sizes()
    fixture = verify_roster()
    wire = fixture['modeled_wire_bytes']
    whole_target = fixture['prior_raw_key_bytes']
    require(wire <= WIRE_CAP, 'Constructive fixture exceeds wire budget')
    slack = WIRE_CAP - wire
    whole = prove_minimum(False, whole_target)
    split = prove_minimum(True, whole_target - slack)
    section = f'''== Receiver storage for a packed 256-owner sweep

Turn 1142 measured 49,475 delivered bytes for a funded Bitcoin sweep and 256 independent UOV approvals. The signed transaction weighed 59,102 WU. The receiver already held 17,043,456 public-key bytes. Removing the 24,576 UOV signature bytes from that delivery leaves {FIXED_BYTES:,} bytes for the transaction and framing.

Holding that allowance fixed, the formal check distributes one ordinary fixed-length signature per owner across seven suites. At a delivery limit of 49,999 bytes, Z3 finds a minimum of {whole_target:,} previously held raw public-key bytes when each key travels whole or stays entirely in the cache. A fresh fixture verified 249 UOV, five QRUOV-AES and two SQIsign approvals. Its signatures occupied {fixture['signature_bytes']:,} bytes, giving {wire:,} bytes with the Turn 1142 allowance. The three suites each rejected a changed message. Only the original UOV transaction has a Bitcoin Core carriage receipt here.

Even if arbitrary key bytes can travel with free fragment framing, Z3 gives a minimum of {split['minimum_prior_raw_key_bytes']:,} previously held bytes. A model with one byte less is unsatisfiable. The model assumes a known suite order and represents each public key by its raw bytes. Roster authentication, key derivation, alternative encodings and aggregate proofs fall outside this calculation. Turn 1143's 199-owner result used a different transaction encoding and a 6,629,628-byte storage cap.

Turn 1144 separately measured a median of 4.904847 ms for one native UOV verification profile and 9.657597 ms for padded Falcon over 256 approvals on its host. The timed operation excluded key enrollment, transaction parsing and cold storage reads. The mixed fixture above establishes a storage result only.

For SIT-BIP-0304, Turn 1140 closed B6 after 168,106 differential cases and 105,145 opened-evaluation checks with zero divergences. Turn 1141 mined a 2,592-WU disclosure-plus-reference spend on stock Core and validated the recovered witness under R3. Stock Core also mined the changed operand that R3 rejected. The receipt establishes block carriage. Default-policy peer relay and ARM64 pricing or the specified fallback still require separate evidence.'''
    draft_status = update_archive(section) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'source_sha256': sha(Path(__file__)),
                      'z3_version': z3.get_version_string(), 'wire_cap': WIRE_CAP,
                      'fixed_bytes_from_turn_1142': FIXED_BYTES, 'fresh_fixture': fixture,
                      'whole_key_model': whole, 'free_fragment_model': split,
                      'formal_replays': replays, 'public_v07_sha256': PUBLIC_HASH,
                      'draft': draft_status}, sort_keys=True))


if __name__ == '__main__':
    main()

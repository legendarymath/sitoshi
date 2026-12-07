import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
F1 = ROOT / 'specs/drafts/sit_bip_0002_r6_6_f1_fe1_panel_intake.py'
SCHEME = 'Falcon-padded-512'
Q = 12289
N = 512
LIMIT = Q ** N
WIDTH = ((LIMIT - 1).bit_length() + 7) // 8
STOCK_HEADER = bytes([9])
RECORD_TAG = bytes([1])  # Local to the typed key record in this experiment.
MARKER = '// release-falcon-public-key-radix-storage-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def encode_key(stock):
    if len(stock) != 897 or stock[:1] != STOCK_HEADER:
        raise ValueError('Falcon-512 public-key framing')
    packed = int.from_bytes(stock[1:], 'big')
    rank = 0
    for shift in range(14 * (N - 1), -1, -14):
        coefficient = (packed >> shift) & 16383
        if coefficient >= Q:
            raise ValueError('noncanonical stock coefficient')
        rank = rank * Q + coefficient
    return RECORD_TAG + rank.to_bytes(WIDTH, 'big')


def decode_key(record):
    if len(record) != WIDTH + 1 or record[:1] != RECORD_TAG:
        raise ValueError('typed key record framing')
    rank = int.from_bytes(record[1:], 'big')
    if rank >= LIMIT:
        raise ValueError('rank outside public polynomial domain')
    packed = 0
    for index in range(N):
        rank, coefficient = divmod(rank, Q)
        packed |= coefficient << (14 * index)
    return STOCK_HEADER + packed.to_bytes(896, 'big')


def expect_rejection(function, value):
    try:
        function(value)
    except ValueError:
        return
    raise RuntimeError('out-of-domain record accepted')


def prove(name, *violation):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*violation)
    result = solver.check()
    require(result == z3.unsat, f'{name}: {result}')
    return name


def formal_checks():
    # Applying the unique last-digit step 512 times recovers every coefficient,
    # including leading zeros because the degree bound fixes the digit count.
    a, b, d, e, rank = z3.Ints('prefix_a prefix_b digit_d digit_e rank')
    checks = [
        prove('unique radix step', a >= 0, b >= 0, d >= 0, d < Q,
              e >= 0, e < Q, Q * a + d == Q * b + e, z3.Or(a != b, d != e)),
        prove('division recovers prefix and coefficient', a >= 0, d >= 0, d < Q,
              rank == Q * a + d, z3.Or(rank / Q != a, rank % Q != d)),
        prove('legal digit fits the stock field', d >= 0, d < Q, d >= 2 ** 14),
    ]
    require(256 ** 869 < LIMIT <= 256 ** 870 and WIDTH == 870,
            'fixed-width capacity for all legal coefficient vectors')
    # Independent positional vectors catch reversed digit order even if both
    # conversions reverse it. These are codec vectors, not generated keys.
    for index in (0, 1, 255, 256, 510, 511):
        for value in (1, Q - 1):
            stock = STOCK_HEADER + (value << (14 * (N - 1 - index))).to_bytes(896, 'big')
            record = RECORD_TAG + (value * Q ** (N - 1 - index)).to_bytes(WIDTH, 'big')
            require(encode_key(stock) == record and decode_key(record) == stock,
                    'positional vector mismatch')
    for edge in (0, LIMIT - 1):
        record = RECORD_TAG + edge.to_bytes(WIDTH, 'big')
        require(encode_key(decode_key(record)) == record, 'rank boundary mismatch')
    expect_rejection(decode_key, RECORD_TAG + LIMIT.to_bytes(WIDTH, 'big'))
    expect_rejection(decode_key, RECORD_TAG + bytes([255]) * WIDTH)
    expect_rejection(decode_key, bytes([2]) + bytes(WIDTH))
    expect_rejection(decode_key, RECORD_TAG + bytes(WIDTH - 1))
    expect_rejection(decode_key, RECORD_TAG + bytes(WIDTH + 1))
    expect_rejection(encode_key, STOCK_HEADER + Q.to_bytes(896, 'big'))
    return checks


def item(payload):
    # Both item lengths are in Bitcoin CompactSize's uint16 interval.
    require(253 <= len(payload) <= 65535, 'unexpected CompactSize interval')
    return bytes([253]) + len(payload).to_bytes(2, 'little') + payload


def enrollment_panel():
    keys = set()
    receipt = hashlib.sha256()
    for slot in range(64):
        with oqs.Signature(SCHEME) as signer:
            original = bytes(signer.generate_keypair())
            message = hashlib.sha256(b'Sitoshi Falcon key storage replay' + slot.to_bytes(4, 'big') + original).digest()
            signature = signer.sign(message)
            record = encode_key(original)
            restored = decode_key(record)
            require(restored == original and encode_key(restored) == record, 'key identity')
            require(signer.verify(message, signature, restored), 'restored key rejected payment')
            changed = bytes([message[0] ^ 1]) + message[1:]
            require(not signer.verify(changed, signature, restored), 'changed payment accepted')
            require((len(item(original)), len(item(record))) == (900, 874), 'wire accounting')
            keys.add(original)
            receipt.update(record)
    require(len(keys) == 64, 'expected 64 distinct enrollments')
    return {'distinct_keys': len(keys), 'exact_public_keys': 64, 'verified_payments': 64,
            'changed_digest_rejections': 64, 'bank_sha256': receipt.hexdigest()}


def archive_section():
    return '\n'.join([
        MARKER,
        '== Falcon public-key storage for enrolled wallets',
        'A stock Falcon-512 public key stores 512 coefficients in 14-bit fields. Each',
        'coefficient ranges from 0 to 12,288. Reading the coefficients as digits in',
        'base 12,289 gives a fixed-width 870-byte integer. A one-byte record tag brings',
        'the total to 871 bytes. The receiver restores the stock header and all 896',
        'coefficient bytes before passing the key to the signature verifier.',
        '',
        'The RunPod check recovered all 64 fresh public keys byte for byte. Each key',
        'verified its signed payment digest and rejected a changed digest. Z3 checked',
        'uniqueness and inversion of the radix step. The fixed-width capacity calculation',
        'covers all legal coefficient vectors, including vectors with leading zeros.',
        '',
        'For a wallet eligible for the 417-byte recovery record tested at Turn 2539,',
        'keeping a separate public-key copy in this format gives a 1,288-byte total.',
        'The intact signing key with its digest occupies 1,313 bytes. A wallet that',
        'already holds the enrolled public key still needs only the 417-byte record.',
        'The 64-key panel tests the public-key codec. Secret-key recovery eligibility',
        'and restore timing come from the separate Turn 2539 experiment.',
        '',
        'With a CompactSize length in both arms, one typed key item takes 874 bytes',
        'on the experimental relay path and expands to the original 900-byte item.',
        'This count covers one disclosed key and excludes peer negotiation. Bitcoin',
        'witness weight uses the reconstructed stock item. The R6.5 veto remains open.',
    ])


def archive():
    before = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in before else '\n'
    block = archive_section().replace('\n', newline).encode('utf-8')
    if MARKER.encode() in before:
        require(before.count(MARKER.encode()) == 1 and block in before, 'existing archive section differs')
        return 'already archived'
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
            candidate = Path(stream.name)
            stream.write(before + (newline * 2).encode() + block + newline.encode())
        with tempfile.TemporaryDirectory() as folder:
            proof = Path(folder) / 'draft-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(proof)],
                           cwd=ROOT, check=True, timeout=180)
            with proof.open('rb') as output:
                require(output.read(5) == b'%PDF-', 'private draft compile failed')
        shutil.copymode(DRAFT, candidate)
        require(DRAFT.read_bytes() == before, 'archival draft changed during verification')
        os.replace(candidate, DRAFT)
        return 'archived'
    finally:
        if candidate is not None:
            candidate.unlink(missing_ok=True)


def main():
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_HASH, 'public v1.3 SHA-256')
    lemmas = formal_checks()
    panel = enrollment_panel()
    replay = subprocess.run([sys.executable, str(F1)], cwd=ROOT, capture_output=True,
                            text=True, timeout=120, check=True)
    lines = [line for line in replay.stdout.splitlines() if line.startswith('PASS: SIT-BIP-0002 R6.6-F1')]
    require(len(lines) == 1 and '20/20 checks' in lines[0], 'F1 replay receipt missing')
    record_bytes = 1 + WIDTH
    require(417 + record_bytes == 1288 and 1313 - (417 + record_bytes) == 25, 'storage totals')
    print(json.dumps({'stock_scheme': SCHEME, 'formal_unsat': lemmas, 'public_key_panel': panel,
                      'typed_public_key_B': record_bytes, 'key_item_B_stock_and_relay': [900, 874],
                      'standalone_B_for_T2539_eligible_wallet': 417 + record_bytes,
                      'sitoshi_f1_replay': lines[0], 'public_v13_sha256': PUBLIC_HASH,
                      'draft': archive()}, sort_keys=True))


if __name__ == '__main__':
    main()

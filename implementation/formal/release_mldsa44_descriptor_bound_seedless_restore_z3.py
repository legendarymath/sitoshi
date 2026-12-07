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

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
STOCK = 'implementation/crypto/mldsa44_seedless_expanded_key_storage.py'
RELAY = 'specs/drafts/sit_bip_0002_r7_2_self_delimiting_ef_record.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
SUITE = 'ML-DSA-44'
N, Q = 256, 8380417
DIGITS = 8 * N
LIMIT = 5 ** DIGITS
RANK_BYTES = ((LIMIT - 1).bit_length() + 7) // 8
ROOTS = [pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(N)]
INV_ROOTS = [pow(x, -1, Q) for x in ROOTS]


def check(condition, label):
    if not condition:
        raise RuntimeError(label)


def formal():
    prefix, digit, value = z3.Ints('prefix digit value')
    for bad in [z3.And(prefix >= 0, digit >= 0, digit < 5,
                        z3.Or((5 * prefix + digit) / 5 != prefix,
                              (5 * prefix + digit) % 5 != digit)),
                z3.And(value >= 0, 5 * (value / 5) + value % 5 != value)]:
        solver = z3.Solver()
        solver.add(bad)
        check(solver.check() == z3.unsat, 'radix step')
    # Count the unconstrained digit alphabet with an independent 32-byte K.
    # This count does not establish an entropy bound conditional on a public key.
    count = LIMIT * 256 ** 32
    check(256 ** 626 < count <= 256 ** 627 and RANK_BYTES == 595, 'alphabet width')


def fields(data, width, count):
    check(len(data) * 8 == width * count, 'packed field length')
    word = int.from_bytes(data, 'little')
    mask = (1 << width) - 1
    return [(word >> (width * i)) & mask for i in range(count)]


def packed(values, width):
    check(all(0 <= x < 1 << width for x in values), 'packed coefficient range')
    word = sum(x << (i * width) for i, x in enumerate(values))
    return word.to_bytes(len(values) * width // 8, 'little')


def encode(sk, pk):
    check(len(sk) == 2560 and len(pk) == 1312, 'stock key sizes')
    check(sk[:32] == pk[:32] and sk[64:128] == hashlib.shake_256(pk).digest(64), 'enrollment fields')
    digits = fields(sk[128:896], 3, DIGITS)
    check(all(d < 5 for d in digits), 'eta coefficient')
    rank = 0
    for digit in reversed(digits):
        rank = rank * 5 + digit
    return sk[32:64] + rank.to_bytes(RANK_BYTES, 'little')


def transform(poly, inverse=False):
    a = list(poly)
    spans = (1, 2, 4, 8, 16, 32, 64, 128)
    for span in spans if inverse else reversed(spans):
        groups = N // (2 * span)
        for group in range(groups):
            index = groups + group
            root = INV_ROOTS[index] if inverse else ROOTS[index]
            begin = group * 2 * span
            for j in range(begin, begin + span):
                x, y = a[j], a[j + span]
                if inverse:
                    a[j], a[j + span] = (x + y) % Q, ((x - y) * root) % Q
                else:
                    a[j], a[j + span] = (x + root * y) % Q, (x - root * y) % Q
    if inverse:
        scale = pow(N, -1, Q)
        return [(x * scale) % Q for x in a]
    return a


def matrix_entry(rho, row, column):
    stream = hashlib.shake_128(rho + bytes([column, row]))
    length = 3 * N
    start = 0
    values = []
    while len(values) < N:
        block = stream.digest(length)
        for i in range(start, length, 3):
            value = int.from_bytes(block[i:i + 3], 'little') & 0x7fffff
            if value < Q:
                values.append(value)
                if len(values) == N:
                    break
        start, length = length, length + 168
    return values


def decode(payload, pk):
    if len(pk) != 1312 or len(payload) != 32 + RANK_BYTES:
        raise ValueError('length')
    rank = int.from_bytes(payload[32:], 'little')
    if rank >= LIMIT:
        raise ValueError('noncanonical rank')
    digits = []
    for _ in range(DIGITS):
        rank, digit = divmod(rank, 5)
        digits.append(digit)
    polys = [[2 - d for d in digits[i:i + N]] for i in range(0, DIGITS, N)]
    s1 = [transform(poly) for poly in polys[:4]]
    rho = pk[:32]
    public_rows = bytearray()
    low_rows = bytearray()
    for row in range(4):
        acc = [0] * N
        for column in range(4):
            entry = matrix_entry(rho, row, column)
            acc = [(v + a * b) % Q for v, a, b in zip(acc, entry, s1[column])]
        t = [(v + s) % Q for v, s in zip(transform(acc, True), polys[4 + row])]
        high = [(x + 4095) >> 13 for x in t]
        public_rows.extend(packed(high, 10))
        low_rows.extend(packed([4096 - (x - (h << 13)) for x, h in zip(t, high)], 13))
    if rho + bytes(public_rows) != pk:
        raise ValueError('enrolled public key mismatch')
    return rho + payload[:32] + hashlib.shake_256(pk).digest(64) + packed(digits, 3) + bytes(low_rows)


def stock_interop():
    for slot in range(4):
        with oqs.Signature(SUITE) as source:
            pk = source.generate_keypair()
            original = source.export_secret_key()
        payload = encode(original, pk)
        rebuilt = decode(payload, pk)
        check(len(payload) == 627 and rebuilt == original, 'exact signing key')
        message = hashlib.sha256(b'Sitoshi release seedless restore' + pk + bytes([slot])).digest()
        with oqs.Signature(SUITE, secret_key=rebuilt) as signer:
            sig = signer.sign(message)
        with oqs.Signature(SUITE) as verifier:
            check(len(sig) == 2420 and verifier.verify(message, sig, pk), 'fresh payment')
            check(not verifier.verify(message[:-1] + bytes([message[-1] ^ 1]), sig, pk), 'changed payment')
        wrong_pk = pk[:32] + bytes([pk[32] ^ 1]) + pk[33:]
        for raw, desc, expected in [(payload[:-1], pk, 'length'), (payload + b'\x00', pk, 'length'),
                                    (payload[:32] + LIMIT.to_bytes(RANK_BYTES, 'little'), pk, 'noncanonical rank'),
                                    (payload, wrong_pk, 'enrolled public key mismatch')]:
            try:
                decode(raw, desc)
            except ValueError as exc:
                check(str(exc) == expected, 'unexpected rejection')
            else:
                raise RuntimeError('invalid record accepted')


def run_existing(path):
    result = subprocess.run([sys.executable, str(ROOT / path)], cwd=ROOT, text=True,
                            capture_output=True, timeout=240)
    if result.returncode:
        raise RuntimeError(path + ' failed\n' + (result.stdout + result.stderr)[-2400:])
    return result.stdout


def nested_rows(value):
    if isinstance(value, list):
        for item in value:
            yield from nested_rows(item)
    elif isinstance(value, dict):
        if 'payload_bytes' in value and 'record_bytes' in value and 'slot' in value:
            yield value
        else:
            for item in value.values():
                yield from nested_rows(item)


def replay_backups():
    output = run_existing(STOCK)
    candidates = []
    for match in re.finditer(r'(?m)^\{', output):
        try:
            obj, _ = json.JSONDecoder().raw_decode(output[match.start():])
        except ValueError:
            continue
        candidates.extend(nested_rows(obj))
    by_key = {(r['slot'], r['payload_bytes']): r for r in candidates}
    check(len(candidates) == len(by_key) == 8, 'eight distinct Turn 2490 records')
    slots = {slot for slot, width in by_key}
    check(len(slots) == 4, 'four paired enrollments')
    for slot in slots:
        for width in (659, 2560):
            row = by_key[slot, width]
            check(row['exact_secret'] and row['payment_verified'] and row['changed_payment_rejected'], 'baseline restore')
            check(row['descriptor_bytes'] == 1316 and row['record_bytes'] == width + 62, 'baseline framing')
    return len(candidates)


def replay_original():
    output = run_existing(RELAY)
    lines = [line for line in output.splitlines() if line.startswith('PASS:')]
    check(any('R72_SELF_DELIMITING_EF_RECORD' in line and '2393 B' in line and '20/20' in line and
              '288 B/96 records' in line for line in lines), 'R7.2 receipt')
    return lines[-1]


def verify_archives():
    directory = ROOT / 'specs/releases'
    manifest = (directory / 'SHA256SUMS.txt').read_text()
    count = 0
    for major, minor in [(0, i) for i in range(1, 10)] + [(1, i) for i in range(4)]:
        name = f'Sitoshi-PQ-BTC-v{major}.{minor}.pdf'
        lines = [line for line in manifest.splitlines() if name in line]
        check(len(lines) == 1, 'archive entry ' + name)
        hashes = re.findall(r'\b[0-9a-fA-F]{64}\b', lines[0])
        observed = hashlib.sha256((directory / name).read_bytes()).hexdigest()
        check(len(hashes) == 1 and hashes[0].lower() == observed, 'archive digest ' + name)
        if (major, minor) == (1, 3):
            check(observed == V13, 'v1.3 release pin')
        count += 1
    return count


SECTION = '''// release-mldsa44-enrolled-rho-627
== Exact ML-DSA-44 recovery with an enrolled public key

A wallet that kept its expanded signing key but lost its generation seed can recover the original 2,560 bytes from a 627-byte payload and its enrolled 1,312-byte public key. The first 32 public-key bytes supply the matrix seed. The payload stores the original 32-byte signing randomizer key and 595 bytes encoding 2,048 short coefficients in base five. Four stock enrollments recovered byte for byte. Each restored key signed a fresh payment, and changing the payment invalidated its signature.

The Turn 2490 encrypted-backup replay recovered all eight records across four enrollments. Its 659-byte payload occupied 721 encrypted bytes. The full 2,560-byte payload occupied 2,622 encrypted bytes. Both used a 1,316-byte descriptor and a separate 32-byte offline key. The new 627-byte measurement covers the plaintext payload only. A wallet must authenticate the payload and bind it to the enrolled descriptor before use. Reconstructing the public key checks the short coefficients but does not authenticate the signing randomizer key.

Z3 checked the base-five packing and unpacking step for every nonnegative prefix and each legal digit. The width calculation covers the unrestricted coefficient representation. It leaves open whether the public key permits a shorter conditional encoding. The experiment measures host interoperability. Physical signer memory, leakage and backup durability remain open.

The independent SIT-BIP-0002 R7.2 replay passed 20 of 20 checks, reproduced the 2,393-byte relay ceiling and saved 288 framing bytes over 96 records. The R6.5 veto remains open pending physical cross-architecture reports and Red-Team acceptance of the peer measurement rules. Public v1.3 remains the signed-off milestone for this entry.
'''


def update_draft():
    before = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in before else '\n'
    addition = SECTION.replace('\n', newline).encode()
    if addition in before:
        return 'already recorded'
    check(b'// release-mldsa44-enrolled-rho-627' not in before, 'existing section differs')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(before + (2 * newline).encode() + addition)
        shutil.copymode(DRAFT, candidate)
        with tempfile.TemporaryDirectory() as work:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(work) / 'proof.pdf')],
                           cwd=ROOT, check=True, timeout=180)
        check(DRAFT.read_bytes() == before, 'draft changed during verification')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    formal()
    stock_interop()
    baseline = replay_backups()
    original = replay_original()
    archives = verify_archives()
    draft = update_draft() if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'payload_bytes': 627, 'raw_bytes_saved': 32,
                      'required_public_key_bytes': 1312, 'exact_stock_keys': 4,
                      'fresh_signatures_verified': 4, 'changed_payments_rejected': 4,
                      'baseline_encrypted_records_replayed': baseline, 'original_replay': original,
                      'archive_hashes_verified': archives, 'v13_sha256': V13, 'draft': draft,
                      'scope': 'Raw codec with separately authenticated payload and enrolled descriptor. Encrypted size of the new representation was not measured.'}, sort_keys=True))


if __name__ == '__main__':
    main()

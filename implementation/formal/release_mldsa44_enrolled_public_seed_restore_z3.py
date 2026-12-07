"""Check the enrolled-public-key recovery option for SIT-BIP-0002 wallets.

Run with the repository's liboqs Python environment. All keys are disposable.
The decoder reconstructs the FIPS 204 key from authenticated wallet inputs.
Only the test oracle has access to the original expanded secret key.
"""
import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
Q = 8380417
N = 256
POLYS = 8
POLY_BITS = (5 ** N - 1).bit_length()
COEFF_BYTES = POLYS * POLY_BITS // 8
MODE = b'\x01'
DOMAIN = b'Sitoshi/research/enrolled-ML-DSA-44/v1\x00'
MARK = '// release-editor-mldsa44-enrolled-public-seed-v1'


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def prove_rounding():
    value, high, low = z3.Ints('value high low')
    canonical = (value + 4095) / 8192
    solver = z3.Solver()
    solver.add(value >= 0, value < Q, value == 8192 * high + low,
               low >= -4095, low <= 4096,
               z3.Or(high != canonical, high < 0, high >= 1024,
                     4096 - low < 0, 4096 - low >= 8192))
    require(solver.check() == z3.unsat, 'Power2Round split or encoding bound')
    solver = z3.Solver()
    remainder = value - 8192 * canonical
    solver.add(value >= 0, value < Q,
               z3.Or(remainder < -4095, remainder > 4096))
    require(solver.check() == z3.unsat, 'Power2Round existence')


def unpack_words(data, bits):
    require(len(data) * 8 == N * bits, 'polynomial width')
    value = int.from_bytes(data, 'little')
    return [(value >> (bits * i)) & ((1 << bits) - 1) for i in range(N)]


def pack_words(words, bits):
    require(len(words) == N and all(0 <= v < 1 << bits for v in words), 'field range')
    value = sum(v << (bits * i) for i, v in enumerate(words))
    return value.to_bytes(N * bits // 8, 'little')


def compact_coefficients(secret):
    source = secret[128:896]
    require(len(secret) == 2560 and len(source) == 768, 'expanded key length')
    packed = 0
    for p in range(POLYS):
        digits = unpack_words(source[96*p:96*(p+1)], 3)
        require(max(digits) < 5, 'invalid eta encoding')
        rank = 0
        for digit in reversed(digits):
            rank = 5 * rank + digit
        packed |= rank << (POLY_BITS * p)
    return packed.to_bytes(COEFF_BYTES, 'little')


def expand_coefficients(payload):
    require(len(payload) == COEFF_BYTES, 'coefficient field length')
    packed = int.from_bytes(payload, 'little')
    polynomials = []
    encoded = bytearray()
    for p in range(POLYS):
        rank = (packed >> (p * POLY_BITS)) & ((1 << POLY_BITS) - 1)
        if rank >= 5 ** N:
            raise ValueError('noncanonical polynomial')
        digits = []
        for _ in range(N):
            rank, digit = divmod(rank, 5)
            digits.append(digit)
        polynomials.append([2 - d for d in digits])
        encoded.extend(pack_words(digits, 3))
    return polynomials, bytes(encoded)


# FIPS 204 NTT butterflies. Inversion undoes the same pairs in reverse stage order.
ZETAS = [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(N)]
INV_ZETAS = [pow(z, -1, Q) for z in ZETAS]
INV_N = pow(N, -1, Q)


def transform(values, inverse=False):
    a = list(values)
    widths = (1, 2, 4, 8, 16, 32, 64, 128)
    for width in (widths if inverse else reversed(widths)):
        k = N // (2 * width)
        for start in range(0, N, 2 * width):
            zeta = INV_ZETAS[k] if inverse else ZETAS[k]
            for j in range(start, start + width):
                x, y = a[j], a[j + width]
                if inverse:
                    a[j], a[j + width] = (x + y) % Q, ((x - y) * zeta) % Q
                else:
                    t = y * zeta % Q
                    a[j], a[j + width] = (x + t) % Q, (x - t) % Q
            k += 1
    return [x * INV_N % Q for x in a] if inverse else a


def matrix_entry(rho, row, col):
    xof = hashlib.shake_128(rho + bytes((col, row)))
    length = 840
    while True:
        stream = xof.digest(length)
        accepted = []
        for i in range(0, length, 3):
            word = int.from_bytes(stream[i:i+3], 'little') & 0x7fffff
            if word < Q:
                accepted.append(word)
                if len(accepted) == N:
                    return accepted
        length *= 2


def rebuild(rho, payload, fresh_k):
    polys, eta_fields = expand_coefficients(payload)
    s1_hat = [transform(poly) for poly in polys[:4]]
    public = bytearray(rho)
    low_fields = bytearray()
    for row in range(4):
        acc = [0] * N
        for col, s in enumerate(s1_hat):
            entry = matrix_entry(rho, row, col)
            acc = [(v + a*b) % Q for v, a, b in zip(acc, entry, s)]
        t = [(x + y) % Q for x, y in zip(transform(acc, inverse=True), polys[4+row])]
        high = [(x + 4095) >> 13 for x in t]
        public.extend(pack_words(high, 10))
        low_fields.extend(pack_words([4096 - (x - (h << 13)) for x, h in zip(t, high)], 13))
    pk = bytes(public)
    tr = hashlib.shake_256(pk).digest(64)
    return pk, rho + fresh_k + tr + eta_fields + bytes(low_fields)


def seal(mac_key, pk, payload):
    body = MODE + payload
    return body + hmac.digest(mac_key, DOMAIN + pk + body, 'sha256')


def restore(record, mac_key, pk, enrollment_pin):
    if len(pk) != 1312 or not hmac.compare_digest(hashlib.sha256(pk).digest(), enrollment_pin):
        raise ValueError('enrollment')
    if len(record) != 1 + COEFF_BYTES + 32 or record[:1] != MODE:
        raise ValueError('envelope')
    tag = hmac.digest(mac_key, DOMAIN + pk + record[:-32], 'sha256')
    if not hmac.compare_digest(tag, record[-32:]):
        raise ValueError('authentication')
    recovered_pk, sk = rebuild(pk[:32], record[1:-32], os.urandom(32))
    if not hmac.compare_digest(recovered_pk, pk):
        raise ValueError('reconstructed public key')
    return sk


def rejected(reason, *args):
    try:
        restore(*args)
    except ValueError as exc:
        require(str(exc) == reason, f'expected {reason}, got {exc}')
        return
    raise AssertionError(f'accepted invalid record: {reason}')


def exercise():
    require(POLY_BITS == 595 and COEFF_BYTES == 595, 'polynomial packing width')
    keys = []
    for _ in range(16):
        with oqs.Signature('ML-DSA-44') as signer:
            pk = bytes(signer.generate_keypair())
            keys.append((pk, bytes(signer.export_secret_key())))
    require(len({pk for pk, _ in keys}) == len(keys), 'distinct enrollment fixtures')
    signatures = negatives = 0
    mac_key = os.urandom(32)
    with oqs.Signature('ML-DSA-44') as verifier:
        for i, (pk, original) in enumerate(keys):
            pin = hashlib.sha256(pk).digest()
            payload = compact_coefficients(original)
            record = seal(mac_key, pk, payload)
            require(len(record) == 628, 'serialized record length')
            randomness_keys = {original[32:64]}
            for trial in range(2):
                recovered = restore(record, mac_key, pk, pin)
                require(recovered[:32] == original[:32] and recovered[64:] == original[64:], 'stock key field mismatch')
                randomness_keys.add(recovered[32:64])
                message = b'enrolled-key recovery fixture' + bytes((i, trial))
                with oqs.Signature('ML-DSA-44', secret_key=recovered) as signer:
                    sig = signer.sign(message)
                require(verifier.verify(message, sig, pk), 'stock signature verification')
                require(not verifier.verify(message + b'!', sig, pk), 'payment binding')
                signatures += 1
            require(len(randomness_keys) == 3, 'fresh signing randomness keys')
            other = keys[(i + 1) % len(keys)][0]
            other_pin = hashlib.sha256(other).digest()
            rejected('enrollment', record, mac_key, other, pin)
            rejected('authentication', record, mac_key, other, other_pin)
            rejected('authentication', record[:-1] + bytes((record[-1] ^ 1,)), mac_key, pk, pin)
            rejected('envelope', record[:-1], mac_key, pk, pin)
            rejected('noncanonical polynomial', seal(mac_key, pk, b'\xff' * COEFF_BYTES), mac_key, pk, pin)
            rejected('reconstructed public key', seal(mac_key, other, payload), mac_key, other, other_pin)
            negatives += 6
    return {'imported_keys': len(keys), 'stock_verified_signatures': signatures,
            'negative_recovery_cases': negatives, 'record_B': len(record),
            'enrolled_public_key_B': len(pk), 'record_plus_public_key_B': len(record) + len(pk)}


def verify_public_hashes():
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text().splitlines()
    pdfs = {p.name: p for p in RELEASES.glob('*.pdf')}
    checked = set()
    for line in manifest:
        if not line.strip():
            continue
        digest, filename = line.split(maxsplit=1)
        name = Path(filename.lstrip('*').strip()).name
        require(re.fullmatch('[0-9a-fA-F]{64}', digest) and name in pdfs and name not in checked, 'manifest entry')
        require(hashlib.sha256(pdfs[name].read_bytes()).hexdigest() == digest.lower(), name)
        checked.add(name)
    require(checked == set(pdfs) and 'Sitoshi-PQ-BTC-v1.3.pdf' in checked, 'release coverage')
    return len(checked)


def archive(result):
    section = f'''{MARK}
== Imported ML-DSA-44 recovery with the enrolled public key

Turn 2695 verified a 660-byte authenticated record for restoring spending authority. A wallet that already retains or can retrieve its complete enrolled public key can omit another 32 bytes. The public key supplies the public matrix seed. The record carries one format byte, 595 bytes of secret polynomial coefficients and a 32-byte authentication tag. The tag binds the record to the full enrolled public key.

On RunPod, the decoder restored {result['imported_keys']} imported keys twice each. Each restore generated a fresh signing-randomness key, reconstructed the complete public key and checked it against the enrollment. Stock liboqs verified {result['stock_verified_signatures']} fresh signatures. The decoder rejected {result['negative_recovery_cases']} invalid recovery cases. Z3 checked the high and low coefficient bounds used to rebuild the key.

The record occupies {result['record_B']} bytes. Keeping a new copy of the public key specifically for recovery brings their combined size to {result['record_plus_public_key_B']} bytes. Both figures exclude the wallet's MAC key, trusted enrollment digest and outer encryption. Recovery depends on continued access to those inputs and fresh signer randomness. Reproducing a historical signed witness still requires its own backup. The Python test measures host correctness. Physical signer leakage, RAM and entropy quality remain open.

This wallet option changes no consensus rule or verification charge. The R6.5 veto remains open. Turn 2701 replayed two honest blocks of 301,362 BIP141 weight units each. A release decision still requires report-linked candidate CPU and a designated honest control measured over a matching interval.
'''
    before = DRAFT.read_bytes()
    if MARK.encode() in before:
        require(section.encode() in before, 'existing archive section differs')
        return 'already archived'
    with tempfile.TemporaryDirectory(prefix='.enrolled-restore-', dir=DRAFT.parent) as tmp:
        source = Path(tmp) / 'draft.typ'
        # Keep the input beside the original so relative Typst imports still resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.enrolled-restore-', suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            source.write_bytes(before.rstrip(b'\r\n') + b'\n\n' + section.encode())
            shutil.copyfile(source, candidate)
            shutil.copymode(DRAFT, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == before, 'archival draft changed during verification')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'compiled and archived'


if __name__ == '__main__':
    prove_rounding()
    result = exercise()
    result['public_PDF_hashes_checked'] = verify_public_hashes()
    result['archive'] = archive(result)
    print(json.dumps({'status': 'passed', **result}, sort_keys=True))

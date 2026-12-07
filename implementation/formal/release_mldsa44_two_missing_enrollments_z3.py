"""Recover missing public enrollments for a fixed group of 16 imported ML-DSA-44 keys.

Both experimental file layouts contain secret coefficients and require confidential,
authenticated wallet storage. Slot order is fixed. Enrollment losses refer to the
external public-key inventory. The private backup file must survive in full.
"""
import argparse
import hashlib
import itertools
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
Q = 8380417
SLOTS = tuple(range(16))
PAIRS = tuple(itertools.combinations(SLOTS, 2))
ZETAS = [pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(256)]
INV256 = pow(256, -1, Q)
ALG = 'ML-DSA-44'
MAGIC = b'ME01'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def replay(filename, expected):
    p = subprocess.run([sys.executable, str(ROOT / 'implementation/formal' / filename)], cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    for line in p.stdout.splitlines():
        try:
            row = json.loads(line)
        except ValueError:
            continue
        if isinstance(row, dict) and all(row.get(k) == v for k, v in expected.items()):
            return
    raise ValueError('Prior benchmark output did not reproduce: ' + filename)


def multiply(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a = ((a << 1) & 255) ^ (27 if a & 128 else 0)
        b >>= 1
    return result


def symbolic_product(constant, x):
    out = z3.BitVecVal(0, 8)
    while constant:
        if constant & 1:
            out = out ^ x
        x = z3.If((x & 128) == 0, x << 1, (x << 1) ^ 27)
        constant >>= 1
    return out


def prove_unique():
    x, y = z3.BitVecs('seed_difference_x seed_difference_y', 8)
    for i, j in PAIRS:
        solver = z3.Solver()
        solver.add((x ^ y) == 0, (symbolic_product(i + 1, x) ^ symbolic_product(j + 1, y)) == 0, z3.Or(x != 0, y != 0))
        check(solver.check() == z3.unsat, 'nonunique parity solution')
        for label in (i + 1, j + 1):
            if label not in checked_labels:
                for b in range(256):
                    expr = z3.substitute(symbolic_product(label, x), (x, z3.BitVecVal(b, 8)))
                    check(z3.simplify(expr).as_long() == multiply(b, label), 'field implementations disagree')
                checked_labels.add(label)


checked_labels = set()


def ntt(values, inverse=False):
    v = list(values)
    width, index = (1, 256) if inverse else (128, 0)
    while 1 <= width <= 128:
        for start in range(0, 256, 2 * width):
            index += -1 if inverse else 1
            z = -ZETAS[index] if inverse else ZETAS[index]
            for k in range(start, start + width):
                a, b = v[k], v[k + width]
                if inverse:
                    v[k], v[k + width] = (a + b) % Q, (z * (a - b)) % Q
                else:
                    v[k], v[k + width] = (a + z * b) % Q, (a - z * b) % Q
        width = width * 2 if inverse else width // 2
    return [(a * INV256) % Q for a in v] if inverse else v


def matrix_entry(rho, i, j):
    shake = hashlib.shake_128(rho + bytes([j, i]))
    length = 840
    while True:
        raw = shake.digest(length)
        v = [int.from_bytes(raw[k:k + 3], 'little') & 0x7fffff for k in range(0, length, 3)]
        accepted = [x for x in v if x < Q]
        if len(accepted) >= 256:
            return accepted[:256]
        length *= 2


def bits(values, width):
    v = 0
    for x in reversed(values):
        check(0 <= x < (1 << width), 'out-of-range coefficient')
        v = (v << width) | x
    return v.to_bytes(len(values) * width // 8, 'little')


def coefficient_record(sk):
    check(len(sk) == 2560, 'unexpected stock secret-key layout')
    v = int.from_bytes(sk[128:896], 'little')
    digits = [(v >> (3 * i)) & 7 for i in range(2048)]
    check(max(digits) <= 4, 'invalid eta digit')
    n = 0
    for digit in reversed(digits):
        n = 5 * n + digit
    return n.to_bytes(595, 'little')


def rebuild(rho, record, fingerprint):
    n = int.from_bytes(record, 'little')
    digits = []
    for _ in range(2048):
        n, digit = divmod(n, 5)
        digits.append(digit)
    check(n == 0, 'noncanonical coefficient record')
    polys = [[2 - x for x in digits[k:k + 256]] for k in range(0, 2048, 256)]
    transformed = [ntt(v) for v in polys[:4]]
    high, low = [], []
    for i in range(4):
        acc = [0] * 256
        for j in range(4):
            acc = [a + b * c for a, b, c in zip(acc, matrix_entry(rho, i, j), transformed[j])]
        for v, e in zip(ntt(acc, inverse=True), polys[4 + i]):
            t = (v + e) % Q
            h = (t + 4095) >> 13
            high.append(h)
            low.append(4096 - (t - (h << 13)))
    pk = rho + bits(high, 10)
    check(digest(pk) == fingerprint, 'reconstructed key disagrees with enrollment')
    sk = rho + os.urandom(32) + hashlib.shake_256(pk).digest(64) + bits(digits, 3) + bits(low, 13)
    return pk, sk


def parity(seeds):
    p, q = bytearray(32), bytearray(32)
    for slot, rho in seeds.items():
        for k, b in enumerate(rho):
            p[k] ^= b
            q[k] ^= multiply(b, slot + 1)
    return bytes(p + q)


def encode(rows, seeds, mode):
    aux = parity(seeds) if mode == 2 else b''.join(seeds[i] for i in SLOTS)
    body = MAGIC + bytes([mode]) + b''.join(bytes([i]) + rows[i][0] + rows[i][1] for i in SLOTS) + aux
    return body + digest(body)


def read_bundle(blob, inventory):
    body = blob[:-32]
    check(len(body) >= 5 and body[:4] == MAGIC and digest(body) == blob[-32:], 'damaged file')
    mode = body[4]
    check(mode in (0, 2), 'unknown layout')
    check(len(body) == 5 + 16 * 628 + (64 if mode == 2 else 512), 'invalid length')
    check(set(inventory).issubset(SLOTS), 'invalid inventory slot')
    rows = {}
    for i in SLOTS:
        pos = 5 + i * 628
        check(body[pos] == i, 'wrong slot order')
        rows[i] = body[pos + 1:pos + 596], body[pos + 596:pos + 628]
    for i, pk in inventory.items():
        check(len(pk) == 1312 and digest(pk) == rows[i][1], 'wrong external enrollment')
    aux = body[5 + 16 * 628:]
    if mode == 0:
        return rows, {i: aux[32 * i:32 * (i + 1)] for i in SLOTS}
    seeds = {i: pk[:32] for i, pk in inventory.items()}
    missing = sorted(set(SLOTS) - seeds.keys())
    check(len(missing) <= 2, 'more than two missing enrollments')
    residual = bytes(a ^ b for a, b in zip(aux, parity(seeds)))
    p, q = residual[:32], residual[32:]
    if len(missing) == 1:
        seeds[missing[0]] = p
    elif len(missing) == 2:
        i, j = missing
        factor = (i + 1) ^ (j + 1)
        inverse = next(v for v in range(1, 256) if multiply(v, factor) == 1)
        seeds[j] = bytes(multiply(inverse, b ^ multiply(i + 1, a)) for a, b in zip(p, q))
        seeds[i] = bytes(a ^ b for a, b in zip(p, seeds[j]))
    check(parity(seeds) == aux, 'parity mismatch')
    return rows, seeds


def expect_rejection(blob, inventory):
    try:
        read_bundle(blob, inventory)
    except ValueError:
        return
    raise AssertionError('invalid recovery accepted')


def fixtures():
    public, rows = {}, {}
    for i in SLOTS:
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            rows[i] = coefficient_record(signer.export_secret_key()), digest(pk)
            public[i] = pk
    seeds = {i: pk[:32] for i, pk in public.items()}
    full, coded = encode(rows, seeds, 0), encode(rows, seeds, 2)
    full_rows, full_seeds = read_bundle(full, {})
    for i in SLOTS:
        check(rebuild(full_seeds[i], *full_rows[i])[0] == public[i], 'standalone restore failed')
    checked = 0
    with oqs.Signature(ALG) as verifier:
        for loss in itertools.chain(((i,) for i in SLOTS), PAIRS):
            available = {i: pk for i, pk in public.items() if i not in loss}
            parsed, recovered = read_bundle(coded, available)
            for i in loss:
                pk, sk = rebuild(recovered[i], *parsed[i])
                check(pk == public[i], 'stock public-key mismatch')
                message = b'ME01 restore test' + bytes(loss) + bytes([i]) + os.urandom(32)
                with oqs.Signature(ALG, secret_key=sk) as signer:
                    signature = signer.sign(message)
                check(verifier.verify(message, signature, public[i]), 'stock verification failed')
                checked += 1
    expect_rejection(coded, {i: public[i] for i in SLOTS[3:]})
    expect_rejection(coded, {**public, 0: public[1]})
    expect_rejection(coded[:-1], public)
    check(checked == 256 and len(full) - len(coded) == 448, 'recovery or byte-count regression')
    return dict(standalone_B=len(full), parity_layout_B=len(coded), saved_B=len(full) - len(coded), stock_signatures=checked)


def check_public_files():
    releases = ROOT / 'specs/releases'
    manifest = (releases / 'SHA256SUMS.txt').read_text()
    files = {}
    for line in manifest.splitlines():
        name = re.search(r'Sitoshi-PQ-BTC-v[0-9.]+\.pdf', line)
        sha = re.search(r'\b[0-9a-fA-F]{64}\b', line)
        if name or sha:
            check(name and sha and name[0] not in files, 'invalid release manifest row')
            files[name[0]] = sha[0].lower()
    check(files and set(files) == {f.name for f in releases.glob('Sitoshi-PQ-BTC-v*.pdf')}, 'release inventory mismatch')
    for name, sha in files.items():
        check(digest((releases / name).read_bytes()).hex() == sha, 'public PDF hash mismatch: ' + name)
    return len(files)


def archive(result):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    marker = '// release-mldsa44-two-missing-enrollments-v1'
    section = f'''\n\n{marker}
== Recovering two missing ML-DSA-44 enrollments

Turn 2707 verified 32 signatures after restoring imported keys from 628-byte records with the complete enrolled public keys available. A separate wallet experiment grouped 16 imported keys. Each confidential row held its slot number, 595 bytes of coefficients and the SHA-256 digest of its enrolled public key. Two 32-byte parity words covered the public seeds in slot order. Each file also included a five-byte header and a 32-byte checksum.

The parity file occupied {result['parity_layout_B']:,} bytes. Storing all 16 seeds in the same layout occupied {result['standalone_B']:,} bytes. The latter file recovered every public key with an empty external inventory. The parity file required the private backup and at least 14 correct external enrollments. Its {result['saved_B']}-byte saving counts backup storage only. Wallets must protect and authenticate the secret backup separately. The file checksum detects accidental corruption.

Z3 proved uniqueness of the two missing seed bytes in every byte position for all 120 slot pairs. The implementation restored spending authority for each of 16 single losses and all 120 double losses. Stock ML-DSA-44 verified {result['stock_signatures']} fresh signatures under the original public keys. This experimental layout uses its own framing. Device memory, signing leakage and the R6.5 block CPU comparison remain open.
'''
    before = draft.read_bytes()
    if marker.encode() in before:
        check(section.strip().encode() in before, 'archival entry differs from replay')
        return 'already archived'
    with tempfile.TemporaryDirectory(dir=draft.parent) as folder:
        pdf = Path(folder) / 'check.pdf'
        with tempfile.NamedTemporaryFile(dir=draft.parent, prefix='.two-enrollments-', suffix='.typ', delete=False) as f:
            pending = Path(f.name)
        try:
            pending.write_bytes(before + section.encode())
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(pending), str(pdf)], cwd=ROOT, check=True)
            check(pdf.stat().st_size > 0 and draft.read_bytes() == before, 'empty compile or concurrent draft update')
            pending.chmod(draft.stat().st_mode & 0o777)
            os.replace(pending, draft)
        finally:
            pending.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    replay('release_mldsa44_enrolled_public_seed_restore_z3.py', {'status': 'passed', 'record_B': 628, 'imported_keys': 16, 'stock_verified_signatures': 32})
    replay('release_bip32_sha512_round_sum_z3.py', {'status': 'passed', 'ANDs_saved': 48987, 'depth_change': 2})
    prove_unique()
    result = fixtures()
    result.update(status='passed', unique_pairs=len(PAIRS), public_PDF_hashes_checked=check_public_files(), T2707_reproduced=True, T2700_reproduced=True)
    if args.archive:
        result['archive'] = archive(result)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()

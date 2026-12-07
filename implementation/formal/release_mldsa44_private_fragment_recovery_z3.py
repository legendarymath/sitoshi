"""Recover synthetic imported ML-DSA-44 keys after losing two private fragments.

The wallet retains an authentic 32-byte manifest digest. The manifest and surviving
fragments must be available. Data fragments contain spending secrets and require
confidential storage. This is erasure coding, not threshold custody. No key or
fragment from the experiment is written to disk. Run with --archive to update Typst.
"""
import argparse
import fcntl
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import secrets
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
ALG = 'ML-DSA-44'
Q = 8380417
N = 256
ZETAS = [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(N)]
TITLE = 'Recovery after loss of two private ML-DSA-44 backup fragments'
DOMAIN = b'Sitoshi/ML-DSA-44/backup-fragment/v1\x00'
COLS = [(1, i) for i in range(1, 17)] + [(1, 0), (0, 1)]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay_baseline():
    script = Path(__file__).with_name('release_mldsa44_two_missing_enrollments_z3.py')
    result = subprocess.run([sys.executable, str(script)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, check=True)
    for line in reversed(result.stdout.splitlines()):
        try:
            row = json.loads(line)
        except ValueError:
            continue
        expected = {'status': 'passed', 'unique_pairs': 120, 'stock_signatures': 256,
                    'parity_layout_B': 10149, 'standalone_B': 10597,
                    'T2700_reproduced': True, 'T2707_reproduced': True}
        if isinstance(row, dict) and all(row.get(k) == v for k, v in expected.items()):
            return
    raise ValueError('T2711 did not reproduce its published receipt')


def pack(values, bits):
    values = list(values)
    require(all(0 <= v < 1 << bits for v in values), 'coefficient range')
    word = sum(v << (bits * i) for i, v in enumerate(values))
    return word.to_bytes((len(values) * bits + 7) // 8, 'little')


def digits3(raw):
    word = int.from_bytes(raw, 'little')
    return [(word >> (3 * i)) & 7 for i in range(2048)]


def encode_record(pk, sk, keep_seed):
    require(len(pk) == 1312 and len(sk) == 2560 and pk[:32] == sk[:32], 'key format')
    digits = digits3(sk[128:896])
    require(max(digits) <= 4, 'invalid eta encoding')
    rank = 0
    for d in reversed(digits):
        rank = 5 * rank + d
    compact = sk[:32] + rank.to_bytes(595, 'little')
    return compact + (sk[32:64] if keep_seed else b'')


def transform(poly, inverse=False):
    out = poly.copy()
    cursor = 256 if inverse else 0
    widths = (1, 2, 4, 8, 16, 32, 64, 128) if inverse else (128, 64, 32, 16, 8, 4, 2, 1)
    for width in widths:
        for start in range(0, N, 2 * width):
            cursor += -1 if inverse else 1
            zeta = ZETAS[cursor]
            for j in range(start, start + width):
                a, b = out[j], out[j + width]
                if inverse:
                    out[j], out[j + width] = (a + b) % Q, (zeta * (b - a)) % Q
                else:
                    t = zeta * b
                    out[j], out[j + width] = (a + t) % Q, (a - t) % Q
    if inverse:
        scale = pow(N, -1, Q)
        return [scale * x % Q for x in out]
    return out


def matrix_entry(rho, row, col):
    xof = hashlib.shake_128(rho + bytes((col, row)))
    size = 840
    while True:
        data = xof.digest(size)
        coeffs = [int.from_bytes(data[i:i + 3], 'little') & 0x7fffff
                  for i in range(0, size, 3)]
        accepted = [x for x in coeffs if x < Q]
        if len(accepted) >= N:
            return accepted[:N]
        size *= 2


def restore_record(raw, keep_seed):
    require(len(raw) == (659 if keep_seed else 627), 'record width')
    rho = raw[:32]
    rank = int.from_bytes(raw[32:627], 'little')
    digits = []
    for _ in range(2048):
        rank, digit = divmod(rank, 5)
        digits.append(digit)
    require(rank == 0, 'noncanonical coefficient rank')
    polynomials = [[2 - d for d in digits[i:i + N]] for i in range(0, 2048, N)]
    s1_hat = [transform(poly) for poly in polynomials[:4]]
    hi, low_encoding = [], []
    for row in range(4):
        acc = [0] * N
        for col in range(4):
            entry = matrix_entry(rho, row, col)
            acc = [(x + a * s) % Q for x, a, s in zip(acc, entry, s1_hat[col])]
        for x, s2 in zip(transform(acc, inverse=True), polynomials[4 + row]):
            t = (x + s2) % Q
            high = (t + 4095) >> 13
            hi.append(high)
            low_encoding.append(4096 - (t - (high << 13)))
    pk = rho + pack(hi, 10)
    signing_seed = raw[627:] if keep_seed else secrets.token_bytes(32)
    sk = rho + signing_seed + hashlib.shake_256(pk).digest(64) + pack(digits, 3) + pack(low_encoding, 13)
    return pk, sk


def field_product(a, b):
    result = 0
    while a:
        if a & 1:
            result ^= b
        a >>= 1
        b = ((b << 1) & 255) ^ (0x1b if b & 128 else 0)
    return result


TABLE = [bytes(field_product(c, b) for b in range(256)) for c in range(256)]
INV = [0] + [TABLE[c].index(1) for c in range(1, 256)]


def xor(a, b):
    require(len(a) == len(b), 'unequal column widths')
    return (int.from_bytes(a, 'little') ^ int.from_bytes(b, 'little')).to_bytes(len(a), 'little')


def linear(a, x, b, y):
    return xor(x.translate(TABLE[a]), y.translate(TABLE[b]))


def syndrome(parts, width):
    left = right = bytes(width)
    for part, (a, b) in zip(parts, COLS):
        if part is not None:
            left = xor(left, part.translate(TABLE[a]))
            right = xor(right, part.translate(TABLE[b]))
    return left, right


def digest(fragment):
    return hashlib.sha256(DOMAIN + fragment).digest()


def make_backup(records, keep_seed):
    width = 659 if keep_seed else 627
    require(len(records) == 16 and all(len(r) == width for r in records), 'wallet shape')
    p, q = syndrome(records, width)
    fragments = [bytes([i]) + raw for i, raw in enumerate([*records, p, q])]
    manifest = b'SMR1' + bytes([int(keep_seed)]) + b''.join(map(digest, fragments))
    return fragments, manifest, hashlib.sha256(manifest).digest()


def recover(fragments, manifest, pin):
    require(hashlib.sha256(manifest).digest() == pin, 'wrong manifest digest')
    require(len(manifest) == 581 and manifest[:4] == b'SMR1' and manifest[4] in (0, 1), 'manifest format')
    require(len(fragments) == len(COLS), 'slot count')
    width = 659 if manifest[4] else 627
    hashes = [manifest[i:i + 32] for i in range(5, len(manifest), 32)]
    parts = []
    for i, raw in enumerate(fragments):
        valid = (raw is not None and len(raw) == width + 1 and raw[0] == i and digest(raw) == hashes[i])
        parts.append(raw[1:] if valid else None)
    missing = [i for i, p in enumerate(parts) if p is None]
    require(len(missing) <= 2, 'more than two missing or damaged fragments')
    left, right = syndrome(parts, width)
    if len(missing) == 1:
        i = missing[0]
        a, b = COLS[i]
        parts[i] = left.translate(TABLE[INV[a]]) if a else right.translate(TABLE[INV[b]])
    elif len(missing) == 2:
        i, j = missing
        a, b = COLS[i]
        c, d = COLS[j]
        det = TABLE[a][d] ^ TABLE[b][c]
        require(det != 0, 'singular erasure pair')
        parts[i] = linear(d, left, c, right).translate(TABLE[INV[det]])
        parts[j] = linear(b, left, a, right).translate(TABLE[INV[det]])
    require(all(digest(bytes([i]) + p) == hashes[i] for i, p in enumerate(parts)), 'rebuilt digest')
    require(syndrome(parts, width) == (bytes(width), bytes(width)), 'parity mismatch')
    return parts[:16]


def symbolic_product(c, value):
    acc = z3.BitVecVal(0, 8)
    while c:
        if c & 1:
            acc = acc ^ value
        c >>= 1
        value = (value << 1) ^ z3.If(z3.Extract(7, 7, value) == 1,
                                      z3.BitVecVal(0x1b, 8), z3.BitVecVal(0, 8))
    return acc


def prove_pair(i, j):
    a, b = COLS[i]
    c, d = COLS[j]
    x, y = z3.BitVecs('delta_x delta_y', 8)
    s = z3.SolverFor('QF_BV')
    s.add(z3.Or(x != 0, y != 0), symbolic_product(a, x) == symbolic_product(c, y),
          symbolic_product(b, x) == symbolic_product(d, y))
    require(s.check() == z3.unsat, f'nonunique byte recovery for {i},{j}')


def total_bytes(backup):
    fragments, manifest, pin = backup
    return sum(map(len, fragments)) + len(manifest) + len(pin)


def must_fail(fn, message):
    try:
        fn()
    except ValueError as e:
        require(str(e) == message, f'unexpected failure: {e}')
        return
    raise ValueError(f'accepted negative control: {message}')


def experiment():
    keys, compact, exact = [], [], []
    for _ in range(16):
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            sk = signer.export_secret_key()
        keys.append((pk, sk))
        exact.append(encode_record(pk, sk, True))
        compact.append(encode_record(pk, sk, False))
    baseline = make_backup(exact, True)
    candidate = make_backup(compact, False)
    require([restore_record(r, True) for r in recover(*baseline)] == keys, 'exact private-key control')
    fragments, manifest, pin = candidate
    checks = pairs = 0
    with oqs.Signature(ALG) as verifier:
        for i, j in itertools.combinations(range(18), 2):
            prove_pair(i, j)
            damaged = fragments.copy()
            damaged[i] = damaged[j] = None
            records = recover(damaged, manifest, pin)
            require(records == compact, 'private records differ')
            for slot in (i, j):
                if slot >= 16:
                    continue
                pk, sk = restore_record(records[slot], False)
                original_pk, original_sk = keys[slot]
                require(pk == original_pk and sk[:32] == original_sk[:32] and sk[64:] == original_sk[64:], 'restored key mismatch')
                msg = b'Sitoshi synthetic recovery test' + bytes([i, j, slot])
                with oqs.Signature(ALG, secret_key=sk) as signer:
                    sig = signer.sign(msg)
                require(verifier.verify(msg, sig, original_pk), 'stock verification')
                checks += 1
            pairs += 1
    for i in range(18):
        damaged = fragments.copy()
        damaged[i] = damaged[i][:-1] + bytes([damaged[i][-1] ^ 1])
        require(recover(damaged, manifest, pin) == compact, 'single damage repair')
    damaged[0] = None
    require(recover(damaged, manifest, pin) == compact, 'mixed loss and corruption')
    damaged[1] = None
    must_fail(lambda: recover(damaged, manifest, pin), 'more than two missing or damaged fragments')
    must_fail(lambda: recover(fragments, manifest, bytes([pin[0] ^ 1]) + pin[1:]), 'wrong manifest digest')
    must_fail(lambda: restore_record(bytes(32) + bytes([255]) * 595, False), 'noncanonical coefficient rank')
    require(pairs == 153 and checks == 272 and total_bytes(candidate) < total_bytes(baseline), 'publication gate')
    return {'two_fragment_losses': pairs, 'Z3_unique_pairs': pairs, 'stock_signatures': checks,
            'exact_private_key_controls': len(keys), 'single_corruptions_repaired': len(fragments),
            'authority_backup_B': total_bytes(candidate), 'exact_key_backup_B': total_bytes(baseline),
            'saved_B': total_bytes(baseline) - total_bytes(candidate), 'manifest_B': len(manifest),
            'external_digest_B': len(pin)}


def check_public_hashes():
    releases = ROOT / 'specs/releases'
    actual = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in releases.glob('*.pdf')}
    expected = {}
    for line in (releases / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        match = re.fullmatch(r'([0-9a-fA-F]{64})\s+\*?(.+?\.pdf)\s*', line)
        require(match is not None, 'unrecognized public checksum line')
        name = Path(match[2]).name
        require(name not in expected, 'duplicate checksum')
        expected[name] = match[1].lower()
    require(actual == expected and 'Sitoshi-PQ-BTC-v1.3.pdf' in actual, 'public PDF hash mismatch')
    return len(actual)


def archive(row):
    section = f'''\n\n== {TITLE}\n\nTurn 2711 reproduced a 10,149-byte backup for 16 imported keys when two public enrollments were missing and all private records survived. The private-fragment experiment assumes an authentic wallet-held manifest digest, an available manifest and access to any 16 of 18 confidential fragments. Each data fragment carries the public seed and the packed secret coefficients for one key. Two parity fragments protect those records. Anyone who obtains a data fragment can reconstruct its spending key.\n\nThe complete backup used {row['authority_backup_B']:,} bytes, including fragment indices, the {row['manifest_B']}-byte manifest and its {row['external_digest_B']}-byte digest. Preserving the original private signing seeds in the same layout used {row['exact_key_backup_B']:,} bytes. The smaller layout draws a fresh signing seed during restoration. Across {row['two_fragment_losses']} pairs of missing fragments, Z3 established unique recovery per byte column. Restored keys produced {row['stock_signatures']} fresh signatures accepted by stock ML-DSA-44 under the original public keys. The experiment measured storage and functional recovery on synthetic keys. Device leakage and physical backup handling remain open.\n'''
    fd = os.open(DRAFT.parent, os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        before = DRAFT.read_bytes()
        if section.encode() in before:
            return 'already archived'
        require(('== ' + TITLE).encode() not in before, 'existing section differs')
        with tempfile.TemporaryDirectory(prefix='.private-fragments-', dir=DRAFT.parent) as tmp:
            source = Path(tmp) / 'candidate.typ'
            source.write_bytes(before + section.encode())
            with tempfile.NamedTemporaryFile(prefix='.private-fragments-', suffix='.typ', dir=DRAFT.parent, delete=False) as out:
                adjacent = Path(out.name)
            try:
                os.replace(source, adjacent)
                adjacent.chmod(DRAFT.stat().st_mode & 0o777)
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(adjacent), str(Path(tmp) / 'preview.pdf')], cwd=ROOT, check=True)
                require(DRAFT.read_bytes() == before, 'archival draft changed during compilation')
                os.replace(adjacent, DRAFT)
            finally:
                adjacent.unlink(missing_ok=True)
        return 'compiled and archived'
    finally:
        os.close(fd)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    replay_baseline()
    row = experiment()
    row['T2711_reproduced'] = True
    row['public_PDF_hashes_checked'] = check_public_hashes()
    row['archive'] = archive(row) if args.archive else 'verification only'
    print(json.dumps({'status': 'passed', **row}, sort_keys=True))


if __name__ == '__main__':
    main()

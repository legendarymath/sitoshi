import hashlib
import hmac
import json
import os
import secrets
import subprocess
import tempfile
from pathlib import Path

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
TITLE = 'Independent polynomial reads in an imported ML-DSA-44 backup'
DOMAIN = b'Sitoshi research ML-DSA-44 polynomial backup v1\x00'
PREFIX = b'\x01'
Q = 8380417
GROUPS = (31,) * 8 + (8,)
POLY_BITS = 595
POLYS = 8
PAYLOAD_BYTES = 659


def require(condition, message):
    if not condition:
        raise ValueError(message)


def width(digits):
    return (5 ** digits - 1).bit_length()


def unsat(*constraints):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*constraints)
    require(solver.check() == z3.unsat, 'packing lemma failed or timed out')


def prove_layout():
    require(sum(GROUPS) == 256 and sum(map(width, GROUPS)) == POLY_BITS, 'layout')
    require(2 ** 594 < 5 ** 256 <= 2 ** 595, 'polynomial alphabet bound')
    require(2 ** (594 * 8) < 5 ** 2048 <= 2 ** (595 * 8), 'byte minimum')
    # Allow even fractional group counts. Infeasibility also covers integer counts.
    counts = [z3.Real(f'count_{d}') for d in range(1, 31)]
    digits = z3.Sum([d * count for d, count in enumerate(counts, 1)])
    bits = z3.Sum([width(d) * count for d, count in enumerate(counts, 1)])
    unsat(*[count >= 0 for count in counts], digits == 256, bits <= 597)
    require(85 * width(3) + width(1) == 598, 'short-group witness')
    index = z3.Int('polynomial_index')
    first = index * POLY_BITS / 8
    end = ((index + 1) * POLY_BITS + 7) / 8
    unsat(index >= 0, index < POLYS,
          z3.Or(first < 0, end > 595, end - first < 75, end - first > 76))
    spans = [((i + 1) * POLY_BITS + 7) // 8 - (i * POLY_BITS) // 8 for i in range(POLYS)]
    require(set(spans) == {75, 76}, 'byte spans must both be attainable')
    return spans


def unpack_fixed(raw, bits, count):
    require(len(raw) * 8 == bits * count, 'fixed field size')
    word = int.from_bytes(raw, 'little')
    return [(word >> (bits * i)) & ((1 << bits) - 1) for i in range(count)]


def pack_fixed(values, bits):
    require(all(0 <= v < 1 << bits for v in values), 'fixed field range')
    word = sum(v << (bits * i) for i, v in enumerate(values))
    return word.to_bytes((len(values) * bits + 7) // 8, 'little')


def encode_body(secret):
    require(len(secret) == 2560, 'expanded key length')
    out = bytearray(secret[:64])
    carry = occupied = 0
    for i in range(POLYS):
        start = 128 + 96 * i
        digits = unpack_fixed(secret[start:start + 96], 3, 256)
        require(max(digits) <= 4, 'noncanonical eta encoding')
        pos = 0
        for size in GROUPS:
            rank = 0
            for digit in reversed(digits[pos:pos + size]):
                rank = 5 * rank + digit
            carry |= rank << occupied
            occupied += width(size)
            while occupied >= 8:
                out.append(carry & 255)
                carry >>= 8
                occupied -= 8
            pos += size
    require(occupied == 0 and len(out) == PAYLOAD_BYTES, 'encoded payload length')
    return bytes(out)


def read_poly(payload, i):
    require(len(payload) == PAYLOAD_BYTES and 0 <= i < POLYS, 'polynomial address')
    cursor = 64 * 8 + i * POLY_BITS
    digits = []
    for size in GROUPS:
        bits = width(size)
        window = payload[cursor // 8:(cursor + bits + 7) // 8]
        rank = (int.from_bytes(window, 'little') >> (cursor % 8)) & ((1 << bits) - 1)
        require(rank < 5 ** size, 'unused group code')
        for _ in range(size):
            rank, digit = divmod(rank, 5)
            digits.append(digit)
        cursor += bits
    return digits


def seal(body, mac_key):
    framed = PREFIX + body
    return framed + hmac.digest(mac_key, DOMAIN + framed, 'sha256')


def open_record(record, mac_key):
    require(len(record) == 692 and record[:1] == PREFIX, 'record framing')
    framed, tag = record[:-32], record[-32:]
    require(hmac.compare_digest(tag, hmac.digest(mac_key, DOMAIN + framed, 'sha256')), 'record MAC')
    return framed[1:]


# FIPS 204 ExpandA samples directly in the NTT domain. Regenerate t0, t1 and tr
# from rho and the decoded secret coefficients without retaining the enrolled sk.
ZETAS = [pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(256)]


def transform(values, inverse=False):
    a = list(values)
    k = 256 if inverse else 0
    lengths = [1, 2, 4, 8, 16, 32, 64, 128]
    for length in (lengths if inverse else reversed(lengths)):
        for start in range(0, 256, 2 * length):
            k += -1 if inverse else 1
            zeta = ZETAS[k]
            for j in range(start, start + length):
                x, y = a[j], a[j + length]
                if inverse:
                    a[j], a[j + length] = (x + y) % Q, (zeta * (y - x)) % Q
                else:
                    a[j], a[j + length] = (x + zeta * y) % Q, (x - zeta * y) % Q
    if inverse:
        scale = pow(256, -1, Q)
        return [x * scale % Q for x in a]
    return a


def matrix_entry(rho, row, col):
    stream = hashlib.shake_128(rho + bytes((col, row)))
    length = 840
    pos = 0
    values = []
    while len(values) < 256:
        raw = stream.digest(length)
        while pos + 3 <= length and len(values) < 256:
            sample = int.from_bytes(raw[pos:pos + 3], 'little') & 0x7fffff
            pos += 3
            if sample < Q:
                values.append(sample)
        length *= 2
    return values


def restore(record, mac_key, enrolled_pk):
    payload = open_record(record, mac_key)
    rho = payload[:32]
    digits = [read_poly(payload, i) for i in range(POLYS)]
    s1 = [transform([2 - d for d in p]) for p in digits[:4]]
    high, low = bytearray(), bytearray()
    for row in range(4):
        acc = [0] * 256
        for col in range(4):
            a = matrix_entry(rho, row, col)
            acc = [(x + y * z) % Q for x, y, z in zip(acc, a, s1[col])]
        t = [(x + 2 - d) % Q for x, d in zip(transform(acc, True), digits[4 + row])]
        t1 = [(x + 4095) >> 13 for x in t]
        high.extend(pack_fixed(t1, 10))
        low.extend(pack_fixed([4096 - (x - (y << 13)) for x, y in zip(t, t1)], 13))
    pk = rho + bytes(high)
    require(hmac.compare_digest(pk, enrolled_pk), 'enrolled public key mismatch')
    tr = hashlib.shake_256(pk).digest(64)
    return payload[:64] + tr + b''.join(pack_fixed(p, 3) for p in digits) + bytes(low)


def rejects(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise AssertionError('invalid record accepted')


def verify_keys():
    reads = signs = 0
    for i in range(16):
        with oqs.Signature('ML-DSA-44') as source:
            pk = source.generate_keypair()
            original = source.export_secret_key()
        key = secrets.token_bytes(32)
        body = encode_body(original)
        record = seal(body, key)
        authenticated = open_record(record, key)
        for j in (7, 0, 5, 2, 6, 1, 4, 3):
            start = 128 + j * 96
            require(pack_fixed(read_poly(authenticated, j), 3) == original[start:start + 96], 'addressed read mismatch')
            reads += 1
        rebuilt = restore(record, key, pk)
        require(hmac.compare_digest(original, rebuilt), 'full key mismatch')
        msg = secrets.token_bytes(32)
        with oqs.Signature('ML-DSA-44', secret_key=rebuilt) as signer, oqs.Signature('ML-DSA-44') as verifier:
            sig = signer.sign(msg)
            require(verifier.verify(msg, sig, pk), 'fresh signature failed')
            signs += 1
        if i == 0:
            rejects(open_record, record[:-1] + bytes([record[-1] ^ 1]), key)
            rejects(restore, record, key, bytes([pk[0] ^ 1]) + pk[1:])
            for offset, count in ((0, 31), (8 * 72, 8)):
                bits = width(count)
                word = int.from_bytes(body[64:], 'little')
                mask = ((1 << bits) - 1) << offset
                word = (word & ~mask) | ((5 ** count) << offset)
                malformed = body[:64] + word.to_bytes(595, 'little')
                rejects(restore, seal(malformed, key), key, pk)
    return reads, signs


def check_public_archive():
    expected = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if line.strip():
            digest, path = line.split(maxsplit=1)
            name = Path(path.strip().lstrip('*')).name
            require(name not in expected, 'duplicate manifest entry')
            expected[name] = digest.lower()
    require(set(expected) == {p.name for p in RELEASES.glob('*.pdf')}, 'public manifest coverage')
    require('Sitoshi-PQ-BTC-v1.3.pdf' in expected, 'missing v1.3')
    for name, digest in expected.items():
        require(hashlib.sha256((RELEASES / name).read_bytes()).hexdigest() == digest, 'public checksum ' + name)
    return len(expected)


def archive():
    section = ('\n\n== ' + TITLE + '\n\n'
        'A wallet keeping an imported ML-DSA-44 key can address any of its eight short secret polynomials after authenticating the complete backup. The tested payload uses 64 bytes for the two retained seed fields and 595 bytes for the coefficients. Within each polynomial, eight 72-bit fields hold 31 base-five digits apiece. A final 19-bit field holds the last eight digits. An indexed read touches 75 or 76 coefficient bytes. Fields can share a boundary byte. The complete record occupies 692 bytes with a one-byte version and a 32-byte HMAC. The MAC key and enrolled public key are stored separately. The record contains signing secrets and requires confidential storage.\n\n'
        'For the full alphabet of 256 base-five digits, a fixed-width polynomial index requires at least 595 bits. In a layout assigning an independent fixed-width binary field to each group, limiting every group to 30 digits raises the minimum to 598 bits per polynomial. This bound applies to that packing rule. The 31-digit layout restored all 2,560 secret-key bytes for each of 16 stock keys, recovered all 128 individually addressed polynomials, and produced 16 fresh signatures verified by liboqs. This is a wallet storage result. Physical signer timing and side-channel behavior remain open.\n')
    before = DRAFT.read_bytes()
    marker = ('== ' + TITLE + '\n').encode()
    if marker in before:
        require(before.count(marker) == 1 and section.strip().encode() in before, 'existing section differs')
        return 'already archived'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.poly-backup-', suffix='.typ', delete=False) as f:
        stage = Path(f.name)
    try:
        stage.write_bytes(before + section.encode())
        with tempfile.TemporaryDirectory() as scratch:
            pdf = Path(scratch) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(pdf)], check=True, cwd=ROOT)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compile')
        require(DRAFT.read_bytes() == before, 'archival draft changed during compile')
        os.chmod(stage, DRAFT.stat().st_mode & 0o777)
        os.replace(stage, DRAFT)
    finally:
        stage.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    spans = prove_layout()
    reads, signatures = verify_keys()
    require((reads, signatures) == (128, 16), 'incomplete key replay')
    public_pdfs = check_public_archive()
    outcome = archive()
    print(json.dumps(dict(status='passed', payload_B=659, authenticated_record_B=692,
        polynomial_bits=595, max_30_digits_min_bits=598, coefficient_read_spans_B=spans,
        individually_checked_polynomials=reads, exact_secret_keys=16, fresh_stock_verifications=signatures,
        public_pdfs_hash_checked=public_pdfs, archival_draft=outcome)))


if __name__ == '__main__':
    main()

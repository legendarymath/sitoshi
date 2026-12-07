import hashlib
import hmac
import json
import os
import subprocess
import sys
import tempfile
from bisect import bisect_right
from pathlib import Path

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
SCHEME = 'Falcon-padded-512'
N = 1024
LIMIT = 16822
STOCK = 0x59
COMPACT = 0xa1
SCALE_BITS = 20
POWER = 24
DOMAIN = b'Sitoshi/Falcon-backup/squared-norm/v1\x00'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def weight(value):
    # Smallest positive w with w^24 * 2^(value^2) >= 2^(20*24).
    target = 1 << (SCALE_BITS * POWER)
    low, high = 1, 1 << SCALE_BITS
    while low < high:
        mid = (low + high) // 2
        if (mid ** POWER << (value * value)) >= target:
            high = mid
        else:
            low = mid + 1
    return low


WEIGHTS = tuple(weight(x) for x in range(-31, 32))
EDGES = [0]
for frequency in WEIGHTS:
    EDGES.append(EDGES[-1] + frequency)
TOTAL = EDGES[-1]
# For squared norm S, product(w)^24 >= 2^(20*24*N-S).
# Pick B so every qualifying final interval is at least 2^-B wide.
TOTAL_POWER = TOTAL ** (POWER * N)
LOG_CEIL = (TOTAL_POWER - 1).bit_length()
BITS = (LOG_CEIL + LIMIT + POWER - 1) // POWER - SCALE_BITS * N
FIELD_BYTES = (BITS + 7) // 8
GRID = 1 << BITS


def seal(raw):
    return hashlib.sha256(DOMAIN + raw).digest()


def stock_parts(raw):
    require(len(raw) == 1281 and raw[0] == STOCK, 'stock key framing')
    packed = int.from_bytes(raw[1:769], 'big')
    digits = [(packed >> (6 * i)) & 63 for i in reversed(range(N))]
    require(32 not in digits and 128 not in raw[769:], 'forbidden signed minimum')
    return [v if v < 32 else v - 64 for v in digits], raw[769:]


def stock_bytes(values, tail):
    require(len(values) == N and len(tail) == 512, 'stock component length')
    packed = 0
    for value in values:
        require(-31 <= value <= 31, 'coefficient outside stock alphabet')
        packed = (packed << 6) | (value & 63)
    return bytes([STOCK]) + packed.to_bytes(768, 'big') + tail


def encode(raw):
    values, tail = stock_parts(raw)
    if sum(x * x for x in values) > LIMIT:
        return raw
    lower, width, denominator = 0, 1, 1
    for value in values:
        digit = value + 31
        lower = lower * TOTAL + width * EDGES[digit]
        width *= WEIGHTS[digit]
        denominator *= TOTAL
    require(width * GRID >= denominator, 'global width bound failed')
    point = (lower * GRID + denominator - 1) // denominator
    require(lower * GRID <= point * denominator < (lower + width) * GRID, 'grid point outside interval')
    return bytes([COMPACT]) + point.to_bytes(FIELD_BYTES, 'big') + tail


def unpack_compact(record):
    require(len(record) == 1 + FIELD_BYTES + 512, 'compact record length')
    numerator = int.from_bytes(record[1:1 + FIELD_BYTES], 'big')
    require(numerator < GRID, 'unused high bits')
    denominator = GRID
    values = []
    for _ in range(N):
        scaled = numerator * TOTAL
        slot = scaled // denominator
        digit = bisect_right(EDGES, slot) - 1
        require(0 <= digit < len(WEIGHTS), 'arithmetic digit')
        values.append(digit - 31)
        numerator = scaled - EDGES[digit] * denominator
        denominator *= WEIGHTS[digit]
    return stock_bytes(values, record[-512:])


def restore(record, trusted_digest):
    require(bool(record), 'empty record')
    if record[0] == COMPACT:
        raw = unpack_compact(record)
    else:
        require(record[0] == STOCK and len(record) == 1281, 'fallback framing')
        raw = record
    require(hmac.compare_digest(seal(raw), trusted_digest), 'enrollment digest mismatch')
    require(encode(raw) == record, 'noncanonical backup')
    return raw


def formal_checks():
    for value, size in zip(range(-31, 32), WEIGHTS):
        shift = value * value
        target = 1 << (SCALE_BITS * POWER)
        require(((size - 1) ** POWER << shift) < target <= (size ** POWER << shift), 'weight rounding')
    exponent = POWER * (BITS + SCALE_BITS * N) - LIMIT
    require((1 << (exponent - POWER)) < TOTAL_POWER <= (1 << exponent), 'global grid bound')

    lower, width, divisor, multiple = z3.Ints('lower width divisor multiple')
    grid = z3.Solver()
    # multiple is the least grid multiple >= lower, in scaled integer units.
    grid.add(divisor > 0, width >= divisor, multiple >= lower, multiple - lower < divisor)
    grid.add(multiple >= lower + width)
    require(grid.check() == z3.unsat, 'closed-left/open-right interval lemma')
    a, b, offset = z3.Ints('digit_start digit_end scaled_offset')
    decode = z3.Solver()
    decode.add(divisor > 0, a >= 0, b > a, offset >= a * divisor, offset < b * divisor)
    # Express the quotient with Euclidean remainder and a putative wrong digit.
    quotient, remainder = z3.Ints('quotient remainder')
    decode.add(offset == quotient * divisor + remainder, remainder >= 0, remainder < divisor)
    decode.add(z3.Or(quotient < a, quotient >= b))
    require(decode.check() == z3.unsat, 'arithmetic symbol selection lemma')
    control = z3.Solver()
    control.add(lower == 1, divisor == 2, width == 1, multiple == 2, multiple >= lower + width)
    require(control.check() == z3.sat, 'short interval control')

    # Exact conversion of T2543 stock median and paired byte-guard delta to a common denominator.
    from fractions import Fraction
    stock = Fraction('37680.603515625')
    delta = Fraction('2294.537109375')
    price = 1628 * (stock + delta) / stock
    for candidate, expected in [(1728, z3.unsat), (1727, z3.sat)]:
        solver = z3.Solver()
        charge = z3.Int('falcon_charge')
        solver.add(charge == candidate, charge * price.denominator < price.numerator)
        require(solver.check() == expected, 'G1 price replay')


def boundary_controls():
    prefix = [-31, 31] * 8 + [31, -22, 1]
    for extra, tag in [(0, COMPACT), (1, STOCK)]:
        values = prefix + [extra] + [0] * (N - len(prefix) - 1)
        require(sum(x * x for x in values) == LIMIT + extra, 'boundary fixture')
        raw = stock_bytes(values, bytes(512))
        record = encode(raw)
        require(record[0] == tag and restore(record, seal(raw)) == raw, 'boundary round trip')


def rejects(record, digest):
    try:
        restore(record, digest)
    except ValueError:
        return True
    return False


def payment_panel():
    public_keys = set()
    norms = []
    edits = 0
    sizes = set()
    for index in range(16):
        with oqs.Signature(SCHEME) as enrolled:
            public_key = enrolled.generate_keypair()
            raw = bytes(enrolled.export_secret_key())
        public_keys.add(bytes(public_key))
        values, _ = stock_parts(raw)
        norms.append(sum(x * x for x in values))
        digest = seal(raw)
        record = encode(raw)
        recovered = restore(record, digest)
        require(record[0] == COMPACT and recovered == raw, 'fresh exact compact restore')
        sizes.add(len(record) + len(digest))
        payment = hashlib.sha256(b'Sitoshi/Falcon/payment-fixture' + index.to_bytes(4, 'big') + public_key).digest()
        changed = bytes([payment[0] ^ 1]) + payment[1:]
        with oqs.Signature(SCHEME, secret_key=recovered) as signer:
            signature = signer.sign(payment)
        with oqs.Signature(SCHEME) as verifier:
            require(verifier.verify(payment, signature, public_key), 'restored payment signature')
            require(not verifier.verify(changed, signature, public_key), 'changed digest accepted')
        bad_field = bytearray(record)
        bad_field[FIELD_BYTES] ^= 1
        bad_tail = record[:-1] + bytes([record[-1] ^ 1])
        wrong_digest = bytes([digest[0] ^ 1]) + digest[1:]
        for body, anchor in [(bytes(bad_field), digest), (bad_tail, digest), (record[:-1], digest), (record, wrong_digest)]:
            require(rejects(body, anchor), 'edited backup accepted')
            edits += 1
    require(len(public_keys) == 16 and len(sizes) == 1, 'distinct enrollments and fixed storage')
    size = sizes.pop()
    require(size <= 1068 and size == 1 + FIELD_BYTES + 512 + 32, 'standalone storage target')
    return dict(fresh_keys=len(public_keys), exact_restores=len(norms), valid_signatures=len(norms), changed_digest_rejections=len(norms), backup_control_rejections=edits, min_squared_norm=min(norms), max_squared_norm=max(norms), compact_with_digest_B=size, fallback_with_digest_B=1281 + 32, saved_vs_T2551_B=1137 - size)


def archive(panel):
    marker = '== Falcon signing-key backup using a squared-norm bound'
    section = f'''{marker}

For Falcon-padded-512, the wallet encodes the first two secret polynomials together when the sum of their 1,024 squared coefficients is at most {LIMIT:,}. An integer interval calculation bounds the coefficient field at {FIELD_BYTES} bytes. A one-byte format tag, 512 remaining secret-key bytes and a separately trusted 32-byte digest of the enrolled signing key bring the total to {panel['compact_with_digest_B']} bytes. This saves {panel['saved_vs_T2551_B']} bytes against the 1,137-byte backup verified at Turn 2551. Above the cutoff the wallet retains the intact key and digest, totaling 1,313 bytes.

The release replay restored all 16 fresh stock keys byte for byte. All 16 restored keys signed the intended test digest under their original public keys. Verification rejected all 16 changed digests, and the restore gate rejected all {panel['backup_control_rejections']} edited records or anchors. Synthetic coefficient vectors exercise both sides of the cutoff. The receipt measures persistent backup bytes. Device peak RAM and restore latency remain unmeasured. The digest requires an authenticated enrollment copy, and the backup requires secret storage.

For SIT-BIP-0002, Turn 2550 supersedes the Falcon price used in the Turn 2546 comparison. The explicit canonical encoding check brings Falcon to 1,728 WU. FE-1 retains its 1,817 WU charge. The R6.5 veto remains open pending physical CPU reports.
'''
    before = DRAFT.read_bytes()
    source = before.decode('utf-8')
    if marker in source:
        require(source.count(marker) == 1 and section in source, 'existing archival section differs')
        return 'already archived'
    stage = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.squared-norm-', suffix='.typ', delete=False) as file:
            stage = Path(file.name)
            file.write(before + b'\n\n' + section.encode('utf-8'))
        with tempfile.TemporaryDirectory() as temp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(Path(temp) / 'draft.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == before, 'archival source changed during preview')
        os.chmod(stage, DRAFT.stat().st_mode & 0o777)
        os.replace(stage, DRAFT)
    finally:
        if stage is not None:
            stage.unlink(missing_ok=True)
    return 'archived'


def main():
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'public v1.3 hash mismatch')
    formal_checks()
    boundary_controls()
    historical = ROOT / 'specs/drafts/sit_bip_0002_r6_6_f1_fe1_panel_intake.py'
    replay = subprocess.run([sys.executable, str(historical)], cwd=ROOT, check=True, capture_output=True, text=True)
    require(any('PASS:' in line and 'F1_FE1_PANEL_INTAKE_FROZEN' in line and '20/20 checks' in line for line in replay.stdout.splitlines()), 'historical F1 intake replay')
    panel = payment_panel()
    result = dict(scheme=SCHEME, coefficient_count=N, squared_norm_limit=LIMIT, grid_bits=BITS, coefficient_field_B=FIELD_BYTES, storage_panel=panel, boundary_norms=[LIMIT, LIMIT + 1], g1_price_WU=1728, fe1_price_WU_from_T2550=1817, historical_F1_replay='20/20', public_v13_sha256=PUBLIC_SHA, draft=archive(panel))
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()

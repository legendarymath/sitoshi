"""Prove and exercise a bounded Falcon wallet archive. Run with --archive to update the private draft after verification."""
import argparse
from bisect import bisect_right
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
SYMBOLS = tuple(range(-31, 32))
COUNT = 1024
NORM_LIMIT = 16822
TOTAL = 1 << 24
FIELD_BYTES = 526
FIELD_BITS = 8 * FIELD_BYTES
RAW_TAG = 0x59
PACKED_TAG = 1
ALG = 'Falcon-padded-512'


def frequencies():
    # Pick the smallest positive integer f with f^23 * 2^(78+x^2) >= TOTAL^23.
    result = []
    for x in SYMBOLS:
        required = 1 << max(0, 24 * 23 - 78 - x * x)
        low, high = 1, TOTAL
        while low < high:
            middle = (low + high) // 2
            if middle ** 23 >= required:
                high = middle
            else:
                low = middle + 1
        result.append(low)
    assert sum(result) <= TOTAL
    result[SYMBOLS.index(0)] += TOTAL - sum(result)
    assert sum(result) == TOTAL
    return tuple(result)


FREQ = frequencies()
START = [0]
for frequency in FREQ:
    START.append(START[-1] + frequency)


def prove_width():
    for x, freq in zip(SYMBOLS, FREQ):
        assert (freq ** 23 << (78 + x * x)) >= TOTAL ** 23
    counts = [z3.Int('count_%d' % i) for i in range(len(SYMBOLS))]
    energy = z3.Sum([n * x * x for n, x in zip(counts, SYMBOLS)])
    cost = z3.Sum([n * (78 + x * x) for n, x in zip(counts, SYMBOLS)])
    solver = z3.Solver()
    solver.add(*[n >= 0 for n in counts], z3.Sum(counts) == COUNT, energy <= NORM_LIMIT)
    # Multiplying the exact symbol inequalities lower-bounds the final interval
    # width by 2^(-cost/23). Width >= one grid spacing suffices for half-open intervals.
    solver.add(cost > 23 * FIELD_BITS)
    assert solver.check() == z3.unsat
    return 'unsat'


def encode_field(values):
    if len(values) != COUNT or any(x < -31 or x > 31 for x in values):
        raise ValueError('coefficient alphabet or length')
    if sum(x * x for x in values) > NORM_LIMIT:
        raise ValueError('coefficient norm')
    lower, width = 0, 1
    for x in values:
        index = x + 31
        lower = lower * TOTAL + width * START[index]
        width *= FREQ[index]
    denominator = 1 << (24 * COUNT)
    lower <<= FIELD_BITS
    point = (lower + denominator - 1) // denominator
    assert lower <= point * denominator < lower + (width << FIELD_BITS)
    return point.to_bytes(FIELD_BYTES, 'big')


def decode_field(data):
    if len(data) != FIELD_BYTES:
        raise ValueError('field length')
    numerator = int.from_bytes(data, 'big')
    denominator = 1 << FIELD_BITS
    values = []
    for _ in range(COUNT):
        numerator *= TOTAL
        index = bisect_right(START, numerator // denominator) - 1
        values.append(SYMBOLS[index])
        numerator -= denominator * START[index]
        denominator *= FREQ[index]
    if encode_field(values) != data:
        raise ValueError('noncanonical field')
    return values


def raw_coefficients(raw):
    bits = int.from_bytes(raw[1:769], 'big')
    result = []
    for shift in range(6 * (COUNT - 1), -1, -6):
        word = (bits >> shift) & 63
        result.append(word if word < 32 else word - 64)
    return result


def pack_six(values):
    bits = 0
    for x in values:
        bits = (bits << 6) | (x & 63)
    return bits.to_bytes(768, 'big')


def archive(raw):
    if len(raw) != 1281 or raw[0] != RAW_TAG:
        raise ValueError('unexpected stock key format')
    values = raw_coefficients(raw)
    if -32 in values or sum(x * x for x in values) > NORM_LIMIT:
        return raw
    return bytes([PACKED_TAG]) + encode_field(values) + raw[769:]


def restore(record):
    if len(record) == 1281 and record[0] == RAW_TAG:
        return record
    if len(record) != 1039 or record[0] != PACKED_TAG:
        raise ValueError('archive framing')
    values = decode_field(record[1:1 + FIELD_BYTES])
    return bytes([RAW_TAG]) + pack_six(values) + record[1 + FIELD_BYTES:]


def test_boundaries():
    values = [-31, 31] * 8 + [-31, 22, 1]
    values += [0] * (COUNT - len(values))
    assert sum(x * x for x in values) == NORM_LIMIT
    assert decode_field(encode_field(values)) == values
    values[-1] = -1
    assert sum(x * x for x in values) == NORM_LIMIT + 1
    fallback = bytes([RAW_TAG]) + pack_six(values) + bytes(512)
    assert archive(fallback) == fallback == restore(fallback)


def wallet_panel():
    norms = []
    for i in range(8):
        with oqs.Signature(ALG) as enrolled:
            public = enrolled.generate_keypair()
            raw = bytes(enrolled.export_secret_key())
        record = archive(raw)
        assert len(record) == 1039 and record[-512:] == raw[-512:]
        restored = restore(record)
        assert restored == raw
        payment = hashlib.sha256(b'Sitoshi Falcon archive payment' + bytes([i])).digest()
        changed = bytes([payment[0] ^ 1]) + payment[1:]
        with oqs.Signature(ALG, secret_key=restored) as wallet:
            signature = wallet.sign(payment)
        with oqs.Signature(ALG) as verifier:
            assert verifier.verify(payment, signature, public)
            assert not verifier.verify(changed, signature, public)
        norms.append(sum(x * x for x in raw_coefficients(raw)))
    return norms


def check_sr1_baseline():
    script = ROOT / 'implementation/formal/release_sr1_opened_view_byte_budget_z3.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, capture_output=True, text=True, check=True)
    report = json.loads(run.stdout.strip().splitlines()[-1])
    assert report['status'] == 'PASS'
    assert report['turn_1655']['remaining_bytes'] == 49313
    assert report['checks']['recorded_residual_alone_fits_target'] == 'unsat'
    return report['turn_1655']['remaining_bytes']


NOTE = '''== Falcon wallet backup and SR-1 recovery evidence

The Falcon-padded-512 backup experiment restored eight fresh 1,281-byte signing keys byte for byte from 1,039-byte records. Stock liboqs verified all eight payment signatures under the enrolled public keys and rejected all eight changed payments. Each record contains a one-byte format tag, a 526-byte field for the first two secret polynomials, and the original 512 bytes for the third. Keeping the third polynomial verbatim saves 45 bytes against the 1,084-byte format tested in Turn 1656. Turn 1658 separately tested reconstructing that polynomial.

The 526-byte bound applies to 1,024 signed coefficients in the range −31 to 31 whose squares sum to at most 16,822. Exact integer frequency checks and a Z3 bound establish that each eligible sequence occupies an interval wide enough to encode. The wallet keeps the stock key when the eligibility check fails. Sizes cover the per-key payload inside an authenticated, encrypted backup. Signer RAM, physical leakage and FN-DSA conformance remain open.

For SIT-BIP-0501, the Turn 1663 Z3 replay confirms that the Turn 1655 transcript retains 49,313 bytes after removing all opened AND-gate data. Turn 1662 measured 21,651,692 bytes for the full account-digest circuit and 21,602,855 bytes for its account-chain-code slice at the hardened BIP-84 account path. The 48,837-byte saving applies to that paired experiment. A recovery verifier still needs to bind the proven derivation to the enrolled spending script and the intended payment. SR-1 remains under review.
'''


def update_draft():
    original = DRAFT.read_bytes()
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    note = NOTE.encode('utf-8').replace(b'\n', newline)
    heading = note.split(newline, 1)[0]
    if heading in original:
        if original.count(heading) != 1 or note not in original:
            raise RuntimeError('existing archival section needs editorial review')
        return 'already present'
    candidate = original + newline * 2 + note
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.falcon-archive-', suffix='.typ', delete=False) as file:
        path = Path(file.name)
    try:
        path.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as scratch:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(scratch) / 'private-check.pdf')], cwd=ROOT, check=True)
        if DRAFT.read_bytes() != original:
            raise RuntimeError('draft changed during private compilation')
        path.chmod(DRAFT.stat().st_mode & 0o777)
        path.replace(DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return 'updated'


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proof = prove_width()
    test_boundaries()
    norms = wallet_panel()
    residual = check_sr1_baseline()
    disposition = update_draft() if args.archive else 'check only'
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(), 'eligible_interval_too_narrow': proof, 'field_bytes': FIELD_BYTES, 'backup_bytes': 1039, 'saved_vs_turn_1656_bytes': 45, 'fresh_keys': len(norms), 'observed_squared_norms': norms, 'changed_payments_rejected': len(norms), 'sr1_transcript_residual_bytes': residual, 'draft': disposition, 'draft_sha256': hashlib.sha256(DRAFT.read_bytes()).hexdigest(), 'public_release': False}))

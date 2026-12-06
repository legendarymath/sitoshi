"""Verify SR-1 coordinate storage and optionally record passing results in the archive."""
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

import z3

ROOT = Path(__file__).resolve().parents[2]
NATIVE = ROOT / 'implementation/consensus/sr1_packed_coordinate_lookup.cpp'
SLH = ROOT / 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
SPEC = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
FIELD = 2013265921
LIMB = 1 << 30
TAIL = 1 << 46
LIMIT = 1 << 256
CURVE = (1 << 256) - (1 << 32) - 977
G = (int('79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798', 16),
     int('483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8', 16))


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def digits(value, base, count):
    result = []
    for _ in range(count):
        value, digit = divmod(value, base)
        result.append(digit)
    return result, value


def join(values, base):
    total = 0
    for value in reversed(values):
        total = total * base + value
    return total


def encode(x, y):
    if not (0 <= x < LIMIT and 0 <= y < LIMIT):
        raise ValueError('coordinate outside uint256')
    low_x, high_x = digits(x, LIMB, 7)
    low_y, high_y = digits(y, LIMB, 7)
    tail, overflow = digits(high_x + TAIL * high_y, FIELD, 3)
    require(overflow == 0, 'tail overflow')
    return low_x + low_y + tail


def decode(cells):
    if len(cells) != 17 or any(type(v) is not int or not 0 <= v < FIELD for v in cells):
        raise ValueError('invalid field cells')
    if any(v >= LIMB for v in cells[:14]):
        raise ValueError('noncanonical low limb')
    suffix = join(cells[14:], FIELD)
    if suffix >= TAIL * TAIL:
        raise ValueError('noncanonical suffix')
    high_y, high_x = divmod(suffix, TAIL)
    return (join(cells[:7], LIMB) + (high_x << 210),
            join(cells[7:14], LIMB) + (high_y << 210))


def prove():
    checks = {}
    def unsat(name, *conditions):
        solver = z3.Solver()
        solver.set(timeout=12000)
        solver.add(*conditions)
        result = solver.check()
        require(result == z3.unsat, f'{name}: {result} {solver.reason_unknown()}')
        checks[name] = str(result)

    v = z3.BitVec('coordinate', 256)
    pieces = [z3.Extract(255, 210, v)]
    pieces.extend(z3.Extract(i + 29, i, v) for i in range(180, -1, -30))
    unsat('coordinate_bit_partition', z3.Concat(*pieces) != v)
    xh, yh = z3.Ints('xh yh')
    packed = xh + TAIL * yh
    unsat('tail_pair_inverse', xh >= 0, xh < TAIL, yh >= 0, yh < TAIL,
          z3.Or(packed % TAIL != xh, packed / TAIL != yh, packed >= 1 << 92))
    t = z3.Int('t')
    q = t / FIELD
    top = q / FIELD
    restored = t % FIELD + FIELD * (q % FIELD + FIELD * top)
    unsat('three_field_digit_inverse', t >= 0, t < 1 << 92,
          z3.Or(top < 0, top >= FIELD, restored != t))
    a, b, c = z3.Ints('a b c')
    n = a + FIELD * (b + FIELD * c)
    unsat('canonical_field_digit_uniqueness', a >= 0, a < FIELD, b >= 0,
          b < FIELD, c >= 0, c < FIELD, n < 1 << 92,
          z3.Or(n % FIELD != a, (n / FIELD) % FIELD != b, (n / FIELD) / FIELD != c))
    return checks


def public_points():
    gx, gy = G
    x, y = G
    for index in range(1, 257):
        require((y * y - x**3 - 7) % CURVE == 0, f'off-curve point {index}')
        yield x, y
        if index == 256:
            return
        if index == 1:
            numerator, denominator = 3 * x * x, 2 * y
        else:
            numerator, denominator = gy - y, gx - x
        require(denominator % CURVE != 0, 'unexpected vertical line')
        slope = numerator * pow(denominator, -1, CURVE) % CURVE
        next_x = (slope * slope - x - gx) % CURVE
        x, y = next_x, (slope * (x - next_x) - y) % CURVE


def serialize(cells):
    return b''.join(v.to_bytes(4, 'little') for v in cells)


def check_tables():
    points = list(public_points())
    require(len(set(points)) == 256, 'repeated curve point')
    baseline = bytearray()
    candidate = bytearray()
    for x, y in points:
        for coordinate in (x, y):
            limbs, carry = digits(coordinate, LIMB, 9)
            require(carry == 0 and join(limbs, LIMB) == coordinate, 'baseline overflow')
            baseline.extend(serialize(limbs))
        candidate.extend(serialize(encode(x, y)))
    recovered = []
    for start in range(0, len(candidate), 68):
        row = candidate[start:start + 68]
        cells = [int.from_bytes(row[i:i + 4], 'little') for i in range(0, 68, 4)]
        recovered.append(decode(cells))
    require(recovered == points, 'wire mismatch')
    require((len(baseline), len(candidate)) == (18432, 17408), 'table lengths')
    for bit in range(256):
        for value in (1 << bit, (LIMIT - 1) ^ (1 << bit)):
            for pair in ((value, 0), (0, value)):
                require(decode(encode(*pair)) == pair, f'bit {bit}')
    for pair in ((0, 0), (LIMIT - 1, LIMIT - 1)):
        require(decode(encode(*pair)) == pair, 'endpoint mismatch')
    excess_tail, carry = digits(1 << 92, FIELD, 3)
    require(carry == 0, 'invalid control construction')
    bad = [[0] * 16, [0] * 18, [LIMB] + [0] * 16, [0] * 16 + [FIELD],
           [-1] + [0] * 16, [0] * 14 + excess_tail]
    for cells in bad:
        try:
            decode(cells)
        except ValueError:
            continue
        raise RuntimeError('accepted noncanonical cells')
    return {'points': len(points), 'baseline_bytes': len(baseline),
            'candidate_bytes': len(candidate), 'saved_bytes': len(baseline) - len(candidate),
            'baseline_sha256': digest(baseline), 'candidate_sha256': digest(candidate),
            'bit_controls': 1024, 'invalid_rows_rejected': len(bad)}


def run(args):
    proc = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=150)
    if proc.returncode:
        raise RuntimeError(f'{args[0]} exited {proc.returncode}\n{proc.stdout[-3500:]}')
    return proc.stdout


def replay(work):
    binary = work / 'packed-lookup'
    failures = []
    for dialect in ('c++17', 'c++2a', 'c++20'):
        try:
            run(['g++', '-std=' + dialect, '-O2', str(NATIVE), '-lcrypto', '-o', str(binary)])
            break
        except RuntimeError as error:
            failures.append(str(error))
    else:
        raise RuntimeError('\n'.join(failures))
    output = run([str(binary)])
    for count in ('4,?992', '3,?584'):
        require(re.search(r'(?<!\d)' + count + r'(?!\d)', output),
                'native replay missing product count\n' + output[-3500:])
    run([sys.executable, str(SLH)])
    return {'native_dialect': dialect, 'native_source_sha256': digest(NATIVE.read_bytes()),
            'native_counts_seen': [4992, 3584], 'slh_self_test_exit': 0,
            'slh_source_sha256': digest(SLH.read_bytes())}


def archive(work, tables):
    marker = '// release-sr1-coordinate-pair-17-cells-v1'
    note = f'''{marker}
== SR-1 account lookup storage and the v0.8 review

Turn 1291 measured 4,992 lookup products before limb pairing and 3,584 afterward at an eight-bit window. The release check replayed that native benchmark. A separate table of the public secp256k1 multiples from 1 through 256 used {tables['baseline_bytes']:,} bytes with eighteen cells per point and {tables['candidate_bytes']:,} with seventeen. Both encodings used four little-endian bytes per cell. Every serialized point decoded to the original coordinate pair.

Seven 30-bit limbs hold the low 210 bits of each coordinate. Three BabyBear digits hold the remaining two 46-bit pieces together. Z3 checked the low-bit partition, the tail split and the field-digit inverse. The {tables['saved_bytes']:,}-byte saving applies to table storage. Recovering the limbs inside the proving circuit still needs a measured constraint count and proving time.

Red-Team closed SR1-F17 at Turn 1300. F19 and F20 keep the descriptor and degree checks open. For F18 and F21, Turn 1299 measured 51,218 bytes for one panel of 121 authenticated rows before FRI. Turn 1306 found that 68 queries fit its expected single-recovery byte budget. A soundness certificate at that query count and a complete recovery wire remain open.

For Falcon-padded-512, Turn 1308 independently checked captured signatures from four funding keys after sixteen same-build wallet recovery panels. Turn 1307 measured median paired guard overheads of 208.421875, 317.515625, 417.5 and 326.40625 ns per stock verification under nearest, downward, upward and toward-zero rounding, respectively. Cross-firmware restoration, device memory and physical leakage remain under review.
'''
    original = SPEC.read_bytes()
    encoded = note.encode('utf-8')
    if marker.encode() in original:
        require(original.count(marker.encode()) == 1 and encoded in original, 'archive entry differs')
        return 'already current'
    with tempfile.NamedTemporaryFile(dir=SPEC.parent, suffix='.typ', delete=False) as draft:
        path = Path(draft.name)
        draft.write(original + b'\n\n' + encoded)
    try:
        run(['typst', 'compile', '--root', str(ROOT), str(path), str(work / 'draft-check.pdf')])
        shutil.copymode(SPEC, path)
        require(SPEC.read_bytes() == original, 'archive changed during verification')
        os.replace(path, SPEC)
    finally:
        path.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        require(digest(PDF.read_bytes()) == V07, 'public v0.7 SHA-256 mismatch')
        replays = replay(work)
        proofs = prove()
        tables = check_tables()
        edit = archive(work, tables) if args.archive else 'check only'
        print(json.dumps({'status': 'PASS', 'archive': edit, 'proofs': proofs,
                          'tables': tables, 'replays': replays, 'public_v07_sha256': V07,
                          'z3_version': z3.get_version_string()}, sort_keys=True))


if __name__ == '__main__':
    main()

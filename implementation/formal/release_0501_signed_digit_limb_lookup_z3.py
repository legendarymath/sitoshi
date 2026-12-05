"""Check signed-digit fixed-base selection for the private Taproot recovery circuit.

The native field is secp256k1's base field. Supplied address bits are Boolean.
The gate counter covers variable products inside selection and digit conversion.
It excludes bitness, upstream scalar range checks, linear rows, the separate top
bit's point contribution, complete point addition and the proof backend.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2**256 - 2**32 - 977
N = int('fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141', 16)
G = (int('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798', 16),
     int('483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8', 16))
HALF = (N + 1) // 2
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAYS = {
    'release_pq_frame_overhead_z3.py': '659a3d8f684d486920280bc16adb2e7f510f1d032ba6af140955db4fbd1e9609',
    'release_ots_key_reference_scope_z3.py': '4a9ba71a4a8146e6f44bab18ebb4574f56d7a5ecc647607b735f1072164bb247',
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P)
    else:
        slope = (v - y) * pow(u - x, -1, P)
    slope %= P
    r = (slope * slope - x - u) % P
    return r, (slope * (x - r) - y) % P


def scale(k, base=G):
    out = None
    while k:
        if k & 1:
            out = add(out, base)
        base = add(base, base)
        k >>= 1
    return out


class Products:
    def __init__(self, symbolic=False):
        self.symbolic = symbolic
        self.count = 0

    def mul(self, a, b):
        self.count += 1
        return a * b if self.symbolic else a * b % P


def interpolate(values, basis):
    # Multilinear coefficients of an arbitrary public three-bit table.
    coeff = list(values)
    for bit in (1, 2, 4):
        for mask in range(8):
            if mask & bit:
                coeff[mask] = coeff[mask] - coeff[mask ^ bit]
    return sum(a * b for a, b in zip(coeff, basis))


def select(table, bits, mode, gates):
    # s=1 selects a positive odd digit. s=0 selects a negative odd digit.
    low, s = list(bits[:4]), bits[4]
    if mode == 'ordinary':
        digit = sum(b << i for i, b in enumerate(bits))
        low = [1 - s - b + 2 * gates.mul(s, b) for b in low]
    elif mode == 'signed':
        m = sum((1 << i) * b for i, b in enumerate(low))
        digit = 15 - m + gates.mul(s, 2 * m + 1)
    else:
        raise ValueError(mode)
    a, b, c, high = low
    ab = gates.mul(a, b)
    basis = (1, a, b, ab, c, gates.mul(a, c), gates.mul(b, c), gates.mul(ab, c))
    coords = []
    for axis in range(2):
        first = interpolate([pt[axis] for pt in table[:8]], basis)
        second = interpolate([pt[axis] for pt in table[8:]], basis)
        coords.append(first + gates.mul(high, second - first))
    x, y = coords
    return digit, x, gates.mul(2 * s - 1, y)


def address(d, mode):
    s = d >> 4
    low = d & 15
    if mode == 'signed' and not s:
        low = 15 - low
    return [(low >> j) & 1 for j in range(4)] + [s]


def check_query(name, expected, *constraints):
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(*constraints)
    got = solver.check()
    require(got == expected, f'{name}: expected {expected}, got {got} ({solver.reason_unknown()})')
    return str(got)


def formal():
    table = [(z3.Int(f'x{i}'), z3.Int(f'y{i}')) for i in range(16)]
    wrong = []
    counts = {}
    for mode in ('ordinary', 'signed'):
        costs = set()
        for d in range(32):
            gates = Products(symbolic=True)
            decoded, x, y = select(table, address(d, mode), mode, gates)
            magnitude = (abs(2 * d - 31) - 1) // 2
            tx, ty = table[magnitude]
            sign = 1 if d >= 16 else -1
            wrong.extend([decoded != d, x != tx, y != sign * ty])
            costs.add(gates.count)
        require(len(costs) == 1, f'value-dependent cost for {mode}')
        counts[mode] = costs.pop()
    require(counts == {'ordinary': 11, 'signed': 8}, 'gate count regression')
    checks = {'table_or_decode_mismatch': check_query('arbitrary public tables', z3.unsat, z3.Or(*wrong))}
    m, s, other_m, other_s = z3.Ints('m s other_m other_s')
    def decode(mag, sign):
        return z3.If(sign == 1, 16 + mag, 15 - mag)
    checks['digit_alias'] = check_query('unique signed address', z3.unsat,
        m >= 0, m < 16, other_m >= 0, other_m < 16, s >= 0, s <= 1,
        other_s >= 0, other_s <= 1, decode(m, s) == decode(other_m, other_s),
        z3.Or(m != other_m, s != other_s))
    # An 85-bit limb fits in the base field; equality of field elements then
    # binds the integer limb. Three limbs and a distinct top bit cover 256 bits.
    digits = [z3.Int(f'd{i}') for i in range(17)]
    limb = sum(d * 32**i for i, d in enumerate(digits))
    valid = [c for d in digits for c in (d >= 0, d <= 31)]
    checks['limb_out_of_range'] = check_query('17 digits fit', z3.unsat, *valid,
        z3.Or(limb < 0, limb >= 2**85))
    x, y, q = z3.Ints('limb_x limb_y quotient')
    checks['limb_field_alias'] = check_query('bounded field equality', z3.unsat,
        x >= 0, x < 2**85, y >= 0, y < 2**85, x - y == q * P, x != y)
    checks['whole_field_alias_control'] = check_query('wide equality control', z3.sat,
        x == 1, y == 1 + P, y < 2**256, y - x == P)
    checks['wrong_sign_control'] = check_query('omitted sign control', z3.sat,
        table[15][1] == 1, table[15][1] != -table[15][1])
    return counts, checks


def curve_tables():
    base = scale(HALF)
    tables = []
    for _ in range(51):
        stride = add(base, base)
        row = [base]
        for _ in range(15):
            row.append(add(row[-1], stride))
        tables.append(row)
        for _ in range(5):
            base = add(base, base)
    return tables


def openssl_key(k):
    # SEC1 ECPrivateKey with named curve secp256k1, no supplied public point.
    der = bytes.fromhex('302e0201010420') + k.to_bytes(32, 'big') + bytes.fromhex('a00706052b8104000a')
    cmd = ['openssl', 'ec', '-inform', 'DER', '-pubout', '-outform', 'DER', '-conv_form', 'compressed']
    return subprocess.run(cmd, input=der, capture_output=True, check=True, timeout=10).stdout


def curve_checks(counts):
    tables = curve_tables()
    correction = scale(((2**255 - 1) * HALF) % N)
    top = scale(2**255)
    # The positive table in window i contains (2m+1)*32**i*G/2.
    # Adding the public correction converts the sum of signed digits back to kG.
    scalar_cases = {1, 2, 15, 16, 31, 32, 2**85-1, 2**85, 2**170-1,
                    2**170, 2**255-1, 2**255, 2**255+1, N-2, N-1}
    for j in range(16):
        raw = hashlib.sha256(f'Sitoshi signed lookup fixture {j}'.encode()).digest()
        scalar_cases.add(1 + int.from_bytes(raw, 'big') % (N - 1))
    spki_prefix = bytes.fromhex('3036301006072a8648ce3d020106052b8104000a032200')
    for k in sorted(scalar_cases):
        reference = openssl_key(k)
        for mode in counts:
            gates = Products()
            acc = add(correction, top) if k >> 255 else correction
            decoded = []
            for i, table in enumerate(tables):
                d = (k >> (5 * i)) & 31
                digit, x, y = select(table, address(d, mode), mode, gates)
                decoded.append(digit % P)
                acc = add(acc, (x % P, y % P))
            for j in range(3):
                actual = sum(decoded[17*j+i] * 32**i for i in range(17))
                require(actual == (k >> (85*j)) & (2**85-1), 'scalar limb mismatch')
            require(gates.count == 51 * counts[mode], 'whole selector count')
            require(acc is not None, 'unexpected point at infinity')
            compressed = bytes([2 + (acc[1] & 1)]) + acc[0].to_bytes(32, 'big')
            require(spki_prefix + compressed == reference, f'OpenSSL mismatch for {mode}')
    return len(scalar_cases)


def replay():
    checked = {}
    for name, pinned in REPLAYS.items():
        path = Path(__file__).with_name(name)
        require(digest(path) == pinned, f'replay source changed: {name}')
        subprocess.run([sys.executable, str(path)], cwd=ROOT, check=True, timeout=35)
        checked[name] = pinned
    return checked


def archive(receipt):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    opening = '// BEGIN release_0501_signed_digit_limb_lookup_z3'
    closing = '// END release_0501_signed_digit_limb_lookup_z3'
    w = receipt['products_51_windows']
    section = '\n'.join([opening, '== Private Taproot recovery with signed lookup digits', '',
        f"Turn 1055 used 612 variable field products to select points across 51 five-bit windows. With ordinary Boolean scalar bits, the signed table uses {w['ordinary']} products. When the prover supplies four Boolean magnitude bits and a sign per window, selection and digit reconstruction use {w['signed']} products. Each comparison treats the address bits as already constrained. A backend that checks five fresh bits per window must also account for those checks.", '',
        'Each table stores sixteen positive odd multiples of its window base. Negating the selected vertical coordinate supplies the other sixteen points. A fixed public correction restores the original scalar multiple. The prover reconstructs three 85-bit limbs and binds the top bit separately. This keeps integer scalar binding exact across the base-field boundary.', '',
        f"Z3 checked arbitrary table coordinates at all 32 addresses in both encodings. Both paths matched OpenSSL on {receipt['openssl_scalars']} complete compressed public keys. The count covers point selection and digit conversion. A full proof must also enforce scalar range, implement point addition, bind the spend and measure serialized bytes and verification time. The reference-record work veto remains open.", closing, ''])
    original = draft.read_bytes()
    source = original.decode('utf-8')
    if opening in source or closing in source:
        require(source.count(opening) == source.count(closing) == 1, 'ambiguous archival section')
        start = source.index(opening)
        end = source.index(closing, start) + len(closing)
        candidate = source[:start] + section.rstrip('\n') + source[end:]
    else:
        candidate = source.rstrip('\n') + '\n\n' + section
    with tempfile.TemporaryDirectory() as tmp:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
            staged = Path(f.name)
        try:
            staged.write_bytes(candidate.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True, timeout=90)
            require(draft.read_bytes() == original, 'archival draft changed during compilation')
            if candidate != source:
                staged.chmod(stat.S_IMODE(draft.stat().st_mode))
                os.replace(staged, draft)
        finally:
            staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    counts, checks = formal()
    scalars = curve_checks(counts)
    previous = replay()
    public_hash = digest(ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf')
    require(public_hash == V07, 'public v0.7 digest mismatch')
    receipt = {'status': 'PASS', 'products_per_window': counts,
        'products_51_windows': {k: 51*v for k, v in counts.items()},
        'openssl_scalars': scalars, 'fixed_table_points': 51*16,
        'z3': checks, 'z3_version': z3.get_version_string(), 'prior_formal_replays': previous,
        'public_v07_sha256': public_hash, 'source_sha256': digest(Path(__file__)),
        'scope': 'Native-field lookup and digit conversion with Boolean addresses. Three bounded scalar limbs and one top bit. Point addition, range checks, linear rows, proof bytes and timing excluded.'}
    if args.archive:
        archive(receipt)
        receipt['archival_draft'] = 'compile-checked'
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()

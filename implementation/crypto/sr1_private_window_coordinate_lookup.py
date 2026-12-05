"""Check four-bit private lookup of secp256k1 coordinate bits over BabyBear.

The default fixture uses public offsets G in windows 0..62 and -63G in
window 63. Their sum is zero. This keeps every table entry finite. Clear
reference addition handles exceptional joins. No exception-free join lemma
is assumed for this fixture. An optional frozen table uses window-major,
digit-major, big-endian x||y records and must match the Turn 1248 digest.
"""
import argparse
import hashlib
import hmac
import json
import os
import statistics
import time
from pathlib import Path

F = 2013265921
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
FROZEN = 'b320ef3a7cb0dfaa457c8e1d8278e1e1c4ff6df1e01727445f539340bb8c4dcc'
SINGLES = (1, 2, 4, 8)
PRODUCTS = tuple(i for i in range(1, 16) if i not in SINGLES)


def add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    if x == u:
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    out = (slope * slope - x - u) % P
    return out, (slope * (x - out) - y) % P


def mul(k):
    out, step = None, G
    k %= N
    while k:
        if k & 1:
            out = add(out, step)
        step = add(step, step)
        k >>= 1
    return out


def word(x):
    return x.to_bytes(32, 'big')


def bip86_account():
    mnemonic = ' '.join(['abandon'] * 11 + ['about'])
    seed = hashlib.pbkdf2_hmac('sha512', mnemonic.encode(), b'mnemonic', 2048)
    raw = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    k, chain = int.from_bytes(raw[:32], 'big'), raw[32:]
    assert 0 < k < N
    account = None
    for i in [2**31 + 86, 2**31, 2**31, 0, 0]:
        if i >= 2**31:
            data = b'\x00' + word(k)
        else:
            x, y = mul(k)
            data = bytes([2 + (y & 1)]) + word(x)
        raw = hmac.digest(chain, data + i.to_bytes(4, 'big'), 'sha512')
        tweak, chain = int.from_bytes(raw[:32], 'big'), raw[32:]
        assert tweak < N
        k = (k + tweak) % N
        assert k
        if i >= 2**31:
            account = k
    assert word(mul(k)[0]).hex() == 'cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115'
    return account


def tables(path):
    raw = Path(path).read_bytes() if path else None
    if raw is not None:
        assert len(raw) == 65536 and hashlib.sha256(raw).hexdigest() == FROZEN
    result, step, offsets = [], G, None
    for w in range(64):
        if raw is None:
            row = [G if w < 63 else mul(-63)]
            for _ in range(15):
                row.append(add(row[-1], step))
        else:
            row = []
            for d in range(16):
                pos = 64 * (16 * w + d)
                row.append(tuple(int.from_bytes(raw[j:j+32], 'big') for j in (pos, pos + 32)))
        for x, y in row:
            assert 0 <= x < P and 0 <= y < P and (y*y - x*x*x - 7) % P == 0
        assert all(add(a, step) == b for a, b in zip(row, row[1:]))
        offsets = add(offsets, row[0])
        result.append(row)
        for _ in range(4):
            step = add(step, step)
    assert offsets is None
    return result


def schedule(balanced):
    gates = []
    depth = {s: 0 for s in SINGLES}
    for mask in PRODUCTS:
        lo, hi = mask & 3, mask & 12
        if balanced and lo and hi:
            a, b = lo, hi
        else:
            a = mask & -mask
            b = mask ^ a
        gates.append((mask, a, b))
        depth[mask] = 1 + max(depth[a], depth[b])
    return gates, max(depth.values())


def witness(digit, gates):
    wires = [1] + [0] * 15
    for s in SINGLES:
        wires[s] = int(bool(digit & s))
    for out, a, b in gates:
        wires[out] = wires[a] * wires[b] % F
    return wires


def gates_ok(wires, gates):
    return (len(wires) == 16 and wires[0] == 1
            and all(0 <= x < F for x in wires)
            and all(wires[s] * (wires[s] - 1) % F == 0 for s in SINGLES)
            and all((wires[a] * wires[b] - wires[out]) % F == 0 for out, a, b in gates))


def coefficients(values):
    # Boolean-cube Möbius inversion. Each returned row is a fixed linear form.
    c = list(values)
    for s in SINGLES:
        for mask in range(16):
            if mask & s:
                c[mask] -= c[mask ^ s]
    return tuple(c)


def rank(columns):
    pivots = {}
    for col in columns:
        v = list(col)
        for j in range(16):
            if not v[j]:
                continue
            if j not in pivots:
                inv = pow(v[j], -1, F)
                pivots[j] = [x * inv % F for x in v]
                break
            factor = v[j]
            v = [(a - factor * b) % F for a, b in zip(v, pivots[j])]
        if len(pivots) == 16:
            break
    return len(pivots)


def compile_window(row):
    packed = [x | (y << 256) for x, y in row]
    columns = [tuple((v >> bit) & 1 for v in packed) for bit in range(512)]
    forms = [coefficients(col) for col in columns]
    return forms, rank(columns)


def decode(forms, wires):
    value = 0
    for bit, form in enumerate(forms):
        b = sum(x*y for x, y in zip(form, wires)) % F
        if b > 1:
            raise ValueError('non-bit coordinate output')
        value |= b << bit
    return value & (2**256 - 1), value >> 256


def check_scalar(k, forms, gates):
    # Scalar range is an external precondition. This host comparison costs no
    # claimed circuit rows and supplies no proof that an HMAC produced k.
    if not 0 < k < N:
        raise ValueError('scalar outside canonical range')
    acc = None
    for w, window in enumerate(forms):
        wires = witness((k >> (4*w)) & 15, gates)
        assert gates_ok(wires, gates)
        acc = add(acc, decode(window, wires))
    return acc


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--turn1248-table')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    table = tables(args.turn1248_table)
    encoded = b''.join(word(x) + word(y) for row in table for x, y in row)
    serial, serial_depth = schedule(False)
    balanced, balanced_depth = schedule(True)
    assert len(serial) == len(balanced) == 11 and (serial_depth, balanced_depth) == (3, 2)
    forms, ranks = [], []
    nonzero_terms = 0
    for row in table:
        window, r = compile_window(row)
        ranks.append(r)
        forms.append(window)
        nonzero_terms += sum(c != 0 for form in window for c in form)
        for d in range(16):
            wires = witness(d, balanced)
            assert gates_ok(wires, balanced) and gates_ok(wires, serial)
            assert wires == witness(d, serial) and decode(window, wires) == row[d]
            assert row[d] != row[d ^ 1]
    # Starting with 1 and four supplied bits gives an affine span of dimension
    # at most five on the 16 valid inputs. Each straight-line product can add
    # at most one dimension. Rank 16 therefore requires at least 11 products.
    # This lower bound excludes lookup gates and unconstrained advice wires.
    assert min(ranks) == 16
    controls = 0
    for gates in (serial, balanced):
        for out in PRODUCTS:
            wires = witness(15, gates)
            wires[out] = (wires[out] + 1) % F
            assert not gates_ok(wires, gates)
            controls += 1
        for s in SINGLES:
            wires = witness(15, gates)
            wires[s] = 2
            # Satisfy all product equations so only input Booleanity can reject.
            for out, a, b in gates:
                wires[out] = wires[a] * wires[b] % F
            assert not gates_ok(wires, gates)
            controls += 1
    account = bip86_account()
    for k in (1, 16, N - 1, account):
        assert check_scalar(k, forms, balanced) == mul(k)
    for k in (0, N, N + 1):
        try:
            check_scalar(k, forms, balanced)
        except ValueError as e:
            assert str(e) == 'scalar outside canonical range'
        else:
            raise AssertionError('scalar range precondition')
    timings = {'serial': [], 'balanced': []}
    expected = mul(account)
    profiles = [('serial', serial), ('balanced', balanced)]
    for i in range(5):
        for name, gates in (profiles if i % 2 == 0 else reversed(profiles)):
            start = time.thread_time_ns()
            actual = check_scalar(account, forms, gates)
            timings[name].append(time.thread_time_ns() - start)
            assert actual == expected
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'table': 'Turn 1248' if args.turn1248_table else 'independent zero-sum offset fixture', 'table_sha256': hashlib.sha256(encoded).hexdigest(), 'account_public_x': word(expected[0]).hex(), 'valid_window_digit_pairs': len(table)*16, 'coordinate_bits_per_pair': 512, 'minimum_coordinate_column_rank': min(ranks), 'straight_line_product_lower_bound_per_digit': min(ranks)-5, 'shared_products_per_account': 64*len(balanced), 'additional_boolean_rows_if_bits_not_prechecked': 256, 'linear_coordinate_outputs': 64*512, 'nonzero_public_linear_coefficients': nonzero_terms, 'product_depth': {'serial': serial_depth, 'balanced': balanced_depth}, 'rejected_wire_controls': controls, 'clear_replay_thread_ns': timings, 'median_clear_replay_thread_ns': {k: statistics.median(v) for k, v in timings.items()}, 'scope': 'Clear scalar-to-leaf relation and reference group sum. Linear forms are reported separately. No AIR layout, seed proof, timing of proof verification or claim of complete-tree addition safety for the default offsets.'}, sort_keys=True))


if __name__ == '__main__':
    main()

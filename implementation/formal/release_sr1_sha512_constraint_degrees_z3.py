"""Check SHA-512 compression equations and their row divisors in the SR-1 R7.10 profile."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2013265921
N, MASKS, D = 32768, 8192, 49152
WORD = (1 << 64) - 1
REG = tuple('abcdefgh')
WIN = tuple('w' + str(i) for i in range(16))
ROTATIONS = (
    ('big0', 'a', (28, 34, 39), False),
    ('big1', 'e', (14, 18, 41), False),
    ('small0', 'w1', (1, 8, 7), True),
    ('small1', 'w14', (19, 61, 6), True),
)
SUMS = (
    ('schedule', ('w0', 'small0', 'w9', 'small1')),
    ('t1', ('h', 'big1', 'choose', 'K', 'w0')),
    ('t2', ('big0', 'majority')),
    ('out_a', ('t1', 't2')),
    ('out_e', ('d', 't1')),
)
SUCCESSOR = ('out_a', 'a', 'b', 'c', 'out_e', 'e', 'f', 'g') + WIN[1:] + ('schedule',)
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def require(value, message):
    if not value:
        raise ValueError(message)


def constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    def cube_root(n):
        lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid ** 3 <= n:
                lo = mid
            else:
                hi = mid
        return lo
    return ([math.isqrt(p << 128) & WORD for p in primes[:8]],
            [cube_root(p << 192) & WORD for p in primes])


IV, K = constants()


def bits(value, width=64):
    return tuple((value >> i) & 1 for i in range(width))


def witness(state, window, round_index):
    words = dict(zip(REG + WIN, state + window))
    words['K'] = K[round_index]
    for name, source, shifts, last_is_shift in ROTATIONS:
        x = words[source]
        lanes = [((x >> k) | (x << (64 - k))) & WORD for k in shifts]
        if last_is_shift:
            lanes[-1] = x >> shifts[-1]
        words[name + '_pair'] = lanes[0] ^ lanes[1]
        words[name] = words[name + '_pair'] ^ lanes[2]
    a, b, c, _, e, f, g, _ = state
    words['choose'] = (e & f) ^ ((~e) & g)
    words['ab_pair'] = a ^ b
    words['majority'] = (a & b) ^ (a & c) ^ (b & c)
    carries = {}
    for dest, sources in SUMS:
        values = [words[s] for s in sources]
        words[dest] = sum(values) & WORD
        carry = 0
        for j in range(8):
            carry = (carry + sum((v >> (8 * j)) & 255 for v in values)) >> 8
            carries[f'{dest}_carry{j}'] = bits(carry, (len(sources) - 1).bit_length())
    row = {name: bits(v) for name, v in words.items()}
    row.update(carries)
    following = [words[s] for s in SUCCESSOR]
    return row, following[:8], following[8:]


def equations():
    # Each monomial is (integer coefficient, *column cells). A '+' prefix reads the next row.
    eqs = []
    def lin(coeff, name, i):
        return (coeff, (name, i))
    def boolean(name, i):
        cell = (name, i)
        eqs.append(('bit', [(1, cell, cell), (-1, cell)]))
    def xor(out, u, v):
        terms = [(1, out), (-1, u)]
        if v is not None:
            terms.extend([(-1, v), (2, u, v)])
        eqs.append(('xor', terms))
    for name in REG + WIN + tuple(d for d, _ in SUMS):
        for i in range(64):
            boolean(name, i)
    for i in range(64):
        for name, source, shifts, last_is_shift in ROTATIONS:
            a, b, c = [(source, (i + k) % 64) for k in shifts]
            if last_is_shift and i + shifts[-1] >= 64:
                c = None
            pair = (name + '_pair', i)
            xor(pair, a, b)
            xor((name, i), pair, c)
        a, b, c, _, e, f, g, _ = [(name, i) for name in REG]
        xor(('ab_pair', i), a, b)
        eqs.append(('choose', [lin(1, 'choose', i), (-1, e, f), (-1, g), (1, e, g)]))
        eqs.append(('majority', [lin(1, 'majority', i), (-1, a, b), (-1, ('ab_pair', i), c)]))
    for dest, sources in SUMS:
        width = (len(sources) - 1).bit_length()
        for j in range(8):
            carry = f'{dest}_carry{j}'
            terms = []
            for i in range(8):
                pos = 8 * j + i
                terms.extend(lin(1 << i, src, pos) for src in sources)
                terms.append(lin(-(1 << i), dest, pos))
            for i in range(width):
                boolean(carry, i)
                terms.append(lin(-(256 << i), carry, i))
                if j:
                    terms.append(lin(1 << i, f'{dest}_carry{j-1}', i))
            eqs.append(('byte_sum', terms))
    for dest, source in zip(REG + WIN, SUCCESSOR):
        for i in range(64):
            eqs.append(('step', [lin(1, '+' + dest, i), lin(-1, source, i)]))
    return eqs


def failures(eqs, row, following=None):
    cells = dict(row)
    if following is not None:
        cells.update({'+' + k: following[k] for k in REG + WIN})
    failed = set()
    for family, terms in eqs:
        if family == 'step' and following is None:
            continue
        total = 0
        for term in terms:
            value = term[0]
            for name, i in term[1:]:
                value *= cells[name][i]
            total += value
        if total % P:
            failed.add(family)
    return failed


def check_messages(eqs):
    fixtures = [b'', b'abc', bytes(range(111)), bytes(range(112)), bytes(range(256))]
    blocks = 0
    controls = {}
    for msg in fixtures:
        padded = msg + b'\x80' + bytes((111 - len(msg)) % 128) + (8 * len(msg)).to_bytes(16, 'big')
        state = IV.copy()
        for start in range(0, len(padded), 128):
            blocks += 1
            window = [int.from_bytes(padded[j:j+8], 'big') for j in range(start, start+128, 8)]
            initial = state.copy()
            prev = None
            for r in range(80):
                row, state, window = witness(state, window, r)
                if prev is not None:
                    require(not failures(eqs, prev, row), 'honest round rejected')
                if blocks == 1 and r == 1:
                    for name, family, delta in [('big0_pair', 'xor', 1), ('choose', 'choose', 1), ('majority', 'majority', 1), ('t1_carry0', 'byte_sum', 1), ('out_a', 'bit', 2)]:
                        changed = dict(prev)
                        v = changed[name]
                        changed[name] = (v[0] + delta,) + v[1:]
                        require(family in failures(eqs, changed, row), name)
                        controls[name] = family
                    for name in ('a', 'w15'):
                        changed = dict(row)
                        v = changed[name]
                        changed[name] = (1 - v[0],) + v[1:]
                        require('step' in failures(eqs, prev, changed), name)
                        controls['next_' + name] = 'step'
                prev = row
            require(not failures(eqs, prev), 'last round rejected')
            state = [(x + y) & WORD for x, y in zip(initial, state)]
        require(b''.join(x.to_bytes(8, 'big') for x in state) == hashlib.sha512(msg).digest(), 'SHA-512 mismatch')
    return {'message_lengths': [len(x) for x in fixtures], 'blocks': blocks, 'mutations_detected': controls}


def certificate(eqs):
    # Pack independent 80-round slots. Padding repeats a valid local row with its public K.
    # Each family has its own vanishing divisor. No high-degree selector multiplies a residual.
    steps = (N // 80) * 79
    maxima = {}
    columns = set()
    offsets = set()
    for family, terms in eqs:
        support = steps if family == 'step' else N
        bound = 0
        for term in terms:
            degree = 0
            for name, i in term[1:]:
                shifted = name.startswith('+')
                base = name.lstrip('+')
                if base == 'K':
                    degree += N - 1
                else:
                    offsets.add(int(shifted))
                    columns.add((base, i))
                    degree += N + MASKS - 1
            bound = max(bound, degree)
        maxima[family] = max(maxima.get(family, -1), bound - support)
    require(offsets == {0, 1}, 'unexpected row reads')
    def unsat(name, conditions):
        solver = z3.Solver()
        solver.add(*conditions)
        require(solver.check() == z3.unsat, name)
    deg = z3.Int('quotient_degree')
    unsat('per-family degree cap', [z3.Or(*[deg <= v for v in maxima.values()]), deg >= D])
    # Prove each bounded byte equation lifts from F_p to the integers; this makes its carry unique.
    lhs, rhs = z3.Ints('lhs rhs')
    max_sources = max(len(src) for _, src in SUMS)
    max_carry = (1 << (max_sources - 1).bit_length()) - 1
    unsat('byte carry modular wrap', [lhs >= 0, lhs <= 255 * max_sources + max_carry, rhs >= 0, rhs <= 255 + 256 * max_carry, (lhs-rhs) % P == 0, lhs != rhs])
    # A full-degree masked Boolean column gives an exact negative control: the quadratic leading term is nonzero.
    sparse_degree = 2 * (N + MASKS - 1) - steps
    require(sparse_degree >= D, 'sparse quadratic control should exceed profile')
    require(max(maxima.values()) == 2 * (N + MASKS - 1) - N, 'quadratic degree control')
    return {'private_bit_and_auxiliary_columns': len(columns), 'offsets': sorted(offsets), 'constraints': len(eqs), 'round_slots': N // 80, 'padding_rows': N % 80, 'transition_divisor_degree': steps, 'max_quotient_degree_by_family': maxima, 'quadratic_with_transition_divisor': sparse_degree, 'z3': z3.get_version_string()}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replays():
    files = ['implementation/formal/release_slh128s_complete_fors_floor_z3.py', 'specs/drafts/sit_bip_0501_r7_10_normative_row_offsets.py']
    result = {}
    for name in files:
        p = ROOT / name
        subprocess.run([sys.executable, str(p)], cwd=ROOT, check=True)
        result[name] = sha(p)
    return result


def archive(report):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    old = path.read_bytes()
    marker = '// release-sr1-sha512-constraint-degrees-v1'
    c = report['certificate']
    highest = max(c['max_quotient_degree_by_family'].values())
    block = (f'{marker}\n== SR-1 two-row SHA-512 compression\n\n'
             f'The reference compressor reproduced {report["messages"]["blocks"]} padded blocks across five SHA-512 messages. '
             f'Its {c["constraints"]:,} scalar equations use {c["private_bit_and_auxiliary_columns"]:,} private columns in this bit-oriented layout. '
             f'Quadratic equations apply on all {N:,} rows, including padding. Only linear register and schedule copies stop at block boundaries. '
             f'The largest quotient degree is {highest:,}, below the strict {D:,} bound. Applying the shorter transition divisor to a full-degree Booleanity equation instead gives degree {c["quadratic_with_transition_divisor"]:,}. '
             'This certificate covers local compression. The initial state, block inputs and digest feed-forward are supplied by the test harness. Binding them into the recovery AIR, checking transcript privacy and measuring a serialized recovery proof remain open.\n')
    text = old.decode('utf-8').replace('\r\n', '\n')
    if marker in text:
        require(text.count(marker) == 1 and block in text, 'archive marker differs from verified entry')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        candidate = Path(tmp) / 'candidate.typ'
        candidate.write_bytes(old + b'\n\n' + block.encode())
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'preview.pdf')], cwd=ROOT, check=True) if False else preview_sibling(path, candidate, tmp, old)
    return 'recorded after preview'


def preview_sibling(path, candidate, tmp, old):
    # Keep relative Typst imports anchored at the archival draft's directory.
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as f:
        sibling = Path(f.name)
        f.write(candidate.read_bytes())
    try:
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(sibling), str(Path(tmp) / 'preview.pdf')], cwd=ROOT, check=True)
        require(path.read_bytes() == old, 'draft changed during preview')
        sibling.chmod(path.stat().st_mode)
        os.replace(sibling, path)
    finally:
        sibling.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    require(sha(ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf') == PUBLIC_HASH, 'public v0.7 digest')
    eqs = equations()
    report = {'public_v07_sha256': PUBLIC_HASH, 'certificate': certificate(eqs), 'messages': check_messages(eqs), 'replays': replays(), 'source_sha256': sha(Path(__file__))}
    if args.record:
        report['archive'] = archive(report)
    report['status'] = 'PASS'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()

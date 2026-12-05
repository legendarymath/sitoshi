'''Check the BIP-32 scalar-addition part of a private SR-1 account derivation.

Both R1CS encodings consume the SAME prechecked little-endian scalar bits.
The parent and child are in [1,n). The HMAC left half is in [0,n).
The field is the secp256k1 coordinate field. Hashing, bit decomposition,
range checks, account multiplication and proof serialization are outside
these row counts. Run with --archive to preview and update the Typst draft.
'''
import argparse
import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B = 2**128
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
FORS = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
ACCOUNT = 'implementation/consensus/sr1_signed_window_account_key.py'
ACCOUNT_ROW_SHA = '1bb3e371f86191d3866bfad9e1e63993112b8234cf3c0496d292acf7d83d729d'
ONE = {0: 1}
ZERO = {}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def combine(*terms):
    result = {}
    for factor, expression in terms:
        for wire, value in expression.items():
            result[wire] = (result.get(wire, 0) + factor * value) % P
    return {i: v for i, v in result.items() if v}


def limb(start, offset, width):
    return {start + offset + i: 1 << i for i in range(width)}


def circuits():
    # Wire 0 is one. Each of the three scalars occupies 256 Boolean wires.
    starts = (1, 257, 513)
    a0, b0, c0 = ({i: 1} for i in starts)
    u = {769: 1}
    a, b, c = (limb(i, 0, 256) for i in starts)
    # u = a0 XOR b0. The second row combines q = u XOR c0 with
    # a+b-c = n*q in F_p, eliminating the explicit reduction-bit wire.
    compact = [
        (combine((2, a0)), b0, combine((1, a0), (1, b0), (-1, u))),
        (combine((2*N, u)), c0, combine((N, u), (N, c0), (-1, a), (-1, b), (1, c))),
    ]
    # Comparator uses two 128-bit limbs. The signed carry k is in {-1,0,1}.
    q, k, square = ({i: 1} for i in (769, 770, 771))
    limbs = [(q, q, q), (k, k, square), (square, k, k)]
    for offset, n_part, carry_factor in [(0, N % B, -B), (128, N // B, 1)]:
        x, y, z = (limb(i, offset, 128) for i in starts)
        difference = combine((1, x), (1, y), (-1, z), (-n_part, q), (carry_factor, k))
        limbs.append((difference, ONE, ZERO))
    return {'two_limb': limbs, 'parity': compact}


def evaluate(rows, wires):
    def value(expr):
        return sum(coef * wires[i] for i, coef in expr.items()) % P
    return all((value(x) * value(y) - value(z)) % P == 0 for x, y, z in rows)


def formal():
    a, b, c, q = z3.Ints('parent tweak child reduction')
    domain = [a >= 1, a < N, b >= 0, b < N, c >= 1, c < N, q >= 0, q <= 1]
    d = a + b - c - q*N
    results = {}

    def check(name, conditions, expected):
        solver = z3.Solver()
        solver.set(timeout=8000)
        solver.add(*(domain + conditions))
        outcome = solver.check()
        require(outcome == expected, name + ' returned ' + str(outcome))
        results[name] = str(outcome)

    # A field equality makes d a multiple of p. This strict interval leaves
    # only -p, 0 and p. The two odd multiples contradict the low-bit row.
    check('outside_single_wrap_interval', [z3.Or(d <= -2*P, d >= 2*P)], z3.unsat)
    check('positive_wrap_with_parity', [d == P, d % 2 == 0], z3.unsat)
    check('negative_wrap_with_parity', [d == -P, d % 2 == 0], z3.unsat)
    check('field_equality_alone_is_weaker', [d == P], z3.sat)
    check('honest_sum_violates_parity', [d == 0, (a+b-c) % 2 != q], z3.unsat)
    check('exact_sum_wrong_child', [d == 0, c != (a+b) % N], z3.unsat)
    check('canonical_addition_lacks_honest_split', [c == (a+b) % N, q == z3.If(a+b >= N, 1, 0), d != 0], z3.unsat)
    for reduction in (0, 1):
        check('valid_reduction_' + str(reduction), [d == 0, q == reduction], z3.sat)
    # Bind the low-bit interpretation used in the lemmas to the actual gates.
    for x in (0, 1):
        for y in (0, 1):
            for z in (0, 1):
                u = x + y - 2*x*y
                extracted = u + z - 2*u*z
                require(extracted == (x+y-z) % 2, 'XOR gate identity')
    return results


def check_vector(models, a, b, c, expected):
    require(1 <= a < N and 0 <= b < N and 1 <= c < N, 'canonical input contract')
    wires = [1] + [(v >> i) & 1 for v in (a, b, c) for i in range(256)]
    u = (a ^ b) & 1
    require(evaluate(models['parity'], wires + [u]) == expected, 'parity result')
    require(not evaluate(models['parity'], wires + [1-u]), 'incorrect intermediate accepted')
    # Exhaust every auxiliary choice satisfying the Boolean and trit rows.
    count = sum(evaluate(models['two_limb'], wires + [q, k, k*k])
                for q in (0, 1) for k in (-1, 0, 1))
    require(count == int(expected), 'two-limb witness count')


def fixtures(models):
    seed = hashlib.sha512(b'Sitoshi public SR-1 scalar-add fixture v1').digest()
    master = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    parent = int.from_bytes(master[:32], 'big')
    chain = master[32:]
    path_steps = []
    pairs = [(1, 0), (N-1, 0), (N-1, N-1), (N-1, 2), (B-1, 1), (B, B-1)]
    for index in (86, 0, 0):
        msg = b'\x00' + parent.to_bytes(32, 'big') + (2**31+index).to_bytes(4, 'big')
        digest = hmac.digest(chain, msg, 'sha512')
        tweak = int.from_bytes(digest[:32], 'big')
        child = (parent+tweak) % N
        require(tweak < N and child != 0, 'invalid derivation in fixed fixture')
        path_steps.append((parent, tweak))
        parent, chain = child, digest[32:]
    pairs.extend(path_steps)
    for i in range(32):
        sample = hashlib.sha512(b'scalar fixtures' + bytes([i])).digest()
        pairs.append((1 + int.from_bytes(sample[:32], 'big') % (N-1), int.from_bytes(sample[32:], 'big') % N))
    for a, b in pairs:
        c = (a+b) % N
        check_vector(models, a, b, c, True)
        check_vector(models, a, b, 1 + c % (N-1), False)
    return {'path': "m/86'/0'/0'", 'hardened_steps': len(path_steps), 'valid_checks_per_model': len(pairs), 'changed_children_per_model': len(pairs)}


def objects(value):
    if isinstance(value, dict):
        yield value
        for item in value.values():
            yield from objects(item)
    elif isinstance(value, list):
        for item in value:
            yield from objects(item)


def replays(work):
    # Some historical drivers emit datasets or preview an archive. Keep all
    # relative outputs in a disposable repository with the original layout.
    for name in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / name, work / name)
    result = {}
    for rel in (FORS, ACCOUNT):
        path = work / rel
        source_sha = sha(path)
        if rel == FORS:
            require(source_sha == 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186', 'external replay source drift')
        run = subprocess.run([sys.executable, str(path)], cwd=work, text=True, capture_output=True, timeout=90)
        require(run.returncode == 0, rel + '\n' + (run.stdout + run.stderr)[-2000:])
        result[rel] = {'exit': run.returncode, 'source_sha256': source_sha}
        if rel == ACCOUNT:
            rows = []
            for pos in re.finditer(r'(?m)^\s*(?=\{)', run.stdout):
                try:
                    data, _ = json.JSONDecoder().raw_decode(run.stdout, pos.end())
                except ValueError:
                    continue
                if isinstance(data, dict) and data.get('status') == 'PASS':
                    rows.extend(r for r in objects(data) if r.get('row_sha256') == ACCOUNT_ROW_SHA)
                    if rows:
                        break
            require(any(r.get('lookup') == 'reflected_half' and r.get('rows') == 2335 and r.get('encoded_constraint_bytes') == 784783 for r in rows), 'Turn 1222 account row mismatch')
            result[rel].update(rows=2335, encoded_constraint_bytes=784783, row_sha256=ACCOUNT_ROW_SHA)
    return result


def archive(result, work):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    title = '== Hardened BIP-32 scalar addition in the SR-1 account circuit'
    m = result['encodings']
    section = (title + '\n\nFor each hardened child, BIP-32 adds the left half of the HMAC output to the parent scalar modulo the group order. '
               'The private circuit can reuse canonical scalar bits if the enclosing proof already checks them. '
               f"On these inputs the two-limb reference used {m['two_limb']['rows']} constraint rows per addition. The parity encoding used {m['parity']['rows']}. "
               'In the secp256k1 coordinate field, the integer difference can wrap by at most one field modulus in either direction. '
               'An odd modulus changes parity at either wrap. Two XOR constraints therefore determine the correct reduction and exclude both wraps. '
               f"Both encodings accepted all {result['fixtures']['valid_checks_per_model']} valid fixture additions and rejected every changed child. "
               'The fixtures included all three hardened steps of a BIP-86 account. The row counts exclude HMAC, canonical range checks and account-key multiplication. '
               'The separate six-bit account-key replay reproduced 2,335 rows and 784,783 bytes of encoded constraints. Proof size and private seed-to-payment authorization remain open.\n')
    if title.encode() in original:
        require(section.encode() in original, 'existing archive entry differs')
        return 'matching section already present'
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
        temp = Path(handle.name)
    try:
        temp.write_bytes(original.rstrip(b'\r\n') + b'\n\n' + section.encode())
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(work / 'preview.pdf')], cwd=ROOT, check=True, timeout=75)
        require(draft.read_bytes() == original, 'archive changed during preview')
        os.chmod(temp, stat.S_IMODE(draft.stat().st_mode))
        os.replace(temp, draft)
    finally:
        temp.unlink(missing_ok=True)
    return 'appended after preview compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public_sha = sha(ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf')
    require(public_sha == PUBLIC_SHA, 'published v0.7 digest mismatch')
    models = circuits()
    dimensions = {name: {'rows': len(rows), 'multiplication_rows_with_two_variable_sides': sum(bool(set(left)-{0}) and bool(set(right)-{0}) for left, right, _ in rows), 'nonzero_coefficient_entries': sum(len(side) for row in rows for side in row)} for name, rows in models.items()}
    result = {'z3_version': z3.get_version_string(), 'formal': formal(), 'encodings': dimensions, 'fixtures': fixtures(models), 'public_v07_sha256': public_sha}
    with tempfile.TemporaryDirectory() as tempdir:
        work = Path(tempdir)
        result['replays'] = replays(work)
        if args.archive:
            result['archive'] = archive(result, work)
    result['scope'] = 'R1CS scalar addition over the secp256k1 base field with canonical bits supplied. Dense coefficient entries are counted. End-to-end proof bytes and verification time are unmeasured.'
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()

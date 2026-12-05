"""Check a private prefix-gap certificate for the BIP-32 scalar upper bound.

Input wires are 256 already-constrained little-endian bits. For a word width w,
choose a prefix ending at a word boundary. Prove Nprefix - Xprefix = 1 + g,
where g has w bits. Any such prefix proves X < N. For completeness use the
first differing word from the most significant end. The selector coefficients
are private field elements summing to one. At least one is nonzero, which is
sufficient. This gadget accepts zero, as required for a child tweak. A parent
or child scalar also needs a separate nonzero constraint.
"""
import argparse
import fcntl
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
P = (1 << 256) - (1 << 32) - 977
N = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
LIMIT = 1 << 256
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARK = '// release-sr1-prefix-gap-range-v1'
PUBLIC = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def rows_for(width):
    # Wire zero is the constant one. Wires 1..256 are existing scalar bits.
    shifts = tuple(range(256 - width, -1, -width))
    require(len(shifts) * width == 256, 'word width must divide 256')
    gap = 257
    selectors = gap + width
    rows = []
    for j in range(width):
        wire = gap + j
        rows.append(({wire: 1}, {wire: 1, 0: -1}, {}))
    for i, shift in enumerate(shifts):
        selector = {selectors + i: 1}
        if i == len(shifts) - 1:
            selector = {0: 1, **{selectors + j: -1 for j in range(i)}}
        difference = {0: 1 - (N >> shift)}
        difference.update({1 + j: 1 << (j - shift) for j in range(shift, 256)})
        difference.update({gap + j: 1 << j for j in range(width)})
        rows.append((selector, difference, {}))
    return shifts, rows


def ripple_rows():
    # Lower partial value initially compares the low bit to the low bit of N (1).
    rows = []
    previous = {0: 1, 1: -1}
    for j in range(1, 256):
        bit = j + 1
        result = {257 + j - 1: 1} if j < 255 else {0: 1}
        if (N >> j) & 1:
            rhs = result.copy()
            rhs[0] = rhs.get(0, 0) - 1
            rhs[bit] = 1
            rows.append(({bit: 1}, previous, {k: v for k, v in rhs.items() if v}))
        else:
            rows.append(({0: 1, bit: -1}, previous, result))
        previous = result
    return rows


def bits(x, count):
    return [(x >> i) & 1 for i in range(count)]


def gap_witness(x, width, shifts):
    choice, gap = 0, 0
    for i, shift in enumerate(shifts):
        d = (N >> shift) - (x >> shift)
        if 1 <= d <= (1 << width):
            choice, gap = i, d - 1
            break
    return [1] + bits(x, 256) + bits(gap, width) + [int(i == choice) for i in range(len(shifts) - 1)]


def ripple_witness(x):
    values = [1] + bits(x, 256)
    for j in range(1, 255):
        mask = (1 << (j + 1)) - 1
        values.append(int((x & mask) < (N & mask)))
    return values


def accepts(rows, values):
    def evaluate(form):
        return sum(coeff * values[wire] for wire, coeff in form.items()) % P
    return all((evaluate(a) * evaluate(b) - evaluate(c)) % P == 0 for a, b, c in rows)


def shape(rows):
    normalized = [[[list(item) for item in sorted(form.items())] for form in row] for row in rows]
    serialized = json.dumps(normalized, separators=(',', ':')).encode('ascii')
    return {'multiplication_rows': len(rows), 'coefficient_entries': sum(len(form) for row in rows for form in row), 'row_sha256': digest(serialized)}


def prove(width, shifts):
    # A nonzero selector forces its field factor to zero. Check that every
    # possible integer lift of that factor is strictly between -P and P.
    x, prefix, gap = z3.Ints('x prefix gap')
    radix = 1 << width
    checks = {}

    def query(name, formula, expected=z3.unsat):
        solver = z3.Solver()
        solver.set(timeout=5000)
        solver.add(formula)
        answer = solver.check()
        require(answer == expected, name + ': ' + str(answer))
        checks[name] = str(answer)

    wraps, false_accepts, misses = [], [], []
    for shift in shifts:
        unit = 1 << shift
        bound = N >> shift
        factor = prefix + 1 + gap - bound
        wraps.append(z3.And(prefix >= 0, prefix <= (LIMIT - 1) >> shift, gap >= 0, gap < radix, z3.Or(factor <= -P, factor >= P)))
        # A gap in [0, radix) exists exactly on this half-open interval of x.
        lower, upper = (bound - radix) * unit, bound * unit
        false_accepts.append(z3.And(x >= lower, x < upper))
        misses.append(z3.Or(x < lower, x >= upper))
    query('field_alias', z3.Or(*wraps))
    query('accepts_out_of_range', z3.And(x >= N, x < LIMIT, z3.Or(*false_accepts)))
    query('valid_scalar_without_certificate', z3.And(x >= 0, x < N, *misses))
    # Tie the interval model to the arithmetic factor for each prefix length.
    mismatches = []
    for shift in shifts:
        unit, bound = 1 << shift, N >> shift
        interval = z3.And(x >= (bound - radix) * unit, x < bound * unit)
        required_gap = bound - prefix - 1
        mismatches.append(z3.And(x >= 0, x < LIMIT, prefix * unit <= x, x < (prefix + 1) * unit, z3.Xor(interval, z3.And(required_gap >= 0, required_gap < radix))))
    query('interval_encoding_disagreement', z3.Or(*mismatches))
    return checks


def fixtures(shifts):
    values = {0, 1, N - 2, N - 1, N, N + 1, P - 1, P, P + 1, LIMIT - 1}
    for shift in shifts:
        boundary = (N >> shift) << shift
        values.update(x for x in (boundary - 1, boundary, boundary + 1, N - (1 << shift)) if 0 <= x < LIMIT)
    for i in range(64):
        values.add(int.from_bytes(hashlib.sha256(b'SR1 prefix comparator' + bytes([i])).digest(), 'big'))
    return sorted(values)


def compare():
    ripple = ripple_rows()
    baseline = shape(ripple)
    profiles = {}
    for width in (8, 16, 32):
        shifts, rows = rows_for(width)
        values = fixtures(shifts)
        for x in values:
            require(accepts(rows, gap_witness(x, width, shifts)) == (x < N), 'prefix comparator disagreement')
            require(accepts(ripple, ripple_witness(x)) == (x < N), 'bitwise comparator disagreement')
        # Reach every selector position, including the implicit last selector.
        for shift in shifts:
            require(((N >> shift) % (1 << width)) > 0, 'unreachable fixture word')
            x = N - (1 << shift)
            witness = [1] + bits(x, 256) + [0] * width + [int(s == shift) for s in shifts[:-1]]
            require(accepts(rows, witness), 'honest first-differing word rejected')
        wrong = gap_witness(N - 1, width, shifts)
        wrong[257] ^= 1
        require(not accepts(rows, wrong), 'changed selected gap accepted')
        # Without bitness, the gap witness -1 certifies equality at x=N.
        forged = [1] + bits(N, 256) + [P - 1] + [0] * (width - 1) + [0] * (len(shifts) - 1)
        require(accepts(rows[width:], forged) and not accepts(rows, forged), 'gap bitness control')
        # Without the implicit last selector, the all-zero vector skips every check.
        omitted = [*rows[:-1], ({}, rows[-1][1], {})]
        equality = [1] + bits(N, 256) + [0] * (width + len(shifts) - 1)
        require(accepts(omitted, equality) and not accepts(rows, equality), 'selector sum control')
        profiles[str(width)] = {**shape(rows), 'private_auxiliary_wires': width + len(shifts) - 1, 'scalar_fixtures': len(values), 'forced_selector_positions': len(shifts), 'z3': prove(width, shifts)}
    return baseline, profiles


def replay(rel, expected_sha):
    src = ROOT / rel
    require(digest(src.read_bytes()) == expected_sha, 'replay source changed: ' + rel)
    run = subprocess.run([sys.executable, str(src)], cwd=ROOT, capture_output=True, text=True, timeout=120)
    require(run.returncode == 0, rel + '\n' + (run.stdout + run.stderr)[-1400:])
    return run.stdout


def archive(paragraph):
    # Hold a stable directory lock across read, preview and atomic replacement.
    directory = os.open(str(DRAFT.parent), os.O_RDONLY)
    try:
        fcntl.flock(directory, fcntl.LOCK_EX)
        old = DRAFT.read_bytes()
        addition = ('\n\n' + MARK + '\n' + paragraph + '\n').encode('utf-8')
        if MARK.encode() in old:
            require(addition in old, 'existing archive entry differs')
            return 'already present'
        with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temp:
            # Keep the preview source beside the archival source for relative assets.
            with tempfile.NamedTemporaryFile(suffix='.typ', dir=DRAFT.parent, delete=False) as handle:
                preview = Path(handle.name)
            try:
                preview.write_bytes(old + addition)
                pdf = Path(temp) / 'preview.pdf'
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(pdf)], cwd=ROOT, check=True, timeout=90)
                require(pdf.read_bytes().startswith(b'%PDF-'), 'invalid preview')
                require(DRAFT.read_bytes() == old, 'draft changed during preview')
                preview.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
                os.replace(preview, DRAFT)
            finally:
                if preview.exists():
                    preview.unlink()
        return 'appended after preview compile'
    finally:
        os.close(directory)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    baseline, profiles = compare()
    prior = json.loads(replay('implementation/crypto/sr1_hardened_scalar_parity_bridge.py', 'f9395b988ff8d523c0766712c497f8ccb849fb21f647be9733c3cd0e9bea2407'))
    parity = prior['systems']['parity']
    expected = (3607, 665480, 'd3cf3ed829a272c964b914e3f825f1881d12570d453bc858c9cd920b4155c05d')
    require(prior['status'] == 'PASS' and (parity['total_rows'], parity['encoded_system_bytes'], parity['system_sha256']) == expected, 'Turn 1230 circuit replay mismatch')
    external_sha = 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186'
    replay('implementation/formal/release_slh128s_complete_fors_floor_z3.py', external_sha)
    require(digest((ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf').read_bytes()) == PUBLIC, 'public PDF digest mismatch')
    selected = profiles['16']
    paragraph = ('== SR-1 private scalar range check\n\nGiven 256 Boolean scalar bits, a wallet can prove that their unsigned integer is below the secp256k1 group order by opening a word boundary inside the private circuit. The selected prefix must be smaller than the corresponding group-order prefix by one plus a 16-bit gap. The circuit keeps the choice private as witness data. The generated 16-bit comparator uses %d multiplication constraints and %d nonzero coefficient entries. The bitwise comparator generated in the same harness uses %d constraints and %d entries. Z3 checked that every in-range scalar has a certificate, every accepted prefix implies the strict bound, and each gated comparison lifts uniquely at zero from the base field. Zero is valid for a child tweak. Parent and child scalars require a separate nonzero check.\n\nThe Turn 1230 three-step circuit reproduced at %d rows and %d encoded bytes. That measurement uses its original comparator. Integration of the prefix check, proof serialization, prover privacy and funded-payment verification remain open. SR1-F8 remains a release blocker.' % (selected['multiplication_rows'], selected['coefficient_entries'], baseline['multiplication_rows'], baseline['coefficient_entries'], expected[0], expected[1]))
    result = {'status': 'PASS', 'z3_version': z3.get_version_string(), 'input_bit_checks_charged_separately': 256, 'bitwise': baseline, 'prefix_profiles': profiles, 'original_replay': {'rows': expected[0], 'encoded_bytes': expected[1], 'system_sha256': expected[2]}, 'external_slh_replay': {'source_sha256': external_sha, 'exit': 0}, 'public_v07_sha256': PUBLIC, 'archive': archive(paragraph) if args.archive else 'disabled'}
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()

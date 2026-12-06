'''Check a quadratic BabyBear binding for a public affine coordinate pair.

The interface takes 512 already Boolean-constrained coordinate bits. The lookup
supplies 17 canonical BabyBear cells. The auxiliary digits are private wires.
Run with Python 3 on the Core pod from any directory.
'''
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = Path('implementation/formal')
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
BASELINE_HASH = 'c11b5139fc7d14c7c4fe67b1232a0241124cd545c64f8229e708597715bf4675'
PRIOR_HASH = 'ae81f3583868076d6817a139ac5971edaaa5ac1d1dd290cb857c6d8dc89873a3'
FIELD = 2013265921
LOW = 1 << 27
LIMB = 1 << 30
TAIL = 1 << 46
CURVE = (1 << 256) - (1 << 32) - 977
GENERATOR = (int('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798', 16), int('483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8', 16))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def formal_checks():
    require(FIELD == 15 * LOW + 1 and all(FIELD % d for d in range(2, math.isqrt(FIELD) + 1)), 'field primality')
    # Over this prime field b(b-1)=0 restricts a wire to 0 or 1. Once the
    # bits are Boolean, the following are bounded linear integer obligations.
    outcomes = {}

    def check(name, expected, *terms):
        solver = z3.Solver()
        solver.set(timeout=20000)
        solver.add(*terms)
        result = str(solver.check())
        require(result == expected, name + ': ' + result)
        outcomes[name] = result

    a, b, c, h, u, v, j, k, digit, wraps = z3.Ints('a b c h u v j k digit wraps')
    hi = a + 12 * b + 144 * c
    bounds = [a >= 0, a < 12, b >= 0, b < 12, c >= 0, c < 16, h >= 0, h < 2048]
    relation = hi == h + FIELD * wraps
    check('high_field_equality_lifts', 'unsat', *bounds, relation, wraps != 0)
    check('last_digit_below_15', 'unsat', *bounds, relation, c >= 15)
    check('unique_high_digits', 'unsat', *bounds, hi == h, z3.Or(a != h % 12, b != (h / 12) % 12, c != h / 144))
    valid = [u >= 0, u < LOW, j >= 0, j <= 14, digit >= 0, digit < FIELD]
    check('cell_equality_lifts', 'unsat', *valid, digit == u + LOW * j + FIELD * wraps, wraps != 0)
    check('cell_split_unique', 'unsat', *valid, v >= 0, v < LOW, k >= 0, k <= 14, u + LOW * j == v + LOW * k, z3.Or(u != v, j != k))
    # Dropping either 0..11 constraint must admit a second digit spelling.
    check('first_range_control', 'sat', a == 12, b == 0, c == 0, hi == 12)
    check('second_range_control', 'sat', a == 0, b == 12, c == 0, hi == 144)
    return outcomes


def bits4(n):
    return [(n >> i) & 1 for i in range(4)]


def parts(x, y):
    require(0 <= x < 1 << 256 and 0 <= y < 1 << 256, 'coordinate width')
    body = [(value >> (30 * i)) % LIMB for value in (x, y) for i in range(7)]
    tail = (x >> 210) + TAIL * (y >> 210)
    low = [(tail >> (27 * i)) % LOW for i in range(3)]
    return body, low, tail >> 81


def encode(x, y):
    body, low, high = parts(x, y)
    digits = [high % 12, (high // 12) % 12, high // 144]
    return body + [u + LOW * d for u, d in zip(low, digits)], [bits4(d) for d in digits]


def equations(x, y, cells, wires):
    # Host splitting below denotes linear combinations of the input bit wires.
    body, low, high = parts(x, y)
    digits = [sum(bit << i for i, bit in enumerate(group)) for group in wires]
    quadratic = [bit * (bit - 1) for group in wires for bit in group]
    quadratic.extend(group[2] * group[3] for group in wires[:2])
    linear = [left - right for left, right in zip(cells[:14], body)]
    linear.append(high - digits[0] - 12 * digits[1] - 144 * digits[2])
    linear.extend(cell - u - LOW * d for cell, u, d in zip(cells[14:], low, digits))
    return quadratic, linear


def accepts(x, y, cells, wires):
    if len(cells) != 17 or len(wires) != 3 or any(len(group) != 4 for group in wires):
        return False
    if any(not 0 <= value < FIELD for value in cells + [bit for group in wires for bit in group]):
        return False
    quadratic, linear = equations(x, y, cells, wires)
    return all(value % FIELD == 0 for value in quadratic + linear)


def decode(cells):
    require(len(cells) == 17 and all(0 <= value < FIELD for value in cells), 'cell encoding')
    require(all(value < LIMB for value in cells[:14]), 'body limb')
    a, b, c = [value // LOW for value in cells[14:]]
    high = a + 12 * b + 144 * c
    require(a < 12 and b < 12 and c < 15 and high < 2048, 'high word')
    low = sum((value % LOW) << (27 * i) for i, value in enumerate(cells[14:]))
    tail = low + (high << 81)
    body = [sum(cells[7 * j + i] << (30 * i) for i in range(7)) for j in range(2)]
    return body[0] + ((tail % TAIL) << 210), body[1] + ((tail // TAIL) << 210)


def high_word_panel():
    panels = 0
    for high in range(2048):
        for low in (0, (1 << 81) - 1):
            tail = (high << 81) + low
            x, y = (tail % TAIL) << 210, (tail // TAIL) << 210
            cells, wires = encode(x, y)
            require(accepts(x, y, cells, wires) and decode(cells) == (x, y), 'high-word round trip')
            panels += 1
    x = y = (1 << 256) - 1
    cells, wires = encode(x, y)
    require(decode(cells) == (x, y), 'full coordinate range')
    for i in range(17):
        changed = cells.copy()
        changed[i] = (changed[i] + 1) % FIELD
        require(not accepts(x, y, changed, wires), 'changed lookup cell')
    for i in range(12):
        changed = [group.copy() for group in wires]
        changed[i // 4][i % 4] = 2
        require(not accepts(x, y, cells, changed), 'non-Boolean auxiliary wire')
    for high, digits in ((12, [12, 0, 0]), (144, [0, 12, 0])):
        y = high << (81 - 46 + 210)
        cells = [0] * 14 + [d * LOW for d in digits]
        groups = [bits4(d) for d in digits]
        quadratic, linear = equations(0, y, cells, groups)
        require(sum(bool(q % FIELD) for q in quadratic) == 1 and not any(linear), 'isolated range control')
        require(not accepts(0, y, cells, groups), 'alternate high digits')
    return panels


def curve_panel():
    # The public corpus here is G through 256G, in affine generator order.
    gx, gy = GENERATOR
    x, y = GENERATOR
    wire = bytearray()
    for index in range(256):
        require((y * y - x**3 - 7) % CURVE == 0, 'curve equation')
        cells, wires = encode(x, y)
        row = struct.pack('<17I', *cells)
        recovered = list(struct.unpack('<17I', row))
        require(accepts(x, y, recovered, wires) and decode(recovered) == (x, y), 'serialized point')
        wire.extend(row)
        if index < 255:
            numerator, denominator = (3 * x * x, 2 * y) if index == 0 else (y - gy, x - gx)
            slope = numerator * pow(denominator % CURVE, -1, CURVE) % CURVE
            next_x = (slope * slope - x - gx) % CURVE
            x, y = next_x, (slope * (x - next_x) - y) % CURVE
    quadratic, linear = equations(x, y, cells, wires)
    require((len(quadratic), len(linear), len(wire)) == (14, 18, 17408), 'gadget or table counts')
    return {'points': 256, 'table_bytes': len(wire), 'table_sha256': sha(wire), 'quadratic': len(quadratic), 'linear': len(linear), 'auxiliary_bit_wires': 12}


def replay_existing(work):
    # Earlier release checks can annotate their draft. Give them private copies.
    repo = work / 'repo'
    for name in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / name, repo / name, ignore=shutil.ignore_patterns('__pycache__', 'target', '.venv'))
    scripts = ('release_slh128s_sibling_xor_cache_z3.py', 'release_sr1_coordinate_pair_17_cells_z3.py')
    outputs = {}
    for name in scripts:
        cmd = [sys.executable, str(repo / FORMAL / name)]
        run = subprocess.run(cmd, cwd=repo, capture_output=True, text=True, timeout=180)
        require(run.returncode == 0, name + '\n' + (run.stdout + run.stderr)[-2500:])
        outputs[name] = run.stdout
    records = [json.loads(line) for line in outputs[scripts[1]].splitlines() if line.strip().startswith('{') and line.strip().endswith('}')]
    result = next(r for r in records if r.get('status') == 'PASS' and 'tables' in r)
    table = result['tables']
    require((table['baseline_sha256'], table['candidate_sha256']) == (BASELINE_HASH, PRIOR_HASH), 'T1312 replay table hashes')
    require((table['baseline_bytes'], table['candidate_bytes'], table['points']) == (18432, 17408, 256), 'T1312 replay counts')
    require(len(result['proofs']) == 4 and set(result['proofs'].values()) == {'unsat'}, 'T1312 replay proofs')
    return {'external_slh_formal_exit': 0, 'prior_coordinate_proofs': result['proofs'], 'prior_table_hashes': [BASELINE_HASH, PRIOR_HASH]}


def update_draft(work, table, panels):
    begin = '// BEGIN SR1 MIXED RADIX COORDINATE BINDING'
    end = '// END SR1 MIXED RADIX COORDINATE BINDING'
    section = f'''{begin}
== A 17-cell account-coordinate lookup with quadratic checks

Turn 1312 reproduced the earlier 18,432-byte and 17,408-byte tables on 256 public points. Its radix encoding has a unique integer inverse. The Core replay accompanying this section checked both archived table digests.

A second encoding binds a lookup row to the coordinate bits already used by the account circuit. Seven 30-bit cells carry the low 210 bits of each coordinate. Concatenating the two 46-bit remainders gives 92 bits, with the x remainder first in little-endian order. Split the low 81 bits into three 27-bit words. Express the remaining 11-bit integer as `a + 12*b + 144*c`. The first two digits range from 0 through 11. The high-word equation bounds the third digit by 14. Add each digit times `2^27` to its corresponding low word. Each resulting cell is smaller than the BabyBear prime.

The gadget used {table['auxiliary_bit_wires']} auxiliary bits, {table['quadratic']} quadratic equations and {table['linear']} linear equations per coordinate pair. The count assumes the surrounding circuit supplies 512 Boolean-constrained coordinate bits and a lookup that binds all 17 field elements. It excludes lookup membership, coordinate range checks against the secp256k1 prime, and curve arithmetic. Z3 checked that the field equalities lift to unique integer decompositions. The executable checked {panels} boundary cases across all high words. The public points G through 256G serialized to {table['table_bytes']} bytes. Their table digest is `{table['table_sha256']}`. Integrated prover cost remains open.

=== Recovery proof size and release status

Turn 1310 serialized a seven-layer FRI transport fixture at 290,112 bytes for eight statements and 352,208 bytes for sixteen. Those batches cost 36,264 and 22,013 bytes per statement, respectively. The fixture leaves the wallet relation and its masking costs open. Turn 1311 found a minimum modeled single-recovery size of 62,449 bytes in the proven soundness regimes it swept. Its full-layer accounting supersedes the earlier 68-query estimate for trace authentication alone. F17 is closed. F18, the F19/F20 descriptor defects and the single-recovery size target remain open at this checkpoint. The council recorded one approval and an active Red-Team veto.
{end}
'''
    before = DRAFT.read_bytes()
    old = before.decode('utf-8')
    newline = '\r\n' if '\r\n' in old else '\n'
    section = section.replace('\n', newline)
    require(old.count(begin) == old.count(end) <= 1, 'ambiguous draft markers')
    if begin in old:
        head, tail = old.split(begin, 1)
        require(end in tail, 'draft marker order')
        updated = head + section.rstrip('\r\n') + tail.split(end, 1)[1]
    else:
        updated = old + newline * 2 + section
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
        handle.write(updated.encode('utf-8'))
    try:
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(work / 'draft-check.pdf')], cwd=ROOT, check=True, timeout=120)
        require(sha(PUBLIC.read_bytes()) == PUBLIC_HASH, 'published v0.7 digest')
        require(DRAFT.read_bytes() == before, 'draft changed during verification')
        if before != candidate.read_bytes():
            shutil.copymode(DRAFT, candidate)
            os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)


def main():
    checks = formal_checks()
    panels = high_word_panel()
    table = curve_panel()
    with tempfile.TemporaryDirectory(prefix='sitoshi-coordinate-air-') as tmp:
        work = Path(tmp)
        replay = replay_existing(work)
        update_draft(work, table, panels)
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(), 'proofs_and_controls': checks, 'high_word_panels': panels, 'gadget': table, 'replay': replay, 'public_v07_sha256': PUBLIC_HASH, 'archive': 'verified'}, sort_keys=True))


if __name__ == '__main__':
    main()

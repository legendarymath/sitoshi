"""Replay the native Boolean wire and certify the fixed-site SR-1 column budget."""
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2013265921
N = 32768
LDE = 524288
QUERIES = 121
BUDGET = 30 * 1024
CPP = Path('implementation/consensus/sr1_boolean_joint_root_full_wire.cpp')
SLH = Path('implementation/formal/release_slh128s_complete_fors_floor_z3.py')
ROWS = Path('specs/drafts/sit_bip_0501_r7_10_normative_row_offsets.py')
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
EXPECTED = {3901: (255509, 218357), 3902: (254069, 216885)}
MARK = '// release-sr1-two-row-radix-wire-v1'


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, cwd):
    proc = subprocess.run([str(x) for x in args], cwd=cwd, capture_output=True, text=True)
    if proc.returncode:
        raise RuntimeError(str(args) + '\n' + (proc.stdout + proc.stderr)[-3500:])
    return proc.stdout


def unsat(*conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    need(solver.check() == z3.unsat, str(solver))


def sites():
    root = pow(31, (P - 1) // LDE, P)
    need(pow(root, LDE, P) == 1 and pow(root, LDE // 2, P) != 1, 'LDE order')
    # Multiplication by the trace generator advances by LDE/N in this ordering.
    stride = LDE // N
    quarter = LDE // 4
    exponents = [(2 * q + offset) * stride + lane * quarter
                 for q in range(QUERIES) for offset in (0, 1) for lane in range(4)]
    points = [31 * pow(root, i, P) % P for i in exponents]
    need(len(points) == len(set(points)) == 968, 'distinct two-row sites')
    need(all(pow(x, N, P) != 1 for x in points), 'trace vanisher is zero')
    return points


def fixture(points):
    # The first 968 mask coefficients already span the evaluations. The square
    # minor is a Vandermonde matrix scaled by a nonzero vanisher at each site.
    random_source = random.Random(129001)
    factors = [(pow(x, N, P) - 1) % P for x in points]
    columns = []
    for col in range(9):
        coeff = [random_source.randrange(P) for _ in points]
        values = []
        for x, factor in zip(points, factors):
            mask = 0
            for c in reversed(coeff):
                mask = (mask * x + c) % P
            values.append((x * (col + 1) + factor * mask) % P)
        columns.append(values)
    return columns


def byte_width(states):
    return ((states - 1).bit_length() + 7) // 8


def encode(values, radix, length):
    number = 0
    for digit in values:
        need(0 <= digit < P, 'field digit outside canonical range')
        number = number * radix + digit
    return number.to_bytes(length, 'big')


def decode(data, radix, count, length):
    if len(data) != length:
        raise ValueError('wrong wire length')
    number = int.from_bytes(data, 'big')
    values = [0] * count
    for i in reversed(range(count)):
        number, values[i] = divmod(number, radix)
        if values[i] >= P:
            raise ValueError('noncanonical digit')
    if number:
        raise ValueError('unused codeword')
    return values


def strings_through(length):
    return ((1 << (8 * (length + 1))) - 1) // 255


def wire_check():
    a, b, u, v = z3.Ints('a b u v')
    unsat(a >= 0, b >= 0, u >= 0, u < P, v >= 0, v < P,
          P * a + u == P * b + v, z3.Or(a != b, u != v))
    cols = fixture(sites())
    rows = []
    for width in (8, 9):
        values = [digit for column in cols[:width] for digit in column]
        count = len(values)
        states = P ** count
        length = byte_width(states)
        fixed = (31 * count + 7) // 8
        for radix, size in ((1 << 31, fixed), (P, length)):
            data = encode(values, radix, size)
            need(decode(data, radix, count, size) == values, 'round trip')
        for bad in (data[1:], data + b'\x00', states.to_bytes(length, 'big')):
            try:
                decode(bad, P, count, length)
            except ValueError:
                continue
            raise ValueError('invalid radix wire accepted')
        need(strings_through(length - 1) < states <= 256 ** length, 'sharp worst-case size')
        need((states <= strings_through(BUDGET)) == (width == 8), 'budget counting')
        rows.append({'columns': width, 'evaluations': count, 'fixed31_bytes': fixed,
                     'radix_bytes': length, 'budget_minus_radix_bytes': BUDGET - length,
                     'packed_sha256': hashlib.sha256(data).hexdigest()})
    need([(r['fixed31_bytes'], r['radix_bytes']) for r in rows] == [(30008, 29918), (33759, 33658)], 'width regression')
    return rows


def documents(text):
    # The native process can emit a full JSON document or a one-line document
    # beside progress messages. Never scan the C++ source for expected values.
    try:
        yield json.loads(text)
        return
    except ValueError:
        pass
    for line in text.splitlines():
        try:
            yield json.loads(line)
        except ValueError:
            continue


def byte_fields(obj, path=()):
    if isinstance(obj, dict):
        for key, value in obj.items():
            yield from byte_fields(value, path + (str(key),))
    elif isinstance(obj, list):
        for index, value in enumerate(obj):
            yield from byte_fields(value, path + (str(index),))
    elif type(obj) is int:
        label = '.'.join(path).lower()
        if re.search(r'bytes?|wire|serializ|sizes?|length|total|(?:^|[._])b(?:[._]|$)', label) and not re.search(r'cpu|time|median|delta|saved', label):
            yield path, obj


def match_sizes(result):
    panels = result.get('panels') if isinstance(result, dict) else None
    need(isinstance(panels, list) and panels, 'native document lacks panels')
    need(result.get('status', 'PASS') == 'PASS', 'native status')
    # Match corresponding numeric fields across both published seeds. The full
    # dataset and the compact dispatch summary use different field names.
    per_seed = {}
    for seed in EXPECTED:
        matched = [p for p in panels if isinstance(p, dict) and p.get('seed') == seed]
        need(matched, 'missing native seed ' + str(seed))
        fields = dict(byte_fields(matched))
        per_seed[seed] = fields
    paths = []
    for i in (0, 1):
        common = set.intersection(*[{path for path, value in per_seed[s].items()
                                     if value == EXPECTED[s][i]} for s in EXPECTED])
        need(common, 'native byte-count mismatch, available fields ' + str(list(per_seed[3901])[:60]))
        paths.append(sorted(common)[0])
    return {'field_paths': ['.'.join(p) for p in paths],
            'bytes_by_seed': {s: [per_seed[s][p] for p in paths] for s in EXPECTED}}


def replay(scratch):
    mirror = scratch / 'repo'
    for directory in ('implementation', 'specs', 'benchmarks', 'site/data'):
        source = ROOT / directory
        if source.is_dir():
            shutil.copytree(source, mirror / directory, ignore=shutil.ignore_patterns('__pycache__', 'target', '.git'))
    for script in (SLH, ROWS):
        run([sys.executable, mirror / script], mirror)
    binary = scratch / 'boolean-wire'
    run(['g++', '-O2', '-std=c++17', mirror / CPP, '-o', binary, '-lcrypto'], mirror)
    # Start with an empty output directory so an old dataset cannot pass replay.
    output = scratch / 'native-output'
    (output / 'benchmarks').mkdir(parents=True)
    stdout = run([binary], output)
    candidates = list(documents(stdout))
    for path in output.rglob('*.json'):
        candidates.extend(documents(path.read_text(encoding='utf-8')))
    candidates = [doc for doc in candidates if isinstance(doc, dict) and 'panels' in doc]
    need(candidates, 'no fresh native panels: ' + stdout[-700:])
    return [match_sizes(doc) for doc in candidates]


def archive(scratch):
    note = '''
// release-sr1-two-row-radix-wire-v1
== SR-1 direct trace openings and the 30 KiB budget

At 121 disjoint radix-four query groups, reading the current and successor rows exposes 968 BabyBear values per column. For independently masked columns, these values can take every field tuple at the fixed sites. The mask evaluation matrix contains a square Vandermonde minor, scaled at each site by the nonzero trace vanisher.

Eight columns occupy 30,008 bytes with 31-bit field elements. Encoding the same tuple as one base-2,013,265,921 integer occupies 29,918 bytes, leaving 802 bytes for authentication and the rest of the proof. Nine columns require a worst-case 33,658 bytes even when the encoding may vary in length. The count assumes the verifier recovers every direct value and knows the sites and width. A protocol that opens linear combinations has a different recovery requirement.

The native Boolean fixtures reproduced 255,509 and 254,069 bytes with separate roots and 218,357 and 216,885 bytes with a shared root. The complete seed-recovery relation and its privacy proof remain under review. SR1-F17 charges ten base-field coordinates per full-degree out-of-domain opening, raising the two-row bound to 988 for one such point per offset. The direct wire calculation above uses zero out-of-domain openings.
'''
    old = DRAFT.read_bytes()
    paragraph = note.strip().encode('utf-8')
    if MARK.encode() in old:
        need(paragraph in old.replace(b'\r\n', b'\n'), 'existing archival entry differs')
        return 'already recorded'
    newline = b'\r\n' if b'\r\n' in old else b'\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        temp = Path(f.name)
    try:
        temp.write_bytes(old + newline * 2 + paragraph.replace(b'\n', newline) + newline)
        shutil.copymode(DRAFT, temp)
        preview = scratch / 'preview.pdf'
        run(['typst', 'compile', '--root', ROOT, temp, preview], ROOT)
        need(preview.is_file() and preview.stat().st_size > 0, 'empty archival preview')
        need(DRAFT.read_bytes() == old, 'archival draft changed during preview')
        os.replace(temp, DRAFT)
    finally:
        temp.unlink(missing_ok=True)
    return 'recorded after preview'


def main():
    need(sha(PUBLIC) == PUBLIC_SHA, 'public v0.7 digest')
    rows = wire_check()
    with tempfile.TemporaryDirectory() as work:
        scratch = Path(work)
        native = replay(scratch)
        report = {'wire': rows, 'native': native, 'public_v07_sha256': PUBLIC_SHA,
                  'source_sha256': {str(path): sha(ROOT / path) for path in (CPP, SLH, ROWS)},
                  'z3_version': z3.get_version_string(), 'scope': 'Independent direct openings at fixed base-field sites'}
        report['archive'] = archive(scratch)
    print(json.dumps(dict(report, status='PASS'), sort_keys=True))


if __name__ == '__main__':
    main()

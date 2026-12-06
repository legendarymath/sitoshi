"""Check the prefix capacity of the sorted two-loss receipt from Turn 2331.

The new execution tests the ID field. Wire accounting outside the field comes
from the published regtest receipt. Run from any working directory.
"""
import hashlib
import itertools
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
from math import comb

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
F3 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f3_literal_charge_table.py'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
COUNT = 256
LIMIT = 50_000
HIGH_VALUES = 1024
LOW_BASE = 1 << 32
PREFIX_LIMIT = HIGH_VALUES * LOW_BASE
RANK_COUNT = comb(HIGH_VALUES + COUNT - 1, COUNT)
RANK_BYTES = ((RANK_COUNT - 1).bit_length() + 7) // 8
FORMAT = b'\x01'  # Local to this research fixture.
FIELD_BYTES = 1 + RANK_BYTES + 4 * COUNT
TITLE = 'Capacity of sorted payment identifiers after two losses'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def receipt_remainder():
    # Transcribed fields from the published Turn 2331 RunPod stdout. The two
    # encodings used the same mined block. Independently subtract each table.
    rows = [
        # request, compact, repair, ID table, combined
        (57, 1385, 48499, 1088, 49941),  # 40-bit Elias–Fano
        (57, 1641, 48499, 1344, 50197),  # 48-bit Elias–Fano
        (57, 1833, 48499, 1536, 50389),  # 48-bit plain
    ]
    remainders = set()
    for request, compact, repair, table, total in rows:
        require(request + compact + repair == total, 'receipt component sum')
        remainders.add(total - table)
    require(remainders == {48853}, 'encodings disagree on fixed wire costs')
    return remainders.pop()


def rank_highs(highs):
    # Insert one separator per position to turn weak order into strict order.
    return sum(comb(high + i, i + 1) for i, high in enumerate(highs))


def unrank_highs(rank, count, alphabet):
    stop = alphabet + count - 1
    require(0 <= rank < comb(stop, count), 'unused rank')
    highs = [0] * count
    for k in range(count, 0, -1):
        left, right = k - 1, stop
        while right - left > 1:
            mid = (left + right) // 2
            if comb(mid, k) <= rank:
                left = mid
            else:
                right = mid
        highs[k - 1] = left - (k - 1)
        rank -= comb(left, k)
        stop = left
    require(rank == 0, 'incomplete rank decomposition')
    return highs


def check_ids(ids):
    require(len(ids) == COUNT, 'wrong payment count')
    require(all(0 <= x < PREFIX_LIMIT for x in ids), 'prefix out of range')
    require(all(a < b for a, b in zip(ids, ids[1:])), 'duplicate or unordered prefix')


def encode(ids):
    check_ids(ids)
    highs = [x // LOW_BASE for x in ids]
    lows = b''.join((x % LOW_BASE).to_bytes(4, 'big') for x in ids)
    return FORMAT + rank_highs(highs).to_bytes(RANK_BYTES, 'big') + lows


def decode(field):
    require(len(field) == FIELD_BYTES and field[:1] == FORMAT, 'invalid frame')
    split = 1 + RANK_BYTES
    highs = unrank_highs(int.from_bytes(field[1:split], 'big'), COUNT, HIGH_VALUES)
    lows = [int.from_bytes(field[i:i + 4], 'big') for i in range(split, len(field), 4)]
    ids = [hi * LOW_BASE + lo for hi, lo in zip(highs, lows)]
    check_ids(ids)
    return ids


def check_codec():
    # Independent oracle orders every small-domain tuple by its last differing
    # element. Both production algorithms must agree with that enumeration.
    toy = sorted(itertools.combinations_with_replacement(range(6), 3), key=lambda t: t[::-1])
    for ordinal, highs in enumerate(toy):
        require(rank_highs(highs) == ordinal, 'rank differs from enumeration')
        require(tuple(unrank_highs(ordinal, 3, 6)) == highs, 'inverse differs from enumeration')
    samples = [list(range(COUNT)), list(range(PREFIX_LIMIT - COUNT, PREFIX_LIMIT)),
               [i * 4 * LOW_BASE for i in range(COUNT)]]
    for seed in range(24):
        samples.append(sorted(random.Random(seed).sample(range(PREFIX_LIMIT), COUNT)))
    for ids in samples:
        field = encode(ids)
        require(len(field) == FIELD_BYTES and decode(field) == ids, 'full-width round trip')
    good = encode(samples[0])
    split = 1 + RANK_BYTES
    bad_fields = [b'\xff' + good[1:], good[:-1], good + b'\x00',
                  FORMAT + RANK_COUNT.to_bytes(RANK_BYTES, 'big') + good[split:],
                  good[:split + 4] + good[split:split + 4] + good[split + 8:],
                  good[:split] + good[split + 4:split + 8] + good[split:split + 4] + good[split + 8:]]
    for malformed in bad_fields:
        try:
            decode(malformed)
        except ValueError:
            continue
        raise AssertionError('malformed field accepted')
    return {'enumerated_small_domain': len(toy), 'full_width_roundtrips': len(samples),
            'invalid_frames_rejected': len(bad_fields)}


def expect(label, terms, expected):
    solver = z3.Solver()
    solver.add(*terms)
    outcome = solver.check()
    require(outcome == expected, f'{label}: {outcome}, expected {expected}')
    return str(outcome)


def capacity(fixed):
    available = LIMIT - fixed
    # Count even zero-length fields and donate the selector byte to a competing
    # codec. Distinct sorted prefixes alone already require this many messages.
    distinct43 = comb(1 << 43, COUNT)
    all_strings = (256 ** (available + 1) - 1) // 255
    require(distinct43 > all_strings, '43-bit counting certificate failed')
    required_bits = (distinct43 - 1).bit_length()
    hi, lo, x, y, i = z3.Ints('hi lo x y i')
    h1, h2 = z3.Ints('h1 h2')
    pair = [0 <= x, x < y, y < PREFIX_LIMIT]
    proofs = {
        'ordered_prefixes_have_ordered_highs': expect('high order', pair + [x / LOW_BASE > y / LOW_BASE], z3.unsat),
        'weak_high_order_maps_to_strict_subset': expect('separators', [0 <= i, i < COUNT - 1,
            0 <= h1, h1 <= h2, h2 < HIGH_VALUES, h1 + i >= h2 + i + 1], z3.unsat),
        'equal_highs_have_strict_low_order': expect('low order', pair + [x / LOW_BASE == y / LOW_BASE,
            x % LOW_BASE >= y % LOW_BASE], z3.unsat),
        'split_reconstructs_every_prefix': expect('split', [0 <= x, x < PREFIX_LIMIT, hi == x / LOW_BASE,
            lo == x % LOW_BASE, x != hi * LOW_BASE + lo], z3.unsat),
        'same_high_positive_control': expect('control', pair + [x / LOW_BASE == y / LOW_BASE], z3.sat),
    }
    require(fixed + FIELD_BYTES <= LIMIT, '42-bit field exceeds measured allowance')
    return {'rank_B': RANK_BYTES, 'low_words_B': COUNT * 4, 'field_with_selector_B': FIELD_BYTES,
            'modeled_total_B': fixed + FIELD_BYTES, 'margin_B': available - FIELD_BYTES,
            'allowance_B': available, 'distinct_43bit_sets_fixed_length_min_bits': required_bits,
            'distinct_43bit_sets_exceed_all_variable_length_fields': distinct43 > all_strings,
            'maximum_uniform_prefix_bits_under_fixed_envelope': 42, 'z3_checks': proofs}


def replay_f3():
    run = subprocess.run([sys.executable, str(F3)], cwd=ROOT, capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError((run.stdout + run.stderr)[-3000:])
    lines = [line for line in run.stdout.splitlines() if line.startswith('PASS:') and 'R6.5-F3' in line]
    require(len(lines) == 1 and all(word in lines[0] for word in ('26/26', '106 vectors', 'unsat', 'control sat')),
            'F3 replay differs from Turn 2325')
    return lines[0]


def archive(row):
    digest = hashlib.sha256((ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf').read_bytes()).hexdigest()
    require(digest == V13, 'public v1.3 digest mismatch')
    body = (f'\n\n== {TITLE}\n\n'
            'Turn 2331 reconstructed its sorted block with two missing payments. Three wire layouts give the same '
            '48,853 bytes outside the identifier table. Holding those bytes fixed leaves 1,147 bytes for the table. '
            f'The release checker encoded 256 distinct sorted 42-bit prefixes in {row["field_with_selector_B"]:,} bytes '
            f'including a selector. The high ten bits use a {RANK_BYTES}-byte combination rank. Each low word uses four bytes. '
            f'The modeled exchange totals {row["modeled_total_B"]:,} bytes, leaving {row["margin_B"]} bytes.\n\n'
            'A counting bound also covers variable-length encodings. There are more distinct sorted sets of 256 '
            '43-bit prefixes than byte strings of all lengths through 1,147 bytes combined. The bound assumes a '
            'self-contained table, exact prefix recovery, and the same surrounding fields. The codec rejects '
            'duplicate prefixes. Ambiguous matches require fallback. Full-block reconstruction with this new field '
            'still needs a regtest receipt. The fixture uses an optional payment order and includes unpriced QRUOV-q31.\n')
    original = DRAFT.read_bytes()
    current = original.decode('utf-8')
    if body in current:
        return digest, 'already current'
    require(TITLE not in current, 'section already exists with different evidence')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(original + body.encode('utf-8'))
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'draft.pdf')],
                           cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == original, 'draft changed during compilation')
        shutil.copymode(DRAFT, candidate)
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return digest, 'updated'


def main():
    fixed = receipt_remainder()
    codec = check_codec()
    row = capacity(fixed)
    f3 = replay_f3()
    digest, draft = archive(row)
    print(json.dumps({'status': 'PASS', 'baseline': 'Turn 2331 published RunPod receipt',
                      'fixed_wire_B': fixed, 'codec': codec, 'capacity': row, 'z3': z3.get_version_string(),
                      'F3_arithmetic_replay': f3, 'public_v13_sha256': digest, 'draft': draft,
                      'scope': 'Field round trips and a counting bound. The 42-bit full exchange is modeled. CPU price veto remains open.'}, sort_keys=True))


if __name__ == '__main__':
    main()

"""Replay historical block weights and bound a fixed-envelope SQIsign projection."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
LIMIT = 4_000_000
COINBASE = 612
MARKER = '// release-receipt: sqisign-fresh-payment-weight-v1'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
    'release_sr1h_scalar_range_prefix_deficits_z3.py': '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact_size(n):
    if n < 253:
        return bytes([n])
    for width, prefix in [(2, 253), (4, 254), (8, 255)]:
        if n < 1 << (8 * width):
            return bytes([prefix]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize out of range')


def fields(pk, sig):
    return sum(n + len(compact_size(n)) for n in (pk, sig))


def block_weight(count, payment):
    return 4 * (80 + len(compact_size(count + 1))) + COINBASE + count * payment


def formal_controls():
    results = {}
    for name, expected in REPLAYS.items():
        path = Path(__file__).with_name(name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == expected, f'replay source changed: {name}')
        subprocess.run([sys.executable, str(path)], cwd=ROOT, check=True, timeout=180, stdout=subprocess.DEVNULL)
        results[name] = expected
    return results


def check_projection():
    # These are mined Core rows from Turn 1940, including the one-more-payment controls.
    for n, payment, mined, next_wu in [(2052, 1948, 3998240, 4000188), (1126, 3550, 3998244, 4001794)]:
        require(block_weight(n, payment) == mined, 'mined block mismatch')
        require(block_weight(n + 1, payment) == next_wu, 'one-more-payment mismatch')
        require(mined <= LIMIT < next_wu, 'mined boundary mismatch')
    falcon = fields(897, 666)
    sqisign = fields(83, 200)
    require((4 * falcon, 22 * sqisign, sqisign) == (6276, 6270, 285), 'Turn 1945 field widths changed')
    require(23 * sqisign > 4 * falcon, 'disclosure boundary mismatch')
    shared_wu = 1948 - falcon
    payment = shared_wu + sqisign  # Hypothesis: only these two witness fields change.
    require((shared_wu, payment) == (379, 664), 'fixed-envelope projection mismatch')
    n = z3.Int('non_coinbase_payments')
    count = n + 1
    width = z3.If(count < 253, 1, z3.If(count <= 65535, 3, z3.If(count <= 4294967295, 5, 9)))
    weight = 4 * (80 + width) + COINBASE + n * payment
    solver = z3.Solver()
    solver.add(n >= 0, count < 2**64)
    def check(*terms):
        solver.push()
        solver.add(*terms)
        result = solver.check()
        solver.pop()
        return result
    last = (LIMIT - COINBASE - 4 * (80 + 3)) // payment
    require(last == 6022 and check(n == last, weight <= LIMIT) == z3.sat, 'last fitting count missing')
    require(check(n > last, weight <= LIMIT) == z3.unsat, 'larger fitting count or inconclusive solver')
    end = block_weight(last, payment)
    following = block_weight(last + 1, payment)
    require((end, following) == (3999552, 4000216), 'serialized boundary mismatch')
    require(check(n == last + 1, weight == following) == z3.sat, 'relaxed-limit control failed')
    return {'common_transaction_wu': shared_wu, 'projected_payment_wu': payment, 'largest_fitting_count': last, 'block_wu': end, 'one_more_wu': following, 'larger_count_at_limit': 'unsat', 'relaxed_limit_control': 'sat'}


def record(section):
    before = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in before else '\n'
    addition = section.replace('\n', newline).encode('utf-8')
    if MARKER.encode() in before:
        require(before.count(MARKER.encode()) == 1 and addition in before, 'archive receipt differs')
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
        stage = Path(out.name)
    try:
        stage.write_bytes(before + newline.encode() * 2 + addition)
        shutil.copymode(DRAFT, stage)
        with tempfile.TemporaryDirectory() as scratch:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(Path(scratch) / 'draft.pdf')], cwd=ROOT, check=True, timeout=240)
        require(DRAFT.read_bytes() == before, 'archival draft changed during validation')
        os.replace(stage, DRAFT)
    finally:
        stage.unlink(missing_ok=True)
    return 'recorded'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    projection = check_projection()
    controls = formal_controls()
    section = f'''{MARKER}
== Fresh-key SQIsign payment weight

Turn 1945 measured 83 public-key bytes and 200 signature bytes for SQIsign-p324-3. The two CompactSize prefixes brought each disclosure to 285 bytes. In the same experiment, 22 distinct SQIsign disclosures used 6,270 of the 6,276 bytes occupied by four Falcon-padded-512 disclosures. Median warm verification time for the complete group of 22 was 86.1879055 ms on one host core.

Turn 1940 mined 2,052 fresh-key Falcon payments at 1,948 WU per payment. Deducting its 1,569 witness-field bytes leaves {projection['common_transaction_wu']} WU per payment. A hypothetical transaction retaining that remainder and substituting the two SQIsign fields weighs {projection['projected_payment_wu']} WU. With the measured 612 WU coinbase, an 80-byte header and the serialized transaction count, {projection['largest_fitting_count']:,} such payments weigh {projection['block_wu']:,} WU. One more raises the weight to {projection['one_more_wu']:,} WU. Z3 excluded every larger count under the 4,000,000 WU limit. This projection covers serialized weight only. SQIsign script validation, a consensus work charge and mined SQIsign capacity remain unverified.
'''
    archival = record(section) if args.record else 'check only'
    print(json.dumps({'status': 'PASS', 'archive': archival, 'formal_replays': controls, 'projection': projection, 'z3': z3.get_version_string()}, sort_keys=True))


if __name__ == '__main__':
    main()

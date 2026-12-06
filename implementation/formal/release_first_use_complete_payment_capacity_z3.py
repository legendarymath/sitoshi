import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
WIRE_LIMIT = 50_000
WU_BUDGET = 4_000_000 - 4_000
SQI_STACK = 286
FALCON_STACK = 1_549
SQI_CHARGE = 77_870  # Fixed Turn 1530 scenario, not a registered row.
MARKER = '// release-first-use-complete-payment-capacity-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def compact_width(count):
    for limit, width in ((253, 1), (2**16 + 1, 3), (2**32, 5), (2**64, 9)):
        if 0 <= count < limit:
            return width
    raise ValueError('Count outside CompactSize range')


def frame(transactions):
    # Each pair counts SQIsign and Falcon inputs in one transaction. Each
    # sender has its own 41-byte input and 43-byte output. Authorization
    # lengths already include their complete witness-stack framing.
    wire = raw_weight = charged = 0
    for sqi, falcon in transactions:
        count = sqi + falcon
        require(min(sqi, falcon) >= 0 and count > 0, 'Invalid fixture')
        stripped = 8 + 2 * compact_width(count) + 84 * count
        witness = 2 + sqi * SQI_STACK + falcon * FALCON_STACK
        wire += stripped + witness
        raw_weight += 4 * stripped + witness
        charged += 4 * stripped + witness + sqi * (SQI_CHARGE - SQI_STACK)
    return {'wire_B': wire, 'raw_WU': raw_weight, 'scenario_WU': charged}


def partition(sqi, falcon, count):
    # Give each transaction one payment, then place the rest in the last.
    payments = [(1, 0)] * sqi + [(0, 1)] * falcon
    require(1 <= count <= len(payments), 'Invalid partition')
    tail = payments[count - 1:]
    return payments[:count - 1] + [(sum(s for s, f in tail), sum(f for s, f in tail))]


def replay_core_fixtures():
    # Literal observations from Turn 1539. These check both the pricing
    # convention and the wire reconstruction against the earlier Core run.
    fixtures = [
        (44, 64, (49_708, 67_756, 3_481_452)),
        (43, 64, (50_971, 69_019, 3_405_131)),
        (43, 1, (50_215, 66_373, 3_402_485)),
    ]
    for sqi, groups, expected in fixtures:
        result = frame(partition(sqi, 64 - sqi, groups))
        actual = tuple(result[k] for k in ('wire_B', 'raw_WU', 'scenario_WU'))
        require(actual == expected, f'Turn 1539 fixture mismatch: {actual} != {expected}')


def certify():
    sqi, falcon, groups = z3.Ints('sqi falcon groups')
    total = sqi + falcon
    # Every transaction needs at least two one-byte counts. Wider counts
    # only raise costs. UNSAT on these lower bounds covers all partitions,
    # including any with counts above 252. Concrete witnesses use frame().
    wire_floor = (84 + SQI_STACK) * sqi + (84 + FALCON_STACK) * falcon + 12 * groups
    charge_floor = (336 + SQI_CHARGE) * sqi + (336 + FALCON_STACK) * falcon + 42 * groups
    solver = z3.Solver()
    solver.set(timeout=10_000)
    solver.add(sqi >= 0, falcon >= 0, groups >= 1, groups <= total,
               wire_floor < WIRE_LIMIT, charge_floor <= WU_BUDGET)
    checks = {}
    def check(name, condition, expected):
        solver.push()
        solver.add(condition)
        result = solver.check()
        detail = str(solver.model()) if result == z3.sat else str(result)
        solver.pop()
        require(result == expected, f'{name}: {detail}, expected {expected}')
        checks[name] = str(result)

    check('70_or_more_payments', total >= 70, z3.unsat)
    check('69_with_other_sqi_count', z3.And(total == 69, sqi != 50), z3.unsat)
    check('69_in_40_or_more_transactions', z3.And(total == 69, groups >= 40), z3.unsat)
    check('69_or_more_separate', z3.And(total >= 69, groups == total), z3.unsat)
    check('69_at_grouping_boundary', z3.And(total == 69, groups == 39), z3.sat)
    check('68_separate', z3.And(total == 68, groups == total), z3.sat)
    return checks


def archive(section):
    original = DRAFT.read_bytes()
    addition = section.encode('utf-8')
    if MARKER.encode() in original:
        require(addition in original, 'Existing capacity section differs from replay')
        return 'matching section already present'
    candidate = original.rstrip(b'\r\n') + b'\n\n' + addition + b'\n'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temp:
        # Keep the source beside the real draft for relative Typst imports.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            staged = Path(f.name)
        try:
            staged.write_bytes(candidate)
            output = Path(temp) / 'draft-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(output)],
                           cwd=ROOT, check=True, timeout=120)
            require(output.read_bytes().startswith(b'%PDF-'), 'Missing compiled draft')
            require(DRAFT.read_bytes() == original, 'Draft changed during verification')
            os.chmod(staged, DRAFT.stat().st_mode & 0o777)
            os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return 'compiled and recorded'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    replay_core_fixtures()
    checks = certify()
    shared = frame(partition(50, 19, 39))
    adjacent = frame(partition(50, 19, 40))
    separate = frame(partition(49, 19, 68))
    for result in (shared, separate):
        require(result['wire_B'] < WIRE_LIMIT and result['scenario_WU'] <= WU_BUDGET,
                f'Concrete boundary fixture failed: {result}')
    require(adjacent['wire_B'] >= WIRE_LIMIT and adjacent['scenario_WU'] <= WU_BUDGET,
            'Adjacent fixture did not isolate the wire boundary')
    section = f'''{MARKER}
== Complete first-use payments under two budgets

Turn 1539 measured 49,708 wire bytes and 67,756 raw WU for 64 separate payments with 44 SQIsign and 20 triplet-packed Falcon keys. Under the Turn 1530 research price of 77,870 WU per SQIsign authorization, the same payments cost 3,481,452 charged WU. Each sender uses a distinct first-use key, spends one input and creates one 43-byte output.

With a strict 50,000-byte limit across all payment transactions and 4,000 WU reserved from the block budget, at most 68 payments can each have their own transaction. A concrete layout with 49 SQIsign and 19 Falcon payments uses {separate['wire_B']:,} bytes and {separate['scenario_WU']:,} charged WU.

Sharing transactions raises the maximum to 69 payments. All feasible layouts at that count require exactly 50 SQIsign and 19 Falcon authorizations. Framing them in 39 transactions takes {shared['wire_B']:,} bytes and {shared['scenario_WU']:,} charged WU. A fortieth transaction brings the total to {adjacent['wire_B']:,} bytes. Z3 excluded every layout with 70 or more payments, including layouts with wider CompactSize counts. The byte limit applies to the payment transactions. The weight reserve covers other block data.

These bounds apply to the fixed R6.27 price and the two first-use encodings tested in Turn 1539. SQIsign remains unregistered. The calculation establishes payment capacity for that pricing scenario. Consensus admission, relay and signature aggregation are separate questions.'''
    outcome = archive(section) if args.archive else 'read-only replay'
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(),
                      'turn_1539_fixtures_matched': 3, 'proofs': checks,
                      'separate_68': separate, 'shared_69_in_39': shared,
                      'shared_69_in_40': adjacent, 'archive': outcome,
                      'section_sha256': hashlib.sha256(section.encode()).hexdigest()}, sort_keys=True))


if __name__ == '__main__':
    main()

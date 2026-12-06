"""Reconcile the Turn 2102 timing workload with M4 and R6.8 input accounting."""
import fcntl
import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

from z3 import And, Ints, Not, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
HANDOFF = ROOT / 'specs/drafts/sit_bip_0304_r6_10_1_fe1_1641_record_handoff.py'
HANDOFF_PASS = 'R6101_FE1_1641_FALCON_1471_RECORD_CLOSED_HANDOFF_LISTED'
LIMIT = 4_000_000
ML, FALCON = 3834, 1471
DISCLOSURE, REFERENCE = 3973, 2658
EXTRA = max(ML, DISCLOSURE) - max(ML, REFERENCE)
TRIPLE = 2 * ML + FALCON
TITLE = '= How much of the two-worker payment queue fits under M4?'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def reproduce_price(honest_checks, upper_ratio):
    spread = 1 + Fraction(105, 100) * (Fraction(upper_ratio) - 1)
    price = Fraction(5 * LIMIT, 6 * honest_checks) * spread
    return -(-price.numerator // price.denominator)


def capacity_receipt():
    # The decimal inputs are the published M4 receipt values. No fresh timings.
    prices = [reproduce_price(1024, k) for k in ('1.169245', '1.157179')]
    slh = reproduce_price(496, '1.177911')
    require(prices == [3834, 3793] and slh == 7976, 'M4 printed price mismatch')
    require(EXTRA == 139, 'Turn 2104 disclosure premium mismatch')
    triples, disclosed, other = Ints('triples disclosed other_wu')
    # Each triple is two ML checks and one Falcon check. Other weight includes
    # every charge above these per-input amounts, including excess Falcon weight.
    domain = And(triples >= 0, disclosed >= 0, disclosed <= 2 * triples, other >= 0)
    charged = TRIPLE * triples + EXTRA * disclosed + other
    fit = charged <= LIMIT
    checks = {}

    def examine(name, expected, *terms):
        solver = Solver()
        solver.add(domain, *terms)
        result = solver.check()
        require(result == expected, f'{name}: expected {expected}, got {result}')
        checks[name] = str(result)

    # The quotient is defined here only for a nonnegative remaining budget.
    remaining = LIMIT - EXTRA * disclosed - other
    examine('integer_capacity_formula', unsat,
            fit != And(remaining >= 0, triples <= remaining / TRIPLE))
    examine('turn_2102_queue_fits', unsat, triples == 512, fit)
    examine('at_least_438_triples_fit', unsat, triples >= 438, fit)
    examine('437_in_floor_model', sat, triples == 437, disclosed == 0, other == 0, fit)
    examine('437_with_46_or_more_disclosures', unsat, triples == 437, disclosed >= 46, fit)
    examine('437_with_45_disclosures_and_two_other_wu', sat,
            triples == 437, disclosed == 45, other == 2, fit)
    examine('437_with_45_disclosures_and_more_other_wu', unsat,
            triples == 437, disclosed == 45, other > 2, fit)
    examine('all_ml_disclosed_at_424_in_floor_model', sat,
            triples == 424, disclosed == 2 * triples, other == 0, fit)
    examine('all_ml_disclosed_at_425_or_more', unsat,
            triples >= 425, disclosed == 2 * triples, fit)
    floor = 512 * TRIPLE
    return {'printed_m4_prices_reproduced_wu': {'ml': prices, 'slh': slh},
            'queue_minimum_wu': floor, 'queue_excess_wu': floor - LIMIT,
            'two_ml_one_falcon_floor_wu': TRIPLE, 'ml_disclosure_extra_wu': EXTRA,
            'triple_ceiling': LIMIT // TRIPLE, 'wu_left_at_ceiling': LIMIT % TRIPLE,
            'all_ml_disclosed_triple_ceiling': LIMIT // (TRIPLE + 2 * EXTRA),
            'z3': checks}


def archive(receipt):
    section = f'''{TITLE}

Turn 2102 gave two workers a queue of 1,024 ML-DSA-44 checks and 512 padded Falcon-512 checks. Starting the workers on different algorithms gave a median completion-time ratio of 0.93428 on sibling threads and 1.00229 on separate physical cores. The opposite order finished sooner in eight of eight sibling trials and two of eight separate-core trials. These measurements cover stock verification with keys already in memory.

At the R6.5.M4 floors of 3,834 and 1,471 WU per check, that queue requires at least {receipt['queue_minimum_wu']:,} WU. It exceeds the block ceiling by {receipt['queue_excess_wu']:,} WU before transaction overhead. Two ML-DSA checks and one Falcon check cost at least {TRIPLE:,} WU together. A block can therefore contain at most {receipt['triple_ceiling']} such groups, with {receipt['wu_left_at_ceiling']:,} WU left at that count for every cost above the floors.

The Turn 2104 ML-DSA disclosure input weighs 3,973 WU. Its reference input weighs 2,658 WU and incurs the 3,834 WU floor. Each disclosure therefore consumes another {EXTRA} WU. At 437 groups, 45 disclosures leave just 2 WU for all remaining costs, and a 46th already exceeds the block ceiling. If every ML-DSA input discloses its key, the upper bound falls to {receipt['all_ml_disclosed_triple_ceiling']} groups before other costs. Z3 checked these integer bounds. Establishing an achievable block size would also require serialized transactions, valid reference targets, coinbase weight and block framing. The queue timings supply no new consensus price.
'''
    directory = os.open(DRAFT.parent, os.O_RDONLY)
    try:
        fcntl.flock(directory, fcntl.LOCK_EX)
        original = DRAFT.read_bytes()
        previous = original.decode('utf-8')
        if TITLE in previous:
            require(previous.count(TITLE) == 1 and section in previous, 'archive section differs')
            return 'already present'
        with tempfile.TemporaryDirectory() as outdir:
            with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
                candidate = Path(f.name)
            try:
                candidate.write_bytes(original + b'\n\n' + section.encode('utf-8'))
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                                str(Path(outdir) / 'private.pdf')], cwd=ROOT, check=True)
                require(DRAFT.read_bytes() == original, 'draft changed during compile')
                candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
                os.replace(candidate, DRAFT)
            finally:
                candidate.unlink(missing_ok=True)
        return 'appended after private compile'
    finally:
        os.close(directory)


def main():
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'public v1.1 digest mismatch')
    receipt = capacity_receipt()
    replay = subprocess.run([sys.executable, str(HANDOFF)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, check=True, timeout=180)
    require(HANDOFF_PASS in replay.stdout, 'missing SIT-BIP-0304 handoff receipt')
    receipt.update({'handoff': HANDOFF_PASS, 'public_v1_1_sha256': PUBLIC_SHA,
                    'timing_source_turn': 2102, 'fresh_cpu_timings': False,
                    'serialized_block_constructed': False})
    receipt['archive'] = archive(receipt)
    print(json.dumps({'status': 'PASS', **receipt}, sort_keys=True))


if __name__ == '__main__':
    main()

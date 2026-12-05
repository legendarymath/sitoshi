"""Verify fixed-cohort funding confirmation budgets and replay the LMS wire ledger.

Run from any directory. Pass --record to typeset and update the archival draft.
The risk calculation uses a race starting at the funding block's parent, a
constant competing hash share, independent block discoveries and ties counted
as success. A checkpoint is fixed by height in advance. Its block identifier
labels the realized history. This is an unconditional model calculation.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from math import comb
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
Q = Fraction(3, 10)
TARGET = Fraction(1, 1_000_000)
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
START = '// BEGIN release_0413_confirmation_portfolio_z3'
END = '// END release_0413_confirmation_portfolio_z3'


def check(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(maxsize=None)
def race(d):
    """Twice the upper binomial tail after 2d-1 discoveries, exactly."""
    check(d >= 1, 'positive confirmation depth required')
    n = 2 * d - 1
    a, b = Q.numerator, Q.denominator
    numerator = sum(comb(n, k) * a**k * (b-a)**(n-k) for k in range(d, n+1))
    return Fraction(2 * numerator, b**n)


def stopping_race(d):
    """Independent calculation at the instant the honest branch reaches d."""
    honest = 1 - Q
    prob = honest**d
    behind = Fraction(0)
    eventual = Fraction(0)
    for k in range(d):
        behind += prob
        eventual += prob * (Q / honest)**(d-k)
        prob *= Q * Fraction(d+k, k+1)
    return 1 - behind + eventual


def risk_sum(d, offsets):
    return sum(count * race(d + offset) for offset, count in offsets.items())


def minimum_depth(offsets):
    for d in range(1, 513):
        if risk_sum(d, offsets) <= TARGET:
            check(d == 1 or risk_sum(d-1, offsets) > TARGET, 'minimum depth')
            return d
    raise ValueError('depth search exhausted')


def funding_events(refs):
    """An event concerns a confirming block at a checkpoint, across all its outputs."""
    events = {}
    for block, funding_height, tip, signing_height in refs:
        key = (block, tip)
        heights = (funding_height, signing_height)
        check(signing_height >= funding_height, 'future funding block')
        check(events.setdefault(key, heights) == heights, 'inconsistent event heights')
    return [tip_height - funding_height + 1 for funding_height, tip_height in events.values()]


def formal_budget():
    # After ordering events, charge each outcome only to the first event it hits.
    old, newly_hit, next_marginal, old_limit, next_limit = z3.Reals('old newly_hit next_marginal old_limit next_limit')
    solver = z3.Solver()
    solver.add(old >= 0, old <= old_limit, newly_hit >= 0,
               newly_hit <= next_marginal, next_marginal <= next_limit,
               old + newly_hit > old_limit + next_limit)
    check(solver.check() == z3.unsat, 'union-bound induction failed')
    # A one-event budget cannot in general be reused for two distinct events.
    left, right, both = z3.Reals('left_only right_only both')
    limit = z3.RealVal('1/1000000')
    solver = z3.Solver()
    solver.add(left >= 0, right >= 0, both >= 0, left+right+both <= 1,
               left+both <= limit, right+both <= limit, left+right+both > limit)
    check(solver.check() == z3.sat, 'distinct-event positive control failed')
    return {'over_budget_induction_step': 'unsat', 'reuse_one_budget_for_two_arbitrary_events': 'sat'}


def portfolios():
    same = minimum_depth({0: 1})
    uniform = minimum_depth({0: 128})
    staggered = minimum_depth({0: 64, 1: 64})
    check(race(1) == 2*Q, 'depth-one control')
    for d in range(1, max(uniform, staggered+1, same)+1):
        check(race(d) == stopping_race(d), f'independent probability mismatch at {d}')
        check(race(d+1) < race(d), f'depth monotonicity at {d}')
    # All 128 outpoints in the first fixture share one block and one signing tip.
    shared_refs = [('shared-block', 100, 'shared-tip', 99+same)] * 128
    spread_refs = []
    for i in range(64):
        height = 1000 + 200*i
        tip = f'tip-{i}'
        spread_refs.extend([(f'owner-{i}', height, tip, height+staggered-1),
                            (f'anchor-{i}', height-1, tip, height+staggered-1)])
    shared = funding_events(shared_refs)
    spread = funding_events(spread_refs)
    check(shared == [same], 'shared cohort')
    check(len(spread) == 128 and spread.count(staggered) == spread.count(staggered+1) == 64, 'staggered cohort')
    # Equal heights on different branches must retain their block identities.
    check(len(funding_events([('a', 1, 't', 9), ('b', 1, 'u', 9)])) == 2, 'branch identity')
    check(len(funding_events([('a', 1, 't', 9), ('a', 1, 'u', 10)])) == 2, 'checkpoint identity')
    rows = {}
    for name, d, offsets in [('shared', same, {0: 1}), ('uniform_128_event_budget', uniform, {0: 128}),
                             ('staggered', staggered, {0: 64, 1: 64})]:
        rows[name] = {'minimum_base_depth_for_sum_bound': d, 'distinct_events_budgeted': sum(offsets.values()),
                      'sum_at_depth_exact': str(risk_sum(d, offsets)),
                      'sum_one_block_earlier_exact': str(risk_sum(d-1, offsets))}
    check(sum(map(race, spread)) == risk_sum(staggered, {0: 64, 1: 64}), 'fixture sum')
    return rows


def lms_replay():
    # The typed-enrollment wire profile fixes the LMS and LM-OTS types at enrollment.
    # A leaf carries its uint16 index, 32-byte nonce and 34 32-byte LM-OTS words.
    expected = {'39_spread': 49558, '40_spread': 50776, '41_spread': 51994,
                '44_adjacent': 49568, '45_adjacent': 50722, '46_adjacent': 51812}
    sizes = {}
    for label, reference in expected.items():
        count, placement = label.split('_')
        n = int(count)
        nodes = set(range(n)) if placement == 'adjacent' else {int(format(i, '010b')[::-1], 2) for i in range(n)}
        peers = 0
        for _ in range(10):
            peers += sum((node ^ 1) not in nodes for node in nodes)
            nodes = {node >> 1 for node in nodes}
        check(nodes == {0}, 'LMS root')
        size = 8 + n*(2+32+34*32) + 32*peers
        check(size == reference, f'LMS wire mismatch for {label}: {size}')
        sizes[label] = size
        if placement == 'adjacent':
            # Each parent has at most two occupied children. A partially occupied
            # parent costs one supplied sibling. This relaxation includes every placement.
            levels = [z3.Int(f'lms_{n}_{h}') for h in range(11)]
            solver = z3.Solver()
            solver.add(levels[0] == n, levels[-1] == 1)
            missing = []
            for child, parent in zip(levels, levels[1:]):
                solver.add(parent >= 1, parent <= child, child <= 2*parent)
                missing.append(2*parent-child)
            solver.add(z3.Sum(missing) < peers)
            check(solver.check() == z3.unsat, f'LMS boundary minimum at {n}')
    return sizes


def archival_text(rows):
    shared = rows['shared']['minimum_base_depth_for_sum_bound']
    uniform = rows['uniform_128_event_budget']['minimum_base_depth_for_sum_bound']
    staggered = rows['staggered']['minimum_base_depth_for_sum_bound']
    return '\n'.join([START, '= Funding confirmations across one-time payments', '',
        'SIT-BIP-0413 remains under review. Turn 1018 established two wallet dependencies. Another holder of an anchor spending path can retire that anchor. A funding transaction replaced after a reorganization can also change an outpoint covered by an existing signature. Confirmation depth addresses the second dependency. Exclusive control of the anchor requires a separate wallet check.', '',
        f'For 64 payments with both inputs confirmed in one block and checked at one signing tip, all 128 references share one block-removal event. At competing hash share 0.30, the modeled probability first falls below one in a million at depth {shared}. A uniform union budget for 128 distinct events requires depth {uniform}. For 64 fixed signing checkpoints with an owner input at depth d and an anchor at depth d + 1, the summed bound first meets the target at d = {staggered}. Each depth counts the confirming block. The model starts a race at the funding parent, assumes independent block discoveries at constant hash share and counts a tie as success. Summing event probabilities allows dependence between races. These are sufficient budgets for the stated cohorts. Adaptive timing, pre-existing leads and future payments require separate analysis.', '',
        'Turn 1014 mined two 847 WU sponsored children using the same 65-byte recipient signature at fees of 2,000 and 8,000 sat. The 445 WU parent used a Taproot surrogate. Turn 1018 keeps the wallet veto open.', '',
        'SIT-BIP-0412 R6.1 completed its freeze regression at Turn 1020. Across 9,616 padding cases the accepted maximum at depth 15 was 1,497 WU, or 375 vB. In the tested relay fee model the maximum owner ratio was 572/197. The model assumes descendant closure and payment of excess sponsor value as fees. Direct miner submission falls outside its relay bound.', '',
        'For BIP-32 recovery, Turn 1019 measured a 3,073,478-byte ripple-carry proof of the master chain code. Carry-save added 35,478 bytes in the same encoder. Turn 1021 reduced the final four rounds from 195 to 72 sequential AND layers across 32 seeds. That circuit measurement leaves the serialized size of the parallel-tail proof and the binding to a Bitcoin output open.', '',
        'The independent LMS replay recovered 49,558, 50,776 and 51,994 bytes for 39 through 41 spread leaves, and 49,568, 50,722 and 51,812 bytes for 44 through 46 adjacent leaves. The figures use the typed-enrollment research encoding on a height-ten tree.', END, ''])


def record(rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    block = archival_text(rows).encode('utf-8')
    if START.encode() in before or END.encode() in before:
        check(before.count(START.encode()) == before.count(END.encode()) == 1 and block in before, 'archive marker or receipt differs')
        candidate = before
    else:
        candidate = before + b'\n\n' + block
    with tempfile.TemporaryDirectory(dir=draft.parent) as tmp:
        # Keep the Typst input beside the real draft so relative includes resolve.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
            stage = Path(f.name)
        try:
            stage.write_bytes(candidate)
            pdf = Path(tmp) / 'editor-proof.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(pdf)], cwd=ROOT, check=True)
            check(pdf.read_bytes().startswith(b'%PDF-'), 'archive typesetting')
            check(draft.read_bytes() == before, 'archive changed concurrently')
            if candidate != before:
                shutil.copymode(draft, stage)
                os.replace(stage, draft)
        finally:
            stage.unlink(missing_ok=True)
    return 'typeset and recorded'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    digest = hashlib.sha256(public.read_bytes()).hexdigest()
    check(digest == V07, 'public v0.7 digest')
    proof = formal_budget()
    rows = portfolios()
    wire = lms_replay()
    archive = record(rows) if args.record else 'verification only'
    print(json.dumps({'status': 'PASS', 'q': str(Q), 'cohort_risk_target': str(TARGET), 'portfolio': rows,
                      'z3': proof, 'lms_wire_bytes': wire, 'lms_adjacent_minimum_controls': 3,
                      'archive': archive, 'public_v07_sha256': digest}, sort_keys=True))


if __name__ == '__main__':
    main()

"""Replay the R4 receipt and certify how block heights translate into wallet observations."""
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
ARCHITECT = ROOT / 'specs/drafts/sit_bip_0412_r4_equal_height_priority.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
HEADING = '== Reserve priority at a known chain tip'


def require(test, detail):
    if not test:
        raise RuntimeError(str(detail))


def replay_r4():
    run = subprocess.run([sys.executable, str(ARCHITECT)], cwd=ROOT, capture_output=True,
                         text=True, timeout=150)
    require(run.returncode == 0, (run.returncode, run.stdout[-4000:], run.stderr[-2000:]))
    decoder = json.JSONDecoder()
    for pos, char in enumerate(run.stdout):
        if char != '{':
            continue
        try:
            report, _ = decoder.raw_decode(run.stdout, pos)
        except ValueError:
            continue
        if isinstance(report, dict) and 'z3_t1' in report and 'weights' in report:
            break
    else:
        raise RuntimeError('Missing complete R4 JSON receipt')
    require(report.get('failures') == [], ('R4 failures', report.get('failures')))
    expected = {'tie_with_depth_le_G': 'unsat', 'owner_loses_with_depth_le_G': 'unsat',
                'tie_at_depth_G_plus_1': 'sat', 'reversal_at_depth_G_plus_1': 'sat',
                'exclusion_at_depth_G_plus_1': 'sat',
                'min_tie_depth_is_G_plus_1_for_G_0_to_24': True}
    for key, value in expected.items():
        require(report['z3_t1'].get(key) == value, (key, report['z3_t1']))
    weights = report['weights']
    require((weights['bare_challenge_wu'], weights['sponsored_challenge_wu'],
             weights['sponsored_challenge_vsize']) == (939, 1341, 336), weights)
    return {'source_sha256': hashlib.sha256(ARCHITECT.read_bytes()).hexdigest(),
            'z3_t1': report['z3_t1'], 'weights': weights, 'failures': report['failures']}


def check_query(results, name, expected, *terms):
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(*terms)
    observed = solver.check()
    if observed != expected:
        detail = solver.model() if observed == z3.sat else solver.reason_unknown()
        raise RuntimeError((name, str(observed), str(detail)))
    results[name] = str(observed)


def verify_heights():
    a, t, d, e, owner, challenger = z3.Ints('original_owner old_tip rollback extension owner challenger')
    fork, tip = t - d, t + e
    confirmations = t - a + 1
    domain = z3.And(a >= 1, t >= a, d >= 0, d <= t, e >= 0)

    def placement(o, c):
        # Height zero denotes an absent owner. A challenger in the surviving prefix was later.
        return z3.And(c >= 1, c <= tip, z3.Or(c > fork, c > a),
                      z3.If(a <= fork, o == a, z3.Or(o == 0, z3.And(o > fork, o <= tip))))

    results = {}
    configurations = [
        ('omitted', owner == 0, d >= confirmations, (0, fork + 1)),
        ('tied', owner == challenger, d >= confirmations, (fork + 1, fork + 1)),
        ('strictly_reversed', z3.And(owner > 0, challenger < owner),
         z3.And(d >= confirmations, d + e >= 2), (fork + 2, fork + 1)),
    ]
    for label, outcome, possible, witness in configurations:
        check_query(results, label + '_requires_boundary', z3.unsat, domain,
                    placement(owner, challenger), outcome, z3.Not(possible))
        instantiate = z3.substitute(outcome, (owner, z3.IntVal(0) if label == 'omitted' else witness[0]),
                                    (challenger, witness[1]))
        check_query(results, label + '_witness_for_every_eligible_depth', z3.unsat,
                    domain, possible, z3.Not(z3.And(placement(*witness), instantiate)))
        check_query(results, label + '_attainable', z3.sat, domain, possible,
                    placement(owner, challenger), outcome)

    # CR-R4 comparator: candidate reveal is in the NEXT block. Age is a height difference.
    age = t + 1 - a
    check_query(results, 'next_block_age_equals_current_confirmations', z3.unsat,
                domain, age != confirmations)
    window = z3.And(age >= 144, age <= 2016)
    check_query(results, 'eligible_next_reveal_commit_survives_shallower_rollback',
                z3.unsat, domain, window, d < age, a > fork)
    for edge in (144, 2016):
        check_query(results, 'next_reveal_edge_' + str(edge), z3.sat, domain, window,
                    age == edge, d == edge, a == fork + 1)
    return results


def enumerate_histories():
    # Independent oracle constructs the retained prefix and appends blocks one height at a time.
    cases = 0
    for t in range(1, 8):
        for a in range(1, t + 1):
            for d in range(t + 1):
                cut = t - d
                for e in range(3):
                    suffix = list(range(cut + 1, t + e + 1))
                    owners = [a] if a in range(1, cut + 1) else [None, *suffix]
                    competitors = list(range(a + 1, cut + 1)) + suffix
                    observed = set()
                    for o in owners:
                        for c in competitors:
                            if o is None:
                                observed.add('omitted')
                            elif c == o:
                                observed.add('tied')
                            elif c < o:
                                observed.add('strictly_reversed')
                    expected = set()
                    if d >= t - a + 1:
                        expected.update(('omitted', 'tied'))
                        if d + e >= 2:
                            expected.add('strictly_reversed')
                    require(observed == expected, (t, a, d, e, observed, expected))
                    cases += 1
    return cases


def record_archive(section):
    original = DRAFT.read_bytes()
    section_bytes = section.encode('utf-8')
    if HEADING.encode() in original:
        require(original.count(HEADING.encode()) == 1 and section_bytes in original,
                'Archive heading exists with a different certificate')
        candidate = original
    else:
        candidate = original + b'\n\n' + section_bytes + b'\n'
    with tempfile.TemporaryDirectory() as out:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as staged:
            staged.write(candidate)
            stage = Path(staged.name)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage),
                            str(Path(out) / 'proof.pdf')], cwd=ROOT, check=True, timeout=90)
            require(DRAFT.read_bytes() == original, 'Archive changed while typesetting')
            if candidate != original:
                shutil.copymode(DRAFT, stage)
                os.replace(stage, DRAFT)
        finally:
            stage.unlink(missing_ok=True)
    return 'typeset and recorded'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    replay = replay_r4()
    results = verify_heights()
    cases = enumerate_histories()
    section = '\n\n'.join([HEADING,
        'For SIT-BIP-0412 R4, suppose the owner has the earliest eligible commitment at height A and the old tip is T. Its confirmation count is T − A + 1. A rollback of fewer blocks preserves that commitment and its strict priority over later competitors. At exactly that count, a replacement branch can omit the owner or include both eligible commitments in the same block. A tie loses strict priority. It does not give the challenger an earlier height.',
        'For the challenger to finish strictly earlier while both commitments reconfirm, the replacement must also contain at least two blocks after the fork. For example, replacing only the old tip can produce a tie at that height. Extending the replacement by one more block permits distinct reconfirmation heights. These are possible placements of available, eligible commitments. Actual inclusion, branch selection and challenge deadlines require separate evidence.',
        'For the external CR-R4 window of 144 through 2,016 blocks, a candidate reveal in the next block has commitment age T + 1 − A. That equals the commitment’s confirmation count at the current tip. The height check establishes eligibility with respect to age alone.',
        f'The release replay matched the corrected R4 gap sweep from 0 through 24 and reproduced its modeled challenge weights of 939 WU bare and 1,341 WU sponsored (336 vB). The independent height proof uses unbounded Z3 integers. A separate enumeration checked {cases} tip, commitment, rollback and extension combinations. SIT-BIP-0412 remains under review.'
    ])
    archive = record_archive(section) if args.record else 'verification only'
    print(json.dumps({'status': 'PASS', 'r4_replay': replay, 'height_checks': results,
                      'enumerated_cases': cases, 'archive': archive}, sort_keys=True))


if __name__ == '__main__':
    main()

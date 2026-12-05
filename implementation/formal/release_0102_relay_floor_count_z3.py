"""Verify the fixed-size fee schedule and record its scope in the archival draft."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

from z3 import And, If, Ints, Not, Or, Solver, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
FORMAL = ROOT / 'implementation/formal'
LABEL = 'sit-0102-turn-567-relay'
SECTION = '''== Which sweep fees reached the mempool? <sit-0102-turn-567-relay>

SIT-BIP-0102 R5.4 is the adopted v0.4 wallet rule. The R5.5 fee display is a candidate for v0.5. A wallet reviewing a replacement needs to distinguish the number of fee increases its owner can afford from the number of transactions on that schedule that meet a specified node fee floor.

Turn 565 measured the first admitted replacement on two signed Bitcoin Core 28 fixtures. At an incremental relay fee of 1,500 sat/kvB, the required increase was 2,394 sat for 1,596 vB and 2,396 sat for 1,597 vB. These measurements apply to those fixtures.

Turn 567 tested two screens, two incremental relay rates and two node minimum relay rates. The original display overstated the number of admissible broadcasts in four of the eight sessions. Counting scheduled transactions whose fee reached the tested floor matched Core in all eight. This count includes the initially signed transaction if it qualifies.

On the 1,597-vB RAISE fixture, the owner signed a 4,796-sat fee under a 9,588-sat ceiling. At an incremental relay fee of 1,000 sat/kvB, the scheduled fees were 4,796, 6,393, 7,990 and 9,587 sat. The tested 5 sat/vB node floor required 7,985 sat. Only the last two scheduled fees qualified. An offline signer can show the assumed floor, whether the signed transaction reaches it, and how many scheduled transactions reach it. Other mempool conditions can still affect admission.

The release check proves the count for arbitrary nonnegative starting fees, ceilings at least as high as the starting fee, and nonnegative integer fee floors at the tested step sizes. R5.5 adoption still requires the corrected display in the signer and an independent replay of that implementation.
'''


def prove_count(step):
    fee, cap, floor, i = Ints('fee cap floor i')
    k = (cap - fee) / step
    first = If(floor <= fee, 0, (floor - fee + step - 1) / step)
    count = If(first > k, 0, k + 1 - first)
    # An integer interval ending at k with length count starts at k + 1 - count.
    suffix = And(i >= k + 1 - count, i <= k)
    eligible = And(i >= 0, fee + i * step <= cap, fee + i * step >= floor)
    solver = Solver()
    solver.set(timeout=10000)
    solver.add(fee >= 0, cap >= fee, floor >= 0)
    if solver.check() != sat:
        raise RuntimeError('fee schedule domain has no witness')
    failures = {
        'interval length': Or(count < 0, count > k + 1),
        'membership at any integer index': suffix != eligible,
        'initial transaction eligibility': And(count > 0, k + 1 - count == 0) != (fee >= floor),
        'maximum scheduled fee': Not(And(fee + k * step <= cap, fee + (k + 1) * step > cap)),
    }
    for name, failure in failures.items():
        solver.push()
        solver.add(failure)
        result = solver.check()
        if result != unsat:
            detail = solver.model() if result == sat else solver.reason_unknown()
            raise RuntimeError(f'{name}, step {step}: {result}, {detail}')
        solver.pop()
    return list(failures)


def replay_fee_rows():
    # Counts from Turn 567, ordered by node floor (1, then 5 sat/vB).
    cases = [('NEW', 2400, 4000, 1597, (2, 0)), ('NEW', 2400, 4000, 2396, (1, 0)),
             ('RAISE', 4796, 9588, 1597, (4, 2)), ('RAISE', 4796, 9588, 2396, (3, 1))]
    rows = []
    for screen, fee, cap, step, expected in cases:
        schedule = list(range(fee, cap + 1, step))
        for floor, observed in zip((1597, 7985), expected):
            qualifying = [value for value in schedule if value >= floor]
            if len(qualifying) != observed:
                raise ValueError(f'{screen} {step} {floor}: {qualifying} versus {observed}')
            rows.append(dict(screen=screen, step_sat=step, floor_sat=floor, scheduled_sat=schedule,
                             qualifying_sat=qualifying, signed_fee_qualifies=fee >= floor))
    return rows


def archive_section(update):
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    block = SECTION.replace('\n', newline).encode('utf-8')
    marker = f'<{LABEL}>'.encode('ascii')
    if marker in original:
        if original.count(marker) != 1 or block not in original:
            raise ValueError('existing archival section differs; review it before editing')
        candidate = original
    else:
        if not update:
            raise ValueError('archival section missing; use --update-draft to install it')
        candidate = original + (newline * 2).encode('ascii') + block
    # Keep relative imports working and check the complete draft before replacing it.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
        staged = Path(out.name)
    try:
        staged.write_bytes(candidate)
        query = subprocess.run(['typst', 'query', '--root', str(ROOT), str(staged), f'<{LABEL}>'],
                               cwd=ROOT, check=True, capture_output=True, text=True)
        hits = json.loads(query.stdout)
        if len(hits) != 1 or hits[0].get('func') != 'heading':
            raise ValueError('Typst did not resolve the archival heading exactly once')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('the draft changed during verification; retry against its current contents')
        if candidate != original:
            staged.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(staged, DRAFT)
        saved = DRAFT.read_bytes()
        if saved != candidate:
            raise RuntimeError('archival draft readback differs from the checked source')
        return {'action': 'added' if candidate != original else 'already present',
                'draft_sha256': hashlib.sha256(saved).hexdigest()}
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    proofs = {step: prove_count(step) for step in (1597, 2394, 2396)}
    rows = replay_fee_rows()
    # Reuse the release lane's clean-generation comparison and proposal proof replays.
    replay = FORMAL / 'release_block_weight_archive_replay.py'
    subprocess.run([sys.executable, str(replay)], cwd=ROOT, check=True)
    archive = archive_section(args.update_draft)
    print(json.dumps({'result': 'PASS', 'proofs': proofs, 'fee_rows': rows, 'archive': archive,
                      'benchmark_replay': replay.name, 'core_evidence': 'archived Turn 567 sessions',
                      'scope': 'fixed-size, equal-step schedule at an explicit integer fee floor'}, sort_keys=True))


if __name__ == '__main__':
    main()

"""Check the five T-005 digest rows against the post-G3 charged-work model.

Run from any directory. Pass --archive to compile and install the checked
Typst addendum. Default execution only verifies. No community code is run.
"""
import argparse
import hashlib
import json
import os
from fractions import Fraction as F
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
REPORTS = (
    (354, 3200000, '1100.8310750959613'),
    (443, 2560000, '82.83063649898558'),
    (414, 1280000, '51507796.33698228'),
    (524, 40145, '4181.492353233337'),
    (396, 750000, '62.5'),
)
BLOCK = 4000000
DENSITY = F(6, 5) / BLOCK
RESERVE = 2560000
CARRIER = 2563861
RECEIVER_WORK = F(768, 1000)
# R6.5 work units and R6.7's stock Falcon mixed-block grinding limit.
FALCON_UNIT = F(1, 2306)
ALPHA = F(3459, 5000000)
G_MIX = 1468 * ALPHA - 1
# The 1,602 WU anchor already funds the frozen FE-1 reconstruction envelope.
# G3 adds the conforming Falcon grinding allowance to that entire anchor.
CLASSES = (
    ('falcon', 1468, (1 + G_MIX) * FALCON_UNIT),
    ('fe1', 1625, (1602 * ALPHA + G_MIX) * FALCON_UNIT),
    ('ml_dsa', 3256, F(1, 1024)),
    ('slh_dsa', 6721, F(1, 496)),
)
REPLAYS = (
    ('implementation/formal/release_falcon512_backup_ntru_residue_z3.py',
     'bc9cf11eb1b07e69a80bfef84bd1d1a27e092774272b512d82700074c2203a34',
     ('4043777', '6291968', 'unsat')),
    ('specs/drafts/sit_bip_0001_w3_7_t005_shard443_sr1_weight_disposition.py',
     'eee1af1fd2478e9e0fc8346af89060a20729e6aa71fefeae4d399fd1a27e3383',
     ('PASS: W3.7', '2563861', '1.198737')),
)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(rel, expected_hash, markers):
    path = ROOT / rel
    require(digest(path) == expected_hash, f'Review changed replay source: {rel}')
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    require(result.returncode == 0 and all(m in result.stdout for m in markers),
            f'Replay failed for {rel}\n{result.stdout[-1800:]}')
    return {'file': rel, 'sha256': expected_hash, 'matched': list(markers)}


def rat(value):
    value = F(value)
    return z3.RealVal(f'{value.numerator}/{value.denominator}')


def check(solver, condition, expected, label):
    solver.push()
    solver.add(condition)
    actual = solver.check()
    solver.pop()
    require(actual == expected, f'{label}: expected {expected}, got {actual}')


def verify_rows():
    require(FALCON_UNIT * ALPHA == DENSITY, 'Falcon unit conversion')
    require(RECEIVER_WORK == RESERVE * DENSITY and 2 * RESERVE > BLOCK,
            'SR-1 receiver reservation or multiplicity changed')
    for name, price, work in CLASSES:
        require(0 < work <= price * DENSITY, f'Underfunded class: {name}')
    fe_work = dict((name, work) for name, _, work in CLASSES)['fe1']
    require(fe_work > 1624 * DENSITY, 'G3 lower-price sensitivity failed')
    counts = [z3.Int(name) for name, _, _ in CLASSES]
    sig_charge = sum(n * price for n, (_, price, _) in zip(counts, CLASSES))
    sig_work = sum(n * rat(work) for n, (_, _, work) in zip(counts, CLASSES))
    results = []
    for shard, weight, claim in REPORTS:
        require(0 < weight <= BLOCK, 'Reported weight outside the block limit')
        cap = DENSITY * weight
        branches = []
        for receiver in (0, 1):
            solver = z3.Solver()
            solver.set(timeout=20000)
            solver.add(*[n >= 0 for n in counts])
            # These two constraints intentionally permit carrier overhead to
            # overlap signature charges. Only the receiver base is reserved.
            solver.add(receiver * CARRIER <= weight,
                       receiver * RESERVE + sig_charge <= weight)
            if receiver * CARRIER > weight:
                check(solver, True, z3.unsat, f'shard {shard} carrier exclusion')
                continue
            work = sig_work + receiver * rat(RECEIVER_WORK)
            check(solver, z3.And(*[n >= 1 for n in counts]), z3.sat,
                  f'shard {shard} nonempty four-class control')
            check(solver, work > rat(cap), z3.unsat, f'shard {shard} work ceiling')
            check(solver, work >= rat(F(claim)), z3.unsat, f'shard {shard} digest ratio')
            branches.append(receiver)
        results.append({'shard': shard, 'reported_wu': weight, 'reported_ratio': claim,
                        'work_ceiling_exact': str(cap), 'feasible_receiver_counts': branches})
    require([r['shard'] for r in results if 1 in r['feasible_receiver_counts']] == [354],
            'Unexpected carrier eligibility')
    return results


def section(rows):
    lines = ['// release-t005-five-reports-g3',
             '== Community work reports after FE1-G3',
             'Turn 2050 records the Red-Team sign-off for FE-1 at 1,625 WU under R6.7. The 1,602 WU figure anchors the frozen reconstruction budget. The earlier 1,636 WU submission included a larger reserve under the G2 pricing rule. Stock Falcon remains at 1,468 WU.',
             '',
             'The following check assumes each reported weight covers all charged operations and each ratio uses one honest reference block as its denominator. It covers Falcon, FE-1, ML-DSA-44, SLH-DSA-128s and the SR-1 receiver. It uses the G3 port limit and the archived per-algorithm work allowances. Native timing, scheduling overhead outside those allowances and the meaning of each reporter’s fields require separate evidence.',
             '',
             '#table(columns: 5, [Shard], [Reported WU], [Reported ratio], [Model ceiling], [SR-1 fits])']
    cells = []
    for row in rows:
        fits = 'yes' if 1 in row['feasible_receiver_counts'] else 'no'
        # All ceilings terminate within seven decimal places.
        cap = F(row['work_ceiling_exact'])
        scaled = cap * 10000000
        require(scaled.denominator == 1, 'Display precision loses information')
        integer, decimal = divmod(scaled.numerator, 10000000)
        display = f'{integer}.{decimal:07d}'.rstrip('0').rstrip('.')
        cells.extend([str(row['shard']), f"{row['reported_wu']:,}", row['reported_ratio'], display, fits])
    lines[-1] = lines[-1][:-1] + ', ' + ', '.join('[' + c + ']' for c in cells) + ')'
    lines += ['', 'Z3 excludes all five reported ratios under these assumptions. At 2,560,000 WU the receiver reservation fits exactly, but the smallest carrier needs 2,563,861 WU. At 3,200,000 WU a carrier fits alongside all four signature classes. Each feasible branch admits at least one check of every class. All five digest rows had zero peer confirmations when checked. Their individual dispositions depend on independent evidence of charged weight, included operations and reference timing.']
    return '\n\n' + '\n'.join(lines) + '\n'


def archive(rows):
    original = DRAFT.read_bytes()
    addition = section(rows).encode('utf-8')
    if addition in original:
        return 'already archived'
    require(b'// release-t005-five-reports-g3' not in original, 'Existing addendum differs')
    fd, name = tempfile.mkstemp(prefix='.g3-brake-', suffix='.typ', dir=DRAFT.parent)
    temp = Path(name)
    try:
        with os.fdopen(fd, 'wb') as stream:
            stream.write(original + addition)
        shutil.copymode(DRAFT, temp)
        with tempfile.TemporaryDirectory() as folder:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp),
                            str(Path(folder) / 'proof.pdf')], cwd=ROOT, check=True, timeout=180)
        require(DRAFT.read_bytes() == original, 'Draft changed during compilation')
        os.replace(temp, DRAFT)
    finally:
        temp.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC) == PUBLIC_SHA, 'Public v1.1 digest mismatch')
    rows = verify_rows()
    replays = [replay(*item) for item in REPLAYS]
    draft = archive(rows) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'rows': rows, 'replays': replays,
                      'public_v1_1_sha256': PUBLIC_SHA, 'draft': draft,
                      'z3_version': z3.get_version_string(),
                      'scope': 'Conditional model comparison. Report provenance remains open.'},
                     sort_keys=True))


if __name__ == '__main__':
    main()

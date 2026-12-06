"""Check whole-signature headroom in the frozen T-005 model near SR-1 admission."""
import argparse
import ast
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
REDTEAM = ROOT / 'implementation/redteam/rt_t005_v12_frozen_table_disposition.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_HASH = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
SCHEMES = ('FA', 'FE', 'ML', 'SLH')
PRICE = (1471, 1641, 3907, 28105)
RESERVE = 2560000
MIN_CARRIER = 2563861
MARK = '// release-sr1-integer-signature-headroom-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay():
    proc = subprocess.run([sys.executable, str(REDTEAM)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=100)
    lines = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    last = lines[-1] if lines else ''
    require(proc.returncode == 0, 'RT-T005-V12 failed\n' + '\n'.join(lines[-12:]))
    require(last.startswith('PASS: RT-T005-V12 | RTT005_V12_SIX_REPORTS_EXCLUDED |'),
            'Missing six-report disposition: ' + last)
    match = re.search(r'\| cmin (\{[^{}]+\}) \| failed \[\]$', last)
    require(match is not None, 'Missing minimum charges or clean receipt: ' + last)
    minima = ast.literal_eval(match.group(1))
    require(minima == dict(zip(SCHEMES, (1471, 1639, 3905, 28093))),
            'Minimum charges changed. Reassess the archival result.')
    return tuple(minima[name] for name in SCHEMES)


def dot(counts, costs):
    return sum(n * cost for n, cost in zip(counts, costs))


def check_window(first, last, winner, minima):
    # One unit of work here is 1.2 / 4,000,000 honest blocks. A minimum
    # integer charge m puts the underlying work in the interval (m-1, m].
    # The receiver is booked at its signed-off work ceiling throughout.
    lower = dot(winner, [m - 1 for m in minima])
    upper = dot(winner, minima)
    require(dot(winner, PRICE) <= first, 'Winning counts do not fit the first budget')
    counts = z3.Ints('n_fa n_fe n_ml n_slh')
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(*(n >= 0 for n in counts), dot(counts, PRICE) <= last)
    solver.add(z3.Or(*(n != w for n, w in zip(counts, winner))))
    solver.add(dot(counts, minima) >= lower)
    result = solver.check()
    require(result == z3.unsat, f'Competing signature allocation in {first}..{last}: {result}')

    # Independently enumerate all tuples at the largest budget. Feasibility
    # is monotone, and the winning tuple already fits the smallest budget.
    ranges = [range(last // p + 1) for p in PRICE]
    feasible = [row for row in itertools.product(*ranges) if dot(row, PRICE) <= last]
    require(winner in feasible, 'Enumeration lost the winning counts')
    require(all(dot(row, minima) < lower for row in feasible if row != winner),
            'Enumeration disagrees with Z3')
    return {'residual_WU': [first, last], 'counts_in_FA_FE_ML_SLH_order': winner,
            'signature_work_WU_equivalents_open_closed': [lower, upper],
            'headroom_at_first_WU_equivalents_closed_open': [first - upper, first - lower],
            'competing_allocation': str(result)}


def normalized(units):
    numerator = 3 * units
    return f'{numerator // 10000000}.{numerator % 10000000:07d}'


def archive_text(a, b):
    lo_a, hi_a = a['headroom_at_first_WU_equivalents_closed_open']
    lo_b, hi_b = b['headroom_at_first_WU_equivalents_closed_open']
    return f'''{MARK}
== Whole signature checks beside an SR-1 recovery

Turn 2142 excluded all six T-005 reports under the frozen v1.2 work model. Its continuous bound covers every block weight through 4,000,000 WU. Whole signature counts tighten that bound near the smallest archived SR-1 carrier, which weighs 2,563,861 WU.

Book one receiver at its full modeled work ceiling of 0.768 honest blocks and reserve 2,560,000 WU. Give the entire residual budget to signature checks. Between {a['residual_WU'][0]:,} and {a['residual_WU'][1]:,} residual WU, two FE-1 checks yield the largest modeled signature work. At the first weight, the margin to the proportional cap is at least {normalized(lo_a)} and strictly below {normalized(hi_a)} honest blocks. Between {b['residual_WU'][0]:,} and {b['residual_WU'][1]:,} residual WU, one ML-DSA-44 check yields the largest modeled signature work. At the first weight in this second range, the margin falls to between {normalized(lo_b)} inclusive and {normalized(hi_b)} exclusive.

The proof uses the minimum integer charges from the live RT-T005-V12 receipt. In units of 1.2 divided by 4,000,000 honest blocks, a minimum charge of m places a check's modeled work above m minus one and at or below m. Z3 and independent enumeration agree on the maximizing counts throughout each range. These margins apply to the receiver branch of the accounting model. Transaction framing can consume some of the residual budget. Establishing which combinations serialize and how long they take on consumer nodes requires separate evidence.
'''


def update_archive(section):
    original = DRAFT.read_bytes()
    current = original.decode('utf-8').replace('\r\n', '\n')
    if MARK in current:
        require(current.count(MARK) == 1 and section in current, 'Existing archival section differs')
        return 'already current'
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='sr1_counts_', suffix='.typ',
                                         delete=False) as handle:
            candidate = Path(handle.name)
            handle.write(original + b'\n\n' + section.encode('utf-8'))
        with tempfile.TemporaryDirectory() as temp:
            pdf = Path(temp) / 'proof.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True, timeout=90)
            with pdf.open('rb') as handle:
                require(handle.read(5) == b'%PDF-', 'Typst produced no PDF')
        require(DRAFT.read_bytes() == original, 'Draft changed during compilation. Retry against the new text.')
        os.chmod(candidate, stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(candidate, DRAFT)
        return 'updated'
    finally:
        if candidate is not None:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_HASH, 'Public v1.1 digest differs from the release record')
    minima = replay()
    first = check_window(MIN_CARRIER - RESERVE, PRICE[2] - 1, (0, 2, 0, 0), minima)
    second = check_window(PRICE[2], 3 * PRICE[0] - 1, (0, 0, 1, 0), minima)
    require(first['headroom_at_first_WU_equivalents_closed_open'] == [583, 585], 'First margin changed')
    require(second['headroom_at_first_WU_equivalents_closed_open'] == [2, 3], 'ML admission margin changed')
    archive = update_archive(archive_text(first, second)) if args.update_archive else 'check only'
    print(json.dumps({'status': 'PASS', 'RT_T005_V12': 'six reports excluded', 'windows': [first, second],
                      'work_unit_in_honest_blocks': '3/10000000', 'receiver_work_booked': '0.768',
                      'scope': 'Integer signature counts with one receiver at its modeled ceiling',
                      'public_v1_1_sha256': digest, 'archive': archive}, sort_keys=True))


if __name__ == '__main__':
    main()

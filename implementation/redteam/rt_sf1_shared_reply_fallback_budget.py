"""Audit the T2583 cold-fetch byte comparison on its archived 16-payment fixture.

A fallback here means choosing the ordinary exchange for the same fixture from
its start. Any extra negotiation or failed attempt must be charged separately.
The calculation predicts neither peer adoption nor payment eligibility.
"""
import hashlib
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

from z3 import Ints, Or, Solver, unsat


ROOT = Path(__file__).resolve().parents[2]
REPLAY = ROOT / 'specs/drafts/sit_bip_0002_shared_payment_fields_relay.py'
PAYLOAD_SHA256 = '503704950c161b062ca4ddb72b470b28845b1886adcb9c8798bf6e73d6735015'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def archived_exchange():
    run = subprocess.run([sys.executable, str(REPLAY)], cwd=ROOT, capture_output=True,
                         text=True, timeout=120, check=False)
    if run.returncode:
        raise RuntimeError(f'T2583 replay exited {run.returncode}\n{run.stderr[-2000:]}\n{run.stdout[-2000:]}')
    matches = []
    for line in run.stdout.splitlines():
        try:
            record = json.loads(line)
        except ValueError:
            continue
        if isinstance(record, dict) and record.get('command') == 'sitblocktx1':
            matches.append(record)
    require(len(matches) == 1, 'Expected one T2583 wire replay result')
    row = matches[0]
    require(row.get('original_reply_payload_sha256') == PAYLOAD_SHA256, 'Archive fixture changed')
    require(row.get('payments') == 16 and row.get('setup_traffic_included') is False,
            'Payment count or setup accounting changed')
    require(set(row['source_forms']) == {'blocktxn', 'full_block'}, 'Missing reconstruction control')
    for key in ('direct_exchange_B', 'ordinary_exchange_B', 'experimental_exchange_B'):
        require(type(row.get(key)) is int and row[key] > 0, f'Invalid byte count for {key}')
    return row


def main():
    row = archived_exchange()
    direct = row['direct_exchange_B']
    ordinary = row['ordinary_exchange_B']
    experimental = row['experimental_exchange_B']
    saving = direct - experimental
    penalty = ordinary - direct
    require((saving, penalty) == (8, 236), 'Archived byte margins changed')
    tie_share = Fraction(penalty, penalty + saving)
    successes_to_win = penalty // saving + 1

    # Sum individual measured exchanges. Positive deltas cost more than direct.
    controls = [(0, 1, 0, 236), (1, 0, 0, -8), (1, 0, 8, 0),
                (29, 1, 0, 4), (30, 1, 0, -4), (30, 1, 4, 0), (59, 2, 0, 0)]
    for successes, fallbacks, extra_bytes, expected_delta in controls:
        costs = [experimental] * successes + [ordinary] * fallbacks
        observed_delta = sum(costs) + extra_bytes - len(costs) * direct
        require(observed_delta == expected_delta, f'Byte ledger disagrees for {(successes, fallbacks, extra_bytes)}')

    good, fallback, extra = Ints('good fallback extra')
    total = good + fallback
    experimental_policy = experimental * good + ordinary * fallback + extra
    direct_policy = direct * total
    # For share p/q at break-even, q*saving + q*penalty equals
    # q*(saving + penalty). Use cross multiplication to keep every byte exact.
    share_margin = tie_share.denominator * good - tie_share.numerator * total
    unit = (saving + penalty) // tie_share.denominator
    require(unit * tie_share.denominator == saving + penalty, 'Nonintegral scale')
    solver = Solver()
    solver.add(good >= 0, fallback >= 0, extra >= 0, total > 0)
    solver.add(Or((experimental_policy < direct_policy) != (unit * share_margin > extra),
                  (experimental_policy == direct_policy) != (unit * share_margin == extra)))
    proof = solver.check()
    require(proof == unsat, f'Byte-budget equivalence failed: {proof}')
    print(json.dumps({'status': 'passed', 'payload_sha256': PAYLOAD_SHA256,
                      'replay_source_sha256': hashlib.sha256(REPLAY.read_bytes()).hexdigest(),
                      'exchange_bytes': {'direct': direct, 'ordinary': ordinary, 'experimental': experimental},
                      'zero_setup_break_even_share': str(tie_share),
                      'successes_for_strict_saving_with_one_fallback': successes_to_win,
                      'ledger_controls': len(controls), 'z3_disagreement': str(proof),
                      'scope': 'Repeated T2583 cold fetches of the same fixture. Extra bytes are charged once to the ledger.'},
                     sort_keys=True))


if __name__ == '__main__':
    main()

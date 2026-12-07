"""Verify joint BIP152 prefill decisions for the two T2603 payment sizes."""
import argparse
import json
import os
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

from z3 import If, Ints, Or, Solver, Sum, unsat


ROOT = Path(__file__).resolve().parents[2]
STATES = range(4)  # Bit 0 is Falcon. Bit 1 is ML-DSA.
# T2603 measured the penalty for sending a payment the receiver already held.
UNNEEDED = (1730, 3899)
HEADER = 24
BLOCK_HASH = 32
SHORT_ID = 6
# All differential indices and vector counts occupy one byte in this block.
TX_BYTES = tuple(penalty + SHORT_ID - 1 for penalty in UNNEEDED)
FOLLOWUP_FIXED = 2 * (HEADER + BLOCK_HASH + 1)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def exchange_bytes(missing, prefill):
    """Count variable bytes plus follow-up framing. Common first-message bytes cancel."""
    compact = sum(1 + size if prefill & (1 << i) else SHORT_ID
                  for i, size in enumerate(TX_BYTES))
    requested = [size for i, size in enumerate(TX_BYTES)
                 if missing & (1 << i) and not prefill & (1 << i)]
    if not requested:
        return compact
    request = HEADER + BLOCK_HASH + 1 + len(requested)
    response = HEADER + BLOCK_HASH + 1 + sum(requested)
    return compact + request + response


def wire_delta(missing, prefill):
    return exchange_bytes(missing, prefill) - exchange_bytes(missing, 0)


def accounting(counts, prefill):
    total = sum(counts)
    delta = 0
    for i, penalty in enumerate(UNNEEDED):
        bit = 1 << i
        if prefill & bit:
            misses = sum(counts[m] for m in STATES if m & bit)
            delta += penalty * (total - misses) - SHORT_ID * misses
    eliminated = sum(counts[m] for m in STATES if m and (m & ~prefill) == 0)
    return delta - FOLLOWUP_FIXED * eliminated


def prove_accounting():
    counts = Ints('held_both missing_falcon missing_mldsa missing_both')
    solver = Solver()
    solver.add(*(n >= 0 for n in counts), Sum(counts) > 0)
    discrepancies = []
    for p in STATES:
        wire = Sum([counts[m] * wire_delta(m, p) for m in STATES])
        discrepancies.append(wire != accounting(counts, p))
    solver.add(Or(*discrepancies))
    require(solver.check() == unsat, 'Wire accounting equivalence failed')

    # Two 45-delivery populations with the specified marginals can differ only
    # in the one occasion per payment on which the receiver holds that payment.
    shape = Solver()
    shape.add(*(n >= 0 for n in counts), Sum(counts) == 45,
              counts[1] + counts[3] == 44, counts[2] + counts[3] == 44)
    held_together = counts[0] == 1
    best = If(held_together, accounting(counts, 0), accounting(counts, 3))
    violations = [If(held_together, accounting(counts, 3) <= best,
                     accounting(counts, 0) <= best)]
    violations.extend(accounting(counts, p) <= best for p in (1, 2))
    shape.add(Or(*violations))
    require(shape.check() == unsat, 'A different choice tied or beat the predicted optimum')


def verify():
    for i, penalty in enumerate(UNNEEDED):
        bit = 1 << i
        require(wire_delta(0, bit) == penalty, 'Unnecessary prefill control failed')
        require(wire_delta(bit, bit) == -120, 'Last missing payment control failed')
        require(wire_delta(3, bit) == -6, 'Remaining follow-up control failed')
    prove_accounting()
    cases = {}
    for name, counts, expected in [('held_together', (1, 0, 0, 44), 85),
                                    ('held_separately', (0, 1, 1, 43), -29)]:
        deltas = [sum(counts[m] * wire_delta(m, p) for m in STATES) for p in STATES]
        require(deltas[3] == expected, '45-delivery wire total changed')
        cases[name] = {'receiver_state_counts': counts, 'delta_B_by_prefill_mask': deltas,
                       'best_prefill_mask': deltas.index(min(deltas))}
    return {'status': 'passed', 'fixture': 'T2603', 'wire_cases': 16,
            'conditional_transaction_sizes_B': TX_BYTES, 'fixed_followup_B': FOLLOWUP_FIXED,
            'single_candidate_break_even_miss_fraction':
                [str(Fraction(cost, cost + 120)) for cost in UNNEEDED],
            'decision_examples': cases, 'z3_accounting_counterexample': 'unsat',
            'z3_optimum_counterexample': 'unsat',
            'scope': 'Two candidate payments, all other payments held, T2603 sizes and 24-byte framing. Examples are constructed receiver populations.'}


SECTION = '''
== Compact-block prefilling when two payments may be missing

The Turn 2603 regtest fixture placed eight Falcon and eight ML-DSA payments in one block. Its 128 delivery cases measured a 120-byte saving when a correct single prefill removed the follow-up exchange. Sending a payment the receiver already held cost 1,730 extra bytes for Falcon and 3,899 for ML-DSA. These figures use 24-byte message headers and one-byte differential indices.

Consider one payment of each kind with all other payments already held. Prefilling a missing payment saves six bytes if the receiver still needs the other payment. Completing the receiver's set also removes 114 bytes of request and response framing. A sender choosing both prefills can collect that 114-byte saving once per delivery.

Two constructed examples show why a sender needs to know how often the payments are missing together. Each payment is missing in 44 of 45 deliveries. If the receiver holds both on the same occasion, prefilling both costs 85 extra bytes over the 45 deliveries and sending neither is cheapest. If the receiver holds each on a different occasion, prefilling both saves 29 bytes and is cheapest. The Z3 check covers all four fixed prefill choices. The calculation counts exchange bytes for this fixture. Physical verifier pricing remains under review.
'''


def update_draft():
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    addition = SECTION.replace('\n', newline).encode('utf-8')
    if addition in original:
        return 'already present'
    title = SECTION.splitlines()[1].encode('utf-8')
    require(title not in original, 'An edited version of the section already exists')
    with tempfile.TemporaryDirectory(dir=draft.parent) as temp:
        preview_pdf = Path(temp) / 'preview.pdf'
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(original + addition)
            shutil.copymode(draft, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview_pdf)], check=True)
            require(preview_pdf.stat().st_size > 0, 'Empty Typst preview')
            require(draft.read_bytes() == original, 'Archival draft changed during compilation')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'appended and preview compiled'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    result = verify()
    if args.update_draft:
        result['archival_draft'] = update_draft()
    print(json.dumps(result, sort_keys=True))

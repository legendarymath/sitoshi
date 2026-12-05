"""Check fee feasibility for the equal-share recovery profile discussed in Turn 452.

Inputs, external payments, and the number of change outputs are fixed. The
entire unused allowance is carried forward. The approved fee interval and the
minimum value per change output are inputs to the model. A singleton interval
represents exact-fee approval. This program never authorizes a fee change.
"""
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
FORMAL = ROOT / 'implementation' / 'formal'
DRAFT = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
MARKER = '// release-equal-share-fee-window-v1'
REPLAYS = {
    'migration_destination_binding_z3.py': (
        'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
        '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'),
    'release_0103_replacement_fee_z3.py': (
        '52c392c75d092210c5888b5a6e4db0284e40a095e7370cf6e25484ac3b00a2ff',
        'b2dc9b5ab880358541d18b097e292308b351185073bb45b02da88147e03fa903'),
}


def replay_archives():
    records = {}
    for name, (source_pin, output_pin) in REPLAYS.items():
        path = FORMAL / name
        if hashlib.sha256(path.read_bytes()).hexdigest() != source_pin:
            raise RuntimeError(f'Archived source changed: {name}')
        output = subprocess.run([sys.executable, str(path)], cwd=ROOT,
                                stdout=subprocess.PIPE, check=True).stdout
        if hashlib.sha256(output).hexdigest() != output_pin:
            raise RuntimeError(f'Archived stdout changed: {name}')
        records[name] = {'source_sha256': source_pin, 'stdout_sha256': output_pin}
    return records


def check_symbolic(fanout):
    cash, budget, low, high, minimum, fee = z3.Ints('cash budget low high minimum fee')
    domain = z3.And(cash >= 0, budget >= 0, low >= 0, high >= low, minimum >= 0)
    first = low + (budget - low) % fanout
    offer = z3.And(cash % fanout == budget % fanout, first <= high,
                   first <= budget, cash - first >= fanout * minimum)

    # The recovery equations use whole satoshis per child. Independent share
    # variables let the solver look for any valid fee that the formula misses.
    value_share, carry_share = z3.Ints('value_share carry_share')
    witness = z3.And(low <= fee, fee <= high, value_share >= minimum,
                     carry_share >= 0, cash - fee == fanout * value_share,
                     budget - fee == fanout * carry_share)
    recovered_value = (cash - first) / fanout
    recovered_carry = (budget - first) / fanout
    reconstructs = z3.And(low <= first, first <= high, recovered_value >= minimum,
                          recovered_carry >= 0, cash == first + fanout * recovered_value,
                          budget == first + fanout * recovered_carry)
    violations = {
        'offered_fee_fails_reconstruction': z3.And(offer, z3.Not(reconstructs)),
        'feasible_approval_missed': z3.And(witness, z3.Not(offer)),
        'smaller_approved_fee_exists': z3.And(witness, fee < first),
    }
    for name, violation in violations.items():
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(domain, violation)
        result = solver.check()
        if result != z3.unsat:
            detail = solver.model() if result == z3.sat else solver.reason_unknown()
            raise RuntimeError(f'{name}, fanout {fanout}: {result}, {detail}')
    return list(violations)


def first_fee(cash, budget, low, high, minimum, fanout):
    fee = low + (budget - low) % fanout
    if cash % fanout != budget % fanout:
        return None
    if fee > min(high, budget, cash - minimum * fanout):
        return None
    return fee


def enumerate_fees(cash, budget, low, high, minimum, fanout):
    for fee in range(low, high + 1):
        value, value_remainder = divmod(cash - fee, fanout)
        carry, carry_remainder = divmod(budget - fee, fanout)
        if value >= minimum and carry >= 0 and value_remainder == carry_remainder == 0:
            return fee
    return None


def check_examples():
    # Synthetic fixtures. Cash is the value left after fixed external payments,
    # before subtracting the fee. All monetary arguments are integer satoshis.
    examples = {
        'different_remainders': ((101, 12, 0, 12, 1, 2), None),
        'range_allows_three': ((101, 13, 2, 6, 1, 2), 3),
        'exact_two': ((101, 13, 2, 2, 1, 2), None),
        'exact_three': ((101, 13, 3, 3, 1, 2), 3),
        'minimum_output_value_binds': ((10, 4, 1, 4, 5, 2), None),
        'zero_carry_allowed': ((9, 3, 3, 3, 2, 3), 3),
    }
    for label, (args, expected) in examples.items():
        if first_fee(*args) != expected or enumerate_fees(*args) != expected:
            raise RuntimeError(f'Fixture failed: {label}')
    cases = 0
    feasible = 0
    for fanout in range(1, 7):
        for cash in range(13):
            for budget in range(13):
                for low in range(6):
                    for high in range(low, 7):
                        for minimum in (0, 1, 2):
                            args = (cash, budget, low, high, minimum, fanout)
                            expected = enumerate_fees(*args)
                            if first_fee(*args) != expected:
                                raise RuntimeError(f'Enumeration mismatch: {args}')
                            cases += 1
                            feasible += int(expected is not None)
    return {'fixtures_first_fee_sat': {k: v[1] for k, v in examples.items()},
            'enumerated_cases': cases, 'feasible_cases': feasible}


def update_draft():
    section = '''
// release-equal-share-fee-window-v1
== Restoring equal shares after a fee adjustment

Turn 452 identified a signing and restoration mismatch for split change. This check covers a wallet that reconstructs the same output value and the same unused fee allowance for each child. It assumes fixed inputs and external payments, and carries the full unused allowance forward.

Let $C$ be the value available for change before the fee, $B$ the remaining fee allowance before this spend, and $k$ the number of children. For a fee $f$, the wallet must divide both $C-f$ and $B-f$ exactly by $k$. A fee adjustment can satisfy both equations only if $C$ and $B$ have the same remainder on division by $k$.

Within an approved interval starting at $L$, the first possible fee is $L$ plus the least nonnegative remainder of $B-L$ on division by $k$. It is usable only when it falls inside the approved interval, fits the remaining allowance, and leaves each change output at or above the wallet's specified minimum value. An exact-fee approval gives the wallet a single candidate. If that candidate fails, the wallet needs a newly reviewed transaction to change the fee.

The release check proved feasibility and minimality for each fanout from 1 through 32 over nonnegative integer amounts. It also compared the formula with direct enumeration. The result applies to equal-share arithmetic. Whether signing and restoration enforce these equations on the same authenticated transaction remains open.
'''
    before = DRAFT.read_bytes()
    current = before.decode('utf-8')
    if MARKER in current:
        if current.count(MARKER) != 1 or section.strip() not in current.replace('\r\n', '\n'):
            raise RuntimeError('Existing archive section differs; preserve it for reconciliation')
        return 'already present'
    candidate = before + b'\n' + section.encode('utf-8')
    with tempfile.TemporaryDirectory() as outdir:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as staged:
            path = Path(staged.name)
        try:
            path.write_bytes(candidate)
            shutil.copymode(DRAFT, path)
            pdf = Path(outdir) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], check=True)
            if not pdf.read_bytes().startswith(b'%PDF-'):
                raise RuntimeError('Private Typst compile produced no PDF header')
            if DRAFT.read_bytes() != before:
                raise RuntimeError('Draft changed during verification; retry against current text')
            os.replace(path, DRAFT)
        finally:
            path.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    archives = replay_archives()
    proofs = {k: check_symbolic(k) for k in range(1, 33)}
    examples = check_examples()
    draft = update_draft() if args.update_draft else 'check only'
    print(json.dumps({'schema': 'sitoshi/release/equal-share-fee-window/1',
                      'z3_version': z3.get_version_string(), 'archived_replays': archives,
                      'unsat_by_fanout': proofs, 'enumeration': examples, 'private_draft': draft,
                      'public_release_requested': False,
                      'scope': 'Equal-value children, equal carry, fixed inputs and external payments. Signer integration and restored transaction authentication remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()

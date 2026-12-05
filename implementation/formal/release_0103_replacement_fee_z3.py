"""Verify the fixed-deposit, single-recipient SIT-BIP-0103 host fee bound."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import struct
import subprocess
import sys
import tempfile

from z3 import And, Bool, If, Implies, Ints, Not, Or, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
LABEL = '<sit-0103-fixed-deposit-fee>'
MAX_MONEY = 21_000_000 * 100_000_000


def check(name, assumptions, query, expected):
    solver = Solver()
    solver.add(*assumptions, query)
    result = solver.check()
    if result != expected:
        detail = solver.model() if result == sat else solver.reason_unknown() if result != unsat else 'unsatisfiable'
        raise ValueError(f'{name}: expected {expected}, got {result}: {detail}')
    return str(result)


def prove():
    total, cap, floor, peak, old, candidate = Ints('total cap payout_floor fee_peak old_payout candidate_payout')
    commit, pick_new = Bool('commit'), Bool('pick_new')
    domain = [total > 0, total <= MAX_MONEY, cap >= 0, cap <= MAX_MONEY]
    # The empty history uses total as the minimum payout and zero as the peak fee.
    def invariant(low, high):
        return And(low >= 0, low <= total, high == total - low, high <= cap)

    # A payout above the authenticated input total would imply a negative fee.
    money = And(candidate >= 0, candidate <= total)
    fee = total - candidate
    review = And(money, candidate >= total - cap)
    accepted = And(commit, review)
    next_floor = If(And(accepted, candidate < floor), candidate, floor)
    next_peak = If(And(accepted, fee > peak), fee, peak)
    state = domain + [invariant(floor, peak)]
    # old ranges over every previously released payout. A reservation can survive
    # a process exit without ever releasing a signature, so floor is conservative.
    history = state + [old >= floor, old <= total]
    selected = If(pick_new, candidate, old)
    selection = history + [Implies(pick_new, accepted)]
    return {
        'empty_history': check('empty history', domain, Not(invariant(total, 0)), unsat),
        'review_equivalence': check('payout guard versus fee cap', domain, review != And(money, fee >= 0, fee <= cap), unsat),
        'arbitrary_next_request': check('inductive step', state, Not(invariant(next_floor, next_peak)), unsat),
        'prior_or_new_receipt': check('selected payout remains covered', selection, Or(selected < next_floor, selected > total, total - selected > cap), unsat),
        'no_commit': check('uncommitted request preserves state', state + [Not(commit)], Or(next_floor != floor, next_peak != peak), unsat),
        'one_sat_over': check('over-cap release', domain + [fee == cap + 1], accepted, unsat),
        'exact_cap_reachable': check('boundary release', domain + [total == 8_000_000, cap == 10_280, fee == cap], accepted, sat),
        'older_receipt_reachable': check('older receipt can still confirm', selection + [total == 8_000_000, cap == 10_280, peak == 2_000, old == floor, fee == cap, accepted], And(Not(pick_new), total - selected == 2_000, next_peak == 10_280), sat),
    }


def wire_check():
    # Eight distinct fixture outpoints, empty scriptSigs, one P2TR payment and
    # one 64-byte DEFAULT Schnorr item per input. Signature bytes stand for size.
    deposits = [1_000_000] * 8
    version = struct.pack('<I', 2)
    locktime = bytes(4)
    inputs = b''.join(bytes([i + 1]) * 32 + struct.pack('<I', i) + b'\x00' + struct.pack('<I', 0xfffffffd) for i in range(len(deposits)))
    destination = bytes.fromhex('5120') + bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
    payout = 7_989_720  # Turn 372 mined recipient balance, used as the output fixture.
    output = struct.pack('<Q', payout) + bytes([len(destination)]) + destination
    body = bytes([len(deposits)]) + inputs + b'\x01' + output
    witness = (b'\x01\x40' + bytes(64)) * len(deposits)
    stripped = version + body + locktime
    full = version + b'\x00\x01' + body + witness + locktime
    weight = 3 * len(stripped) + len(full)
    vsize = (weight + 3) // 4
    fee = sum(deposits) - payout
    if (weight, vsize, fee) != (2054, 514, 10280) or fee != 20 * vsize:
        raise ValueError(f'Turn 372 wire or fee mismatch: {weight}, {vsize}, {fee}')
    return dict(stripped_bytes=len(stripped), full_bytes=len(full), weight_wu=weight, vsize=vsize, fee_sat=fee)


SECTION = '''

= Fee approval across SIT-BIP-0103 replacements <sit-0103-fixed-deposit-fee>

For a sweep with one recipient, a fixed set of authenticated deposits worth $T$ sat and an approved fee ceiling of $C$ sat, the signer must check that the recipient receives at least $T - C$ sat. The payout must also lie between zero and $T$. The signer must derive the reviewed message from the transaction and its authenticated prevouts. An enrolled key that accepts raw digests leaves this check under host control.

Every replacement in this family spends the same outpoints. Bitcoin's single-spend rule therefore permits at most one family member on a given active chain. The Z3 model tracks the lowest payout ever authorized and the highest fee ever reserved. Their sum stays equal to $T$ across any number of requests. If an older approval confirms after a newer one was issued, its payout still meets the original floor. The proof assumes a fixed ceiling, an atomic durable reservation before release, and storage that preserves committed state across restarts. Separate fee-paying children, overlapping enrollment families and physical storage rollback require their own accounting.

Turn 372 mined the eight-input replacement at 2,054 WU (514 vB). The recipient received 7,989,720 sat from 8,000,000 sat in deposits, giving a fee of 10,280 sat at 20 sat/vB. The release check independently serializes the same transaction shape to reproduce its weight. Turn 376 refused 10,281 sat before Schnorr signing. In Turn 380 the host SQLite fixture passed four process-exit tests. Four concurrent releases used one provider call, and the recovered ML-DSA approval occupied 2,420 bytes. Bitcoin Core enforced the Schnorr spends in these trials. The ML-DSA approval was a host wallet control.
'''


def update_draft():
    original = DRAFT.read_bytes()
    section = SECTION.replace('\n', '\r\n' if b'\r\n' in original else '\n').encode()
    if LABEL.encode() in original:
        if original.count(LABEL.encode()) != 1 or section not in original:
            raise ValueError('Draft already contains an edited fee section; preserve it for reconciliation')
        proposed = original
    else:
        proposed = original + section
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.fee-review-', suffix='.typ', delete=False) as out:
        temporary = Path(out.name)
        out.write(proposed)
    try:
        result = subprocess.run(['typst', 'query', '--root', str(ROOT), str(temporary), LABEL], cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True)
        headings = json.loads(result.stdout)
        if len(headings) != 1 or headings[0].get('func') != 'heading':
            raise ValueError('Typst did not render the fee section as a unique heading')
        if DRAFT.read_bytes() != original:
            raise ValueError('Working draft changed during verification; retry against the current source')
        if proposed != original:
            temporary.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(temporary, DRAFT)
        return hashlib.sha256(proposed).hexdigest()
    finally:
        temporary.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    external = 'implementation/formal/migration_destination_binding_z3.py'
    subprocess.run([sys.executable, str(ROOT / external)], cwd=ROOT, check=True)
    report = {'external_replay': external, 'fixed_family_z3': prove(), 'independent_wire_fixture': wire_check(), 'public_release_requested': False}
    if args.update_draft:
        report['working_draft_sha256'] = update_draft()
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()

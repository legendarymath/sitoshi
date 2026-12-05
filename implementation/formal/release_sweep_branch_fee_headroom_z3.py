"""Check the fee available to one further approval across compatible histories."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import And, Bool, If, Implies, Ints, Not, Or, SolverFor, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
ARCHIVE = ROOT / 'implementation/formal/release_block_weight_archive_replay.py'
SOURCES = {
    'implementation/crypto/sweep_confirmed_parent_fee_budget.py':
        '2a78b3baca72145e206cc7ad6a6de87c48b7b03898847defd7c439f5c7f58348',
    'implementation/regtest/sweep_fee_alternative_branches.py':
        'b7ac7bf406171be2313cfbf7392c312f770285feade54b42e503bf2874fa3a57',
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(label, formula, expected):
    solver = SolverFor('QF_LIA')
    solver.set(timeout=10000)
    solver.add(formula)
    result = solver.check()
    if result != expected:
        detail = solver.model() if result == sat else solver.reason_unknown()
        raise RuntimeError(f'{label}: expected {expected}, got {result}: {detail}')
    return str(result)


def verify_rule():
    cap, per_request, fee, peak, load = Ints('cap per_request fee peak load')
    eligible = Bool('eligible')
    domain = And(cap >= 0, per_request >= 0, fee >= 0,
                 peak >= 0, peak <= cap, load >= 0, load <= cap)
    # Start with one compatible history. Fold in other histories in any order.
    # Each load includes fees of compatible outstanding approvals, even offline.
    larger = If(load > peak, load, peak)
    new_peak = If(eligible, larger, peak)
    pointwise = And(fee <= per_request, peak + fee <= cap,
                    Implies(eligible, load + fee <= cap))
    ceiling = If(per_request < cap - new_peak, per_request, cap - new_peak)
    return {
        'first_compatible_history': check('base', And(domain,
            (fee <= cap - load) != (load + fee <= cap)), unsat),
        'add_arbitrary_history': check('fold', And(domain,
            (fee <= ceiling) != pointwise), unsat),
        'peak_remains_in_domain': check('induction domain', And(domain,
            Or(new_peak < 0, new_peak > cap)), unsat),
        'exact_boundary_is_admissible': check('boundary', And(domain,
            fee == ceiling, Not(pointwise)), unsat),
        'one_sat_above_is_refused': check('boundary plus one', And(domain,
            fee == ceiling + 1, pointwise), unsat),
        'positive_exact_boundary_reachable': check('nonvacuity', And(domain,
            eligible, load > peak, fee == ceiling, fee > 0, pointwise), sat),
    }


def fixture(name, loads, compatible, expected):
    budget = 10280
    admitted = [load for load, present in zip(loads, compatible, strict=True) if present]
    if not admitted:
        raise ValueError('candidate needs at least one compatible history')
    fee, = Ints('fixture_fee')
    allowed = And(fee >= 0, fee <= budget, *[load + fee <= budget for load in admitted])
    check(name + ' exact', And(allowed, fee == expected), sat)
    check(name + ' above', And(allowed, fee > expected), unsat)
    return {'existing_fees_sat': loads, 'candidate_compatible': compatible,
            'maximum_candidate_fee_sat': expected,
            'compatible_totals_at_boundary_sat': [load + expected for load in admitted]}


def draft_section(rows):
    child = rows['exact_parent_child']['maximum_candidate_fee_sat']
    independent = rows['independent_with_full_replacement']['maximum_candidate_fee_sat']
    later = rows['same_payment_on_both_branches']['maximum_candidate_fee_sat']
    return f'''// BEGIN release-sweep-branch-fees-v1
= Sweep fees across competing transaction histories

A signer must account for fees on transactions it has already signed, including transactions the host has kept offline. Confirmation and disconnect each return zero spending authority under the conservative reservation rule. A replacement can inherit reservations under S-R2 when it spends all inputs of the approvals it replaces and its fee covers their combined fees. S-R1 binds signing to the transaction and authenticated input data reviewed by the signer. These wallet rules apply to the working SIT-BIP-0102 and SIT-BIP-0103 profiles.

Turn 389 tested a narrower case on Core 28 regtest. One parent paid 2,000 sat. A competing signed parent paid 10,280 sat. A child spending the first parent's exact output could pay {child:,} sat. The two mined histories each cost 10,280 sat. An independently funded payment eligible on either of those histories has {independent:,} sat of room under that same budget.

Turn 391 tested a payment funded by a separate deposit. Its signed bytes confirmed on both histories. The separate sweeps paid 5,000 sat together and the combined sweep paid 8,280 sat. The maximum common payment fee was {later:,} sat. At that fee the branch totals were 7,000 and 10,280 sat.

For the tested fixtures, first identify every history on which the candidate can confirm. Count the maximum fees of previously issued approvals that can confirm alongside it on each such history. Subtract the largest of those totals from the owner's budget and apply the per-request cap. The Z3 induction checks that adding a history preserves this bound and that one satoshi above the boundary fails. The proof assumes complete history coverage and authenticated dependencies. The regtest cases establish those dependencies for their fixed outpoints. General wallet history discovery, crash-safe integrated signing and Red-Team clearance remain open.

== Related v0.4 evidence

SIT-BIP-0102 R5 reproduced 14 accepts and 35 rejects from the frozen inputs with an independent liboqs validator. For the eight-input tree fixture, two 34-byte P2WSH outputs gave 5,478 WU. Two 22-byte P2WPKH outputs gave 5,382 WU. The 24 stripped bytes account for the full 96 WU difference. This gate covers transaction validation. The shared signer veto remains open.

For the measured two-input HORS/FRI encoding, Turn 392 replayed a 578,212-byte proof in a 578,933-WU carrier. Holding that carrier layout fixed, a proof of at most 399,279 bytes meets the 400,000-WU standard weight ceiling. At most 3,769 bytes matches the 4,488-WU tree sweep. The verdict covers this encoding and fixture.
// END release-sweep-branch-fees-v1
'''


def record_draft(section):
    before = DRAFT.read_bytes()
    start, end = (line.encode() for line in (section.splitlines()[0], section.splitlines()[-1]))
    newline = b'\r\n' if b'\r\n' in before else b'\n'
    body = section.rstrip('\n').encode().replace(b'\n', newline)
    if start in before or end in before:
        if before.count(start) != 1 or before.count(end) != 1:
            raise ValueError('ambiguous draft section markers')
        left = before.index(start)
        right = before.index(end, left) + len(end)
        after = before[:left] + body + before[right:]
    else:
        after = before + newline * 2 + body + newline
    # Keep relative Typst imports anchored at the original drafts directory.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as source:
        candidate = Path(source.name)
    try:
        candidate.write_bytes(after)
        shutil.copymode(DRAFT, candidate)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'review.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True)
            if not pdf.read_bytes().startswith(b'%PDF-'):
                raise ValueError('private draft did not compile to PDF')
        if DRAFT.read_bytes() != before:
            raise RuntimeError('working draft changed during review')
        if before != after:
            os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return sha(after)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record-draft', action='store_true')
    args = parser.parse_args()
    for path, expected in SOURCES.items():
        if sha((ROOT / path).read_bytes()) != expected:
            raise ValueError(f'published regtest source identity changed: {path}')
    proof = verify_rule()
    rows = {
        'exact_parent_child': fixture('389 child', [2000, 10280], [True, False], 8280),
        'independent_with_full_replacement': fixture('389 independent control',
            [2000, 10280], [True, True], 0),
        'same_payment_on_both_branches': fixture('391 common payment',
            [5000, 8280], [True, True], 2000),
    }
    # This existing replay regenerates the block-weight archive and runs both the
    # external migration and original first-use Z3 checks. Core branch data above
    # are receipt fixtures. This command does not mine either branch again.
    subprocess.run([sys.executable, str(ARCHIVE)], cwd=ROOT, check=True)
    receipt = {'schema': 'sitoshi/release/sweep-branch-fee-headroom/1',
               'z3': proof, 'receipt_fixtures': rows, 'core_source_sha256': SOURCES,
               'archive_replay': 'passed', 'public_release_requested': False}
    if args.record_draft:
        receipt['private_build_source_sha256'] = record_draft(draft_section(rows))
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()

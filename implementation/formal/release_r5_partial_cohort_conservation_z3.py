"""Check the R5 fee allowance over a partial cohort on one confirmed history."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
R5 = 'specs/drafts/sit_bip_0103_r5_cohort_sweep_gate.py'
R5_HASH = '7dc994613f015fe299701b6f377a9313aedcf538e9667dd32f1d4efd7c8abae7'
REPLAYS = {
    'migration_destination_binding_z3.py': ('adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e', '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'),
    'release_0103_replacement_fee_z3.py': ('52c392c75d092210c5888b5a6e4db0284e40a095e7370cf6e25484ac3b00a2ff', 'b2dc9b5ab880358541d18b097e292308b351185073bb45b02da88147e03fa903'),
}
CAP = 10280


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def replay():
    require(digest((ROOT / R5).read_bytes()) == R5_HASH, 'Turn 455 source has changed')
    result = {}
    for name, (source_hash, output_hash) in REPLAYS.items():
        path = Path(__file__).with_name(name)
        require(digest(path.read_bytes()) == source_hash, f'{name}: source differs from the archive')
        run = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=120)
        actual = digest(run.stdout)
        require(actual == output_hash, f'{name}: stdout SHA-256 {actual}, expected {output_hash}')
        result[name] = {'source_sha256': source_hash, 'stdout_sha256': actual}
    return result


def formal_checks():
    results = {}

    def prove(name, premises, claim):
        solver = z3.Solver()
        solver.set(timeout=10000)
        solver.add(*premises)
        require(solver.check() == z3.sat, f'{name}: premises have no verified witness')
        solver.add(z3.Not(claim))
        outcome = solver.check()
        require(outcome == z3.unsat, f'{name}: {outcome}')
        results[name] = str(outcome)

    # x and y are successive exact cumulative quotas. Integer cuts are their floors.
    x, y = z3.Reals('x y')
    a, b, distributed, cap = z3.Ints('a b distributed cap')
    cuts = [0 <= x, x <= y, y <= cap, a <= x, x < a + 1, b <= y, y < b + 1]
    prove('first_cut_is_zero', cuts + [x == 0], a == 0)
    prove('every_share_is_nonnegative', cuts, b - a >= 0)
    prove('next_share_preserves_prefix_sum', cuts + [distributed == a], distributed + (b - a) == b)
    prove('last_cut_exhausts_integer_allowance', cuts + [y == cap], b == cap)

    # The selected and untouched sets partition the live outpoints. Historical fees
    # count once on the confirmed branch. Carries can be retired at an external output.
    paid, selected, untouched, fee, carry = z3.Ints('paid selected untouched fee carry')
    before = [paid >= 0, selected >= 0, untouched >= 0, paid + selected + untouched <= cap]
    transition = before + [0 <= fee, fee <= selected, 0 <= carry, carry <= selected - fee]
    prove('partial_spend_preserves_global_bound', transition, paid + fee + carry + untouched <= cap)
    prove('exact_fee_leaves_untouched_allowance', transition + [fee == selected], z3.And(carry == 0, paid + fee + untouched <= cap))
    prove('full_carry_conserves_every_satoshi', transition + [carry == selected - fee], paid + fee + carry + untouched == paid + selected + untouched)
    return results


def shares(total, weights):
    require(total >= 0 and weights and min(weights) > 0, 'invalid share vector')
    denominator = sum(weights)
    cuts = [total * prefix // denominator for prefix in itertools.accumulate(weights, initial=0)]
    return [right - left for left, right in zip(cuts, cuts[1:])]


def subset_checks(total, weights):
    allocations = shares(total, weights)
    require(sum(allocations) == total and min(allocations) >= 0, 'allocation mismatch')
    checked = 0
    for assignment in itertools.product(range(3), repeat=len(weights)):
        # Two disjoint spends draw their exact maximum fee in either confirmation order.
        # Group 2 stays live. Each debit uses the shares fixed at enrollment.
        budgets = [sum(v for group, v in zip(assignment, allocations) if group == i) for i in range(3)]
        for first, second in ((0, 1), (1, 0)):
            remaining = total - budgets[first]
            require(remaining >= budgets[second] and remaining - budgets[second] == budgets[2], 'untouched balance changed')
        checked += 1
    return {'shares_sat': allocations, 'disjoint_assignments_checked': checked}


def schedule_check():
    # Inputs from Turn 455. Turn 456 independently reported the mined total.
    fees = [2000, 1160, 2520, 3000, 1600]
    balances = [CAP - used for used in itertools.accumulate(fees)]
    require(balances == [8280, 7120, 4600, 1600, 0], 'five-stage reconciliation failed')
    return {'fees_sat': fees, 'remaining_after_each_stage_sat': balances, 'total_sat': sum(fees)}


def update_draft(equal, odd, schedule):
    marker = '// release-r5-partial-cohort-conservation-v1'
    block = f'''{marker}
== Spending part of an enrolled sweep cohort

Turn 455 assigned eight deposits {equal['shares_sat'][0]:,} sat each under one {CAP:,}-sat cap. Its software signer produced a signature accepted by the SIT-BIP-0102 fixture. In a separate Bitcoin Core regtest, Turn 456 mined five Taproot spends paying {schedule['total_sat']:,} sat in total. The fee schedule of {', '.join(f'{v:,}' for v in schedule['fees_sat'])} sat leaves {', '.join(f'{v:,}' for v in schedule['remaining_after_each_stage_sat'])} sat after successive spends.

For each enrolled deposit, take the difference between adjacent rounded-down cumulative shares. The first cut is zero and the final cut equals the integer cap, so the shares sum to the cap even when individual divisions leave remainders. The independent accounting fixture checked {equal['disjoint_assignments_checked']:,} assignments of eight deposits to two disjoint spends and an untouched set, in both spend orders. A separate uneven-weight fixture checked {odd['disjoint_assignments_checked']:,} assignments with a one-satoshi allowance, including deposits with zero fee allowance.

The Z3 induction counts confirmed fees and the allowances on all live outputs on one branch. Each accepted spend consumes its selected outpoints once and passes on at most their allowance after fees. Under those premises the total stays within the enrollment cap. Establishing those premises on a restored device still requires authenticated enrollment, complete input accounting and correct successor handling. The Core fixture exercised Taproot settlement. The R5 signature check ran in the proposal validator. Both sweep proposals remain under review.
'''
    original = DRAFT.read_bytes()
    old = original.decode('utf-8')
    if marker in old:
        require(old.count(marker) == 1 and block in old, 'existing archival section differs')
        return False
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as build:
        # Place the temporary source beside the real draft to preserve relative imports.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(original + b'\n\n' + block.encode('utf-8'))
            preview = Path(build) / 'private-preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], cwd=ROOT, check=True, timeout=120)
            require(preview.read_bytes().startswith(b'%PDF-'), 'private Typst build failed')
            require(DRAFT.read_bytes() == original, 'draft changed during verification')
            candidate.chmod(DRAFT.stat().st_mode & 0o777)
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    archived = replay()
    proofs = formal_checks()
    equal = subset_checks(CAP, [1] * 8)
    require(equal['shares_sat'] == [1285] * 8, 'Turn 455 root shares differ')
    odd = subset_checks(1, [1, 2, 3, 4, 5, 6, 7, 8])
    require(odd['shares_sat'] == [0] * 7 + [1], 'one-satoshi boundary differs')
    schedule = schedule_check()
    changed = update_draft(equal, odd, schedule) if args.update_draft else False
    print(json.dumps({'schema': 'sitoshi/release/r5-partial-cohort/1', 'r5_source_sha256': R5_HASH, 'z3_version': z3.get_version_string(), 'archived_replays': archived, 'proofs': proofs, 'turn455_allocation_reconstruction': equal, 'synthetic_one_sat_boundary': odd, 'published_schedule_reconstruction': schedule, 'draft_updated': changed, 'public_release_requested': False, 'scope': 'Independent arithmetic model on one confirmed branch. The signer, hardware and regtest were not rerun by this receipt.'}, sort_keys=True))


if __name__ == '__main__':
    main()

"""Check what aggregate fees establish about an omitted Hourglass canary."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import Int, Ints, Solver, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MARKER = '// release-editor: aggregate-fee-evidence-v1'


def impossible(label, *conditions):
    solver = Solver()
    solver.add(*conditions)
    result = solver.check()
    if result != unsat:
        raise AssertionError(f'{label}: expected unsat, got {result}')


def allocation(total, min_a, min_b, *conditions):
    a, b = Ints('payment_a_sat payment_b_sat')
    solver = Solver()
    solver.add(a >= min_a, b >= min_b, a + b == total)
    solver.add(*(predicate(a, b) for predicate in conditions))
    result = solver.check()
    if result != sat:
        raise AssertionError(f'fee allocation: expected sat, got {result}')
    model = solver.model()
    return [model.eval(fee).as_long() for fee in (a, b)]


def check_fees():
    # For rate p/q and size v, the first integer fee strictly above the
    # threshold is floor(p*v/q)+1. Sum these minima over non-coinbase txs.
    fee, quotient, rem, den = Ints('fee quotient remainder denominator')
    impossible('integer comparison at a rational feerate', den > 0,
               rem >= 0, rem < den, quotient >= 0, fee >= 0,
               (fee * den > quotient * den + rem) != (fee >= quotient + 1))
    prefix_fee, prefix_min, next_min = Ints('prefix_fee prefix_min next_min')
    # Empty prefix has fee and minimum zero. Each high-fee transaction
    # preserves the lower bound. Equality is attained by paying each minimum.
    impossible('sum of strict fee minima', prefix_fee >= prefix_min,
               fee >= next_min, prefix_fee + fee < prefix_min + next_min)

    size = 141
    rate = 3
    low_ceiling = size * rate
    high_min = low_ceiling + 1
    boundary = 2 * high_min
    a, b = Ints('a b')
    impossible('both payments high one sat below boundary',
               a >= high_min, b >= high_min, a + b == boundary - 1)
    below = allocation(boundary - 1, 0, 0, lambda a, b: a == low_ceiling)
    high = allocation(boundary, high_min, high_min)
    mixed = allocation(boundary, 0, 0, lambda a, b: a == low_ceiling)

    # With identical relay evidence for A only, a low fee elsewhere is
    # insufficient. Swap which payment pays the low fee at the same total.
    relay_a_low = allocation(boundary - 1, 0, 0, lambda a, b: a == low_ceiling)
    relay_a_high = allocation(boundary - 1, high_min, 0, lambda a, b: b == low_ceiling)
    # Coinbase outputs minus subsidy can understate fees. Keep the same
    # claimed amount while allowing exactly one satoshi to go unclaimed.
    reward_excess = boundary - 1
    claimed_full = sum(below) - reward_excess
    claimed_partial = sum(high) - reward_excess
    if (claimed_full, claimed_partial) != (0, 1):
        raise AssertionError('coinbase underclaim controls failed')
    return {'sizes_vB': [size, size], 'threshold_sat_per_vB': rate,
            'first_all_high_total_sat': boundary, 'just_below_sat': below,
            'same_exact_total_sat': {'both_high': high, 'one_low': mixed},
            'relay_seen_only_for_A': [relay_a_low, relay_a_high],
            'same_claim_above_subsidy_sat': reward_excess,
            'unclaimed_fees_sat': [claimed_full, claimed_partial]}


def replay(work):
    # Prior scripts may write their own receipts. Give them private copies.
    for folder in ('implementation', 'benchmarks', 'specs'):
        shutil.copytree(ROOT / folder, work / folder,
                        ignore=shutil.ignore_patterns('__pycache__'))
    paths = ('implementation/formal/migration_destination_binding_z3.py',
             'implementation/formal/first_use_input_budget_z3.py',
             'specs/drafts/sit_bip_0401_r14_convention_invariant_depth.py')
    for rel in paths:
        run = subprocess.run([sys.executable, str(work / rel)], cwd=work,
                             capture_output=True, text=True)
        if run.returncode:
            raise RuntimeError(f'{rel} failed\n{run.stdout[-1500:]}\n{run.stderr[-1500:]}')
        if rel == paths[-1]:
            for receipt in ('PASS SIT-BIP-0401 R14', 'griefer 0.5% median Z=9',
                            'deliberate a=1% Z=9'):
                if receipt not in run.stdout:
                    raise AssertionError(f'R14 benchmark replay missing {receipt!r}')
    return paths


def check_public():
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    lines = (PUBLIC.parent / 'SHA256SUMS.txt').read_text().splitlines()
    if digest != PUBLIC_HASH or not any(digest in line and PUBLIC.name in line for line in lines):
        raise AssertionError('public v0.1 checksum or manifest mismatch')
    return digest


def update_archive(work, fees):
    boundary = fees['first_all_high_total_sat']
    section = f'''{MARKER}
= What an Hourglass reviewer can recover from total fees

Turn 175 followed one unspent P2MR deposit through pruning. Bitcoin Core reported its 300-sat funding fee while the funding block was retained, including after pruning the spent parent's block. After pruning the funding block, Core still found the deposit by script and amount. The block RPC could no longer supply the funding fee. In Turn 170 two observers reconstructed the same 282-sat fee for a 141-vB payment. Only the live observer recorded its relay before mining.

Consider a nonempty block that omits the canary. Suppose a reviewer knows every non-coinbase transaction's size and their exact total fee. At a threshold of 3 sat/vB, a 141-vB payment qualifies at 423 sat and first exceeds the threshold at 424 sat. For two such payments, a total of {boundary - 1} sat guarantees at least one low-fee payment. At {boundary} sat, both 424 + 424 and 423 + 425 fit the record. These are fee allocations in the model. The comparison holds transaction sizes and the fee total fixed.

For a rational threshold, round each transaction's threshold fee down to whole satoshis and add one. Summing those amounts gives the smallest total compatible with every transaction exceeding the threshold. Applying this test requires an upper bound on actual fees. Subtracting the subsidy from coinbase outputs gives a lower bound because a miner may leave reward unclaimed. Even with an exact total, if only one of the two payments has documented standalone relay, either payment could be the one paying 423 sat. An R13 reviewer needs evidence linking the qualifying fee and relay observation to the same payment before recording a documented omission.

R14 keeps version-bits signalling as the activation gate. Its replay gives a median depth of 9 in the 0.5% canary-inclusion scenario and a depth of 9 at the modeled 1% deliberate share under the stated extension assumption. Turn 174 closed the fixed-depth veto mechanism and retained the congestion objection to R13 scoring. The fee evidence check leaves the deployment veto open.
'''
    before = DRAFT.read_bytes()
    content = before.decode('utf-8')
    if MARKER in content:
        if content.count(MARKER) != 1 or section not in content:
            raise RuntimeError('existing archival section differs; inspect before replacing')
        candidate = before
    else:
        candidate = (content.rstrip('\r\n') + '\n\n' + section).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        staged = Path(stream.name)
    try:
        staged.write_bytes(candidate)
        rendered = work / 'archive.pdf'
        cli = shutil.which('typst')
        if cli:
            subprocess.run([cli, 'compile', '--root', str(ROOT), str(staged), str(rendered)], check=True)
        else:
            import typst
            typst.compile(str(staged), output=str(rendered), root=str(ROOT))
        pdf = rendered.read_bytes()
        if not pdf.startswith(b'%PDF-'):
            raise AssertionError('missing archival PDF render')
        check_public()
        if DRAFT.read_bytes() != before:
            raise RuntimeError('archival draft changed during verification')
        if candidate != before:
            shutil.copymode(DRAFT, staged)
            os.replace(staged, DRAFT)
        return hashlib.sha256(pdf).hexdigest()
    finally:
        staged.unlink(missing_ok=True)


def main():
    public = check_public()
    fees = check_fees()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        paths = replay(work)
        render = update_archive(work, fees)
    print(json.dumps({'replays': paths, 'fee_evidence': fees,
                      'public_v01_sha256': public, 'archival_render_sha256': render}, indent=2))
    print('PASS aggregate fee bounds, relay and underclaim controls, formal and R14 replays, archival render')


if __name__ == '__main__':
    main()

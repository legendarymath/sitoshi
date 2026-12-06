import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BLOCK = 4_000_000
# Express CPU in units of P/BLOCK, where P is the honest baseline block time.
ALLOWANCE = 6 * BLOCK // 5
TEN_PROOF_TIME = ALLOWANCE // 10
SECTION = '== SR-1H R9.5 verification time in mixed blocks'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def solver_check(name, expected, *constraints):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*constraints)
    result = solver.check()
    require(result == expected, f'{name}: expected {expected}, got {result}')
    return str(result)


def certificate():
    # A recovery transaction reserves at least c WU. Its complete CPU cost t
    # includes the public work for every claimed input. Ordinary filler here
    # has a maximum density of P/BLOCK. Unused block space costs zero CPU.
    count, ordinary = z3.Ints('count ordinary')
    time = z3.Real('time')
    checks = {}
    panels = []
    for charge in (358000, 363636, 363637, 380000, 399999, 400000, 400001):
        limit = BLOCK // charge
        # For k positive recovery transactions the time ceiling is
        # c + (ALLOWANCE-BLOCK)/k. The smallest ceiling occurs at k=limit.
        ceiling = Fraction(charge) + Fraction(ALLOWANCE - BLOCK, limit)
        rational = z3.RealVal(f'{ceiling.numerator}/{ceiling.denominator}')
        fits = [count >= 0, ordinary >= 0, charge * count + ordinary <= BLOCK]
        checks[f'all_fills_{charge}'] = solver_check(
            f'all fills at {charge}', z3.unsat, *fits,
            count * rational + ordinary > ALLOWANCE)
        full_remainder = BLOCK - limit * charge
        checks[f'tight_{charge}'] = solver_check(
            f'tight ceiling at {charge}', z3.unsat, time > rational,
            limit * time + full_remainder <= ALLOWANCE)
        panels.append({'illustrative_charge_wu': charge, 'count': limit,
                       'max_time_over_P': str(ceiling / BLOCK)})

    # Solve for the smallest reservation that supports the stated fixed time.
    # Ten identical transactions fit for every candidate below 400,000 WU.
    charge = z3.Int('candidate_charge')
    checks['smaller_reservation'] = solver_check(
        'smaller reservation with ten transactions and ordinary filler', z3.unsat,
        charge >= 1, charge < 400000, 10 * charge <= BLOCK,
        10 * TEN_PROOF_TIME + (BLOCK - 10 * charge) <= ALLOWANCE)
    checks['adequate_reservation'] = solver_check(
        '400000 WU across all integer counts', z3.unsat,
        count >= 0, ordinary >= 0, 400000 * count + ordinary <= BLOCK,
        TEN_PROOF_TIME * count + ordinary > ALLOWANCE)
    require(10 * TEN_PROOF_TIME + BLOCK - 10 * 399999 == ALLOWANCE + 10,
            'one-WU boundary arithmetic disagrees')

    # Prove closure under addition for different recovery claim counts and
    # other transaction classes. Five times work <= six times charge is the
    # integer-scaled form of t/P <= 1.2*c/BLOCK. Induction starts at (0,0).
    used, extra = z3.Ints('used extra')
    work, increment = z3.Reals('work increment')
    checks['mixed_row_induction'] = solver_check(
        'composable charge certificate', z3.unsat, used >= 0, extra >= 0,
        work >= 0, increment >= 0, 5 * work <= 6 * used,
        5 * increment <= 6 * extra, used + extra <= BLOCK,
        5 * (work + increment) > 6 * (used + extra))
    checks['block_limit'] = solver_check(
        'inductive invariant at block limit', z3.unsat, used <= BLOCK,
        5 * work <= 6 * used, work > ALLOWANCE)
    return {'solver': z3.get_version_string(), 'checks': checks,
            'panels': panels, 'min_charge_at_0.12P_wu': 400000,
            'full_native_verifier_ms': None}


def replay(relative):
    path = ROOT / relative
    proc = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT,
                          capture_output=True, text=True, timeout=150)
    if proc.returncode:
        raise RuntimeError(f'{relative} failed ({proc.returncode})\n{proc.stdout[-1500:]}\n{proc.stderr[-1500:]}')
    require(re.search(r'\bPASS\b', proc.stdout), f'{relative}: missing PASS result')
    provenance = {'file': relative, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}
    return proc.stdout, provenance


def replay_baselines():
    output, r95 = replay('specs/drafts/sit_bip_0501_r9_5_hash_only_account_relation.py')
    # Use the published result line. Numbers elsewhere can be model inputs.
    published = re.search(r'^PASS: R9\.5 width (\d+) <= (\d+) \(tau=(\d+)\); T1712 (\d+) \(tau=(\d+)\); (\d+)/(\d+) mutations rejected; n_max (\d+) claims at (\d+) B\s*$', output, re.M)
    require(published is not None, 'R9.5 result line missing or changed; inspect its output')
    values = tuple(map(int, published.groups()))
    require(values == (204406, 228093, 14, 212870, 15, 96, 96, 236, 358127),
            f'R9.5 historical replay diverged: {values}')
    output, scalar = replay('implementation/formal/release_sr1h_scalar_range_prefix_deficits_z3.py')
    rows = [json.loads(line) for line in output.splitlines() if line.startswith('{') and line.endswith('}')]
    require(any(row.get('status') == 'PASS' and row.get('extra_r1cs_rows') == 36
                and row.get('support_disagreement') == 'unsat' for row in rows),
            'published scalar range result did not reproduce')
    _, mldsa = replay('implementation/formal/release_mldsa44_hint_reference_crossover_z3.py')
    return [r95, scalar, mldsa]


def sync_draft():
    original = DRAFT.read_bytes()
    section = (SECTION + '\n\n'
        'Turn 1727 checked 96 payment-statement mutations. Its R9.5 model uses 204,406 witness bits and projects 358,127 proof bytes at 14 trees. The modeled size permits up to 236 claims under the draft wire assumptions. The complete native verifier still needs a measured upper time bound that includes public validation of every claimed input.\n\n'
        'Let $P$ be the honest baseline block time and $W = 4000000$ the block weight limit. Suppose each recovery transaction reserves at least $c$ weight units and takes at most $T$ to verify. If ordinary transactions use at most $P/W$ time per weight unit, then $k$ recoveries and ordinary traffic take at most $k T + (W-k c) P/W$. For a single recovery class with $1 <= c <= W$, set $m = floor(W/c)$. The exact allowable time in this fill model is $T/P <= c/W + 1/(5m)$. A block containing $m$ recoveries attains the boundary when ordinary traffic fills the remaining weight at its assumed maximum density.\n\n'
        'At $T = 0.12P$, the smallest sufficient reservation is 400,000 WU per recovery. A reservation of 399,999 WU leaves ten weight units for ordinary work after ten recoveries have consumed the entire CPU allowance. For heterogeneous classes, a sufficient rule is to reserve at least $ceil(W T/(1.2P))$ WU for each transaction using an upper bound on its complete verification time. Summing those reservations bounds the whole block. These results concern charged weight. Applying them to R9.5 requires a full-verifier measurement and a charge that covers the measured claim count.\n')
    newline = '\r\n' if b'\r\n' in original else '\n'
    data = section.replace('\n', newline).encode('utf-8')
    if SECTION.encode() in original:
        require(original.count(SECTION.encode()) == 1 and data in original,
                'existing R9.5 CPU section differs; review before replacing')
        return 'already present'
    merged = original + (newline * 2).encode() + data
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as candidate:
        stage = Path(candidate.name)
    try:
        stage.write_bytes(merged)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage),
                            str(Path(tmp) / 'check.pdf')], cwd=ROOT, check=True, timeout=120)
        require(DRAFT.read_bytes() == original, 'archival source changed during private build')
        stage.chmod(DRAFT.stat().st_mode)
        stage.replace(DRAFT)
    finally:
        stage.unlink(missing_ok=True)
    return 'added after private Typst build'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--sync-draft', action='store_true')
    args = parser.parse_args()
    result = certificate()
    result['repository_replays'] = replay_baselines()
    if args.sync_draft:
        result['archival_section'] = sync_draft()
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()

"""Reconcile CR-R4 opening fees with the separately mined DR-3 marker chain."""
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

from z3 import If, Int, Solver, Sum, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
RULE = 'specs/drafts/sit_bip_dormant_recovery_evidence_rule_r3.py'
RELAY = 'implementation/regtest/dormant_reserve_ladder_marker_relay.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BEGIN = '// BEGIN release_dormant_relay_chain_fee_z3'
END = '// END release_dormant_relay_chain_fee_z3'
VERIFY = 'python3 implementation/formal/release_dormant_relay_chain_fee_z3.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(args):
    process = subprocess.run(args, cwd=ROOT, text=True, capture_output=True, timeout=180)
    if process.returncode:
        raise RuntimeError(f'{args[0]} exited {process.returncode}\n{process.stdout[-2000:]}\n{process.stderr[-2000:]}')
    return process.stdout


def replay_opening():
    output = run([sys.executable, RULE])
    lines = [line for line in output.splitlines() if line.startswith('PASS DR-3 R3 reserve ladder:')]
    require(len(lines) == 1, 'Missing or ambiguous Turn 861 verification receipt')
    size = re.search(r'(\d+) ladders, max (\d+) rungs', lines[0])
    fees = re.search(r'0\.01 BTC P2WPKH flat 5: (\d+) vs (\d+) sat', lines[0])
    require(size and fees, 'Turn 861 receipt no longer identifies the fee fixture and sweep bounds')
    ladders, maximum = map(int, size.groups())
    opening, baseline = map(int, fees.groups())
    require((ladders, maximum, opening, baseline) == (21, 9, 1499, 20000), 'Turn 861 figures changed')
    return maximum, opening, baseline


def fee_records(value):
    if isinstance(value, dict):
        if 'rungs' in value and 'total_fee_sat_each_layout' in value:
            yield value['rungs'], value['total_fee_sat_each_layout']
        for child in value.values():
            yield from fee_records(child)
    elif isinstance(value, list):
        for child in value:
            yield from fee_records(child)


def replay_relay(report_path):
    run([sys.executable, RELAY, '--output', str(report_path)])
    report = json.loads(report_path.read_text(encoding='utf-8'))
    require(report['schema'] == 'sitoshi/dormant-reserve-ladder-marker-relay/1', 'Unexpected relay report schema')
    require(report['result'] == 'PASS' and report['core_version'] == 280000, 'Expected passing Core 28.0 relay fixture')
    rows = list(fee_records(report))
    require(all(type(n) is int and type(fee) is int for n, fee in rows), 'Invalid fee record')
    require(set(rows) == {(1, 1000), (2, 2000), (9, 9000)}, 'Turn 864 fee receipts changed')
    return dict(rows)


def proof(name, constraints, expected, checks):
    solver = Solver()
    solver.add(*constraints)
    actual = solver.check()
    require(actual == expected, f'{name}: expected {expected}, got {actual}')
    checks[name] = str(actual)


def chain_budget(maximum, opening, baseline, paid):
    # Both policies buy a first marker. Only the extra transactions enter the difference.
    difference = baseline - opening
    extra_count = maximum - 1
    ceiling = (difference - 1) // extra_count
    saving = difference - (paid[maximum] - paid[1])
    count = Int('additional_marker_count')
    fees = [Int(f'additional_fee_{i}') for i in range(extra_count)]
    used = Sum([If(i < count, fee, 0) for i, fee in enumerate(fees)])
    domain = [count >= 0, count <= extra_count] + [fee >= 0 for fee in fees]
    checks = {}
    proof('strict_saving_under_each_fee_cap', domain + [f <= ceiling for f in fees] + [used >= difference], unsat, checks)
    proof('next_integer_cap_can_erase_saving', domain + [count == extra_count] + [f == ceiling + 1 for f in fees] + [used > difference], sat, checks)
    proof('equal_total_cost_at_exact_extra_budget', domain + [count == extra_count, used == difference], sat, checks)
    proof('fixed_fixture_fee_saving_floor', domain + [f == paid[1] for f in fees] + [difference - used < saving], unsat, checks)
    require(all(total == n * paid[1] for n, total in paid.items()), 'Fixed per-marker fee assumption failed')
    return {'opening_saving_sat': difference, 'strict_total_extra_fee_limit_sat': difference - 1,
            'max_uniform_cap_per_extra_tx_sat': ceiling, 'minimum_saving_at_uniform_cap_sat': difference - extra_count * ceiling,
            'saving_at_next_cap_with_all_extra_tx_sat': difference - extra_count * (ceiling + 1),
            'minimum_saving_at_fixture_fee_sat': saving, 'z3': checks}


def archive(text, directory):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    section = BEGIN + '\n' + text.strip() + '\n' + END
    require(source.count(BEGIN) == source.count(END) and source.count(BEGIN) <= 1, 'Ambiguous archive markers')
    if BEGIN in source:
        before, _, tail = source.partition(BEGIN)
        _, marker, after = tail.partition(END)
        require(marker, 'Archive markers out of order')
        candidate = before + section + after
    else:
        candidate = source.rstrip('\n') + '\n\n' + section + '\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-chain-', suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate.encode('utf-8'))
        pdf = directory / 'private-preview.pdf'
        run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)])
        with pdf.open('rb') as handle:
            require(handle.read(5) == b'%PDF-', 'Private draft compilation produced no PDF')
        require(DRAFT.read_bytes() == original, 'Archival draft changed during verification')
        if candidate == source:
            return 'existing section verified'
        os.chmod(staged, stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(staged, DRAFT)
        return 'updated after private compile'
    finally:
        staged.unlink(missing_ok=True)


def main():
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        maximum, opening, baseline = replay_opening()
        paid = replay_relay(directory / 'marker-relay.json')
        budget = chain_budget(maximum, opening, baseline, paid)
        text = f'''== Dormant recovery fees when the sponsor relays each marker separately

For the 0.01 BTC P2WPKH fixture at a flat opening rate of 5 sat/vB, Turn 861 measured {opening:,} sat for the selected ladder opening and {baseline:,} sat for RF-1. Turn 864 mined separate sponsor transactions on Bitcoin Core 28.0. Its one-marker and nine-marker chains paid {paid[1]:,} and {paid[9]:,} sat respectively.

A wallet comparing the policies must include the first marker on both sides. Applying the measured nine-marker budget to the ladder gives a combined cost of {opening + paid[9]:,} sat. Applying the one-marker budget to RF-1 gives {baseline + paid[1]:,} sat. The difference of {budget['minimum_saving_at_fixture_fee_sat']:,} sat is a conservative saving for up to {maximum} rungs under this fixed sponsor fee schedule. Nine rungs is the maximum across the sweep. The opening and relay figures come from separate fixtures.

With the first marker priced equally, the wallet spends less overall whenever the extra sponsor fees sum to at most {budget['strict_total_extra_fee_limit_sat']:,} sat. For up to {maximum - 1} additional transactions, a ceiling of {budget['max_uniform_cap_per_extra_tx_sat']:,} sat on each preserves a saving even if their fees differ. Paying one satoshi more on every additional transaction at maximum length makes the ladder cost {-budget['saving_at_next_cap_with_all_extra_tx_sat']:,} sat more than RF-1. These bounds price transactions in satoshis. Relay at a specified market fee rate requires the signed virtual size of each transaction. Confirmation timing and the dormant-recovery veto remain separate gates.'''
        result = {'schema': 'sitoshi/dormant-relay-chain-fee/1', 'core_version': 280000,
                  'measured_sponsor_fees_sat_by_marker_count': paid, 'opening_fees_sat': {'r3': opening, 'rf1': baseline},
                  'budget': budget, 'source_sha256': {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in (RULE, RELAY)},
                  'archive': archive(text, directory), 'verify_cmd': VERIFY, 'result': 'PASS'}
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()

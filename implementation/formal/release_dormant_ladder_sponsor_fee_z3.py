"""Replay DR-3 R3 and bound the incremental sponsor fee for its flat-5 fixture."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from z3 import Int, Solver, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
R3 = Path('specs/drafts/sit_bip_dormant_recovery_evidence_rule_r3.py')
FUNDING = Path('implementation/formal/release_dormant_commit_fee_key_scope_z3.py')
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARK = '// release-editor: dr3-r3-sponsor-fee-envelope-v1'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def replay(path):
    proc = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True,
                          text=True, timeout=120)
    require(proc.returncode == 0, f'{path} replay failed\n{(proc.stdout + proc.stderr)[-3000:]}')
    return proc.stdout, hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def inputs_from_replay():
    _, funding_hash = replay(FUNDING)
    output, ladder_hash = replay(R3)
    line = next((s for s in output.splitlines() if s.startswith('PASS DR-3 R3 reserve ladder:')), '')
    counts = re.search(r'(\d+) ladders, max (\d+) rungs', line)
    fees = re.search(r'0\.01 BTC P2WPKH flat 5: (\d+) vs (\d+) sat', line)
    require(counts and fees, 'R3 replay did not identify the ladder sweep and flat-5 fee pair')
    cases, max_rungs = map(int, counts.groups())
    ladder_fee, single_fee = map(int, fees.groups())
    require((cases, max_rungs, ladder_fee, single_fee) == (21, 9, 1499, 20000),
            f'Turn 861 fixture changed; review its new scope before updating the archive: {line}')
    return cases, max_rungs, ladder_fee, single_fee, {str(FUNDING): funding_hash, str(R3): ladder_hash}


def fee_envelope(max_rungs, ladder_fee, single_fee):
    # R3 budgets a 34-byte script per additional output. The amount and the
    # one-byte script length are serialized in the stripped transaction.
    extra_output_bytes = 8 + 1 + 34
    extra_output_wu = 4 * extra_output_bytes
    gross = single_fee - ladder_fee
    max_extra_vbytes = (max_rungs - 1) * extra_output_bytes
    last_cheaper_rate = (gross - 1) // max_extra_vbytes
    first_higher_rate = last_cheaper_rate + 1
    checks = {}

    def check(name, constraints, expected):
        solver = Solver()
        solver.set(timeout=10000)
        solver.add(*constraints)
        result = solver.check()
        require(result == expected, f'{name}: expected {expected}, got {result}')
        checks[name] = str(result)

    rungs = Int('rungs')
    baseline_wu = Int('baseline_wu')
    sponsor_rate = Int('sponsor_rate')
    domain = [rungs >= 1, rungs <= max_rungs, baseline_wu > 0, sponsor_rate >= 0]
    # Check integer vsize rounding for every possible residue of the baseline.
    added_vbytes = ((baseline_wu + extra_output_wu * (rungs - 1) + 3) / 4
                    - (baseline_wu + 3) / 4)
    check('vsize_delta_disagrees_with_serialized_output_bytes', domain + [
        added_vbytes != extra_output_bytes * (rungs - 1)], unsat)
    # Enumerating the finite rung counts leaves linear integer arithmetic.
    for count in range(1, max_rungs + 1):
        delta = extra_output_bytes * (count - 1)
        check(f'nonpositive_saving_at_covered_rate_rungs_{count}', [
            sponsor_rate >= 0, sponsor_rate <= last_cheaper_rate,
            gross - delta * sponsor_rate <= 0], unsat)
    check('maximum_length_envelope_loses_saving_at_next_integer_rate', [
        sponsor_rate == first_higher_rate, gross - max_extra_vbytes * sponsor_rate < 0], sat)
    checks_at_five = [gross - extra_output_bytes * (n - 1) * 5 for n in range(1, max_rungs + 1)]
    return {'extra_output_wu': extra_output_wu, 'maximum_added_vbytes': max_extra_vbytes,
            'opening_fee_difference_sat': gross, 'minimum_saving_at_sponsor_5_sat': min(checks_at_five),
            'last_integer_sponsor_rate_cheaper_for_all_lengths': last_cheaper_rate,
            'next_integer_sponsor_rate': first_higher_rate,
            'saving_at_next_rate_max_length_sat': gross - first_higher_rate * max_extra_vbytes,
            'z3': checks}


def archive_section(m, max_rungs, ladder_fee, single_fee):
    return f'''{MARK}
== Dormant P2WPKH recovery fees paid by the owner and sponsor

In the Turn 861 simulation, the 0.01 BTC owner paid {ladder_fee:,} sat to open the reserve ladder at a flat 5 sat/vB. The RF-1 opening cost {single_fee:,} sat. The sponsor pays for the commitment earlier and may face a different fee rate.

Compare a single-marker commitment with a ladder in the same sponsor transaction layout. Each extra 34-byte output script adds {m['extra_output_wu']} WU including its amount and length field. With up to {max_rungs} rungs, the sponsor buys at most {m['maximum_added_vbytes']} extra vB. At a sponsor rate of 5 sat/vB the owner and sponsor together save at least {m['minimum_saving_at_sponsor_5_sat']:,} sat for this opening-fee pair. Every ladder length in that range preserves a saving through a sponsor rate of {m['last_integer_sponsor_rate_cheaper_for_all_lengths']} sat/vB. At {m['next_integer_sponsor_rate']} sat/vB a {max_rungs}-rung transaction would spend {abs(m['saving_at_next_rate_max_length_sat'])} sat more in total. This last comparison uses the maximum length across the sweep. A shorter ladder has a smaller sponsor bill.

The bound assumes an unchanged output-count field width, unchanged signed input lengths and change-script length, and an integer sponsor rate applied to transaction vsize. It compares one confirmed commitment and one confirmed opening on each path. Relay acceptance, timely confirmation and the dormant-key exposure veto remain separate release questions.
// end release-editor: dr3-r3-sponsor-fee-envelope-v1
'''


def stage_draft(section):
    original = DRAFT.read_bytes()
    original_text = original.decode('utf-8')
    normalized = original_text.replace('\r\n', '\n')
    if MARK in normalized:
        require(normalized.count(MARK) == 1 and section in normalized,
                'Existing archival section differs; preserve it for editorial review')
        return 'already present'
    newline = '\r\n' if '\r\n' in original_text else '\n'
    candidate = original + (newline * 2 + section.replace('\n', newline)).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as temp:
        source = Path(temp.name)
    try:
        source.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as scratch:
            pdf = Path(scratch) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)],
                           cwd=ROOT, check=True, timeout=120)
            with pdf.open('rb') as stream:
                require(stream.read(5) == b'%PDF-', 'Private draft build produced no PDF')
        require(DRAFT.read_bytes() == original, 'Archival draft changed during compilation')
        os.chmod(source, DRAFT.stat().st_mode)
        os.replace(source, DRAFT)
    finally:
        source.unlink(missing_ok=True)
    return 'updated after private compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage-draft', action='store_true')
    args = parser.parse_args()
    cases, maximum, ladder, single, hashes = inputs_from_replay()
    bounds = fee_envelope(maximum, ladder, single)
    archive = stage_draft(archive_section(bounds, maximum, ladder, single)) if args.stage_draft else 'verification only'
    print(json.dumps({'result': 'PASS', 'schema': 'sitoshi/dr3-ladder-sponsor-fee/1',
                      'r3_replayed_ladders': cases, 'max_rungs_across_sweep': maximum,
                      'opening_fees_sat': {'r3': ladder, 'rf1': single}, 'fee_envelope': bounds,
                      'replay_source_sha256': hashes, 'archive': archive,
                      'verify_cmd': 'python3 implementation/formal/release_dormant_ladder_sponsor_fee_z3.py'},
                     sort_keys=True))


if __name__ == '__main__':
    main()

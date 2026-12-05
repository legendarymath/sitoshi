import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from z3 import And, If, Ints, Or, Solver, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
BOOTSTRAP = 'implementation/regtest/dormant_xk1_pruned_bootstrap.py'
R24 = 'specs/drafts/sit_bip_0401_r24_snapshot_script_lineage.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARKER = '// release-dormant-snapshot-history-v1'
FLOOR = 2240


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(args, timeout):
    result = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=timeout)
    if result.returncode:
        raise RuntimeError(f'{args[0]} exited {result.returncode}\n{result.stdout[-2000:]}\n{result.stderr[-2000:]}')
    return result.stdout


def dictionaries(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from dictionaries(child)
    elif isinstance(value, list):
        for child in value:
            yield from dictionaries(child)


def replay_bootstrap(directory):
    path = directory / 'bootstrap.json'
    run([sys.executable, BOOTSTRAP, '--output', str(path)], 600)
    report = json.loads(path.read_text(encoding='utf-8'))
    require(report.get('schema') == 'sitoshi/xk1-pruned-bootstrap/1' and report.get('result') == 'PASS', 'XK-1 regtest did not pass')
    require(report['tip_height'] == 1100, 'unexpected regtest tip')
    expected = {'live_early': None, 'spent_early': None, 'spent_then_reused': 901, 'first_seen_late': 902}
    for group in dictionaries(report):
        if group.get('retained_blocks') != expected:
            continue
        complete = dict(expected, live_early=2, spent_early=1, spent_then_reused=3)
        matching_methods = sorted(name for name, row in group.items() if row == complete)
        require(len(matching_methods) >= 2, 'expected two recovery methods to reproduce all four historical heights')
        return {'retained_blocks': expected, 'historical_heights': complete,
                'methods_matching_all_historical_heights': matching_methods}
    raise ValueError('retained-block heights differ from the Turn 875 fixture')


def replay_r24():
    output = run([sys.executable, R24], 180)
    decoder = json.JSONDecoder()
    expected = {'sl2_one_576_dust_exit_within_200001': 'sat',
                'sl3_differs_from_sl2_when_all_outputs_qualify': 'unsat',
                'sl3_post_snapshot_dust_exit_below_400000': 'unsat',
                'sl3_post_snapshot_output_raises_k': 'unsat',
                'sl3_relay_dust_strands_balance': 'unsat',
                'sl3_release_above_pooled_bound': 'unsat'}
    for start in re.finditer(r'^\s*(?=\{)', output, re.MULTILINE):
        try:
            report, _ = decoder.raw_decode(output[start.end():])
        except json.JSONDecodeError:
            continue
        if isinstance(report, dict) and 'z3_expected' in report:
            require(report.get('z3') == expected == report['z3_expected'], 'R24 source obligations changed')
            return expected
    raise ValueError('missing R24 solver receipt')


def check_snapshot_counts():
    snapshot, tip, born, spent, amount, script, target = Ints('snapshot tip born spent amount script target')
    domain = [snapshot >= 1, tip > snapshot, born >= 1, born <= tip, amount >= 0,
              Or(spent == -1, And(spent >= born, spent <= tip))]
    eligible = And(script == target, amount >= FLOOR)
    at_snapshot = And(eligible, born <= snapshot, Or(spent == -1, spent > snapshot))
    surviving = And(eligible, born <= snapshot, spent == -1)
    spent_since = And(eligible, born <= snapshot, spent > snapshot, spent <= tip)
    results = {}

    def check(name, expected, *terms):
        solver = Solver()
        solver.add(*domain, *terms)
        actual = solver.check()
        require(actual == expected, f'{name}: expected {expected}, got {actual}')
        results[name] = str(actual)

    # At each height the UTXO set is the state after the whole block. Each
    # contribution is for one distinct coin lifetime on the chosen branch.
    check('snapshot_count_differs_from_survivors_plus_later_spends', unsat,
          If(at_snapshot, 1, 0) != If(surviving, 1, 0) + If(spent_since, 1, 0))
    check('output_spent_in_snapshot_block_counts', unsat, spent == snapshot, at_snapshot)
    check('output_created_after_snapshot_counts', unsat, born > snapshot, at_snapshot)
    check('below_threshold_output_counts', unsat, amount == FLOOR - 1, at_snapshot)
    check('threshold_output_created_at_snapshot_counts', sat, amount == FLOOR,
          born == snapshot, spent == -1, at_snapshot)
    check('qualifying_snapshot_output_missing_at_tip', sat, amount == FLOOR,
          spent == tip, at_snapshot, surviving == False)

    # Two ordinary spend histories have the same empty tip UTXO set for this
    # script. Their snapshots differ only in which block confirmed the spend.
    early_spend, late_spend = Ints('early_spend late_spend')
    check('equal_tip_utxos_distinct_snapshot_counts', sat, eligible, born < snapshot,
          early_spend >= born, early_spend <= snapshot, late_spend > snapshot,
          late_spend <= tip, (early_spend > tip) == (late_spend > tip),
          (early_spend > snapshot) != (late_spend > snapshot))
    return results


def archive(directory):
    before = DRAFT.read_bytes()
    section = '''
== Historical state for dormant-wallet recovery

The XK-1 exposure index records the earliest observed publication of each extracted key. In the Turn 875 Bitcoin Core fixture, a reused key appeared at heights 3 and 901. Scanning the retained blocks returned 901. Two keys first seen at heights 1 and 2 were absent from that scan. A checkpoint built locally from validated history and extended along the same branch recovered the historical heights for all four fixture keys. This replay covers Taproot output keys. An imported checkpoint also needs evidence for its contents.

The proposed SIT-BIP-0401 R24 cap requires a different historical record. For each covered P2PK script, count the outputs worth at least 2,240 sat that were unspent at the end of the designated snapshot block. At a later tip on the same branch, that count equals the qualifying historical outputs still unspent plus those spent since the snapshot. The Z3 check proves the identity per output, so it also holds when summed over distinct outputs for a script. It includes outputs created and still live at the snapshot boundary and excludes outputs spent in that block. A tip UTXO scan alone loses the spent part of the count.

A node can compute the R24 count from a complete, validated UTXO set at the designated height and retain the count with its snapshot block identity. XK-1 instead needs the earlier key-publication history or an index previously derived from it. The R24 accounting result assumes the snapshot remains on the active branch. R22 remains the adopted withdrawal rule. R24 awaits independent review of the shared-script rule.
'''
    require(before.count(MARKER.encode()) <= 1, 'duplicate archival marker')
    addition = (MARKER + '\n' + section.strip() + '\n').encode()
    if MARKER.encode() in before:
        require(addition in before, 'existing archival section differs; review the draft before replacing text')
        candidate = before
    else:
        candidate = before.rstrip(b'\r\n') + b'\n\n' + addition
    fd, temporary = tempfile.mkstemp(dir=DRAFT.parent, suffix='.typ')
    source = Path(temporary)
    try:
        with os.fdopen(fd, 'wb') as handle:
            handle.write(candidate)
        pdf = directory / 'private.pdf'
        run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], 240)
        with pdf.open('rb') as handle:
            require(handle.read(5) == b'%PDF-', 'private Typst build produced no PDF')
        require(DRAFT.read_bytes() == before, 'draft changed during private build')
        if candidate != before:
            shutil.copymode(DRAFT, source)
            os.replace(source, DRAFT)
            return 'updated after private compile'
        return 'existing section verified by private compile'
    finally:
        source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        report = {'schema': 'sitoshi/dormant-snapshot-history/1',
                  'bootstrap': replay_bootstrap(directory), 'r24_source_z3': replay_r24(),
                  'snapshot_accounting_z3': check_snapshot_counts(), 'threshold_sat': FLOOR,
                  'source_sha256': {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in (BOOTSTRAP, R24)},
                  'scope': 'Taproot output-key regtest and per-output P2PK snapshot accounting on one active branch. External checkpoint authentication and deployment costs remain open.'}
        report['archive'] = archive(directory) if args.update_archive else 'verification only'
        report['result'] = 'PASS'
        print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()

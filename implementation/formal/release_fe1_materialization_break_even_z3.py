"""Check the FE-1 reference budget including one-time key preparation.

Run directly for a read-only review. --archive also compiles and installs
an editorial addition to the draft after the checks pass.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
NATIVE = 'implementation/consensus/fe1_r5_reference_key_materialization.py'
REPLAYS = {
    'implementation/formal/release_slh128s_complete_fors_floor_z3.py':
        'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'specs/drafts/sit_bip_0304_r5_per_check_charge_gate.py':
        '8dd7e1727639532504148c019dadf62564d5a4d843f5afb9f6c02964b8d7937b',
}
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
# distinct keys, total preparation ns, median stock and stored ns/payment
ARCHIVED = [(1, 10265, '37633.009765625', '37642.166015625'),
            (256, 2123946, '37705.875', '37727.078125')]
LIMIT = Fraction(11, 10)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_budget(keys, preparation, stock, stored, payments):
    stock, stored = Fraction(stock), Fraction(stored)
    if min(keys, preparation, stock, stored, payments) <= 0:
        raise ValueError('expected positive measured costs and workload sizes')
    # Fit I + n*C <= 1.10*n*S using exact rational median service times.
    # The preparation measurement is for the whole table, not per slot.
    headroom = LIMIT * stock - stored
    n = z3.Int('total_references')
    fits = n * headroom.numerator >= preparation * headroom.denominator
    result = {'distinct_keys': keys, 'preparation_ns': preparation,
              'median_stock_ns': str(stock), 'median_stored_ns': str(stored),
              'headroom_ns_per_reference': str(headroom),
              'references_in_timed_batch': payments,
              'modeled_ratio_at_timed_batch': float((preparation + payments * stored) / (payments * stock)),
              'modeled_batch_within_limit': preparation <= payments * headroom}
    solver = z3.Solver()
    solver.add(n >= 0, fits)
    if headroom <= 0:
        if solver.check() != z3.unsat:
            raise AssertionError('positive setup cost covered with zero or negative headroom')
        return dict(result, first_total_references_within_limit=None, any_fit='unsat')
    required = Fraction(preparation) / headroom
    first = -(-required.numerator // required.denominator)
    solver.push()
    solver.add(n < first)
    below = solver.check()
    solver.pop()
    solver.add(n == first)
    at = solver.check()
    if (below, at) != (z3.unsat, z3.sat):
        raise AssertionError(f'boundary failed for {keys} keys: {below}, {at}')
    return dict(result, first_total_references_within_limit=first,
                smaller_count_fits=str(below), boundary_fits=str(at))


def run_python(root, relative):
    proc = subprocess.run([sys.executable, str(root / relative)], cwd=root,
                          capture_output=True, text=True, timeout=180)
    if proc.returncode:
        raise RuntimeError(f'{relative} exited {proc.returncode}\n{proc.stdout[-2500:]}\n{proc.stderr[-2500:]}')
    return proc.stdout


def read_profiles(output):
    decoder = json.JSONDecoder(parse_float=Decimal)
    for start in re.finditer(r'(?m)^[ \t]*\{', output):
        try:
            packet, _ = decoder.raw_decode(output, output.index('{', start.start()))
        except json.JSONDecodeError:
            continue
        if isinstance(packet, dict) and isinstance(packet.get('profiles'), list):
            return packet['profiles']
    raise ValueError('native benchmark did not emit a profiles packet')


def replay_native(root):
    profiles = read_profiles(run_python(root, NATIVE))
    if sorted(p['distinct_keys'] for p in profiles) != [1, 256]:
        raise ValueError('native key-count fixtures changed')
    results = []
    for row in sorted(profiles, key=lambda p: p['distinct_keys']):
        if row['payments'] != 256:
            raise ValueError('native payment count changed')
        medians = row['median_thread_ns_per_payment']
        result = check_budget(row['distinct_keys'], row['insertion_materialize_thread_ns_total'],
                              medians['stock'], medians['stored'], row['payments'])
        compare = row['comparison_to_stock']
        result['native_comparison_to_stock'] = compare
        result['paired_median_order_reproduced'] = (
            Fraction(compare['stored']['median_paired_ratio']) <= LIMIT
            < Fraction(compare['rebuild']['median_paired_ratio']))
        results.append(result)
    return results


def archive(rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    heading = '= Falcon FE-1 reference preparation cost'
    section = f'''\n\n{heading}\n\nTurn 1178 timed 256 resolved references on one x86 host. Preparing a stored public key took 10,265 ns for the one-key fixture. Preparing all 256 keys for the distinct-key fixture took 2,123,946 ns. Stored-key verification stayed below 1.10 times stock Falcon in all 18 paired batches of each fixture. Rebuilding the key on every reference exceeded that allowance in all 18 batches of each fixture. The separate warm evaluation-domain verifier in Turn 1169 reached a worst paired ratio of 0.5382.\n\nSuppose the reference budget pays the full table preparation cost once. For a fixed table, let I be its measured preparation time, S the median stock verification time per payment, and C the median stored-key verification time per payment. The budget covers n references when I + n C is at most 1.10 n S. On the archived timings the first qualifying totals are {rows[0]['first_total_references_within_limit']} references for the one-key table and {rows[1]['first_total_references_within_limit']} for the 256-key table. Z3 checked every smaller nonnegative count. These are projections from medians measured at 256 payments. Time spent on disclosure, slot resolution and cold reads requires separate accounting.\n\nR5 retains its 1,591 WU floor per FE-1 check. The table preparation calculation leaves the ARM64 and cold-table activation evidence open.\n'''.encode('utf-8')
    if section in original:
        return 'already current'
    if heading.encode() in original:
        raise RuntimeError('existing section differs; review the archival text before replacing it')
    with tempfile.TemporaryDirectory(dir=draft.parent) as tmp:
        # Keep the Typst source beside the draft so relative imports resolve.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as stream:
            candidate = Path(stream.name)
        try:
            candidate.write_bytes(original + section)
            shutil.copymode(draft, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(tmp) / 'draft-check.pdf')], cwd=ROOT, check=True, timeout=120)
            if draft.read_bytes() != original:
                raise RuntimeError('archival draft changed during compilation')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    release_hash = digest(ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf')
    if release_hash != V07:
        raise RuntimeError('public v0.7 SHA-256 mismatch')
    recorded = [check_budget(*case, payments=256) for case in ARCHIVED]
    if [r['first_total_references_within_limit'] for r in recorded] != [3, 567]:
        raise AssertionError('archived exact break-even regression')
    replays = {}
    # Older editorial scripts can update their local draft. Run them on copies.
    with tempfile.TemporaryDirectory() as tmp:
        checkout = Path(tmp) / 'repo'
        for directory in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / directory, checkout / directory,
                            ignore=shutil.ignore_patterns('__pycache__', 'target'))
        for path, expected in REPLAYS.items():
            actual = digest(checkout / path)
            if actual != expected:
                raise RuntimeError(f'review changed replay source: {path} ({actual})')
            run_python(checkout, path)
            replays[path] = {'sha256': actual, 'exit': 0}
        native_hash = digest(checkout / NATIVE)
        fresh = replay_native(checkout)
    reproduced = all(r['paired_median_order_reproduced'] and
                     r['modeled_batch_within_limit'] == old['modeled_batch_within_limit']
                     for r, old in zip(fresh, recorded))
    report = {'archived': recorded, 'fresh': fresh, 'formal_replays': replays,
              'native_source_sha256': native_hash, 'public_v07_sha256': release_hash,
              'z3_version': z3.get_version_string(), 'qualitative_replay_matched': reproduced,
              'scope': 'Fixed measured setup and median service times. A host timing replay checks the direction of the result. Neither test establishes a worst-case block CPU bound.'}
    if not reproduced:
        print(json.dumps(report, default=str, sort_keys=True), flush=True)
        raise SystemExit('native replay changed a gate comparison; archival update held')
    report['draft'] = archive(recorded) if args.archive else 'read only'
    report['status'] = 'PASS'
    print(json.dumps(report, default=str, sort_keys=True))


if __name__ == '__main__':
    main()

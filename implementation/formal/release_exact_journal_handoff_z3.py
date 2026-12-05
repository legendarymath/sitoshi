"""Check whether a crash during journal replacement can hide a signed record."""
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
FORMAL = Path(__file__).resolve().parent


def covered(required, available):
    return (required & available) == required


def txid_groups(rows):
    # Each fee choice has two signed children with the same stripped transaction.
    return [z3.Extract(i + 1, i, rows) != 0 for i in (0, 2, 4)]


def handoff_checks():
    snap, late, durable, cached = z3.BitVecs('snapshot appended durable_rows cached_rows', 6)
    issued, synced, boots_new, retired = z3.Bools('selector_issued selector_synced boots_new old_retired')
    snap_gen, swap_gen = z3.Ints('snapshot_generation generation_at_switch')
    live = snap | late
    zero = z3.BitVecVal(0, 6)
    after_restart = z3.If(boots_new, durable, z3.If(retired, zero, live))
    missing = live & ~after_restart
    # Before selector sync a crash may expose either selector. All appends in this
    # model occur on the old journal before the atomic compare-and-switch.
    base = [snap_gen >= 0, swap_gen >= snap_gen, (snap & late) == zero,
            z3.Implies(late != zero, swap_gen > snap_gen), covered(durable, cached),
            z3.Implies(synced, issued), z3.Implies(boots_new, issued),
            z3.Implies(synced, boots_new)]
    rules = {
        'exact_readback': z3.Implies(issued, covered(snap, durable)),
        'generation_check': z3.Implies(issued, swap_gen == snap_gen),
        'retirement_order': z3.Implies(retired, synced),
    }
    results = {}

    def check(label, expected, conditions, omit=None):
        solver = z3.Solver()
        solver.add(*base, *(rule for key, rule in rules.items() if key != omit), *conditions)
        actual = solver.check()
        if actual != expected:
            raise RuntimeError(f'{label}: expected {expected}, got {actual}')
        record = {'solver': str(actual)}
        if actual == z3.sat:
            model = solver.model()
            record['masks'] = {key: format(model.eval(value, model_completion=True).as_long(), '06b') for key, value in [('snapshot', snap), ('appended', late), ('durable_replacement', durable), ('missing_after_restart', missing)]}
        results[label] = record

    check('a_crash_hides_an_acknowledged_record', z3.unsat, [missing != zero])
    check('a_complete_six_record_handoff_can_retire_the_source', z3.sat,
          [snap == 63, retired, missing == zero])
    check('a_late_append_can_survive_an_aborted_switch', z3.sat,
          [snap == 31, late == 32, durable == snap, z3.Not(issued), missing == zero])
    check('cached_readback_can_lose_a_record', z3.sat,
          [snap == 63, cached == snap, durable == 31, retired, missing != zero], 'exact_readback')
    check('txid_coverage_can_lose_three_signed_children', z3.sat,
          [snap == 63, durable == 21, *[a == b for a, b in zip(txid_groups(snap), txid_groups(durable))],
           retired, missing == 42], 'exact_readback')
    check('an_append_after_snapshot_can_be_lost_without_generation_check', z3.sat,
          [snap == 31, late == 32, durable == snap, retired, missing == late], 'generation_check')
    check('early_retirement_can_leave_a_durable_copy_undiscoverable', z3.sat,
          [snap == 63, durable == snap, issued, z3.Not(synced), z3.Not(boots_new), retired,
           missing == snap], 'retirement_order')
    return results


def replay_wallet_evidence():
    script = FORMAL / 'release_v07_wallet_evidence_replay.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, capture_output=True, text=True, timeout=120)
    if run.returncode:
        raise RuntimeError(run.stderr[-2000:] or run.stdout[-2000:])
    records = []
    for line in run.stdout.splitlines():
        try:
            records.append(json.loads(line))
        except ValueError:
            continue
    report, = [r for r in records if isinstance(r, dict) and 'wire_fixtures' in r]
    fields = ('item_bytes', 'stripped_bytes', 'total_bytes', 'weight_wu', 'vsize')
    sizes = sorted(tuple(row[k] for k in fields) for row in report['wire_fixtures'])
    if report['result'] != 'PASS' or sizes != [(64, 94, 162, 444, 111), (65, 94, 163, 445, 112)]:
        raise RuntimeError('Turn 802 Taproot fixture replay differs from the release record')
    for subject in ('hybrid_detached_approval', 'sit_bip_0102_unmined_signed_child'):
        for condition, expected in [('exact_copy_retained', 'unsat'), ('last_copy_deleted', 'sat')]:
            if report['retention_checks'][f'{subject}_{condition}_histories_indistinguishable'] != expected:
                raise RuntimeError(f'retention replay differs for {subject} / {condition}')
    return {'wire_fixture_fields': fields, 'wire_fixtures': sizes, 'source_sha256': hashlib.sha256(script.read_bytes()).hexdigest()}


MARKER = '// v0.7 working evidence / exact journal handoff'
SECTION = '''
// v0.7 working evidence / exact journal handoff
== Recovering the signatures a wallet actually stored

Turn 804 tested three conflicting fee choices with two Taproot signature hash types per choice. Its external journal returned all six signed children byte for byte. The journal occupied 927 bytes, including a four-byte length for each record. This measurement covers the six serialized records and their framing. The wallet backup and chain lookups were separate recovery paths in that experiment.

The release model tests a wallet replacing its only journal. Each record identifies the exact bytes the wallet acknowledged. The wallet verifies the durable replacement against its snapshot, then checks the source generation while switching recovery to the replacement. An append increments that generation. The wallet keeps the old journal until restart can reliably find the new one. Under these assumptions Z3 found no crash state that hides an acknowledged record. Omitting the generation check permits a signature added during copying to disappear. Checking one transaction identifier per fee choice can also lose one of the two signed children in each pair.

This model covers one journal switch with six record slots, an append-only source and an atomic generation check and selector update. It assumes the storage system honors the stated durability ordering. Physical power-loss behavior requires a device test. The same exact-record rule applies to a detached post-quantum approval when its original bytes are part of the wallet's recovery promise.

Turn 803's AS-3 candidate matched AS-2 on all 15 earlier vectors and passed its 11 additional vectors. The Red-Team veto remains open. A wallet presenting both a funding receipt and a mined-witness receipt must also check their named blocks against one chain tip. Turn 806 demonstrated that separate reads at equal tip heights can accept receipts from incompatible branches.
'''


def stage_draft():
    target = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = target.read_bytes()
    section = SECTION.encode('utf-8')
    if MARKER.encode() in original and section not in original:
        raise RuntimeError('existing handoff section differs; preserve it for reconciliation')
    candidate = original if section in original else original + b'\n' + section
    with tempfile.TemporaryDirectory() as tmp, tempfile.NamedTemporaryFile(dir=target.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
        try:
            handle.write(candidate)
            handle.close()
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True, timeout=120)
            if target.read_bytes() != original:
                raise RuntimeError('archival source changed during typesetting')
            if candidate != original:
                shutil.copymode(target, staged)
                os.replace(staged, target)
        finally:
            staged.unlink(missing_ok=True)
    return {'working_typst_sha256': hashlib.sha256(candidate).hexdigest(), 'changed': candidate != original}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage-draft', action='store_true')
    args = parser.parse_args()
    report = {'handoff': handoff_checks(), 'prior_wallet_evidence': replay_wallet_evidence(),
              'scope': 'One append-only journal handoff. Bits denote recoverable exact records. Atomic generation comparison, ordered storage and a durable restart selector are assumptions. The model excludes media loss, later appends on the replacement and physical device behavior.',
              'verify_cmd': 'python3 implementation/formal/release_exact_journal_handoff_z3.py'}
    if args.stage_draft:
        report['draft'] = stage_draft()
    print(json.dumps({'result': 'PASS', **report}, sort_keys=True))


if __name__ == '__main__':
    main()

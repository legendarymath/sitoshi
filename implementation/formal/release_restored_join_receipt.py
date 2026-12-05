"""Reconcile Turn 440's published Core rows and privately compile the archival entry.

The rows below are transcribed RunPod evidence. This check does not rerun the
regtest or attest to a particular wallet implementation. The fee reconstruction
assumes one enrollment, two compatible siblings and conservation of their carry.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import Ints, Or, Solver, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC_NAME = 'Sitoshi-PQ-BTC-v0.3.pdf'
PUBLIC_HASH = '68fb7f283bfe5d85efb4c7e6cef1098a1c501030f34d3e9edddb1431585a70de'
REGTEST = 'implementation/regtest/sweep_restored_join_issuance.py'
REPLAYS = (
    'migration_race_z3.py',
    'release_0103_replacement_fee_z3.py',
    'release_block_weight_archive_replay.py',
)
# Fields copied from the visible split, second_sibling and join records.
# Deliberately omit the clipped first-sibling row and final-spend record.
ROWS = {
    'split': dict(stripped=180, weight=788, mined_fee=2000, reviewed_fee=2000, carry=8280, checkpoint=2428),
    'second_sibling': dict(stripped=94, weight=444, mined_fee=2520, reviewed_fee=2520, carry=3000, checkpoint=2428),
    'join': dict(stripped=135, weight=674, mined_fee=3000, reviewed_fee=3000, carry=1600, checkpoint=2428),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fee_reconciliation():
    split, second, join = (ROWS[name] for name in ('split', 'second_sibling', 'join'))
    for name, row in ROWS.items():
        if row['reviewed_fee'] != row['mined_fee']:
            raise ValueError(f'{name} reviewed and mined fees disagree')
    if split['mined_fee'] + split['carry'] != 10280:
        raise ValueError('split does not reconcile to the enrollment')
    first_fee, first_carry, available = Ints('first_fee first_carry available')
    solver = Solver()
    solver.add(first_fee >= 0, first_carry >= 0, available >= 0)
    solver.add(first_fee + first_carry + second['mined_fee'] + second['carry'] == split['carry'])
    solver.add(available == first_carry + second['carry'])
    solver.add(available == join['mined_fee'] + join['carry'])
    if solver.check() != sat:
        raise ValueError('published rows are inconsistent with the two-sibling accounting rule')
    fields = (first_fee, first_carry, available)
    model = solver.model()
    values = tuple(model.eval(field).as_long() for field in fields)
    if values != (1160, 1600, 4600):
        raise ValueError(f'unexpected reconstruction {values}')
    solver.add(Or(*(field != value for field, value in zip(fields, values))))
    if solver.check() != unsat:
        raise ValueError('sibling reconstruction is not unique')
    return dict(inferred_first_fee_sat=values[0], inferred_first_carry_sat=values[1], inferred_pre_join_allowance_sat=values[2], alternative_reconstruction='unsat')


def wire_reconciliation():
    result = {}
    for name, row in ROWS.items():
        # BIP-141 weight = 3 * stripped size + total serialized size.
        total = row['weight'] - 3 * row['stripped']
        witness_delta = total - row['stripped']
        if witness_delta <= 0 or total >= row['checkpoint']:
            raise ValueError(f'{name} sizes do not establish the checkpoint boundary')
        result[name] = dict(total_bytes=total, bytes_beyond_stripped=witness_delta)
    if result['join'] != dict(total_bytes=269, bytes_beyond_stripped=134):
        raise ValueError('unexpected join serialization')
    return result


def verify_public_hash():
    releases = ROOT / 'specs/releases'
    entries = []
    for line in (releases / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[1].lstrip('*') == PUBLIC_NAME:
            entries.append(parts[0].lower())
    actual = digest((releases / PUBLIC_NAME).read_bytes())
    if entries != [PUBLIC_HASH] or actual != PUBLIC_HASH:
        raise ValueError('v0.3 PDF, checksum manifest and publication pin must agree')
    return actual


def replay(tmp):
    # Earlier release scripts can write private drafts. Give them a disposable
    # repository so the live archival source has exactly one writer here.
    clone = tmp / 'repository'
    for folder in ('implementation', 'benchmarks', 'specs'):
        shutil.copytree(ROOT / folder, clone / folder, ignore=shutil.ignore_patterns('__pycache__'))
    receipts = []
    for name in REPLAYS:
        source = clone / 'implementation/formal' / name
        run = subprocess.run([sys.executable, str(source)], cwd=clone, capture_output=True, timeout=120)
        if run.returncode:
            diagnostic = (run.stdout + run.stderr).decode(errors='replace')[-2400:]
            raise RuntimeError(f'{name} exited {run.returncode}\n{diagnostic}')
        receipts.append(dict(file=name, exit_code=0, source_sha256=digest(source.read_bytes()), stdout_sha256=digest(run.stdout)))
    return receipts


MARKER = '// release-editor:turn-440-restored-join-v1'


def archive_text(fees, wire):
    join = ROWS['join']
    return f'''{MARKER}
== Restored sweep join and checkpoint issuance

Turn 440 tested a restored software signer on Bitcoin Core regtest. The split paid 2,000 sat and left 8,280 sat for two change branches. The second sibling paid 2,520 sat and carried 3,000 sat forward. The join paid {join['mined_fee']:,} sat and issued a checkpoint for {join['carry']:,} sat. Core mined the same join fee that the signer reviewed.

With one enrollment and both sibling balances conserved, Z3 gives a unique reconstruction. The first sibling paid {fees['inferred_first_fee_sat']:,} sat and retained {fees['inferred_first_carry_sat']:,} sat. Together the siblings supplied {fees['inferred_pre_join_allowance_sat']:,} sat to the join. These first-sibling figures are derived from the other published rows.

The mined join weighed 674 WU with 135 stripped bytes. BIP-141 therefore gives {wire['join']['total_bytes']} serialized bytes, including {wire['join']['bytes_beyond_stripped']} bytes beyond the stripped transaction. The signed checkpoint alone occupied {join['checkpoint']:,} bytes. Core validated the native spend. The restored software signer authenticated the off-chain fee allowance and issued the next checkpoint.

At Turn 440, SIT-BIP-0102 and SIT-BIP-0103 remained under review. Integrated signing still had to preserve the original allowance across re-enrollment, verify the remaining total before issuing a checkpoint, and derive each eligible output’s share from the same enrolled change policy. Turn 438 tested policy binding with one pinned funding outpoint and a finite set of scripts. The council recorded two of five release approvals and an open Red-Team veto.
'''


def compile_candidate(tmp, section, apply):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    if MARKER in text:
        if text.count(MARKER) != 1 or section not in text.replace('\r\n', '\n'):
            raise ValueError('archived section differs from the verified receipt')
        candidate = original
    else:
        candidate = original + ('\n\n' + section).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.restored-join-', suffix='.typ', delete=False) as handle:
        path = Path(handle.name)
    try:
        path.write_bytes(candidate)
        pdf = tmp / 'private-join.pdf'
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], cwd=ROOT, check=True, timeout=90)
        binary = pdf.read_bytes()
        if not binary.startswith(b'%PDF-') or not binary.rstrip().endswith(b'%%EOF'):
            raise ValueError('incomplete private PDF')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('live draft changed during compilation')
        changed = apply and candidate != original
        if changed:
            shutil.copymode(DRAFT, path)
            os.replace(path, DRAFT)
        return dict(draft_updated=changed, candidate_sha256=digest(candidate), private_pdf_sha256=digest(binary), private_pdf_bytes=len(binary))
    finally:
        path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    fees = fee_reconciliation()
    wire = wire_reconciliation()
    receipt = dict(schema='sitoshi/release/restored-join/1', historical_runpod_turn=440, regtest_checkout_source_sha256=digest((ROOT / REGTEST).read_bytes()), transcribed_rows=ROWS, reconstructed=fees, wire=wire, public_v03_sha256=verify_public_hash(), public_release_requested=False)
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        receipt['fresh_replays'] = replay(tmp)
        receipt['archive'] = compile_candidate(tmp, archive_text(fees, wire), args.update_draft)
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()

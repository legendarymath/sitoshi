"""Replay the BIP-141 receipt and stock SLH pricing checks, then audit restore work.

Run from any directory. --record updates the archival draft after a private Typst build.
The work model uses Turn 1405's quarter-checkpoint-block floor per header.
"""
import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RECEIPTS = 'specs/drafts/sit_bip_0413_r8_6_2_bip141_anchor_receipt.py'
PRICING = 'specs/drafts/sit_bip_0002_r6_26_1_slh_anchor_identity.py'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
HEADER = struct.Struct('<i32s32sIII')
MARK = '// release-editor: 0413-restore-receipt-work-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay(path):
    run = subprocess.run([sys.executable, str(ROOT / path)], cwd=ROOT,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True, errors='replace', timeout=65)
    if run.returncode:
        raise RuntimeError(f'{path} exited {run.returncode}\n{run.stdout[-3500:]}')
    return run.stdout


def checked(name, expected, *constraints):
    solver = z3.Solver()
    solver.set(timeout=4000)
    solver.add(*constraints)
    result = solver.check()
    require(result == expected, f'{name}: {result}, expected {expected}')
    return str(result)


def work_checks():
    # Work units are quarters of a checkpoint-era block. One current block
    # costs 4*g units. Seven current blocks is the comparison in Turn 1405.
    growth, count = z3.Ints('growth count')
    ceiling, current, credited = z3.Reals('ceiling current credited')
    return {
        'minimum_count_suffices': checked('minimum count', z3.unsat,
            growth >= 1, count >= 28 * growth, count < 7 * (4 * growth)),
        'one_fewer_misses': checked('one fewer', z3.unsat,
            growth >= 1, count == 28 * growth - 1, count >= 7 * (4 * growth)),
        'k143_at_fivefold_meets_reference': checked('K143 at 5x', z3.unsat,
            count == 1 + 143, growth == 5, count < 7 * (4 * growth)),
        'k143_at_tenfold_falls_short': checked('K143 at 10x', z3.sat,
            count == 1 + 143, growth == 10, count < 7 * (4 * growth)),
        'bounded_current_work': checked('independent ceiling', z3.unsat,
            current > 0, current <= ceiling, credited >= 7 * ceiling,
            credited < 7 * current),
        'fixed_receipt_without_growth_ceiling': checked('unbounded growth', z3.sat,
            count == 144, growth >= 1, count < 7 * (4 * growth)),
    }


def header_section(count):
    # Layout fixtures only. Header acceptance is exercised by the regtest replay.
    return b''.join(HEADER.pack(1, bytes(32), bytes(32), i, 0, 0)
                    for i in range(count))


def measure():
    rows = []
    for growth in (1, 5, 10):
        # Find the boundary by enumeration, independently of the symbolic formula.
        count = next(n for n in range(1, 1001) if Fraction(n, 4 * growth) >= 7)
        require(count == 28 * growth, 'symbolic and enumerated counts differ')
        rows.append({'difficulty_growth': growth, 'min_total_headers': count,
                     'min_successors': count - 1, 'header_bytes': len(header_section(count)),
                     'seven_headers_current_blocks': str(Fraction(7, 4 * growth)),
                     '144_headers_current_blocks': str(Fraction(144, 4 * growth))})
    short, long = header_section(7), header_section(144)
    require(long.startswith(short), 'header section prefix mismatch')
    sizes = (len(short), len(long), len(long[len(short):]))
    require(sizes == (560, 11520, 10960), f'header section lengths {sizes}')
    return rows, sizes


def archive_note(rows, sizes):
    totals = ', '.join(str(row['min_total_headers']) for row in rows)
    return f'''{MARK}
== Restoring a SIT-BIP-0413 signer

The R8.6.2 reference verifier follows the witness commitment through the coinbase transaction to the header. Turn 1402 accepted 53 of 53 synthetic receipts and 29 of 29 regtest receipts. On the same regtest data, R8.6.1 accepted zero. Receipt membership establishes which witness the supplied header commits to. The header work a restored signer requires is a separate wallet decision.

Turn 1405 compared header work with a reference of seven current blocks. Its model credits each floor header with one quarter of a checkpoint-era block. At fivefold difficulty growth, seven such headers represent 0.35 current blocks and 144 represent 7.2. At tenfold growth the same 144 represent 3.6. These figures describe modeled proof-of-work cost. A signer using this comparison needs an independently justified bound on difficulty growth to claim a minimum in current-block units. The receipt alone supplies no such bound or evidence of the freshest tip.

Counting the anchor header once, the minimum totals at onefold, fivefold and tenfold growth are {totals} headers respectively. Going from six to 143 successors expands the serialized header section from {sizes[0]:,} to {sizes[1]:,} bytes, an increase of {sizes[2]:,} bytes. These counts cover only the headers. The coinbase, both Merkle paths and receipt framing are additional. The 143-successor policy is a Red-Team comparison case. Adoption and withdrawal of the restore veto require a council decision.
'''


def record(note):
    original = DRAFT.read_bytes()
    encoded = note.encode('utf-8')
    if MARK.encode() in original:
        require(original.count(MARK.encode()) == 1 and encoded in original,
                'existing archive entry differs; review before replacing')
        return 'already recorded'
    updated = original + b'\n\n' + encoded
    # Keep includes relative to the original draft. The private PDF lives only
    # in the temporary directory. Compare the source again before replacement.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(updated)
        candidate.chmod(DRAFT.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'proof.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True, timeout=60)
            with pdf.open('rb') as proof:
                require(proof.read(5) == b'%PDF-', 'missing private PDF')
        require(DRAFT.read_bytes() == original, 'archival draft changed during typesetting')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'recorded after private build'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_HASH, 'public v0.7 digest mismatch')
    manifest = PUBLIC.with_name('SHA256SUMS.txt').read_text()
    require(any(digest in line and PUBLIC.name in line for line in manifest.splitlines()),
            'v0.7 manifest entry differs')
    replay(PRICING)
    output = replay(RECEIPTS)
    for pattern in (r'PASS: R8\.6\.2 honest 53/53\b', r'dataset 29/29 accepted',
                    r'29 mainnet-floor rejects, R8\.6\.1 0\b', r'Z3 6/6\b'):
        require(re.search(pattern, output), f'missing receipt replay evidence {pattern}\n{output[-1600:]}')
    checks = work_checks()
    rows, sizes = measure()
    archive = record(archive_note(rows, sizes)) if args.record else 'check only'
    print(json.dumps({'status': 'PASS', 'r6261_stock_slh_pricing_replay': 'PASS',
                      'r862_regtest_receipts': '29/29', 'r861_same_receipts': '0/29',
                      'work_reference_current_blocks': 7, 'rows': rows, 'z3': checks,
                      'header_section_7_bytes': sizes[0], 'header_section_144_bytes': sizes[1],
                      'additional_header_bytes': sizes[2], 'public_v07_sha256': digest,
                      'archive': archive}, sort_keys=True))


if __name__ == '__main__':
    main()

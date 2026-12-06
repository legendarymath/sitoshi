"""Verify transaction-local PQ disclosure bounds and optionally update the archive."""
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

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
F3 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f3_literal_charge_table.py'
RELEASES = ROOT / 'specs/releases'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
STANDARD = 400_000
BLOCK = 4_000_000
BEGIN = '// BEGIN release_transaction_scoped_disclosure_policy_z3'
END = '// END release_transaction_scoped_disclosure_policy_z3'
SIZES = {
    'ML-DSA-44': (1312, 2420),
    'Falcon-padded-512': (897, 666),
    'OV-Is': (412160, 96),
    'OV-Is-pkc': (66576, 96),
    'OV-Is-pkc-skc': (66576, 96),
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def release_digest():
    pdf = RELEASES / 'Sitoshi-PQ-BTC-v1.3.pdf'
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    entries = [line.split() for line in manifest.splitlines() if line.strip()]
    matches = [fields[0].lower() for fields in entries if len(fields) == 2 and Path(fields[1].lstrip('*')).name == pdf.name]
    require(matches == [V13], 'v1.3 manifest entry missing, duplicated or changed')
    actual = hashlib.sha256(pdf.read_bytes()).hexdigest()
    require(actual == V13, 'v1.3 PDF digest mismatch')
    return actual


def replay_f3():
    run = subprocess.run([sys.executable, str(F3)], cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    if run.returncode:
        raise RuntimeError('F3 replay failed\n' + run.stdout[-4000:])
    lines = [line for line in run.stdout.splitlines() if line.startswith('PASS:') and 'F3_LITERAL_TABLE_CONSENSUS_READY' in line]
    require(len(lines) == 1, 'missing F3 verdict')
    for anchor in ('26/26 checks', 'cpp==py all/106 vectors', 'z3 unsat control sat'):
        require(anchor in lines[0], 'F3 receipt changed at ' + anchor)
    return lines[0]


def compact_size(n):
    if n < 253:
        return bytes([n])
    for maximum, tag, width in ((65535, 253, 2), (4294967295, 254, 4), (2**64 - 1, 255, 8)):
        if n <= maximum:
            return bytes([tag]) + n.to_bytes(width, 'little')
    raise ValueError(n)


def witness_item(value):
    return compact_size(len(value)) + value


def measure_items(name, expected):
    msg = b'Sitoshi release audit of transaction-scoped disclosure\x00' + name.encode('ascii')
    with oqs.Signature(name) as signer:
        key = signer.generate_keypair()
        signature = signer.sign(msg)
    with oqs.Signature(name) as verifier:
        require(verifier.verify(msg, signature, key), 'fresh signature verification failed for ' + name)
    require((len(key), len(signature)) == expected, 'profile width changed for ' + name)
    return {'key_B': len(key), 'signature_B': len(signature), 'disclosure_items_B': len(witness_item(key)) + len(witness_item(signature))}


def check(expected, *constraints):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*constraints)
    result = solver.check()
    require(result == expected, f'expected {expected}, got {result}: {solver.sexpr()}')
    return str(result)


def disclosure_bound(width, limit):
    disclosures, other_weight = z3.Ints('disclosures other_weight')
    maximum = limit // width
    constraints = [disclosures >= 0, other_weight >= 0, disclosures * width + other_weight <= limit]
    return {'max_in_item_only_model': maximum,
            'one_more': check(z3.unsat, *constraints, disclosures > maximum),
            'item_only_boundary': check(z3.sat, *constraints, disclosures == maximum, other_weight == 0)}


def reference_scope(width, limit):
    local, references, elsewhere, remainder = z3.Ints('local references elsewhere remainder')
    # All same-profile references in this transaction require a local disclosure.
    # Giving the reference and all additional fields zero weight relaxes the limit.
    constraints = [local >= 0, references >= 1, elsewhere >= 0, remainder >= 0,
                   z3.Implies(references > 0, local >= 1), width * local + remainder <= limit]
    expected = z3.sat if width <= limit else z3.unsat
    return {'with_locality': check(expected, *constraints),
            'only_another_transaction_discloses': check(z3.unsat, *constraints, local == 0, elsewhere >= 1)}


def draft_section(rows):
    raw = rows['OV-Is']['disclosure_items_B']
    packed = rows['OV-Is-pkc']['disclosure_items_B']
    return '\n'.join([BEGIN, '= Standard relay and transaction-scoped PQ key references', '',
        f'A SIT-BIP-0002 reference uses a key disclosed in its own transaction. A fresh liboqs OV-Is authorization used {raw:,} bytes for the serialized public-key and signature items alone. Each witness byte contributes one weight unit. Even if every other field cost zero, the transaction would exceed the 400,000 WU standard relay limit by {raw-STANDARD:,} WU. This also rules out a standard transaction containing a reference to that uncompressed disclosure. A disclosure in an earlier transaction cannot satisfy the local reference rule.', '',
        f'For OV-Is-pkc and OV-Is-pkc-skc, the corresponding items occupied {packed:,} bytes per independent key and signature. Five disclosures consume {5*packed:,} WU before overhead. Six consume {6*packed:,} WU, already {6*packed-STANDARD:,} WU over the policy limit. Five is an upper bound. An individual transaction must still account for its inputs, outputs and remaining witness fields. The calculation concerns the profile selected for the committed key and supplies no conversion for an existing commitment.', '',
        'The RunPod receipt replays the F3 integer table, including its 106 Python and C++ vectors. It also signs and verifies fresh ML-DSA-44 and Falcon-padded-512 controls. The Z3 checks distinguish the standard transaction limit from the 4,000,000 WU consensus block limit. They establish byte bounds only. In the archived RT-Q3D.6 record, one earlier timing series closed two of three runs and the subsequent series sealed three of three on the tested host. Both observations remain relevant to CPU reproducibility.', END])


def install_section(section):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    require(source.count(BEGIN) == source.count(END) and source.count(BEGIN) <= 1, 'ambiguous archive markers')
    newline = '\r\n' if '\r\n' in source else '\n'
    section = section.replace('\n', newline)
    if BEGIN in source:
        start = source.index(BEGIN)
        finish = source.index(END, start) + len(END)
        updated = source[:start] + section + source[finish:]
    else:
        updated = source + newline * 2 + section + newline
    # Keep relative Typst includes in the same directory. The preview PDF is temporary.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(updated.encode('utf-8'))
        shutil.copymode(DRAFT, candidate)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'preview.pdf')], cwd=ROOT, check=True, timeout=300)
        require(DRAFT.read_bytes() == original, 'draft changed during verification')
        if original == candidate.read_bytes():
            return 'already current'
        os.replace(candidate, DRAFT)
        return 'updated'
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    digest = release_digest()
    f3 = replay_f3()
    rows = {}
    for name, expected in SIZES.items():
        row = measure_items(name, expected)
        width = row['disclosure_items_B']
        row['standard_envelope'] = disclosure_bound(width, STANDARD)
        row['block_envelope'] = disclosure_bound(width, BLOCK)
        row['standard_reference'] = reference_scope(width, STANDARD)
        rows[name] = row
    require(rows['OV-Is']['disclosure_items_B'] == 412262, 'OV-Is anchor changed')
    for name in ('OV-Is-pkc', 'OV-Is-pkc-skc'):
        width = rows[name]['disclosure_items_B']
        require(width == 66678 and 6 * width - STANDARD == 68, 'compressed boundary changed')
    draft = install_section(draft_section(rows)) if args.update_draft else 'check only'
    print(json.dumps({'status': 'PASS', 'f3_replay': f3, 'profiles': rows, 'z3': z3.get_version_string(), 'public_v13_sha256': digest, 'draft': draft, 'scope': 'Item-only lower bounds on physical weight. SAT denotes arithmetic feasibility. Full transaction acceptance and CPU timing require separate receipts.'}, sort_keys=True))


if __name__ == '__main__':
    main()

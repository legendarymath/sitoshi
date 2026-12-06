"""Check the serialized scope of the W31-F3 timing panel and update the archive."""
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import struct
import subprocess
import sys
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
LIMIT = 4_000_000
OLD_FLOOR = 6_721
PANEL = 595
V09 = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
PINS = {
    'release_mldsa44_hint_reference_crossover_z3.py': (
        '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': (
        '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
        '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def signature_field():
    names = {re.sub('[^a-z0-9]', '', name.lower()): name
             for name in oqs.get_enabled_sig_mechanisms()}
    scheme = next((names[key] for key in ('slhdsapuresha2128s', 'slhdsasha2128s')
                   if key in names), None)
    require(scheme is not None, 'Stock SLH-DSA-SHA2-128s mechanism unavailable')
    fields = []
    for index in range(2):
        message = hashlib.sha256(f'Sitoshi/W31-F3/field/{index}'.encode()).digest()
        with oqs.Signature(scheme) as signer:
            public = signer.generate_keypair()
            signature = signer.sign(message)
            require(signer.verify(message, signature, public), 'Valid signature rejected')
            changed = bytes([message[0] ^ 1]) + message[1:]
            require(not signer.verify(changed, signature, public), 'Changed digest accepted')
        require(len(signature) == 7856, 'Unexpected stock signature length')
        # CompactSize for a value in [253, 65535] uses fd followed by uint16 LE.
        field = b'\xfd' + struct.pack('<H', len(signature)) + signature
        require(field[:3] == bytes.fromhex('fdb01e'), 'Incorrect witness field prefix')
        fields.append(field)
    require(fields[0] != fields[1], 'Expected distinct signed records')
    return scheme, len(fields[0])


def solver_check(expected, *constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    actual = solver.check()
    require(actual == expected, f'Expected {expected}, got {actual} for {constraints}')


def relaxed_maximum(unit, expected):
    count = z3.Int('count')
    budget = [count >= 0, unit * count <= LIMIT]
    solver_check(z3.unsat, *budget, count > expected)
    solver_check(z3.sat, *budget, count == expected)
    require(LIMIT // unit == expected, 'Integer division disagrees with Z3')
    return expected


def accounting(field):
    # Outpoint hash, output index, empty scriptSig length and sequence.
    input_bytes = len(bytes(32) + struct.pack('<I', 0) + b'\x00' + struct.pack('<I', 0xffffffff))
    input_wu = input_bytes * 4
    require((field, input_wu) == (7859, 164), 'Unexpected field or stripped input size')
    # Inductive step for summing the actual per-input max(W_i, sum of floors).
    # The prior totals can represent any prefix of the block. The empty prefix is zero.
    total, lower, charged_checks, wire, fields, checks = z3.Ints(
        'total lower charged_checks wire fields checks')
    item = z3.If(wire >= OLD_FLOOR * checks, wire, OLD_FLOOR * checks)
    solver_check(z3.unsat, total >= lower, total >= charged_checks,
                 fields >= 0, checks >= 0, wire >= input_wu + field * fields,
                 z3.Or(total + item < lower + input_wu + field * fields,
                       total + item < charged_checks + OLD_FLOOR * checks))
    results = {
        'old_floor_only_check_ceiling': relaxed_maximum(OLD_FLOOR, 595),
        'literal_field_only_ceiling': relaxed_maximum(field, 508),
        'one_field_per_separate_input_ceiling': relaxed_maximum(field + input_wu, 498),
        'field_wu': field,
        'stripped_input_lower_bound_wu': input_wu,
        'panel_field_wu': PANEL * field,
        'panel_excess_wu': PANEL * field - LIMIT,
        'first_excluded_field_count_excess_wu': 509 * field - LIMIT,
    }
    require((results['panel_field_wu'], results['panel_excess_wu'],
             results['first_excluded_field_count_excess_wu']) == (4676105, 676105, 231),
            'Archival figures disagree with the serialization check')
    return results


def replay_pins():
    records = {}
    for name, (source_pin, output_pin) in PINS.items():
        path = FORMAL / name
        require(digest(path.read_bytes()) == source_pin, f'Source pin mismatch for {name}')
        result = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE,
                                check=True, timeout=180)
        require(digest(result.stdout) == output_pin, f'Raw stdout pin mismatch for {name}')
        records[name] = {'source_sha256': source_pin, 'stdout_sha256': output_pin}
    return records


def public_hash():
    name = 'Sitoshi-PQ-BTC-v0.9.pdf'
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines()
    entries = [line.split(maxsplit=1) for line in manifest if line.strip()]
    pins = [parts[0].lower() for parts in entries if len(parts) == 2
            and Path(parts[1].lstrip('*')).name == name]
    actual = digest((RELEASES / name).read_bytes())
    require(pins == [actual] and actual == V09, 'Published v0.9 or manifest mismatch')
    return actual


HEADING = '== W31-F3 and the serialized block limit'
SECTION = '''== W31-F3 and the serialized block limit

Turn 1892 timed a receiver on 595 distinct SLH-DSA-SHA2-128s records. Under the earlier 6,721 WU floor, dividing the block budget by the floor gives a ceiling of 595 checks. Each distinct stock signature supplied as its own witness item also occupies 7,856 data bytes and a three-byte CompactSize prefix. Those 595 fields alone weigh 4,676,105 WU, which exceeds the block ceiling by 676,105 WU.

At most 508 such fields fit the field-only budget. With one signature per separate input, each input adds at least 164 stripped WU, bringing the upper bound to 498. Both bounds omit other block data. A script that uses a signature more than once can have different check and field counts. The formal replay accounts for the per-input maximum of serialized weight and check floors.

The W31-F3 timings remain evidence about receiver CPU and fixture reuse. On the Turn 1892 server, the 496-check reference took 216.01 ms with 16 cycled records and 214.54 ms with distinct records. The 595-distinct-record timing is a working-set experiment. W31-F3 used five replays. The host qualification gate calls for at least eight, and the Red-Team veto remains open.
'''


def update_draft():
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    normalized = text.replace('\r\n', '\n')
    present = HEADING in normalized.splitlines()
    if present:
        require(normalized.splitlines().count(HEADING) == 1 and SECTION in normalized,
                'Existing W31-F3 section differs. Review before replacing it.')
    newline = '\r\n' if b'\r\n' in original else '\n'
    candidate = original if present else original + ('\n\n' + SECTION).replace('\n', newline).encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='w31-field-', suffix='.typ',
                                     delete=False) as temp:
        staged = Path(temp.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as output:
            pdf = Path(output) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)],
                           cwd=ROOT, check=True, timeout=240)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Missing compiled draft PDF')
        require(DRAFT.read_bytes() == original, 'Archival draft changed during compilation')
        if not present:
            os.chmod(staged, stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return {'section': 'present' if present else 'added', 'draft_sha256': digest(candidate)}


def main():
    scheme, field = signature_field()
    bounds = accounting(field)
    replays = replay_pins()
    published = public_hash()
    archive = update_draft()
    print(json.dumps({'status': 'PASS', 'vote': 'WORKING', 'stock_scheme': scheme,
                      'fresh_verified_signatures': 2, 'changed_digest_rejections': 2,
                      'accounting': bounds, 'pinned_replays': replays,
                      'public_v09_sha256': published, 'archive': archive,
                      'z3_version': z3.get_version_string()}, sort_keys=True))


if __name__ == '__main__':
    main()

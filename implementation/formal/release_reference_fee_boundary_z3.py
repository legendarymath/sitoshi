"""Replay published weight fixtures and verify marginal fees under SIT-BIP-0002 R6.8."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIGRATION_HASH = 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e'
MIGRATION_STDOUT = '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'
# name, key bytes, signature bytes, floor, Turn 50 wire WU, Turn 57 minimum sat, Turn 58 wire WU
PROFILES = (
    ('ML-DSA-44', 1312, 2420, 3256, 2589, 814, 2658),
    ('Falcon-padded-512', 897, 666, 1446, 835, 361, 904),
    ('SLH-DSA-SHA2-128s', 32, 7856, 6721, 8025, 2006, 8094),
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def compact(n):
    if n < 253:
        return bytes([n])
    for tag, fmt, limit in ((253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)):
        if n < limit:
            return bytes([tag]) + struct.pack(fmt, n)
    raise ValueError(n)


def stack(*items):
    return compact(len(items)) + b''.join(compact(len(item)) + item for item in items)


def vbytes(weight):
    return (weight + 3) // 4


def weights(input_count, padding, disclosure, reference, floor):
    # One ordinary witness input varies the incumbent weight residue. The next
    # input discloses the key. All later inputs reference it. Fields are opaque.
    ordinary = stack(bytes(padding))
    refs = input_count - 2
    assert refs >= 0
    version = struct.pack('<I', 2)
    inputs = []
    for index in range(input_count):
        inputs.append(bytes(32) + struct.pack('<I', index) + b'\x00' + b'\xff' * 4)
    output = b'\x01' + struct.pack('<Q', 330) + b'\x01\x51'
    body = compact(input_count) + b''.join(inputs) + output
    locktime = bytes(4)
    stripped = version + body + locktime
    full = version + b'\x00\x01' + body + ordinary + disclosure + reference * refs + locktime
    wire = 3 * len(stripped) + len(full)
    disclosure_wu = 4 * len(inputs[1]) + len(disclosure)
    reference_wu = 4 * len(inputs[1]) + len(reference)
    surcharge = max(0, floor - disclosure_wu) + refs * max(0, floor - reference_wu)
    return wire, wire + surcharge


def prove_interval(increment, count_field_growth):
    incumbent = z3.Int('incumbent_weight')
    extra = increment + 4 * count_field_growth
    low, high = extra // 4, vbytes(extra)
    change = (incumbent + extra + 3) / 4 - (incumbent + 3) / 4
    solver = z3.Solver()
    solver.add(incumbent > 0)
    assert solver.check(z3.Or(change < low, change > high)) == z3.unsat
    assert solver.check(change == low) == z3.sat
    assert solver.check(change == high) == z3.sat
    return [low, high]


def replay_profile(profile):
    name, pk, sig, floor, old_wire, old_fee, expected_wire = profile
    signature = bytes(sig)
    # Turn 50's lower-bound fixture includes the signature and an empty field.
    assert 164 + len(stack(signature, b'')) == old_wire
    assert max(old_wire, floor) // 4 == old_fee
    # Turn 58's minimal reference has a signature, a 35-byte leaf and a
    # 33-byte control block. Only serialized lengths enter this calculation.
    reference = stack(signature, bytes(35), bytes(33))
    disclosure = stack(bytes(pk), signature, bytes(35), bytes(33))
    ref_wire = 164 + len(reference)
    inline_wire = 164 + len(disclosure)
    assert ref_wire == expected_wire
    charged = max(ref_wire, floor)
    saved = max(inline_wire, floor) - charged
    if name == 'ML-DSA-44':
        assert (inline_wire - ref_wire, saved) == (1315, 717)
    ranges = {}
    for before in (2, 251, 252, 253):
        growth = len(compact(before + 1)) - len(compact(before))
        assert growth == (2 if before == 252 else 0)
        interval = prove_interval(charged, growth)
        observed, residues = set(), set()
        for padding in range(4):
            wire, weight = weights(before, padding, disclosure, reference, floor)
            next_wire, next_weight = weights(before + 1, padding, disclosure, reference, floor)
            assert next_wire - wire == ref_wire + 4 * growth
            assert next_weight - weight == charged + 4 * growth
            observed.add(vbytes(next_weight) - vbytes(weight))
            residues.add(weight % 4)
        assert residues == set(range(4))
        assert observed == set(range(interval[0], interval[1] + 1))
        ranges[f'{before}->{before + 1}'] = interval
    return dict(profile=name, turn50_wire_WU=old_wire, turn57_min_sat_at_1=old_fee,
                r68_wire_WU=ref_wire, r68_charged_WU=charged,
                relay_bytes_saved=inline_wire - ref_wire, charged_WU_saved=saved,
                marginal_vB=ranges)


def migration_replay():
    script = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    assert digest(script.read_bytes()) == MIGRATION_HASH, 'Turn 59 migration source changed'
    result = subprocess.run([sys.executable, str(script)], cwd=ROOT, capture_output=True, check=True, timeout=60)
    assert digest(result.stdout) == MIGRATION_STDOUT, 'Turn 59 migration receipt changed'
    return digest(result.stdout)


def archival_section(rows):
    lines = ['// release-reference-fee-boundary-v1', '= What an additional key reference costs', '',
             'Turn 57 admitted a 330-sat P2MR funding output on Core 28.0.0 regtest. Relay admission tests the funding transaction. A wallet pricing the later spend also needs the selected leaf, its verification charge and the size of the spending transaction.', '',
             'The following figures use the Turn 58 single-check, three-item reference witness. Each comparison appends one reference after the key disclosure. The output, prior input lengths and other checks stay fixed. The wallet applies an integer sat/vB rate to the ceiling of the whole charged transaction weight divided by four. At 1 sat/vB the marginal virtual bytes below equal the additional fee in satoshis.', '']
    for row in rows:
        ordinary = row['marginal_vB']['251->252']
        boundary = row['marginal_vB']['252->253']
        def span(bounds):
            return str(bounds[0]) if bounds[0] == bounds[1] else f'{bounds[0]}–{bounds[1]}'
        lines.append(f"- {row['profile']} uses {row['r68_wire_WU']:,} wire WU and {row['r68_charged_WU']:,} charged WU per reference. Input 252 adds {span(ordinary)} vB. Input 253 adds {span(boundary)} vB.")
    lines.extend(['', 'At 253 inputs, CompactSize expands the stripped input count by two bytes. Those bytes contribute eight weight units outside the reference input. The ranges reflect the incumbent transaction weight modulo four. A Z3 integer proof bounds every residue, and matched unsigned serializations reach each endpoint. These fixtures measure weight. Funding, signature validity and current mempool fee policy are outside their scope.', '',
                  'For ML-DSA-44, replacing a disclosure with a reference in the Turn 58 framing saves 1,315 relay bytes and 717 charged WU. The older Turn 41 figures used a different witness layout. R6.8 uses the complete BIP141 input weight when applying the floor.', '',
                  'Two wallet results also delimit this draft. In Turn 53, Core confirmed the 1,134 WU four-input Taproot sweep paying 164,800 sat with a 1,200-sat fee. The shared ML-DSA approval was detached. In Turn 60, the XMSS fixture recovered indices 2 and 3 for two restored copies using one surviving allocator after reservation 1 lost its acknowledgment. A stale backup alone could certify no unused index when exhaustion remained possible. Allocator rollback and hardware failure remain open.', ''])
    return '\n'.join(lines).encode('utf-8')


def archive(section):
    original = DRAFT.read_bytes()
    marker = section.splitlines()[0]
    if marker in original and section not in original:
        raise RuntimeError('Existing archival section differs; review its text before replacing it')
    candidate = original if section in original else original + b'\n\n' + section
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        temporary = Path(handle.name)
    try:
        temporary.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'draft-check.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temporary), str(pdf)], check=True, timeout=90)
            else:
                import typst
                typst.compile(str(temporary), output=str(pdf), root=str(ROOT))
            assert pdf.read_bytes().startswith(b'%PDF-')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Draft changed during rendering; rerun against the current draft')
        if candidate != original:
            shutil.copymode(DRAFT, temporary)
            os.replace(temporary, DRAFT)
        return digest(DRAFT.read_bytes())
    finally:
        temporary.unlink(missing_ok=True)


def main():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    assert digest(PUBLIC.read_bytes()) == PUBLIC_HASH
    migration_hash = migration_replay()
    rows = [replay_profile(profile) for profile in PROFILES]
    draft_hash = archive(archival_section(rows))
    print(json.dumps(dict(profiles=rows, migration_stdout_sha256=migration_hash,
                          z3_version=z3.get_version_string(), public_v01_sha256=PUBLIC_HASH,
                          archival_typst_sha256=draft_hash), indent=2))
    print('PASS migration replay, two witness framings, whole-transaction fee bounds and archival render')


if __name__ == '__main__':
    main()

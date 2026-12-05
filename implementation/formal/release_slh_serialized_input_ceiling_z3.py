"""Check the physical weight of separate SLH signature inputs against the R6.8 charge model."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIGRATION_SHA = '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'
TURN106_BUDGET = 3995672
FULL_BLOCK_WU = 4000000
SLH_FLOOR = 6721
MARKER = '// release-editor: slh-separate-input-weight-v1'


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replay(path):
    return subprocess.run([sys.executable, str(ROOT / path)], cwd=ROOT, check=True,
                          stdout=subprocess.PIPE, timeout=240).stdout


def signer_receipt():
    output = replay('implementation/crypto/slh128s_streaming_sign.py').decode()
    decoder = json.JSONDecoder()
    for pos, character in enumerate(output):
        if character != '{':
            continue
        try:
            row, _ = decoder.raw_decode(output[pos:])
        except json.JSONDecodeError:
            continue
        if isinstance(row, dict) and row.get('profile') == 'SLH_DSA_PURE_SHA2_128S':
            require(row['backup_B'] == 48, 'Backup width changed')
            require(row['native_accepts_intended_digest'] is True, 'Intended digest failed')
            require(row['native_accepts_changed_digest'] is False, 'Changed digest passed')
            require((row['signature_element_writes'], row['each_write_B']) == (491, 16),
                    'Stream framing differs from Turn 107')
            require(row['signature_B'] == row['signature_element_writes'] * row['each_write_B'],
                    'Stream byte count differs from signature length')
            return row
    raise RuntimeError('Missing FIPS 205 pure SHA2-128s signer receipt')


def compact_size(n):
    if n < 253:
        return struct.pack('<B', n)
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 4294967295:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def minimum_input_weight(signature_bytes):
    # One outpoint, empty scriptSig, and sequence. The witness count occupies at least one byte.
    stripped = bytes(32) + struct.pack('<I', 0) + compact_size(0) + struct.pack('<I', 0xffffffff)
    field = compact_size(signature_bytes) + bytes(signature_bytes)
    return 4 * len(stripped) + len(compact_size(1)) + len(field)


def ceiling(budget, per_input):
    count = budget // per_input
    # SAT at count means that the byte inequality permits it. Extra spend fields can lower it.
    query = f'''(set-logic QF_LIA)
(declare-const n Int)
(assert (>= n 0))
(assert (<= (* n {per_input}) {budget}))
(push 1)
(assert (= n {count}))
(check-sat)
(pop 1)
(assert (> n {count}))
(check-sat)
'''
    result = subprocess.run(['z3', '-in'], input=query, text=True, capture_output=True,
                            check=True, timeout=20).stdout.split()
    require(result == ['sat', 'unsat'], f'Unexpected Z3 answers for {budget}, {per_input}: {result}')
    return {'budget_WU': budget, 'per_input_WU': per_input, 'upper_bound': count,
            'next_count_excess_WU': (count + 1) * per_input - budget, 'z3': result}


def render_and_record(section, record):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    if MARKER in text:
        require(text.count(MARKER) == 1 and section in text, 'Existing archival entry differs')
        updated = original
    else:
        updated = original + ('\n\n' + section + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(updated)
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'archival-proof.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                               cwd=ROOT, check=True, timeout=90)
            else:
                import typst
                typst.compile(str(candidate), root=str(ROOT), output=str(pdf))
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Missing archival PDF render')
        if record and updated != original:
            require(DRAFT.read_bytes() == original, 'Draft changed during verification')
            shutil.copymode(DRAFT, candidate)
            os.replace(candidate, DRAFT)
        return digest(DRAFT.read_bytes())
    finally:
        if candidate.exists():
            candidate.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true', help='Record the verified result in the archival draft')
    args = parser.parse_args()
    require(digest(PUBLIC.read_bytes()) == PUBLIC_SHA, 'Public v0.1 digest mismatch')
    migration_sha = digest(replay('implementation/formal/migration_destination_binding_z3.py'))
    require(migration_sha == MIGRATION_SHA, f'Migration replay stdout digest changed: {migration_sha}')
    signer = signer_receipt()
    width = signer['signature_B']
    per_input = minimum_input_weight(width)
    require(compact_size(width) == bytes.fromhex('fdb01e'), 'Unexpected CompactSize encoding')
    charge_only = ceiling(TURN106_BUDGET, SLH_FLOOR)
    usable = ceiling(TURN106_BUDGET, per_input)
    full = ceiling(FULL_BLOCK_WU, per_input)
    require(charge_only['upper_bound'] == 594, 'Turn 106 charge ceiling did not reproduce')
    require(per_input == 8024 and usable['upper_bound'] == 497 and full['upper_bound'] == 498,
            'Separate-input serialization boundary changed')
    section = f'''{MARKER}
== How many full SHA2-128s signature inputs fit?

Turn 106 closed the R6.8 verifier CPU comparison against its BIP342 baseline. Its charge of {SLH_FLOOR:,} WU permits {charge_only['upper_bound']} SLH checks within {TURN106_BUDGET:,} WU in the charge-only calculation. The native measurements cover signature verification. Full node validation time requires a separate measurement.

For a spend carrying one full signature in a distinct witness field per input, physical serialization gives a tighter ceiling. Each input contributes at least 164 WU for its stripped bytes, one WU for the witness item count, three WU for the signature length, and {width:,} WU for the signature. At {per_input:,} WU per input, Z3 bounds the count at {usable['upper_bound']} under the Turn 106 budget. The next input exceeds that budget by {usable['next_count_excess_WU']} WU before keys, scripts, control blocks, outputs, or transaction overhead. Applying the same inequality to all {FULL_BLOCK_WU:,} WU gives an upper bound of {full['upper_bound']}. An attainable count requires a fully serialized valid block. Aggregated signatures and multiple checks of one field have different accounting.

The FIPS 205 pure SHA2-128s host signer reproduced Turn 107 from a fresh 48-byte backup. It emitted {signer['signature_element_writes']} writes of {signer['each_write_B']} bytes. Native verification accepted the intended digest and rejected a changed digest. Hardware signing latency and total device memory remain open. The SIT-BIP-0401 deployment and allowance-pinning veto remains open.'''
    archival_sha = render_and_record(section, args.record)
    print(json.dumps({'profile': signer['profile'], 'signature_B': width,
                      'signature_element_writes': signer['signature_element_writes'],
                      'each_write_B': signer['each_write_B'], 'turn106_charge_only': charge_only,
                      'separate_inputs_turn106_budget': usable, 'separate_inputs_full_budget': full,
                      'migration_stdout_sha256': migration_sha, 'public_v01_sha256': PUBLIC_SHA,
                      'archival_typst_sha256': archival_sha, 'record_requested': args.record}, indent=2))
    print('PASS signer replay, migration replay, separate-input weight ceilings and archival render')


if __name__ == '__main__':
    main()

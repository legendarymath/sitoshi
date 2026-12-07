"""Release receipt for a relay adapter whose Bitcoin-facing output is always padded.

Run without arguments for a fresh panel. Use --save-fixture FILE to retain only
public data, then --replay FILE to reproduce transaction hashes and byte counts.
Use --update-draft to apply the archival note after all checks pass.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
WIDTHS = (1, 16, 252, 253)
PAD = 666
SCHEME = 'Falcon-padded-512'
MAGIC = b'SIT-FR1'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
S1 = ROOT / 'specs/drafts/sit_bip_0002_r6_6_s1_taproot_digest_work_charge.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if 253 <= n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    raise ValueError('outside receipt framing range')


def take(stream, n):
    data = stream.read(n)
    require(len(data) == n, 'incomplete relay record')
    return data


def read_compact(stream):
    prefix = take(stream, 1)[0]
    if prefix < 253:
        return prefix
    require(prefix == 253, 'length exceeds receipt range')
    n = int.from_bytes(take(stream, 2), 'little')
    require(n >= 253, 'nonminimal length')
    return n


def field(data):
    return compact(len(data)) + data


def transport(padded):
    records = []
    for sig in padded:
        require(len(sig) == PAD and sig[:1] == b'\x39', 'expected stock padded signature')
        records.append(field(sig.rstrip(b'\0')))
    return MAGIC + compact(len(records)) + b''.join(records)


def restore(packet, expected):
    stream = io.BytesIO(packet)
    require(take(stream, len(MAGIC)) == MAGIC, 'wrong packet type')
    require(read_compact(stream) == expected, 'input association count')
    result = []
    for _ in range(expected):
        n = read_compact(stream)
        # Each of 512 coefficients consumes at least nine bits after the 41-byte prefix.
        require(617 <= n <= PAD, 'signature record length')
        record = take(stream, n)
        require(record[0] == 0x39 and record[-1] != 0, 'relay record boundary')
        result.append(record.ljust(PAD, b'\0'))
    require(stream.read(1) == b'', 'surplus packet data')
    return result


def prove_padding():
    a, b = z3.Ints('short_length long_length')
    i = z3.Int('byte_position')
    byte = z3.BitVecSort(8)
    x = z3.Array('x', z3.IntSort(), byte)
    y = z3.Array('y', z3.IntSort(), byte)
    zero = z3.BitVecVal(0, 8)

    def padded_byte(s, n, j):
        return z3.If(j < n, s[j], zero)

    def prove(name, premises, violation):
        solver = z3.Solver()
        solver.add(*premises)
        require(solver.check() == z3.sat, name + ' vacuous premises')
        solver.add(violation)
        require(solver.check() == z3.unsat, name + ' proof failed')
        return name

    # For stripping an existing padded record, bytes at and after its cut are zero.
    # A free index suffices because a single changed byte would refute identity.
    recovery = prove('restore preserves every padded byte',
                     [617 <= a, a <= PAD, 0 <= i, i < PAD,
                      x[a - 1] != zero, z3.Implies(i >= a, x[i] == zero)],
                     padded_byte(x, a, i) != x[i])
    # At the final nonzero byte of the longer record the shorter record is zero.
    lengths = prove('distinct canonical lengths have distinct padded images',
                    [617 <= a, a < b, b <= PAD, y[b - 1] != zero],
                    padded_byte(x, a, b - 1) == padded_byte(y, b, b - 1))
    contents = prove('equal-length records preserve content distinctions',
                     [617 <= a, a <= PAD, 0 <= i, i < a, x[i] != y[i]],
                     padded_byte(x, a, i) == padded_byte(y, a, i))
    return [recovery, lengths, contents]


def sha(data):
    return hashlib.sha256(data).digest()


def hash_id(data):
    return sha(sha(data))[::-1].hex()


def tx_parts(width):
    version = struct.pack('<I', 2)
    inputs = []
    for index in range(width):
        prev = sha(b'SIT relay receipt outpoint' + struct.pack('<HH', width, index))
        inputs.append(prev + struct.pack('<I', 0) + field(b'') + b'\xff' * 4)
    outputs = compact(1) + struct.pack('<Q', 1000) + field(b'\x51')
    return version, compact(width) + b''.join(inputs) + outputs, bytes(4)


def message(stripped, index):
    # Synthetic payment-bound messages. This receipt exercises witness serialization.
    return sha(b'SIT relay receipt signature\0' + sha(stripped) + struct.pack('<I', index))


def serialize(parts, signatures):
    version, body, locktime = parts
    witness = b''.join(compact(1) + field(sig) for sig in signatures)
    return version + b'\x00\x01' + body + witness + locktime


def fresh_fixture():
    rows = []
    for width in WIDTHS:
        stripped = b''.join(tx_parts(width))
        with oqs.Signature(SCHEME) as signer:
            pk = signer.generate_keypair()
            signatures = [signer.sign(message(stripped, i)).hex() for i in range(width)]
        rows.append({'width': width, 'public_key': pk.hex(), 'signatures': signatures})
    return {'format': 'sit-padded-witness-fixture/1', 'rows': rows}


def check_panel(fixture):
    require(fixture['format'] == 'sit-padded-witness-fixture/1', 'fixture format')
    require(tuple(r['width'] for r in fixture['rows']) == WIDTHS, 'layout coverage')
    require(compact(252).hex() == 'fc' and compact(253).hex() == 'fdfd00', 'CompactSize boundary')
    result = []
    with oqs.Signature(SCHEME) as verifier:
        for row in fixture['rows']:
            width = row['width']
            pk = bytes.fromhex(row['public_key'])
            stock = [bytes.fromhex(s) for s in row['signatures']]
            require(len(pk) == 897 and len(stock) == width, 'fixture dimensions')
            packet = transport(stock)
            restored = restore(packet, width)
            require(restored == stock and transport(restored) == packet, 'byte-exact relay round trip')
            parts = tx_parts(width)
            stripped = b''.join(parts)
            original = serialize(parts, stock)
            received = serialize(parts, restored)
            require(received == original, 'serialized transaction identity')
            for i, sig in enumerate(restored):
                require(verifier.verify(message(stripped, i), sig, pk), 'restored stock verification')
            weight = 3 * len(stripped) + len(received)
            # Independent length account: two marker/flag bytes and one stack per input.
            require(weight == 4 * len(stripped) + 2 + width * (1 + 3 + PAD), 'BIP141 weight')
            result.append({'inputs': width, 'stock_verifications': width, 'txid': hash_id(stripped),
                           'wtxid': hash_id(received), 'weight': weight, 'relay_packet_B': len(packet),
                           'original_signature_items_B': width * (3 + PAD)})
    return result


def replay_s1():
    p = subprocess.run([sys.executable, str(S1)], cwd=ROOT, capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError((p.stdout + p.stderr)[-3000:])
    lines = [s for s in p.stdout.splitlines() if s.startswith('PASS: SIT-BIP-0002 R6.6-S1')]
    require(len(lines) == 1, 'missing S1 release receipt')
    for token in ('S1_DIGEST_PRICED_ROWS_RAISED', 'FA=1628', 'FE=1817', 'ML=3920', 'SLH=28108', '13/13'):
        require(token in lines[0], 'S1 receipt lacks ' + token)
    return lines[0]


NOTE = '''// BEGIN release-falcon-padded-witness-identity
== Falcon relay and the Bitcoin witness

The receiver restores each ordered Falcon signature to 666 bytes before constructing the Bitcoin witness. Turn 2524 measured 171,264 signature-item bytes in padded form and 168,491 after trimming across 256 signatures. Those totals cover signature items. Packet headers and transaction association have their own costs.

The release receipt certified byte recovery and injectivity for records ending at their last nonzero byte. It reconstructed transactions with 1, 16, 252 and 253 inputs, compared their complete serialization, checked BIP-141 weight independently and verified each restored signature with stock Falcon-padded-512. The fixtures use synthetic outpoints and messages. This check covers transport and serialization. Script execution, payment sighash validation and relay negotiation require separate tests.

RT-TD1 requires one accepted encoding per consensus check. This adapter supplies the existing padded representation. A proposal to admit trimmed witnesses on chain still requires its own canonical syntax and Red-Team review.

The R6.6-S1 replay passed all 13 checks with digest-inclusive charges of 1,628 WU for Falcon, 1,817 WU provisionally for FE-1, 3,920 WU for ML-DSA-44 and 28,108 WU for SLH-DSA-128s. The calibration uses the measured payment layouts from Turn 2521. The direct FE-1 panel and physical ARM64, Apple Silicon and RISC-V reports remain outstanding at this checkpoint.
// END release-falcon-padded-witness-identity
'''


def update_draft():
    original = DRAFT.read_bytes()
    note = NOTE.encode('utf-8')
    if note in original:
        return 'already present'
    require(b'// BEGIN release-falcon-padded-witness-identity' not in original, 'existing archival note differs')
    candidate = original + b'\n\n' + note
    with tempfile.TemporaryDirectory() as out:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            temp = Path(f.name)
        try:
            temp.write_bytes(candidate)
            shutil.copymode(DRAFT, temp)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(Path(out) / 'proof.pdf')],
                           cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == original, 'draft changed during preflight')
            os.replace(temp, DRAFT)
        finally:
            temp.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--replay', type=Path)
    mode.add_argument('--save-fixture', type=Path)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    digest = sha((ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf').read_bytes()).hex()
    require(digest == V13, 'published v1.3 hash mismatch')
    proofs = prove_padding()
    s1 = replay_s1()
    fixture = json.loads(args.replay.read_bytes()) if args.replay else fresh_fixture()
    payload = json.dumps(fixture, sort_keys=True, separators=(',', ':')).encode('ascii')
    rows = check_panel(fixture)
    require(rows == check_panel(json.loads(payload)), 'public fixture replay differs')
    if args.save_fixture:
        with args.save_fixture.open('xb') as f:
            f.write(payload)
    draft = update_draft() if args.update_draft else 'check only'
    print(json.dumps({'status': 'PASS', 'z3_unsat': proofs, 's1': s1, 'fixture_sha256': sha(payload).hex(),
                      'public_v13_sha256': digest, 'layouts': rows, 'draft': draft}))


if __name__ == '__main__':
    main()

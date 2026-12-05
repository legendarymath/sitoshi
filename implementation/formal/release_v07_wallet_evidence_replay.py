"""Replay the release's wallet proofs and independently serialize their size fixture."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
VERIFY = 'python3 implementation/formal/release_v07_wallet_evidence_replay.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay(filename):
    path = FORMAL / filename
    proc = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True,
                          text=True, timeout=90, check=False)
    if proc.returncode:
        raise RuntimeError(f'{filename} exited {proc.returncode}\n{proc.stderr[-2000:]}\n{proc.stdout[-2000:]}')
    # The earlier release scripts print one JSON report. Allow informational lines.
    decoder = json.JSONDecoder()
    for start, char in enumerate(proc.stdout):
        if char != '{':
            continue
        try:
            value, _ = decoder.raw_decode(proc.stdout, start)
        except ValueError:
            continue
        if isinstance(value, dict) and ('checks' in value or 'sit_bip_0103_and_detached_approval_model' in value):
            return value, hashlib.sha256(path.read_bytes()).hexdigest()
    raise ValueError(f'Missing formal report from {filename}')


def dictionaries(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from dictionaries(child)
    elif isinstance(value, list):
        for child in value:
            yield from dictionaries(child)


def size_fixture(width):
    # One native witness input and one P2TR-shaped output. The witness is opaque.
    version = (2).to_bytes(4, 'little')
    locktime = bytes(4)
    outpoint = bytes.fromhex('11' * 32) + bytes(4)
    txin = outpoint + b'\x00' + bytes.fromhex('fdffffff')
    script = bytes.fromhex('5120') + bytes.fromhex('22' * 32)
    txout = (1000).to_bytes(8, 'little') + bytes([len(script)]) + script
    body = b'\x01' + txin + b'\x01' + txout
    witness = b'\x01' + bytes([width]) + bytes(64) + (b'\x01' if width == 65 else b'')
    stripped = version + body + locktime
    full = version + b'\x00\x01' + body + witness + locktime
    weight = 3 * len(stripped) + len(full)
    return {'item_bytes': width, 'total_bytes': len(full), 'stripped_bytes': len(stripped),
            'weight_wu': weight, 'vsize': (weight + 3) // 4}


def main():
    mined_file = 'release_mined_approval_evidence_z3.py'
    depth_file = 'release_confirmation_depth_retention_z3.py'
    mined, mined_hash = replay(mined_file)
    depth, depth_hash = replay(depth_file)
    model = mined['sit_bip_0103_and_detached_approval_model']
    require(model['perfect_cache_only_classifier_exists'] == 'unsat', 'Unexpected cache-only result')
    require(model['perfect_authenticated_receipt_classifier_exists'] == 'sat', 'Unexpected receipt result')
    require(depth.get('result') == 'PASS', 'Retention proof did not pass')
    for subject in ('hybrid_detached_approval', 'sit_bip_0102_unmined_signed_child'):
        for storage, expected in [('last_copy_deleted', 'sat'), ('exact_copy_retained', 'unsat')]:
            name = f'{subject}_{storage}_histories_indistinguishable'
            require(depth['checks'].get(name) == expected, f'Unexpected retention result for {name}')
    rows = [size_fixture(width) for width in (64, 65)]
    fields = ('stripped_bytes', 'weight_wu', 'vsize')
    reference = {tuple(row[k] for k in fields) for row in dictionaries(mined) if all(k in row for k in fields)}
    for row in rows:
        require(tuple(row[k] for k in fields) in reference, f'Serialized fixture differs from formal replay: {row}')
    print(json.dumps({'result': 'PASS', 'source_sha256': {mined_file: mined_hash, depth_file: depth_hash},
                      'wire_fixtures': rows, 'retention_checks': depth['checks'], 'verify_cmd': VERIFY,
                      'scope': 'Independent wire-size reproduction for single-input, single-output Taproot fixtures. Signature bytes are placeholders. The Z3 results use the assumptions of their named source files.'}, sort_keys=True))


if __name__ == '__main__':
    main()

"""Check first-disclosure placement before signing an R6.8 transaction.

Bitcoin Core decodes synthetic witness envelopes. The payloads stand in for
fixed-width fields. Core does not execute a PQ leaf in this experiment.
Run without --archive for a read-only check of the repository artifacts.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIGRATION_SOURCE = 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e'
MIGRATION_OUTPUT = '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'
# name, signature B, key B, floor WU, Turn 58 depth-zero reference WU,
# depth to pair with zero in the Core fixture
PROFILES = (
    ('ML-DSA-44', 2420, 1312, 3256, 2658, 19),
    ('Falcon-padded-512', 666, 897, 1446, 904, 17),
    ('SLH-DSA-SHA2-128s', 7856, 32, 6721, 8094, 7),
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if 253 <= n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError(n)


def field(data):
    return compact(len(data)) + data


def witness(sig_bytes, key_bytes, depth, disclose):
    items = [bytes(sig_bytes)]
    if disclose:
        items.append(bytes(key_bytes))
    items.extend([bytes(35), bytes(33 + 32 * depth)])
    return compact(len(items)) + b''.join(field(item) for item in items)


def transaction(records):
    version = (2).to_bytes(4, 'little')
    inputs = [bytes([identity]) * 32 + bytes(4) + b'\x00' + b'\xff' * 4 for identity, _ in records]
    outputs = b'\x01' + (1000).to_bytes(8, 'little') + field(b'\x51')
    body = compact(len(records)) + b''.join(inputs) + outputs
    bare = version + body + bytes(4)
    full = version + b'\x00\x01' + body + b''.join(w for _, w in records) + bytes(4)
    return full, 3 * len(bare) + len(full)


def check_proof(profile):
    name, sig, key, floor, base, _ = profile
    key_field = len(field(bytes(key)))
    first_above = None
    for depth in range(129):
        expected = base + 32 * depth + 2 * int(depth >= 7)
        ref = 164 + len(witness(sig, key, depth, False))
        full = 164 + len(witness(sig, key, depth, True))
        assert (ref, full) == (expected, expected + key_field), (name, depth)
        if first_above is None and ref > floor:
            first_above = depth
    assert first_above is not None
    shallow, deep = z3.Ints('shallow deep')

    def premium(depth):
        ref = base + 32 * depth + z3.If(depth >= 7, 2, 0)
        full = ref + key_field
        return z3.If(full > floor, full, floor) - z3.If(ref > floor, ref, floor)

    # Subtract the two transactions' shared all-reference accounting baseline.
    # Only the premium for placing the mandatory disclosure changes.
    difference = premium(deep) - premium(shallow)
    bound = z3.simplify(premium(z3.IntVal(128)) - premium(z3.IntVal(0))).as_long()
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(0 <= shallow, shallow <= deep, deep <= 128)
    assert solver.check(z3.Or(difference < 0, difference > bound)) == z3.unsat, name
    assert solver.check(difference == bound) == z3.sat, name
    return first_above, bound


def core_checks(cli):
    rows = []
    for profile in PROFILES:
        name, sig, key, floor, _, deep = profile
        crossing, bound = check_proof(profile)
        orders = []
        for depths in ((0, deep), (deep, 0)):
            # Outpoint identity follows the deposit across the reordering.
            records = [(1 if d == 0 else 2, witness(sig, key, d, i == 0)) for i, d in enumerate(depths)]
            raw, calculated = transaction(records)
            decoded = json.loads(subprocess.check_output(cli + ['decoderawtransaction', raw.hex(), 'true'], timeout=15))
            assert (decoded['size'], decoded['weight']) == (len(raw), calculated)
            top_up = sum(max(0, floor - (164 + len(w))) for _, w in records)
            orders.append({'txid': decoded['txid'], 'wire_B': len(raw), 'wire_WU': calculated, 'charged_WU': calculated + top_up})
        shallow_first, deep_first = orders
        assert shallow_first['txid'] != deep_first['txid']
        assert shallow_first['wire_B'] == deep_first['wire_B']
        assert shallow_first['wire_WU'] == deep_first['wire_WU']
        assert deep_first['charged_WU'] - shallow_first['charged_WU'] == bound
        rows.append({'profile': name, 'depth_pair': [0, deep], 'first_depth_above_floor': crossing,
                     'shallow_first': shallow_first, 'deep_first': deep_first,
                     'maximum_charge_difference_WU': bound, 'outside_bound': 'unsat', 'bound_attained': 'sat'})
    assert [r['first_depth_above_floor'] for r in rows] == [19, 17, 0]
    return rows


def isolated_core():
    with tempfile.TemporaryDirectory() as data:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        args = ['-regtest', '-datadir=' + data, '-rpcport=' + str(port)]
        cli = ['bitcoin-cli', *args, '-rpcconnect=127.0.0.1']
        node = subprocess.Popen(['bitcoind', *args, '-listen=0', '-networkactive=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        try:
            info = json.loads(subprocess.check_output(cli + ['-rpcwait', '-rpcwaittimeout=30', 'getnetworkinfo'], timeout=35))
            return info['subversion'], core_checks(cli)
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def archive(rows):
    marker = '// BEGIN release_disclosure_order_z3'
    cells = []
    for r in rows:
        cells.append('  [{}], [0 and {}], [{}], [{}], [{}],'.format(r['profile'], r['depth_pair'][1], r['shallow_first']['wire_WU'], r['shallow_first']['charged_WU'], r['deep_first']['charged_WU']))
    section = '\n'.join([marker, '== Which input discloses a repeated key?',
        'Consider two inputs with the same algorithm and committed key, one PQ check per input, and different Merkle paths. The first input discloses the key. Before signing, a wallet that can freely order these inputs can put the shallower path first. Both orders carry the same number of bytes. The shallower reference can fall below the verification floor, so making it the disclosure instead can reduce the total charge.', '',
        '#table(columns: 5, [Profile], [Path depths], [Wire WU, either order], [Charged WU, shallow first], [Charged WU, deep first],', *cells, ')', '',
        'Bitcoin Core decoded both orders of each synthetic two-input transaction. The charged columns apply the proposed R6.8 rule to those bytes. Each disclosure adds one framed public key. The reference has a 35-byte leaf and a control block of 33 bytes plus 32 bytes per level. The control-block length prefix grows by two bytes at depth seven.', '',
        'Z3 checked every ordered depth pair from 0 through 128. Under this framing the shallower disclosure always ties or lowers the charge. Each displayed pair attains the largest difference for its profile. Reordering changes the transaction ID and requires the wallet to authorize that order before signing. These fixtures measure serialization and proposed charges. They use opaque witness payloads.', '',
        '== Hourglass V2 wallet migration',
        'Turn 64 tested a resolved-prevout model with one P2PK input per block, a one-bitcoin outflow cap, and fees counted in outflow. With uncontested block access and a 1,000-satoshi fee per spend, one 50 BTC output took 50 blocks and paid 50,000 satoshis in fees. Two separate 0.5 BTC outputs took two blocks and paid 2,000 satoshis. The cap limits withdrawal speed. Historical ownership before registration and the treatment of mixed inputs remain open.',
        '// END release_disclosure_order_z3', ''])
    original = DRAFT.read_bytes()
    if marker.encode() in original:
        assert section.encode() in original.replace(b'\r\n', b'\n'), 'Existing archive section differs'
        return digest(original)
    candidate = original.rstrip(b'\r\n') + b'\n\n' + section.encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        staged = Path(f.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], cwd=ROOT, check=True, timeout=45)
            assert pdf.read_bytes().startswith(b'%PDF-')
        assert DRAFT.read_bytes() == original, 'Draft changed during rendering'
        staged.chmod(DRAFT.stat().st_mode)
        os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return digest(DRAFT.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public = digest((ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf').read_bytes())
    assert public == PUBLIC_HASH
    migration = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    assert digest(migration.read_bytes()) == MIGRATION_SOURCE
    replay = subprocess.check_output([sys.executable, str(migration)], cwd=ROOT, timeout=30)
    assert digest(replay) == MIGRATION_OUTPUT
    version, rows = isolated_core()
    receipt = {'core': version, 'z3': z3.get_version_string(), 'profiles': rows,
               'public_v01_sha256': public, 'migration_stdout_sha256': digest(replay),
               'scope': 'Two pre-signing order choices for one repeated key. Core measures synthetic wire weight. R6.8 charges are computed by the model.'}
    if args.archive:
        receipt['archival_typst_sha256'] = archive(rows)
    print(json.dumps(receipt, indent=2))
    print('PASS Core wire weights, R6.8 disclosure placement bounds and external migration replay')


if __name__ == '__main__':
    main()

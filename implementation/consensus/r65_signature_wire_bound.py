"""Measure mandatory R6 witness fields with Bitcoin Core's transaction decoder."""
import hashlib
import json
import os
import platform
import socket
import struct
import subprocess
import tempfile
from contextlib import contextmanager
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks' / 'r65_signature_wire_bound.json'
BLOCK_WU = 4_000_000
# Registered field widths and R6.5 charges from the Turn 41 receipt.
PROFILES = (
    ('ML-DSA-44', ('ML-DSA-44',), 1312, 2420, 3256),
    ('Falcon-padded-512', ('Falcon-padded-512',), 897, 666, 1446),
    ('SLH-DSA-SHA2-128s', ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SLH-DSA-pure-SHA2-128s'), 32, 7856, 6721),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if n <= 65535 and n >= 253:
        return b'\xfd' + struct.pack('<H', n)
    raise ValueError('fixture field outside supported CompactSize range')


def field(data):
    return compact(len(data)) + data


def prevout(index):
    digest = hashlib.sha256(b'Sitoshi R6.5 wire bound' + struct.pack('<I', index)).digest()
    return digest + struct.pack('<I', 0)


def transaction(key, signatures):
    # Project each witness onto just its key slot and signature. Other required
    # authorization and script-path fields can only increase its wire weight.
    inputs = []
    witnesses = []
    for index, signature in enumerate(signatures):
        inputs.append(prevout(index) + field(b'') + b'\xff' * 4)
        key_slot = key if index == 0 else b''
        witnesses.append(compact(2) + field(key_slot) + field(signature))
    version = struct.pack('<I', 2)
    locktime = struct.pack('<I', 0)
    output = struct.pack('<Q', 0) + field(b'')
    body = compact(len(inputs)) + b''.join(inputs) + compact(1) + output
    stripped = version + body + locktime
    wire = version + b'\x00\x01' + body + b''.join(witnesses) + locktime
    return wire, stripped


@contextmanager
def regtest_decoder():
    with tempfile.TemporaryDirectory(prefix='sitoshi-wire-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        options = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        cli = ['bitcoin-cli', *options, '-rpcconnect=127.0.0.1']
        node = subprocess.Popen(['bitcoind', *options, '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        try:
            info = subprocess.check_output([*cli, '-rpcwait', '-rpcwaittimeout=25', 'getnetworkinfo'], text=True, timeout=30)

            def decode(raw):
                result = subprocess.run([*cli, '-stdin', 'decoderawtransaction'], input=raw.hex() + '\ntrue\n', capture_output=True, text=True, timeout=15, check=True)
                return json.loads(result.stdout)

            yield json.loads(info)['subversion'], decode
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def measure(profile, aliases, pk_width, sig_width, floor, decode):
    available = set(oqs.get_enabled_sig_mechanisms())
    mechanism = next((name for name in aliases if name in available), None)
    require(mechanism is not None, 'missing registered liboqs mechanism for ' + profile)
    signatures = []
    with oqs.Signature(mechanism) as signer:
        key = signer.generate_keypair()
        require(len(key) == pk_width, profile + ' key width')
        for index in range(8):
            message = hashlib.sha256(b'field-width fixture/' + profile.encode() + prevout(index)).digest()
            signature = signer.sign(message)
            require(len(signature) == sig_width, profile + ' signature width')
            require(signer.verify(message, signature, key), profile + ' fixture verification')
            signatures.append(signature)

    sizes = {}
    for count in (1, 2, 8):
        wire, stripped = transaction(key, signatures[:count])
        decoded = decode(wire)
        weight = 3 * len(stripped) + len(wire)
        require(decoded['size'] == len(wire) and decoded['weight'] == weight, profile + ' Core size/weight disagreement')
        require(decoded['vsize'] == (weight + 3) // 4, profile + ' Core vsize disagreement')
        require(len(decoded['vin']) == count, profile + ' input count')
        for index, txin in enumerate(decoded['vin']):
            expected = [key.hex() if index == 0 else '', signatures[index].hex()]
            require(txin['txinwitness'] == expected, profile + ' Core witness field disagreement')
        sizes[count] = {'wire_B': len(wire), 'stripped_B': len(stripped), 'core_weight_WU': weight, 'core_vsize': decoded['vsize']}

    # Between one and eight inputs the vin count has constant width. The first
    # disclosure stays in place, so subtraction isolates one reference input.
    marginal = sizes[2]['core_weight_WU'] - sizes[1]['core_weight_WU']
    stripped_input = len(prevout(1)) + len(field(b'')) + 4
    reference_witness = len(compact(2)) + len(field(b'')) + len(field(signatures[1]))
    require(marginal == 4 * stripped_input + reference_witness, profile + ' marginal component sum')
    require(sizes[8]['core_weight_WU'] - sizes[1]['core_weight_WU'] == 7 * marginal, profile + ' eight-input replay')
    # An inline key occupies at least as many bytes as an empty slot. Hence
    # every input in this one-check-per-input family pays at least marginal
    # wire WU. Independently each check must meet the registered R6.5 floor.
    minimum = max(marginal, floor)
    limit = BLOCK_WU // minimum
    require(limit * minimum <= BLOCK_WU < (limit + 1) * minimum, profile + ' integer bound')
    group_minimum = max(sizes[8]['core_weight_WU'], 8 * floor)
    return {
        'profile': profile, 'oqs_mechanism': mechanism, 'fixture_signatures_verified': len(signatures),
        'public_key_B': len(key), 'signature_B': sig_width, 'projected_transactions': sizes,
        'minimum_stripped_input_B': stripped_input, 'projected_reference_witness_B': reference_witness,
        'core_marginal_reference_WU': marginal, 'registered_floor_WU': floor,
        'lower_bound_WU_per_check': minimum, 'floor_only_checks_upper_bound': BLOCK_WU // floor,
        'wire_and_floor_checks_upper_bound': limit,
        'eight_input_tx_lower_bound_WU': group_minimum,
        'checks_upper_bound_if_all_checks_in_complete_eight_input_txs': 8 * (BLOCK_WU // group_minimum),
    }


def main():
    with regtest_decoder() as (core_version, decode):
        rows = [measure(*profile, decode) for profile in PROFILES]
    for row in rows:
        tighter = row['wire_and_floor_checks_upper_bound'] < row['floor_only_checks_upper_bound']
        require(tighter == (row['profile'] == 'SLH-DSA-SHA2-128s'), row['profile'] + ' floor comparison')
    receipt = {
        'benchmark': 'r65_signature_wire_bound', 'bitcoin_core': core_version,
        'liboqs': oqs.oqs_version(), 'python': platform.python_version(), 'block_budget_WU': BLOCK_WU,
        'scope': 'Single-profile blocks with one R6 PQ check per relevant input. Core decodes unsigned-spend projections containing genuine PQ signatures over fixture messages. Upper bounds omit coinbase, block header and other authorization fields. They do not assert that a block at the ceiling is constructible or that Core enforces R6.',
        'rows': rows,
    }
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=OUTPUT.parent, delete=False, encoding='utf-8') as pending:
        pending_path = Path(pending.name)
    try:
        pending_path.write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf-8')
        os.replace(pending_path, OUTPUT)
    finally:
        pending_path.unlink(missing_ok=True)
    for row in rows:
        print(row['profile'], 'reference wire WU', row['core_marginal_reference_WU'], 'floor-only ceiling', row['floor_only_checks_upper_bound'], 'joint ceiling', row['wire_and_floor_checks_upper_bound'])
    print('PASS', OUTPUT)


if __name__ == '__main__':
    main()

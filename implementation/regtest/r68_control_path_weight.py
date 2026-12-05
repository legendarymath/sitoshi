"""Reconcile R6.8 input accounting with Core's decoder and funded BIP341 controls."""
import hashlib
import json
import os
import socket
import struct
import subprocess
import tempfile
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
PROFILES = (
    ('ML-DSA-44', ('ML-DSA-44',), 1312, 2420, 3256, 2589),
    ('Falcon-padded-512', ('Falcon-padded-512',), 897, 666, 1446, 835),
    ('SLH-DSA-SHA2-128s', ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'), 32, 7856, 6721, 8025),
)
P = 2**256 - 2**32 - 977
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
INTERNAL = G[0].to_bytes(32, 'big')
PREIMAGE = hashlib.sha256(b'Sitoshi funded path fixture').digest()
LOCK = b'\xa8\x20' + hashlib.sha256(PREIMAGE).digest() + b'\x87'
SIBLINGS = [hashlib.sha256(f'Sitoshi branch {i}'.encode()).digest() for i in range(128)]
TEST_OUTPUT = (1000, b'\x51\x20' + INTERNAL)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def field(data):
    return compact(len(data)) + data


def tagged(tag, data):
    prefix = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(prefix + prefix + data).digest()


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    m = (3 * x * x * pow(2 * y, -1, P) if a == b else (v - y) * pow(u - x, -1, P)) % P
    z = (m * m - x - u) % P
    return z, (m * (x - z) - y) % P


def funded_path(depth):
    root = tagged('TapLeaf', b'\xc0' + field(LOCK))
    for sibling in SIBLINGS[:depth]:
        root = tagged('TapBranch', b''.join(sorted((root, sibling))))
    tweak = int.from_bytes(tagged('TapTweak', INTERNAL + root), 'big')
    assert tweak < ORDER
    output, base = G, G
    while tweak:
        if tweak & 1:
            output = add(output, base)
        base = add(base, base)
        tweak >>= 1
    x, y = output
    control = bytes([0xc0 | (y & 1)]) + INTERNAL + b''.join(SIBLINGS[:depth])
    return x.to_bytes(32, 'big'), control


def transaction(inputs, output=TEST_OUTPUT):
    base, stacks = bytearray(), bytearray()
    for txid, index, witness in inputs:
        base.extend(bytes.fromhex(txid)[::-1] + struct.pack('<I', index) + b'\x00' + b'\xff' * 4)
        stacks.extend(compact(len(witness)) + b''.join(map(field, witness)))
    sat, script = output
    return (struct.pack('<I', 2) + b'\x00\x01' + compact(len(inputs)) + base + b'\x01' +
            struct.pack('<Q', sat) + field(script) + stacks + bytes(4)).hex()


def cli_for(datadir, port):
    prefix = ['bitcoin-cli', '-regtest', f'-datadir={datadir}', f'-rpcport={port}', '-rpcwait', '-rpcwaittimeout=30']

    def rpc(method, *args):
        result = subprocess.run(prefix + [method] + [str(a) for a in args], capture_output=True, text=True, timeout=45)
        if result.returncode:
            raise RuntimeError(f'{method} failed: {result.stderr.strip()}')
        value = result.stdout.strip()
        try:
            return json.loads(value)
        except ValueError:
            return value
    return rpc


def confirmed_controls(rpc):
    rpc('createwallet', 'depthbench')
    miner = rpc('getnewaddress')
    rpc('generatetoaddress', 101, miner)
    destination = bytes.fromhex(rpc('getaddressinfo', miner)['scriptPubKey'])
    paths, payments = {}, {}
    for depth in (6, 7):
        key, control = funded_path(depth)
        desc = rpc('getdescriptorinfo', f'rawtr({key.hex()})')['descriptor']
        address = rpc('deriveaddresses', desc)[0]
        payments[address] = 0.001
        paths[depth] = (b'\x51\x20' + key, control)
    funding = rpc('sendmany', '', json.dumps(payments))
    rpc('generatetoaddress', 1, miner)
    funded = rpc('decoderawtransaction', rpc('gettransaction', funding)['hex'])
    receipts = []
    for depth, (script, control) in paths.items():
        out, = [o for o in funded['vout'] if o['scriptPubKey']['hex'] == script.hex()]
        assert round(out['value'] * 100_000_000) == 100000
        raw = transaction([(funding, out['n'], [PREIMAGE, LOCK, control])], (98000, destination))
        accepted, = rpc('testmempoolaccept', json.dumps([raw]))
        assert accepted['allowed'], accepted
        txid = rpc('sendrawtransaction', raw)
        decoded = rpc('decoderawtransaction', raw)
        assert decoded['txid'] == txid and decoded['vin'][0]['txinwitness'][-1] == control.hex()
        receipts.append({'depth': depth, 'txid': txid, 'control_B': len(control), 'control_prefix_B': len(compact(len(control))), 'weight_WU': decoded['weight']})
    block, = rpc('generatetoaddress', 1, miner)
    mined = rpc('getblock', block)['tx']
    assert all(row['txid'] in mined for row in receipts)
    assert receipts[1]['weight_WU'] - receipts[0]['weight_WU'] == 34
    return {'funding_txid': funding, 'confirming_block': block, 'spends': receipts}


def profile_run(rpc, ordinal, profile):
    label, names, pk_width, sig_width, floor, turn50 = profile
    enabled = set(oqs.get_enabled_sig_mechanisms())
    mech = next((name for name in names if name in enabled), None)
    if mech is None:
        raise RuntimeError(f'{label} unavailable; wanted one of {names}')
    with oqs.Signature(mech) as signer:
        pk = signer.generate_keypair()
        messages = [f'Sitoshi encoding measurement {i}'.encode() for i in range(2)]
        signatures = [signer.sign(m) for m in messages]
        assert len(pk) == pk_width and all(len(s) == sig_width for s in signatures)
        assert all(signer.verify(m, s, pk) for m, s in zip(messages, signatures))
    alg = bytes([ordinal])
    key_id = tagged('SitoshiPQKey/v0', alg + pk)
    leaf = b'\x21' + alg + key_id + b'\xcc'
    assert len(leaf) == len(LOCK) == 35
    # The PQ byte values are local placeholders. Only serialization is under test.
    prefix = b'\xc2' + INTERNAL
    head = ('11' * 32, 0, [signatures[0], pk, leaf, prefix])
    base = rpc('decoderawtransaction', transaction([head]))

    def marginal(stack):
        extended = rpc('decoderawtransaction', transaction([head, ('22' * 32, 1, stack)]))
        assert extended['vin'][1]['txinwitness'] == [v.hex() for v in stack]
        delta_bytes = extended['size'] - base['size']
        delta_weight = extended['weight'] - base['weight']
        witness_bytes = len(compact(len(stack))) + sum(len(field(v)) for v in stack)
        assert delta_bytes - witness_bytes == 41
        assert delta_weight == 164 + witness_bytes
        return delta_weight

    fields = [signatures[1], b'']
    field_weight = marginal(fields)
    assert field_weight == turn50, (label, field_weight, turn50)
    rows = []
    for depth in range(129):
        control = prefix + b''.join(SIBLINGS[:depth])
        wire = marginal(fields + [leaf, control])
        assert wire - field_weight == len(field(leaf)) + len(field(control))
        if rows:
            assert wire - rows[-1]['wire_WU'] == (34 if depth == 7 else 32)
        rows.append({'depth': depth, 'control_B': len(control), 'control_prefix_B': len(compact(len(control))), 'wire_WU': wire, 'floor_surcharge_WU': max(0, floor - wire), 'charged_WU': max(wire, floor)})
    first_above = next(r['depth'] for r in rows if r['wire_WU'] > floor)
    assert all(r['wire_WU'] <= floor for r in rows[:first_above])
    assert all(r['wire_WU'] > floor for r in rows[first_above:])
    return {'profile': label, 'liboqs_mechanism': mech, 'signature_B': sig_width, 'key_B': pk_width, 'floor_WU': floor, 'field_only_core_delta_WU': field_weight, 'field_only_witness_B': field_weight - 164, 'stripped_input_B': 41, 'leaf_script_B': len(leaf), 'first_depth_wire_strictly_above_floor': first_above, 'depths': rows}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-depth-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = subprocess.Popen(['bitcoind', '-regtest', f'-datadir={datadir}', f'-rpcport={port}', '-server=1', '-listen=0', '-connect=0', '-acceptnonstdtxn=0', '-fallbackfee=0.0002', '-printtoconsole=0'])
        try:
            rpc = cli_for(datadir, port)
            assert rpc('getblockchaininfo')['chain'] == 'regtest'
            version = rpc('getnetworkinfo')['subversion']
            controls = confirmed_controls(rpc)
            profiles = [profile_run(rpc, i, p) for i, p in enumerate(PROFILES, 1)]
        finally:
            node.terminate()
            try:
                node.wait(timeout=25)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()
    receipt = {'bitcoin_core': version, 'funded_bip341_controls': controls, 'r68_model': profiles, 'scope': 'Core confirmed SHA256 preimage tapscript spends. Core decoded the PQ candidates with synthetic prevouts. Liboqs signed fixture messages. The PQ model uses one 35-byte committed-key leaf and one check per input. The first input and all transaction-wide fields stay fixed within each paired measurement. R6.8 charging is applied in Python. Turn 54 used a different framing whose exact composition is unverified.'}
    target = ROOT / 'benchmarks' / 'r68_control_path_weight.json'
    target.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=target.parent, delete=False) as out:
        json.dump(receipt, out, indent=2, allow_nan=False)
        out.write('\n')
    os.replace(out.name, target)
    print('Funded controls:', json.dumps(controls['spends']))
    for p in profiles:
        print(p['profile'], 'field-only input WU', p['field_only_core_delta_WU'], 'first depth above floor', p['first_depth_wire_strictly_above_floor'])
    print('PASS', version, target)


if __name__ == '__main__':
    main()

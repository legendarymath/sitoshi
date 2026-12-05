"""Measure saved receipt verification versus retrieval on one private pruned Core node."""
import base64
import hashlib
import http.client
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal

import oqs


ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks' / 'migration_pruned_receipt_restart.json'
WALLET = 'prune-fixture'
COIN = 100_000_000


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def txid(data):
    return sha(sha(data))[::-1].hex()


class RPCError(Exception):
    def __init__(self, error):
        super().__init__(error['message'])
        self.code = error['code']


@contextmanager
def node(directory, wallet_enabled):
    cookie = directory / 'regtest' / '.cookie'
    with socket.socket() as probe:
        probe.bind(('127.0.0.1', 0))
        port = probe.getsockname()[1]
    binary = shutil.which('bitcoind')
    require(binary, 'bitcoind missing from PATH')
    args = [binary, '-regtest', '-server', '-listen=0', '-connect=0', '-discover=0',
            '-prune=1', '-fastprune=1', '-txindex=0', '-fallbackfee=0.0001',
            '-rpcbind=127.0.0.1', f'-rpcport={port}', f'-datadir={directory}',
            f'-disablewallet={int(not wallet_enabled)}', '-printtoconsole=0']
    process = subprocess.Popen(args, stdin=subprocess.DEVNULL)

    def rpc(method, *params):
        auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
        connection = http.client.HTTPConnection('127.0.0.1', port, timeout=60)
        try:
            connection.request('POST', '/', json.dumps({'id': 1, 'method': method, 'params': params}),
                               {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            response = connection.getresponse()
            reply = json.loads(response.read(), parse_float=Decimal)
            if reply['error'] is not None:
                raise RPCError(reply['error'])
            return reply['result']
        finally:
            connection.close()

    ready = False
    try:
        deadline = time.monotonic() + 40
        while time.monotonic() < deadline:
            if process.poll() is not None:
                raise RuntimeError(f'private bitcoind exited during startup, code {process.returncode}')
            try:
                state = rpc('getblockchaininfo')
                require(state['chain'] == 'regtest' and state['pruned'], 'wrong chain or pruning mode')
                ready = True
                break
            except RPCError as error:
                if error.code != -28:
                    raise
            except (OSError, http.client.HTTPException):
                pass
            time.sleep(0.1)
        require(ready, 'private bitcoind startup timed out')
        yield rpc
    finally:
        if process.poll() is None:
            try:
                if ready:
                    rpc('stop')
                else:
                    process.terminate()
                process.wait(timeout=20)
            except (OSError, RPCError, http.client.HTTPException, subprocess.TimeoutExpired):
                process.kill()
                process.wait()


def compact(number):
    if number < 253:
        return bytes([number])
    return b'\xfd' + struct.pack('<H', number)


def field(data):
    return compact(len(data)) + data


def carrier(payload):
    chunks = [payload[i:i + 64] for i in range(0, len(payload), 64)]
    # Each OP_SHA256 <digest> OP_EQUALVERIFY consumes the next witness item.
    script = b''.join(b'\xa8\x20' + sha(chunk) + b'\x88' for chunk in chunks) + b'\x51'
    return chunks, script, b'\x00\x20' + sha(script)


def transaction(prev_id, vout, amount, spk, witness=None):
    vin = bytes.fromhex(prev_id)[::-1] + struct.pack('<I', vout) + b'\x00' + b'\xff' * 4
    body = b'\x01' + vin + b'\x01' + struct.pack('<Q', amount) + field(spk)
    prefix = struct.pack('<I', 2)
    locktime = bytes(4)
    if witness is None:
        return prefix + body + locktime
    return prefix + b'\x00\x01' + body + compact(len(witness)) + b''.join(map(field, witness)) + locktime


def mine(rpc, address, count=1):
    return rpc('generatetoaddress', count, address)[-1]


def make_fixture(rpc):
    rpc('createwallet', WALLET)
    address = rpc('getnewaddress', '', 'legacy')
    sink = bytes.fromhex(rpc('getaddressinfo', address)['scriptPubKey'])
    mine(rpc, address, 101)
    coin = rpc('listunspent', 101)[0]
    amount = int(coin['amount'] * COIN)
    deposit = sha(b'Sitoshi pruning fixture deposit')
    payment = sha(b'Sitoshi pruning fixture reviewed payment')
    message = b'Sitoshi/pruning/v1\x00' + deposit + payment
    with oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
        sig = signer.sign(message)
    require((len(pk), len(sig)) == (1312, 2420), 'unexpected ML-DSA-44 wire encoding')
    payload = pk + sig
    chunks, script, spk = carrier(payload)
    unsigned = transaction(coin['txid'], coin['vout'], amount - 10000, spk)
    signed = rpc('signrawtransactionwithwallet', unsigned.hex())
    require(signed['complete'], 'funding signature incomplete')
    parent = bytes.fromhex(signed['hex'])
    parent_id = rpc('sendrawtransaction', parent.hex())
    require(txid(parent) == parent_id, 'funding input was not legacy')
    parent_block = mine(rpc, address)
    stripped = transaction(parent_id, 0, amount - 20000, sink)
    raw = transaction(parent_id, 0, amount - 20000, sink, list(reversed(chunks)) + [script])
    admission = rpc('testmempoolaccept', [raw.hex()])[0]
    require(admission['allowed'], f'opening failed mempool admission: {admission}')
    child_id = rpc('sendrawtransaction', raw.hex())
    require(child_id == txid(stripped), 'stripped opening txid mismatch')
    block = mine(rpc, address)
    proof = rpc('gettxoutproof', [child_id], block)
    height = rpc('getblockheader', block)['height']
    return dict(address=address, message=message, pk=pk, payload=payload, parent=parent,
                parent_id=parent_id, parent_block=parent_block, child=stripped, child_id=child_id,
                block=block, height=height, proof=proof, opening_wire_bytes=len(raw))


def verify(rpc, f, payload, proof, cutoff):
    if len(payload) != 3732 or payload[:1312] != f['pk']:
        return False
    with oqs.Signature('ML-DSA-44') as verifier:
        if not verifier.verify(f['message'], payload[1312:], f['pk']):
            return False
    parent = rpc('decoderawtransaction', f['parent'].hex(), False)
    child = rpc('decoderawtransaction', f['child'].hex(), False)
    if len(child['vin']) != 1:
        return False
    prev = child['vin'][0]
    if prev['txid'] != parent['txid'] or prev['vout'] >= len(parent['vout']):
        return False
    if parent['vout'][prev['vout']]['scriptPubKey']['hex'] != carrier(payload)[2].hex():
        return False
    header_hash = txid(bytes.fromhex(proof)[:80])
    header = rpc('getblockheader', header_hash)
    if header['confirmations'] < 1 or header['height'] > cutoff:
        return False
    return rpc('verifytxoutproof', proof) == [child['txid']]


def retrieval(rpc, method, *params):
    try:
        data = bytes.fromhex(rpc(method, *params))
    except RPCError as error:
        return {'available': False, 'rpc_code': error.code, 'message': str(error)}
    return {'available': True, 'bytes': len(data), 'sha256': sha(data).hex()}


def snapshot(rpc, f):
    state = rpc('getblockchaininfo')
    return {
        'tip': state['bestblockhash'], 'tip_height': state['blocks'], 'prune_height': state['pruneheight'],
        'saved_receipt_verified': verify(rpc, f, f['payload'], f['proof'], f['height']),
        'fresh_spender_proof': retrieval(rpc, 'gettxoutproof', [f['child_id']], f['block']),
        'opening_block': retrieval(rpc, 'getblock', f['block'], 0),
        'opening_transaction': retrieval(rpc, 'getrawtransaction', f['child_id'], False, f['block']),
        'funding_transaction': retrieval(rpc, 'getrawtransaction', f['parent_id'], False, f['parent_block'])}


def run(directory):
    with node(directory, True) as rpc:
        core = rpc('getnetworkinfo')['subversion']
        f = make_fixture(rpc)
        rpc('unloadwallet', WALLET)
        h = f['height']
        proof = f['proof']
        payload = f['payload']
        other = rpc('gettxoutproof', [f['parent_id']], f['parent_block'])
        require(not verify(rpc, f, payload, other, h), 'unrelated active proof accepted')
        require(not verify(rpc, f, payload, proof, h - 1), 'late opening accepted')
        changed = payload[:-1] + bytes([payload[-1] ^ 1])
        require(not verify(rpc, f, changed, proof, h), 'changed approval accepted')
        rpc('invalidateblock', f['block'])
        require(not verify(rpc, f, payload, proof, h), 'disconnected receipt accepted')
        rpc('reconsiderblock', f['block'])
        require(verify(rpc, f, payload, proof, h), 'reconnected receipt rejected')
        # Cross the manual-pruning activation height and roll several small block files.
        while rpc('getblockcount') < 1200:
            mine(rpc, f['address'], 128)
        before = snapshot(rpc, f)
        keys = ('fresh_spender_proof', 'opening_block', 'opening_transaction', 'funding_transaction')
        require(before['saved_receipt_verified'] and all(before[k]['available'] for k in keys),
                'pre-pruning control failed')
        require(before['fresh_spender_proof']['sha256'] == sha(bytes.fromhex(proof)).hex(),
                'pre-pruning proof differs from cached proof')
        requested = before['tip_height'] - 300
        returned = rpc('pruneblockchain', requested)
        after = snapshot(rpc, f)
        require(after['prune_height'] > h, 'prune boundary did not pass the opening')
        require(not after['opening_block']['available'] and 'prun' in after['opening_block']['message'].lower(),
                'Core did not confirm pruning of the opening block')
    with node(directory, False) as rpc:
        restarted = snapshot(rpc, f)
    require(before['tip'] == after['tip'] == restarted['tip'], 'active tip changed across comparison')
    require(restarted == after, 'restart changed receipt or retrieval observations')
    # Record either outcome for the research question. The controls above verify the experiment.
    return {'schema': 1, 'core': core, 'source_sha256': sha(Path(__file__).read_bytes()).hex(),
            'opening_block': f['block'], 'opening_height': h, 'funding_txid': f['parent_id'],
            'opening_txid': f['child_id'], 'prune_requested_height': requested, 'prune_rpc_return': returned,
            'fixture_bytes': {'stripped_parent': len(f['parent']), 'stripped_opening': len(f['child']),
                              'spender_proof': len(bytes.fromhex(proof)), 'signed_payload': len(payload),
                              'full_opening': f['opening_wire_bytes']},
            'before_pruning': before, 'after_pruning': after, 'after_restart_wallet_disabled': restarted,
            'controls_passed': ['wrong active proof', 'deadline', 'changed signature', 'disconnect', 'reconnect'],
            'scope': 'One confirmed native P2WSH spend, 64-byte approval chunks, a cached enrolled key and reviewed digest, and a fully validating regtest node. Retrieval uses explicit block hashes with txindex disabled. This fixture tests retention; it does not establish enrollment priority or completeness of competing openings.'}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='sitoshi-pruned-receipt-') as tmp:
        result = run(Path(tmp))
    OUTPUT.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write('\n')
    os.replace(out.name, OUTPUT)
    print(json.dumps(result, sort_keys=True), flush=True)
    print('PASS', OUTPUT.relative_to(ROOT))

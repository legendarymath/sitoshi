"""Check block-specific receipts for the same signed child across a reorg."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError
from urllib.request import Request, urlopen


DATASET = 'benchmarks/sweep_child_receipt_reconfirmation.json'
VERIFY = 'python3 implementation/regtest/sweep_child_receipt_reconfirmation.py --output ' + DATASET


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


class RPCError(Exception):
    def __init__(self, error):
        self.code = error['code']
        super().__init__(error['message'])


class Node:
    def __init__(self, datadir, port):
        self.url = f'http://127.0.0.1:{port}'
        self.cookie = datadir / 'regtest' / '.cookie'

    def call(self, method, *params, wallet=False):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        req = Request(self.url + ('/wallet/bench' if wallet else '/'), data=body,
                      headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=30) as response:
                reply = json.load(response)
        except HTTPError as exc:
            with exc:
                reply = json.load(exc)
        if reply.get('error') is not None:
            raise RPCError(reply['error'])
        return reply['result']

    def address(self):
        return self.call('getnewaddress', '', 'bech32m', wallet=True)


def start_node(datadir, log):
    binary = shutil.which('bitcoind')
    require(binary, 'bitcoind missing from RunPod PATH')
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    node = Node(datadir, port)
    cmd = [binary, '-regtest', '-server=1', '-listen=0', '-listenonion=0', '-discover=0',
           '-dnsseed=0', '-txindex=0', '-prune=0', '-fallbackfee=0.0002', '-printtoconsole=1',
           f'-datadir={datadir}', f'-rpcport={port}', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1']
    process = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT)
    return node, process


def await_ready(node, process):
    deadline = time.monotonic() + 45
    while time.monotonic() < deadline:
        require(process.poll() is None, 'bitcoind exited during startup')
        try:
            info = node.call('getblockchaininfo')
        except (OSError, RPCError):
            time.sleep(0.1)
            continue
        require(info['chain'] == 'regtest' and not info['pruned'], 'unexpected node configuration')
        return
    raise RuntimeError('regtest RPC startup timed out')


def make_child(node):
    node.call('createwallet', 'bench')
    miner = node.address()
    node.call('generatetoaddress', 101, miner)
    deposit = node.address()
    parent = node.call('sendtoaddress', deposit, 1, wallet=True)
    node.call('generateblock', miner, [parent])
    parent_hex = node.call('gettransaction', parent, wallet=True)['hex']
    outputs = node.call('decoderawtransaction', parent_hex)['vout']
    matches = [out for out in outputs if out['scriptPubKey'].get('address') == deposit]
    require(len(matches) == 1 and matches[0]['value'] == 1, 'missing unique one-BTC funding output')
    unsigned = node.call('createrawtransaction', [{'txid': parent, 'vout': matches[0]['n']}],
                         [{node.address(): 0.9999}])
    signed = node.call('signrawtransactionwithwallet', unsigned, wallet=True)
    require(signed['complete'], 'child signature incomplete')
    child = node.call('decoderawtransaction', signed['hex'])
    require(len(child['vin']) == 1 and len(child['vin'][0]['txinwitness']) == 1,
            'expected a signed single-input Taproot child')
    return signed['hex'], child['txid'], child['hash']


def observe(node, txid, wtxid, raw, block, proof, expected_active):
    tx = node.call('getrawtransaction', txid, 1, block)
    header = node.call('getblockheader', block)
    require(tx['txid'] == txid and tx['hash'] == wtxid and tx['hex'] == raw,
            'block-qualified lookup returned different signed bytes')
    require(tx['blockhash'] == block and tx['in_active_chain'] is expected_active,
            'qualified lookup active-chain flag mismatch')
    confirmations = header['confirmations']
    require(confirmations > 0 if expected_active else confirmations == -1,
            'header chain status mismatch')
    try:
        included = node.call('verifytxoutproof', proof)
        proof_result = {'txids': included, 'rpc_code': None}
    except RPCError as exc:
        proof_result = {'txids': [], 'rpc_code': exc.code, 'message': str(exc)}
    if expected_active:
        require(proof_result['rpc_code'] is None and proof_result['txids'] == [txid],
                'active receipt failed inclusion verification')
    else:
        require(proof_result['rpc_code'] == -5, 'expected inactive-block proof rejection')
    return {'block': block, 'height': header['height'], 'confirmations': confirmations,
            'in_active_chain': tx['in_active_chain'], 'signed_bytes_match': True,
            'proof_bytes': len(bytes.fromhex(proof)),
            'proof_sha256': hashlib.sha256(bytes.fromhex(proof)).hexdigest(),
            'verifytxoutproof': proof_result}


def benchmark(node):
    version = node.call('getnetworkinfo')
    require(280000 <= version['version'] < 290000, 'fixture targets Bitcoin Core 28.x')
    raw, txid, wtxid = make_child(node)
    common = node.call('getbestblockhash')
    old = node.call('generateblock', node.address(), [raw])['hash']
    old_proof = node.call('gettxoutproof', [txid], old)
    first = observe(node, txid, wtxid, raw, old, old_proof, True)

    node.call('invalidateblock', old)
    require(node.call('getbestblockhash') == common, 'disconnect did not restore common tip')
    empty = node.call('generateblock', node.address(), [])['hash']
    alternative = node.call('getblock', empty, 1)
    require(alternative['previousblockhash'] == common and alternative['height'] == first['height']
            and len(alternative['tx']) == 1, 'replacement block must contain only its coinbase')
    disconnected = observe(node, txid, wtxid, raw, old, old_proof, False)

    new = node.call('generateblock', node.address(), [raw])['hash']
    new_proof = node.call('gettxoutproof', [txid], new)
    require(old_proof != new_proof and node.call('getblockheader', new)['previousblockhash'] == empty,
            'expected distinct confirming blocks and proofs')
    tip = node.call('getbestblockhash')
    require(tip == new, 'unexpected reconfirmation tip')
    old_again = observe(node, txid, wtxid, raw, old, old_proof, False)
    current = observe(node, txid, wtxid, raw, new, new_proof, True)
    require(node.call('getbestblockhash') == tip, 'tip moved during paired receipt comparison')
    return {'schema': 'sitoshi/sweep-child-reconfirmation/1', 'result': 'PASS',
            'core': version['subversion'], 'core_version': version['version'], 'txindex': False,
            'txid': txid, 'wtxid': wtxid, 'signed_child_bytes': len(bytes.fromhex(raw)),
            'common_tip': common, 'alternative_empty_block': empty,
            'first_confirmation': first, 'after_disconnect': disconnected,
            'after_reconfirmation': {'tip': tip, 'archived_receipt': old_again, 'new_receipt': current},
            'scope': 'One wallet-signed Taproot child on an isolated unpruned node. The inclusion proof covers the txid. Exact witness bytes are checked separately against the saved transaction using the trusted node. This tests receipt validity across a disconnect; journal retention duration is outside the fixture.',
            'verify_cmd': VERIFY}


def run():
    with tempfile.TemporaryDirectory(prefix='sitoshi-child-reconfirmation-') as tmp:
        datadir = Path(tmp)
        log_path = datadir / 'console.log'
        with log_path.open('wb') as log:
            node, process = start_node(datadir, log)
            try:
                await_ready(node, process)
                return benchmark(node)
            except Exception as exc:
                with log_path.open('rb') as reader:
                    reader.seek(max(0, log_path.stat().st_size - 2500))
                    tail = reader.read().decode(errors='replace')
                raise RuntimeError(f'{exc}\nPrivate regtest log tail:\n{tail}') from exc
            finally:
                if process.poll() is None:
                    process.terminate()
                    try:
                        process.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait()


def write_dataset(path, result):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=path.parent,
                                     delete=False) as output:
        temporary = Path(output.name)
        try:
            json.dump(result, output, indent=2, sort_keys=True)
            output.write('\n')
            output.flush()
            os.fsync(output.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = run()
    if args.output:
        write_dataset(args.output, result)
    print(json.dumps(result, sort_keys=True))

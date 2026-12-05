"""Measure exact-witness retrieval after a different valid witness confirms on Core regtest."""

import base64
import hashlib
import http.client
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = 'benchmarks/hybrid_wallet_mined_witness_retrieval.json'
VERIFY = 'python3 implementation/regtest/hybrid_wallet_mined_witness_retrieval.py'
WALLET = 'receipt'
PROFILE = 'ML-DSA-44'


def require(condition, message):
    if not condition:
        raise AssertionError(message)


class RpcError(RuntimeError):
    pass


class Node:
    def __init__(self, datadir):
        self.datadir = Path(datadir)
        with socket.socket() as port_socket:
            port_socket.bind(('127.0.0.1', 0))
            self.port = port_socket.getsockname()[1]
        binary = shutil.which('bitcoind')
        if not binary:
            raise FileNotFoundError('bitcoind must be on PATH')
        self.proc = subprocess.Popen([
            binary, '-regtest', '-server=1', '-listen=0', '-networkactive=0',
            '-printtoconsole=0', '-txindex=1', '-fallbackfee=0.0002',
            '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1',
            f'-datadir={self.datadir}', f'-rpcport={self.port}',
        ], stdin=subprocess.DEVNULL)

    def call(self, method, *params, wallet=False):
        cookie = (self.datadir / 'regtest' / '.cookie').read_bytes().strip()
        auth = base64.b64encode(cookie).decode('ascii')
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params})
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=60)
        try:
            conn.request('POST', '/wallet/' + WALLET if wallet else '/', body,
                         {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            response = conn.getresponse()
            reply = json.loads(response.read())
        finally:
            conn.close()
        if reply['error'] is not None:
            raise RpcError(f'{method}: {reply["error"]}')
        return reply['result']

    def ready(self):
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            if self.proc.poll() is not None:
                raise RuntimeError(f'bitcoind exited at startup: {self.proc.returncode}')
            try:
                return self.call('getnetworkinfo')['subversion']
            except (OSError, RpcError, http.client.HTTPException):
                time.sleep(0.1)
        raise TimeoutError('regtest RPC startup')

    def wait_for_index(self, blockhash):
        height = self.call('getblockheader', blockhash)['height']
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            index = self.call('getindexinfo', 'txindex').get('txindex', {})
            if index.get('synced') and index.get('best_block_height', -1) >= height:
                return
            time.sleep(0.05)
        raise TimeoutError('transaction index did not reach the fixture block')

    def close(self):
        if self.proc.poll() is not None:
            return
        try:
            self.call('stop')
        except (OSError, RpcError, http.client.HTTPException):
            self.proc.terminate()
        try:
            self.proc.wait(timeout=20)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()


def approval_message(raw):
    # The domain belongs to this retrieval experiment. It commits to every signed byte.
    return hashlib.sha256(b'Sitoshi/witness-retrieval-test/v1\x00' + bytes.fromhex(raw)).digest()


def fund_cases(node, miner):
    addresses = [node.call('getnewaddress', '', 'bech32m', wallet=True) for _ in range(2)]
    funding = node.call('sendmany', '', {addr: '0.01000000' for addr in addresses}, wallet=True)
    block = node.call('generatetoaddress', 1, miner)[0]
    outputs = node.call('getrawtransaction', funding, True, block)['vout']
    outpoints = []
    for address in addresses:
        matches = [out['n'] for out in outputs if out['scriptPubKey'].get('address') == address]
        require(len(matches) == 1, 'funding output must be unique')
        outpoints.append({'txid': funding, 'vout': matches[0]})
    return outpoints


def run_case(node, signer, pubkey, prevout, miner, reviewed_mode, mined_mode):
    destination = node.call('getnewaddress', '', 'bech32m', wallet=True)
    body = node.call('createrawtransaction', [prevout], [{destination: '0.00990000'}])
    stripped_bytes = bytes.fromhex(body)
    txid = hashlib.sha256(hashlib.sha256(stripped_bytes).digest()).digest()[::-1].hex()
    raw = {}
    wtxid = {}
    for mode in (reviewed_mode, mined_mode):
        signed = node.call('signrawtransactionwithwallet', body, [], mode, wallet=True)
        require(signed['complete'], f'incomplete signing for {mode}')
        raw[mode] = signed['hex']
        decoded = node.call('decoderawtransaction', raw[mode])
        require(decoded['txid'] == txid, 'signed version changed the stripped transaction')
        wtxid[mode] = decoded['hash']
        admission = node.call('testmempoolaccept', [raw[mode]])[0]
        require(admission['allowed'] and admission['wtxid'] == wtxid[mode], str(admission))
    require(wtxid[reviewed_mode] != wtxid[mined_mode], 'expected two distinct signed versions')
    approved = raw[reviewed_mode]
    mined = raw[mined_mode]
    signature = signer.sign(approval_message(approved))
    require(signer.verify(approval_message(approved), signature, pubkey), 'saved archive failed verification')
    require(not signer.verify(approval_message(mined), signature, pubkey), 'approval accepted another witness')

    require(node.call('sendrawtransaction', approved) == txid, 'unexpected submitted txid')
    entry = node.call('getmempoolentry', txid)
    require(entry['wtxid'] == wtxid[reviewed_mode], 'wrong witness in mempool before mining')
    before = node.call('gettransaction', txid, wallet=True)
    require(before['confirmations'] == 0 and before['hex'] == approved, 'wallet did not record submitted bytes')

    block = node.call('generateblock', miner, [mined])['hash']
    require(node.call('getbestblockhash') == block, 'fixture block did not become active')
    included = node.call('getblock', block, 2)['tx']
    require(len(included) == 2 and included[1]['txid'] == txid and included[1]['hash'] == wtxid[mined_mode],
            'decoded block must contain the explicitly selected witness')
    require(txid not in node.call('getrawmempool'), 'confirmed payment still in mempool')
    node.wait_for_index(block)
    block_copy = node.call('getrawtransaction', txid, False, block)
    index_copy = node.call('getrawtransaction', txid)
    require(block_copy == mined and index_copy == mined, 'block or index disagrees with mined bytes')
    wallet_live = node.call('gettransaction', txid, wallet=True)
    node.call('unloadwallet', WALLET)
    node.call('loadwallet', WALLET)
    wallet_reloaded = node.call('gettransaction', txid, wallet=True)
    for record in (wallet_live, wallet_reloaded):
        require(record['confirmations'] == 1 and record['blockhash'] == block, 'wallet confirmation mismatch')

    sources = {'block_hash_lookup': block_copy, 'txindex_lookup': index_copy,
               'wallet_live': wallet_live['hex'], 'wallet_reloaded': wallet_reloaded['hex']}
    observations = {}
    for source, candidate in sources.items():
        require(candidate in (approved, mined), f'unexpected third serialization at {source}')
        mode = reviewed_mode if candidate == approved else mined_mode
        valid = bool(signer.verify(approval_message(candidate), signature, pubkey))
        require(valid == (candidate == approved), f'approval disagrees with byte comparison at {source}')
        observations[source] = {'mode': mode, 'wtxid': wtxid[mode], 'raw_bytes': len(candidate) // 2,
                                'matches_mined_bytes': candidate == mined, 'saved_approval_verifies': valid}
    return {'txid': txid, 'blockhash': block, 'mempool_mode': reviewed_mode, 'mined_mode': mined_mode,
            'wtxid_by_mode': wtxid, 'stripped_bytes': len(stripped_bytes), 'approval_bytes': len(signature),
            'archive_positive_control': True, 'mined_alternate_rejected_by_approval': True,
            'retrieval': observations}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-witness-retrieval-') as datadir:
        node = Node(datadir)
        try:
            core = node.ready()
            node.call('createwallet', WALLET)
            miner = node.call('getnewaddress', '', 'bech32m', wallet=True)
            node.call('generatetoaddress', 101, miner)
            coins = fund_cases(node, miner)
            with oqs.Signature(PROFILE) as signer:
                pubkey = signer.generate_keypair()
                cases = [run_case(node, signer, pubkey, coin, miner, first, second)
                         for coin, (first, second) in zip(coins, [('DEFAULT', 'ALL'), ('ALL', 'DEFAULT')], strict=True)]
        finally:
            node.close()
    result = {'result': 'PASS', 'core': core, 'approval_profile': PROFILE, 'cases': cases,
              'scope': 'Two native Taproot payments on private regtest. ML-DSA approvals are detached and verified by the harness. Wallet observations apply to the reported Core version. The experiment tests funding-body and witness identity only.',
              'dataset': DATASET, 'verify_cmd': VERIFY}
    path = ROOT / DATASET
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=path.parent, delete=False) as stream:
        staged = Path(stream.name)
        try:
            json.dump(result, stream, indent=2, sort_keys=True, allow_nan=False)
            stream.write('\n')
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        os.replace(staged, path)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()

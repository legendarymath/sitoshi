"""Measure funding-body reuse across wallet roles using confirmed Taproot spends.

C funds A. A creates one deposit and funds B, which creates another deposit.
The deposit funding receipts contain A and B. Their parent receipts contain C
and A. Core checks two signed versions of A before either enters the mempool.
Only the DEFAULT version is mined. All inputs spend native Taproot outputs, so
the unsigned templates have exactly the stripped bytes of the signed spends.
This fixture measures wallet receipts. It does not run the R9 signer gate.
"""
import hashlib
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import subprocess
import tempfile
import time
from base64 import b64encode
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def bitcoin_id(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()[::-1].hex()


def executable():
    configured = os.environ.get('BITCOIND') or 'bitcoind'
    found = shutil.which(configured)
    if found:
        return found
    for root in ('/workspace/sitoshi', '/opt', '/usr/local', '/tmp'):
        for pattern in ('bin/bitcoind', 'bitcoin*/bin/bitcoind', 'tools/bitcoin*/bin/bitcoind'):
            for candidate in sorted(Path(root).glob(pattern)):
                if candidate.is_file() and os.access(candidate, os.X_OK):
                    return str(candidate)
    raise RuntimeError('Set BITCOIND to the Bitcoin Core daemon executable')


class Node:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        password = secrets.token_hex(24)
        self.url = f'http://127.0.0.1:{port}'
        self.auth = 'Basic ' + b64encode(('surveyor:' + password).encode()).decode()
        self.process = subprocess.Popen([
            executable(), '-regtest', '-server=1', '-listen=0', '-connect=0',
            '-discover=0', '-printtoconsole=0', '-fallbackfee=0.0002',
            f'-datadir={directory}', f'-rpcport={port}', '-rpcuser=surveyor',
            f'-rpcpassword={password}'], stdout=subprocess.DEVNULL)

    def call(self, method, *params, wallet=False):
        body = json.dumps({'jsonrpc': '1.0', 'id': 'receipt', 'method': method,
                           'params': params}).encode()
        req = Request(self.url + ('/wallet/receipt' if wallet else '/'), data=body,
                      headers={'Authorization': self.auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=40) as response:
                reply = json.load(response)
        except HTTPError as error:
            raise RuntimeError(f'{method} RPC: {error.read().decode()}') from error
        if reply['error'] is not None:
            raise RuntimeError(f'{method} RPC: {reply["error"]}')
        return reply['result']

    def ready(self):
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            if self.process.poll() is not None:
                raise RuntimeError(f'bitcoind exited with {self.process.returncode}')
            try:
                info = self.call('getblockchaininfo')
            except (URLError, OSError, RuntimeError):
                time.sleep(0.15)
                continue
            require(info['chain'] == 'regtest', 'expected a private regtest node')
            return
        raise TimeoutError('private regtest RPC did not become ready')

    def close(self):
        if self.process.poll() is None:
            try:
                self.call('stop')
            except (OSError, URLError, RuntimeError):
                self.process.terminate()
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def experiment(node):
    rpc = node.call
    rpc('createwallet', 'receipt')

    def address():
        return rpc('getnewaddress', '', 'bech32m', wallet=True)

    def template(txid, vout, amounts):
        outputs = [{address(): amount} for amount in amounts]
        return rpc('createrawtransaction', [{'txid': txid, 'vout': vout}], outputs)

    def sign(unsigned, mode):
        signed = rpc('signrawtransactionwithwallet', unsigned, [], mode, wallet=True)
        require(signed['complete'], f'incomplete {mode} signature')
        raw = bytes.fromhex(signed['hex'])
        stripped = bytes.fromhex(unsigned)
        decoded = rpc('decoderawtransaction', signed['hex'])
        require(bitcoin_id(stripped) == decoded['txid'], 'template differs from stripped spend')
        require(bitcoin_id(raw) == decoded['hash'], 'full witness ID mismatch')
        require(decoded['weight'] == 3 * len(stripped) + len(raw), 'Core weight mismatch')
        return {'wire': raw, 'base': stripped, 'tx': decoded}

    def submit(row):
        require(rpc('sendrawtransaction', row['wire'].hex()) == row['tx']['txid'], 'broadcast txid')

    mine_to = address()
    rpc('generatetoaddress', 101, mine_to)
    coin = next(u for u in rpc('listunspent', 101, 9999999, [mine_to], wallet=True)
                if u['spendable'] and u['amount'] == 50)
    c = sign(template(coin['txid'], coin['vout'], ['49.99990000']), 'DEFAULT')
    submit(c)
    unsigned_a = template(c['tx']['txid'], 0, ['20.00000000', '29.99980000'])
    a = sign(unsigned_a, 'DEFAULT')
    alternate = sign(unsigned_a, 'ALL')
    require(a['tx']['txid'] == alternate['tx']['txid'], 'funding txid changed')
    require(a['tx']['hash'] != alternate['tx']['hash'], 'missing witness distinction')
    for row, width in ((a, 64), (alternate, 65)):
        witness = row['tx']['vin'][0]['txinwitness']
        require(len(witness) == 1 and len(bytes.fromhex(witness[0])) == width, 'key-path width')
        admission = rpc('testmempoolaccept', [row['wire'].hex()])[0]
        require(admission.get('allowed') is True, f'Core refused funding variant: {admission}')
    submit(a)
    b = sign(template(a['tx']['txid'], 1, ['29.99970000']), 'DEFAULT')
    submit(b)
    block = rpc('generatetoaddress', 1, mine_to)[0]
    for row in (c, a, b):
        mined = rpc('getrawtransaction', row['tx']['txid'], True, block)
        require(bytes.fromhex(mined['hex']) == row['wire'], 'mined serialization differs')
        require(mined['hash'] == row['tx']['hash'], 'mined witness identity differs')
    child_input = b['tx']['vin'][0]
    require((child_input['txid'], child_input['vout']) == (alternate['tx']['txid'], 1),
            'alternate receipt does not identify the mined child prevout')
    require(alternate['tx']['hash'] != rpc('getrawtransaction', child_input['txid'], True, block)['hash'],
            'alternate receipt unexpectedly identifies the mined witness')

    # The second role deliberately supplies the other Core-admissible receipt.
    funding, parents = (a, b), (c, alternate)
    receipts = funding + parents
    per_role = sum(len(row['base']) for row in receipts)
    distinct = sum(map(len, {row['base'] for row in receipts}))
    require(per_role - distinct == len(a['base']), 'overlap must be precisely funding body A')
    require(len({row['wire'] for row in receipts}) == len(receipts), 'unexpected exact-wire reuse')
    return {'result': 'PASS', 'core': rpc('getnetworkinfo')['subversion'],
            'admissible_funding_encodings': 2, 'confirmed_transactions_checked': 3,
            'per_role_stripped_bytes': per_role, 'distinct_stripped_bytes': distinct,
            'reusable_stripped_funding_bytes': per_role - distinct,
            'funding_default_wire_bytes': len(a['wire']), 'funding_all_wire_bytes': len(alternate['wire']),
            'funding_txid': a['tx']['txid'], 'mined_wtxid': a['tx']['hash'],
            'alternate_wtxid': alternate['tx']['hash'], 'confirmation_block': block,
            'scope': 'Taproot wallet receipt identity and transport. The S23-c signer freeze requires its own replay.'}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='surveyor-funding-') as directory:
        node = Node(directory)
        try:
            node.ready()
            print(json.dumps(experiment(node), sort_keys=True))
        finally:
            node.close()

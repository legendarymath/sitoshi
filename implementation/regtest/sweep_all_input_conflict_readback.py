"""Read direct conflicts for every input of a signed sweep on isolated Core 28 regtest."""
import json
import os
import secrets
import shutil
import socket
import subprocess
import tempfile
import time
from base64 import b64encode
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_all_input_conflict_readback.json'
VERIFY = 'python3 implementation/regtest/sweep_all_input_conflict_readback.py'
COIN = 100_000_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


class RpcError(Exception):
    def __init__(self, error):
        super().__init__(error['message'])
        self.code = error['code']


class Rpc:
    def __init__(self, port, password):
        self.url = f'http://127.0.0.1:{port}'
        self.auth = 'Basic ' + b64encode(f'bench:{password}'.encode()).decode()

    def call(self, method, *params, wallet=False):
        url = self.url + ('/wallet/bench' if wallet else '/')
        body = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': params}).encode()
        request = Request(url, body, {'Authorization': self.auth, 'Content-Type': 'application/json'})
        try:
            response = urlopen(request, timeout=60)
        except HTTPError as error:
            response = error
        with response:
            reply = json.load(response, parse_float=Decimal)
        if reply['error'] is not None:
            raise RpcError(reply['error'])
        return reply['result']


def outpoint(row):
    return row['txid'], row['vout']


def sign_payment(rpc, coins, fee_sat):
    inputs = [{'txid': coin['txid'], 'vout': coin['vout'], 'sequence': 4294967293} for coin in coins]
    total_sat = sum(int(coin['amount'] * COIN) for coin in coins)
    address = rpc.call('getnewaddress', '', 'bech32m', wallet=True)
    amount = format(Decimal(total_sat - fee_sat) / COIN, '.8f')
    raw = rpc.call('createrawtransaction', inputs, [{address: amount}])
    signed = rpc.call('signrawtransactionwithwallet', raw, wallet=True)
    require(signed['complete'], 'Wallet did not finish signing the payment')
    decoded = rpc.call('decoderawtransaction', signed['hex'])
    require([outpoint(v) for v in decoded['vin']] == [outpoint(v) for v in inputs], 'Signed inputs changed')
    return signed['hex'], decoded


def observe(rpc, probe_inputs, original_id):
    try:
        entry = rpc.call('getmempoolentry', original_id)
        descendant_count = entry['descendantcount']
    except RpcError as error:
        if error.code != -5:
            raise
        descendant_count = None
    rows = rpc.call('gettxspendingprevout', probe_inputs)
    by_outpoint = {outpoint(row): row.get('spendingtxid') for row in rows}
    keys = [outpoint(item) for item in probe_inputs]
    require(len(rows) == len(keys) and set(by_outpoint) == set(keys), 'Incomplete or duplicate RPC input coverage')
    spenders = [by_outpoint[key] for key in keys]
    # The chain view separates a mined input from one still available after the mempool clears.
    chain_unspent = [rpc.call('gettxout', txid, index, False) is not None for txid, index in keys]
    return {'original_descendantcount_including_self': descendant_count, 'spending_txid_by_input': spenders,
            'distinct_mempool_spenders': sorted({txid for txid in spenders if txid is not None}),
            'chain_unspent_by_input': chain_unspent}


def run_fixture(rpc):
    network = rpc.call('getnetworkinfo')
    require(network['version'] == 280000, f"Fixture requires Core 28.0, found {network['subversion']}")
    require(rpc.call('getblockchaininfo')['chain'] == 'regtest', 'Expected regtest')
    rpc.call('createwallet', 'bench')
    miner = rpc.call('getnewaddress', '', 'bech32m', wallet=True)
    rpc.call('generatetoaddress', 110, miner)
    coins = sorted(rpc.call('listunspent', 101, wallet=True), key=outpoint)[:7]
    require(len(coins) == 7 and len({outpoint(c) for c in coins}) == 7, 'Need seven distinct mature coins')
    original_hex, original = sign_payment(rpc, coins[:2], 2000)
    candidate_hex, candidate = sign_payment(rpc, coins[:6], 12000)
    second_hex, second = sign_payment(rpc, coins[4:5], 2000)
    unrelated_hex, unrelated = sign_payment(rpc, coins[6:], 2000)
    inputs = [{'txid': v['txid'], 'vout': v['vout']} for v in candidate['vin']]
    original_id, second_id = original['txid'], second['txid']
    require(len({original_id, second_id, unrelated['txid'], candidate['txid']}) == 4, 'Need four distinct transactions')
    require(rpc.call('testmempoolaccept', [candidate_hex])[0]['allowed'], 'Signed candidate failed initial preflight')
    empty = [None] * len(inputs)
    available = [True] * len(inputs)
    parent_only = [original_id, original_id, None, None, None, None]
    two_payments = [original_id, original_id, None, None, second_id, None]
    snapshots = []

    def check(stage, descendants, spenders, unspent):
        row = observe(rpc, inputs, original_id)
        require(row['original_descendantcount_including_self'] == descendants, f'{stage}: original entry differs')
        require(row['spending_txid_by_input'] == spenders, f'{stage}: incorrect input-to-spender mapping')
        require(row['chain_unspent_by_input'] == unspent, f'{stage}: incorrect confirmed UTXO view')
        snapshots.append({'stage': stage, **row})

    check('before_broadcast', None, empty, available)
    require(rpc.call('sendrawtransaction', original_hex) == original_id, 'Original txid mismatch')
    check('original_only', 1, parent_only, available)
    require(rpc.call('sendrawtransaction', unrelated_hex) == unrelated['txid'], 'Unrelated txid mismatch')
    check('unrelated_payment_added', 1, parent_only, available)
    require(rpc.call('sendrawtransaction', second_hex) == second_id, 'Second payment txid mismatch')
    check('added_input_spent_by_second_payment', 1, two_payments, available)
    block_hash = rpc.call('generatetoaddress', 1, miner)[0]
    mined = set(rpc.call('getblock', block_hash, 1)['tx'])
    require({original_id, second_id, unrelated['txid']} <= mined and candidate['txid'] not in mined, 'Unexpected block contents')
    check('after_confirmation', None, empty, [False, False, True, True, False, True])
    return {'result': 'PASS', 'core': network['subversion'], 'verify_cmd': VERIFY,
            'scope': 'One isolated peer with a quiescent mempool during each read. Separate RPC calls do not form an atomic snapshot. This test measures input coverage only.',
            'candidate_txid': candidate['txid'], 'candidate_vsize': candidate['vsize'], 'ordered_candidate_inputs': inputs,
            'original_txid': original_id, 'second_payment_txid': second_id, 'unrelated_txid': unrelated['txid'],
            'confirming_block': block_hash, 'snapshots': snapshots}


def main():
    binary = shutil.which('bitcoind')
    require(binary is not None, 'bitcoind must be on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-all-inputs-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        password = secrets.token_hex(24)
        rpc = Rpc(port, password)
        args = [binary, '-regtest', f'-datadir={datadir}', '-server=1', '-listen=0', '-networkactive=0',
                '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}', '-rpcuser=bench',
                f'-rpcpassword={password}', '-printtoconsole=0']
        node = subprocess.Popen(args)
        try:
            for _ in range(300):
                require(node.poll() is None, 'Isolated bitcoind exited during startup')
                try:
                    rpc.call('getblockcount')
                    break
                except URLError:
                    pass
                except RpcError as error:
                    if error.code != -28:
                        raise
                time.sleep(0.1)
            else:
                raise TimeoutError('Core RPC did not become ready')
            result = run_fixture(rpc)
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as output:
        json.dump(result, output, indent=2)
        output.write('\n')
    os.replace(output.name, DATASET)
    print(json.dumps({'result': result['result'], 'core': result['core'], 'dataset': str(DATASET.relative_to(ROOT)),
                      'candidate_vsize': result['candidate_vsize'], 'snapshots': [
                          {'stage': row['stage'], 'original_descendantcount': row['original_descendantcount_including_self'],
                           'distinct_mempool_spenders': len(row['distinct_mempool_spenders']),
                           'chain_unspent_inputs': sum(row['chain_unspent_by_input'])} for row in result['snapshots']]}))


if __name__ == '__main__':
    main()

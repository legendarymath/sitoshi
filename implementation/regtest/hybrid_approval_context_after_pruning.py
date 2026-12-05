"""Measure block-qualified approval-context recovery across manual Core pruning."""
import argparse
import base64
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener


VERIFY = 'python3 implementation/regtest/hybrid_approval_context_after_pruning.py --output benchmarks/hybrid_approval_context_after_pruning.json'
WALLET = 'prune-study'
COIN = Decimal(100_000_000)


def require(condition, message):
    if not condition:
        raise ValueError(message)


class RpcError(Exception):
    def __init__(self, error):
        self.code = error['code']
        super().__init__(error['message'])


class Node:
    def __init__(self, directory, port):
        self.cookie = directory / 'regtest' / '.cookie'
        self.url = f'http://127.0.0.1:{port}'
        self.http = build_opener(ProxyHandler({}))

    def request(self, method, *params, wallet=False):
        credentials = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        data = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': params}).encode()
        endpoint = self.url + (f'/wallet/{WALLET}' if wallet else '/')
        req = Request(endpoint, data, {'Authorization': 'Basic ' + credentials, 'Content-Type': 'application/json'})
        try:
            with self.http.open(req, timeout=90) as reply:
                body = reply.read()
        except HTTPError as exc:
            with exc:
                body = exc.read()
        response = json.loads(body, parse_float=Decimal)
        if response['error'] is not None:
            raise RpcError(response['error'])
        return response['result'], len(body)

    def call(self, method, *params, wallet=False):
        return self.request(method, *params, wallet=wallet)[0]


def measure_lookup(node, txid, block):
    try:
        tx, size = node.request('getrawtransaction', txid, 2, block)
    except RpcError as exc:
        message = str(exc).lower()
        require('prun' in message or 'block not available' in message, f'unexpected lookup error: {exc.code} {exc}')
        return None, {'available': False, 'rpc_code': exc.code, 'message': str(exc)}
    require(tx['txid'] == txid and tx['blockhash'] == block and tx['in_active_chain'], 'wrong transaction or branch')
    return tx, {'available': True, 'response_body_bytes': size}


def fixture(node):
    node.call('createwallet', WALLET)
    miner = node.call('getnewaddress', '', 'bech32', wallet=True)
    deposit = node.call('getnewaddress', '', 'bech32m', wallet=True)
    destination = node.call('getnewaddress', '', 'bech32m', wallet=True)
    node.call('generatetoaddress', 101, miner)
    funding_id = node.call('sendtoaddress', deposit, '0.01500037', wallet=True)
    funding_block, = node.call('generatetoaddress', 1, miner)
    script = node.call('validateaddress', deposit)['scriptPubKey']
    funding = node.call('getrawtransaction', funding_id, 1, funding_block)
    output, = [v for v in funding['vout'] if v['scriptPubKey']['hex'] == script]
    require(output['value'] * COIN == 1_500_037, 'unexpected deposit amount')
    # Space the transactions far enough apart to occupy different fast-prune files.
    # Mine the filler blocks to a script outside the wallet.
    node.call('generatetodescriptor', 800, 'raw(51)')
    unsigned = node.call('createrawtransaction', [{'txid': funding_id, 'vout': output['n']}], [{destination: '0.01499037'}])
    signed = node.call('signrawtransactionwithwallet', unsigned, wallet=True)
    require(signed['complete'], 'wallet did not finish signing')
    reference = node.call('decoderawtransaction', signed['hex'])
    witness = reference['vin'][0]['txinwitness']
    require(len(witness) == 1 and len(bytes.fromhex(witness[0])) == 64, 'expected Taproot key-path signature')
    payment_id = node.call('sendrawtransaction', signed['hex'])
    require(payment_id == reference['txid'], 'broadcast transaction differs from reference')
    payment_block, = node.call('generatetoaddress', 1, miner)
    node.call('unloadwallet', WALLET)
    node.call('generatetodescriptor', 800, 'raw(51)')
    transactions = {'funding': (funding_id, funding_block), 'payment': (payment_id, payment_block)}
    expected = {'funding_txid': funding_id, 'vout': output['n'], 'amount_sat': 1_500_037, 'script': script,
                'witness': witness, 'payment_wtxid': reference['hash']}
    return transactions, expected


def snapshot(node, transactions, proofs, expected, availability, tip):
    info = node.call('getblockchaininfo')
    require(info['bestblockhash'] == tip and info['pruned'], 'tip or pruning configuration changed')
    result = {'tip': tip, 'pruneheight': info['pruneheight'], 'transactions': {}}
    for name, (txid, block) in transactions.items():
        tx, lookup = measure_lookup(node, txid, block)
        require(lookup['available'] == availability[name], f'{name} block availability differs from fixture')
        proved = node.call('verifytxoutproof', proofs[name])
        require(proved == [txid], f'{name} archived txid proof failed')
        lookup['archived_proof_verified_txid'] = proved[0]
        if name == 'payment' and tx is not None:
            vin, = tx['vin']
            prevout = vin['prevout']
            require((vin['txid'], vin['vout']) == (expected['funding_txid'], expected['vout']), 'outpoint mismatch')
            require(prevout['value'] * COIN == expected['amount_sat'], 'spent amount mismatch')
            require(prevout['scriptPubKey']['hex'] == expected['script'], 'spent script mismatch')
            require(vin['txinwitness'] == expected['witness'] and tx['hash'] == expected['payment_wtxid'], 'mined witness mismatch')
            lookup['matched'] = ['outpoint', 'amount_sat', 'scriptPubKey', 'witness_stack', 'wtxid']
        result['transactions'][name] = lookup
    return result


def benchmark(node):
    network = node.call('getnetworkinfo')
    require(node.call('getblockchaininfo')['chain'] == 'regtest', 'expected isolated regtest')
    transactions, expected = fixture(node)
    require(node.call('listwallets') == [] and 'txindex' not in node.call('getindexinfo'), 'unexpected recovery source')
    tip = node.call('getbestblockhash')
    proofs = {name: node.call('gettxoutproof', [txid], block) for name, (txid, block) in transactions.items()}
    heights = {name: node.call('getblockheader', block)['height'] for name, (_, block) in transactions.items()}
    # A valid proof for the other transaction must not identify the payment.
    require(transactions['payment'][0] not in node.call('verifytxoutproof', proofs['funding']), 'proof identity control failed')
    states = {}
    def record(name, funding, payment):
        states[name] = snapshot(node, transactions, proofs, expected, {'funding': funding, 'payment': payment}, tip)

    record('both_blocks_retained', True, True)
    first_target = node.call('pruneblockchain', heights['payment'] - 1)
    record('funding_block_pruned', False, True)
    second_target = node.call('pruneblockchain', heights['payment'] + 500)
    record('both_blocks_pruned', False, False)
    return {'schema': 'sitoshi/hybrid-approval-context-after-pruning/1', 'result': 'PASS', 'core': network['subversion'],
            'core_version': network['version'], 'txindex': False, 'loaded_wallets_during_recovery': [],
            'transactions': {n: {'txid': t, 'block': b, 'height': heights[n], 'archived_proof_bytes': len(bytes.fromhex(proofs[n]))}
                             for n, (t, b) in transactions.items()},
            'pruneblockchain_return_values': [first_target, second_target], 'states': states, 'verify_cmd': VERIFY,
            'scope': 'Trusted local Core node, one active branch and one key-path input. Successful lookup sizes include the JSON-RPC response envelope. Archived proofs establish txid inclusion. The mined witness comparison uses the block-qualified node response and the saved signer reference. This fixture measures retrieval of approval inputs and does not validate a detached PQ signature.'}


def run():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(binary, 'bitcoind must be on PATH or set in BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-prune-context-') as tmp:
        directory = Path(tmp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(directory, port)
        args = [binary, f'-datadir={directory}', '-regtest', '-server=1', '-listen=0', '-listenonion=0', '-connect=0',
                '-prune=1', '-fastprune=1', '-txindex=0', '-fallbackfee=0.0002', f'-rpcport={port}', '-printtoconsole=0']
        with (directory / 'startup.log').open('wb') as log:
            process = subprocess.Popen(args, stdout=log, stderr=log)
            try:
                deadline = time.monotonic() + 30
                while True:
                    if process.poll() is not None:
                        raise RuntimeError((directory / 'startup.log').read_text(errors='replace')[-3000:])
                    try:
                        node.call('getblockcount')
                        break
                    except (OSError, RpcError):
                        if time.monotonic() >= deadline:
                            raise
                        time.sleep(0.1)
                return benchmark(node)
            finally:
                if process.poll() is None:
                    process.terminate()
                try:
                    process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = run()
    payload = json.dumps(result, sort_keys=True, indent=2) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as temp:
            temp.write(payload)
            staged = Path(temp.name)
        try:
            require(json.loads(staged.read_text(encoding='utf-8')) == result, 'dataset readback mismatch')
            staged.replace(args.output)
        finally:
            staged.unlink(missing_ok=True)
    print(payload, end='')


if __name__ == '__main__':
    main()

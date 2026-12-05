"""Exercise a branch-bound child fee authorization on two Bitcoin Core histories.

One owner, one budget, two signed alternatives for the same funding input,
exactly one eligible output per parent, and children paying one reviewed script.
In any valid history, at most one parent and one child of that parent can spend.
The signer retains both parent records across disconnects. Confirmation permits
review of the named output. It never deposits fee credit into a general pool.
This is a host wallet-policy fixture using ordinary regtest Taproot signatures.
"""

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
from decimal import Decimal
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


COIN = 100_000_000
CAP = 10_280
LOW = 2_000
SEQUENCE = 0xfffffffd


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sats(value):
    scaled = Decimal(str(value)) * COIN
    check(scaled == scaled.to_integral_value(), 'fractional satoshi')
    return int(scaled)


class Node:
    def __init__(self, root, port):
        self.cookie = root / 'regtest' / '.cookie'
        self.url = f'http://127.0.0.1:{port}'
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        check(binary, 'set BITCOIND to the Bitcoin Core daemon path')
        self.proc = subprocess.Popen([
            binary, f'-datadir={root}', '-regtest', '-server', '-listen=0',
            '-discover=0', '-dnsseed=0', '-rpcbind=127.0.0.1',
            '-rpcallowip=127.0.0.1', f'-rpcport={port}', '-printtoconsole=0',
        ])

    def call(self, method, *args, wallet=False):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        data = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': args}).encode()
        req = Request(self.url + ('/wallet/branchbudget' if wallet else '/'), data,
                      {'Content-Type': 'application/json', 'Authorization': 'Basic ' + auth})
        try:
            with urlopen(req, timeout=60) as reply:
                result = json.load(reply, parse_float=Decimal)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if result.get('error'):
            raise RuntimeError(f'{method}: {result["error"]}')
        return result['result']

    def ready(self):
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            check(self.proc.poll() is None, 'bitcoind exited during startup')
            try:
                return self.call('getblockchaininfo')
            except (FileNotFoundError, URLError, OSError, RuntimeError):
                time.sleep(0.1)
        raise RuntimeError('bitcoind RPC startup timed out')

    def close(self):
        if self.proc.poll() is None:
            try:
                self.call('stop')
                self.proc.wait(timeout=20)
            except (OSError, RuntimeError, subprocess.TimeoutExpired):
                self.proc.terminate()
                self.proc.wait(timeout=15)


def spend(node, outpoint, amount_sat, address):
    check(amount_sat > 0, 'output must be positive')
    txid, index = outpoint
    inputs = [{'txid': txid, 'vout': index, 'sequence': SEQUENCE}]
    outputs = [{address: format(Decimal(amount_sat) / COIN, '.8f')}]
    return node.call('createrawtransaction', inputs, outputs, 0, True)


def sign(node, raw):
    unsigned = node.call('decoderawtransaction', raw)
    signed = node.call('signrawtransactionwithwallet', raw, [], 'DEFAULT', wallet=True)
    check(signed['complete'], 'wallet did not complete signing')
    tx = node.call('decoderawtransaction', signed['hex'])
    check(tx['txid'] == unsigned['txid'], 'signing changed transaction identity')
    witness = tx['vin'][0]['txinwitness']
    check(len(witness) == 1 and len(bytes.fromhex(witness[0])) == 64, 'expected Taproot DEFAULT key spend')
    return signed['hex'], tx


class Refused(Exception):
    pass


class ChildSigner:
    def __init__(self, node, parents, recipient_script):
        self.node = node
        self.parents = parents
        self.recipient_script = recipient_script
        self.sign_calls = 0

    def approve(self, raw):
        tx = self.node.call('decoderawtransaction', raw)
        if len(tx['vin']) != 1 or len(tx['vout']) != 1 or tx['version'] != 2 or tx['locktime'] != 0:
            raise Refused('transaction shape')
        vin, output = tx['vin'][0], tx['vout'][0]
        if vin.get('sequence') != SEQUENCE or vin.get('scriptSig', {}).get('hex') != '' or 'txinwitness' in vin:
            raise Refused('input framing')
        point = (vin.get('txid'), vin.get('vout'))
        if point not in self.parents:
            raise Refused('unreviewed outpoint')
        if output['scriptPubKey']['hex'] != self.recipient_script:
            raise Refused('recipient')
        parent_fee, parent_value, parent_script = self.parents[point]
        coin = self.node.call('gettxout', *point, False)
        if coin is None or coin['confirmations'] < 1:
            raise Refused('parent output unavailable on active chain')
        if sats(coin['value']) != parent_value or coin['scriptPubKey']['hex'] != parent_script:
            raise Refused('prevout mismatch')
        fee = parent_value - sats(output['value'])
        if fee < 0 or parent_fee + fee > CAP:
            raise Refused('branch fee cap')
        self.sign_calls += 1
        return sign(self.node, raw)


def expect_refusal(signer, raw, expected):
    before = signer.sign_calls
    try:
        signer.approve(raw)
    except Refused as exc:
        check(str(exc) == expected, f'expected {expected}, got {exc}')
        check(signer.sign_calls == before, 'refusal reached wallet signing')
        return
    raise ValueError(f'expected refusal: {expected}')


def mine(node, miner, signed_hex, txid, expected_fee):
    blockhash = node.call('generateblock', miner, [signed_hex])['hash']
    block = node.call('getblock', blockhash, 1)
    check(block['tx'][1:] == [txid], 'mined transaction set differs from review')
    stats = node.call('getblockstats', block['height'], ['blockhash', 'totalfee'])
    check(stats['blockhash'] == blockhash, 'fee receipt identifies a different block')
    check(stats['totalfee'] == expected_fee, 'unexpected mined fee')
    return {'hash': blockhash, 'height': block['height'], 'fee_sat': stats['totalfee']}


def run(node):
    check(node.ready()['chain'] == 'regtest', 'requires private regtest')
    node.call('createwallet', 'branchbudget')
    def address():
        return node.call('getnewaddress', '', 'bech32m', wallet=True)
    miner, parent_address, recipient = address(), address(), address()
    recipient_script = node.call('getaddressinfo', recipient, wallet=True)['scriptPubKey']
    parent_script = node.call('getaddressinfo', parent_address, wallet=True)['scriptPubKey']
    blocks = node.call('generatetoaddress', 101, miner)
    def subsidy(blockhash):
        coinbase = node.call('getblock', blockhash, 2)['tx'][0]
        output, = [o for o in coinbase['vout'] if o['scriptPubKey'].get('address') == miner]
        return (coinbase['txid'], output['n']), sats(output['value'])
    funding, amount = subsidy(blocks[0])
    independent, independent_amount = subsidy(blocks[1])
    check(sats(node.call('gettxout', *funding, False)['value']) == amount, 'funding value')
    records = {}
    parents = {}
    for requested_fee in (LOW, CAP):
        raw = spend(node, funding, amount - requested_fee, parent_address)
        signed, tx = sign(node, raw)
        vin, = tx['vin']
        output, = tx['vout']
        check((vin['txid'], vin['vout']) == funding, 'parents must spend the same funding output')
        check(output['scriptPubKey']['hex'] == parent_script, 'unexpected parent output')
        value = sats(output['value'])
        fee = amount - value
        check(fee == requested_fee, 'parent fee mismatch')
        point = (tx['txid'], output['n'])
        records[point] = (fee, value, parent_script)
        parents[fee] = (signed, point)
    check(len(records) == 2, 'parent alternatives must be distinct')
    signer = ChildSigner(node, records, recipient_script)
    low_hex, low_point = parents[LOW]
    high_hex, high_point = parents[CAP]
    def child(point, fee, pay_to=recipient):
        return spend(node, point, records[point][1] - fee, pay_to)
    remaining = CAP - LOW
    at_cap = child(low_point, remaining)
    unavailable = 'parent output unavailable on active chain'
    expect_refusal(signer, at_cap, unavailable)
    low_block = mine(node, miner, low_hex, low_point[0], LOW)
    expect_refusal(signer, spend(node, independent, independent_amount - remaining, recipient), 'unreviewed outpoint')
    expect_refusal(signer, child(low_point, remaining, miner), 'recipient')
    expect_refusal(signer, child(low_point, remaining + 1), 'branch fee cap')
    child_hex, signed_child = signer.approve(at_cap)
    child_block = mine(node, miner, child_hex, signed_child['txid'], remaining)
    node.call('invalidateblock', low_block['hash'])
    check(node.call('getbestblockhash') == blocks[-1], 'unexpected common ancestor')
    for old in (low_block, child_block):
        check(node.call('getblockheader', old['hash'])['confirmations'] == -1, 'block still active')
    expect_refusal(signer, at_cap, unavailable)
    high_block = mine(node, miner, high_hex, high_point[0], CAP)
    check(high_block['height'] == low_block['height'], 'replacement at different height')
    check(node.call('getblockhash', low_block['height']) == high_block['hash'], 'replacement branch inactive')
    expect_refusal(signer, child(high_point, 1), 'branch fee cap')
    expect_refusal(signer, at_cap, unavailable)
    branch_fees = [low_block['fee_sat'] + child_block['fee_sat'], high_block['fee_sat']]
    check(branch_fees == [CAP, CAP] and signer.sign_calls == 1, 'budget or signer count')
    return {'schema': 'sitoshi/0103-confirmed-parent-fee-budget/1',
            'core_version': node.call('getnetworkinfo')['version'], 'cap_sat': CAP,
            'parent_and_child': [low_block, child_block], 'replacement': high_block,
            'branch_fees_sat': branch_fees, 'child_signing_calls': signer.sign_calls,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'scope': 'Trusted local Core, two fixed conflicting parents, one eligible output per parent, one child level, host fee policy and Taproot DEFAULT. Detached ML-DSA, physical signer persistence and general transaction graphs require separate evidence.'}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='sitoshi-child-budget-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(Path(tmp), port)
        try:
            print(json.dumps(run(node), sort_keys=True))
        finally:
            node.close()

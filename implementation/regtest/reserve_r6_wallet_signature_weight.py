"""Measure the sponsor allowance in SIT-BIP-0412 R6 with stock Core wallets.

The escrow is a standard P2WSH weight fixture. Its sole output preserves the
escrow amount. The script carries inert bytes to reproduce each R6 bare weight.
Core supplies the fee signatures and independently measures and validates each
transaction. Only the R5/R6 weight predicates are evaluated outside Core.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/sit_bip_0412_r6_depth_indexed_challenge_cap.py'
DATASET = ROOT / 'benchmarks/reserve_r6_wallet_signature_weight.json'
ESCROW_SAT = 100_000
FEE_COIN_SAT = 2_000
PROFILES = {
    'one_default': [('a_tr', 'DEFAULT')],
    'one_all': [('a_tr', 'ALL')],
    'one_attachable': [('a_tr', 'ALL|ANYONECANPAY')],
    'one_wpkh': [('b_wpkh', 'ALL')],
    'two_default': [('a_tr', 'DEFAULT'), ('b_tr', 'DEFAULT')],
    'default_and_all': [('a_tr', 'DEFAULT'), ('b_tr', 'ALL')],
    'two_all': [('a_tr', 'ALL'), ('b_tr', 'ALL')],
    'two_attachable': [('a_tr', 'ALL|ANYONECANPAY'), ('b_tr', 'ALL|ANYONECANPAY')],
    'default_and_wpkh': [('a_tr', 'DEFAULT'), ('b_wpkh', 'ALL')],
}


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    return b'\xfd' + struct.pack('<H', n)


def field(data):
    return compact(len(data)) + data


def push_and_drop(size):
    opcode = b'\x4c' + bytes([size]) if size <= 255 else b'\x4d' + struct.pack('<H', size)
    return opcode + bytes(size) + b'\x75'


def bare_weight(depth):
    return 555 + 32 * depth


def escrow_script(depth):
    # A one-input, one-P2TR-output transaction has 94 stripped bytes.
    # Its remaining bytes are the marker, flag, stack count and script field.
    for prefix in (b'', push_and_drop(400)):
        for size in range(76, 521):
            script = prefix + push_and_drop(size) + b'\x51'
            if 4 * 94 + 3 + len(field(script)) == bare_weight(depth):
                return script
    raise ValueError(f'cannot construct depth {depth} fixture')


def unsigned_fixture(escrow, sponsors, script, destination):
    coins = [escrow, *sponsors]
    inputs = bytearray()
    for index, (txid, vout) in enumerate(coins):
        sequence = 1 if index == 0 else 0xfffffffd
        inputs.extend(bytes.fromhex(txid)[::-1] + struct.pack('<I', vout) + b'\x00' + struct.pack('<I', sequence))
    output = struct.pack('<Q', ESCROW_SAT) + field(destination)
    witness = b'\x01' + field(script) + b'\x00' * len(sponsors)
    return (struct.pack('<I', 3) + b'\x00\x01' + compact(len(coins)) + inputs + b'\x01' + output + witness + bytes(4)).hex()


class Node:
    def __init__(self, directory, port):
        self.url = f'http://127.0.0.1:{port}'
        self.cookie = directory / 'regtest/.cookie'

    def call(self, method, *params, wallet=None):
        endpoint = self.url + ('/wallet/' + wallet if wallet else '/')
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        body = json.dumps({'jsonrpc': '1.0', 'id': 'weight', 'method': method, 'params': params}).encode()
        request = Request(endpoint, body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(request, timeout=45) as response:
                reply = json.load(response)
        except HTTPError as error:
            raise RuntimeError(f'{method}: {error.read().decode()}') from error
        if reply['error']:
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']


def measure(node):
    call = node.call
    info = call('getnetworkinfo')
    check(280000 <= info['version'] < 290000, info['subversion'])
    for wallet in ('miner', 'a', 'b'):
        call('createwallet', wallet)
    miner = call('getnewaddress', '', 'bech32m', wallet='miner')
    destination = bytes.fromhex(call('getaddressinfo', miner, wallet='miner')['scriptPubKey'])
    check(len(destination) == 34 and destination[:2] == b'\x51\x20', 'P2TR destination')
    call('generatetoaddress', 101, miner)
    sponsors = {
        'a_tr': call('getnewaddress', '', 'bech32m', wallet='a'),
        'b_tr': call('getnewaddress', '', 'bech32m', wallet='b'),
        'b_wpkh': call('getnewaddress', '', 'bech32', wallet='b'),
    }
    scripts = [escrow_script(depth) for depth in range(16)]
    escrows = [call('decodescript', '0020' + hashlib.sha256(script).hexdigest())['address'] for script in scripts]
    payments = {address: '0.00100000' for address in escrows}
    payments.update({address: '0.00002000' for address in sponsors.values()})
    fund = call('sendmany', '', payments, wallet='miner')
    funding = call('getrawtransaction', fund, True)
    outputs = {out['scriptPubKey']['address']: (fund, out['n']) for out in funding['vout']}
    check(all(address in outputs for address in payments), 'missing fixture output')
    call('generatetoaddress', 1, miner)
    records = []
    mine_hex = None
    for depth, script in enumerate(scripts):
        escrow = outputs[escrows[depth]]
        control = unsigned_fixture(escrow, [], script, destination)
        base = call('decoderawtransaction', control)['weight']
        check(base == bare_weight(depth), f'depth {depth}: base weight {base}')
        for name, profile in PROFILES.items():
            coins = [outputs[sponsors[key]] for key, _ in profile]
            raw = unsigned_fixture(escrow, coins, script, destination)
            for key, mode in profile:
                signed = call('signrawtransactionwithwallet', raw, [], mode, wallet=key.split('_')[0])
                raw = signed['hex']
            tx = call('decoderawtransaction', raw)
            check(tx['version'] == 3 and tx['vin'][0]['sequence'] == 1, 'escrow sequence or version')
            check(tx['vin'][0]['txinwitness'] == [script.hex()], 'escrow witness changed')
            check(len(tx['vout']) == 1 and tx['vout'][0]['scriptPubKey']['hex'] == destination.hex(), 'escrow destination')
            check(round(tx['vout'][0]['value'] * 100_000_000) == ESCROW_SAT, 'escrow amount')
            sizes = []
            sum_added = 0
            for index, (key, mode) in enumerate(profile, start=1):
                vin = tx['vin'][index]
                check((vin['txid'], vin['vout']) == coins[index - 1] and vin['scriptSig']['hex'] == '', 'sponsor outpoint or scriptSig')
                items = [bytes.fromhex(item) for item in vin['txinwitness']]
                lengths = list(map(len, items))
                if key.endswith('_tr'):
                    expected = {'DEFAULT': (64, None), 'ALL': (65, 1), 'ALL|ANYONECANPAY': (65, 129)}[mode]
                    check(lengths == [expected[0]], (key, mode, lengths))
                    check(expected[1] is None or items[0][-1] == expected[1], 'Taproot sighash byte')
                else:
                    check(len(items) == 2 and lengths[1] == 33 and items[0][-1] == 1, 'P2WPKH witness')
                added = 4 * 41 + len(compact(len(items))) + sum(len(field(item)) for item in items)
                sum_added += added
                sizes.append({'address_type': key.split('_')[1], 'sighash': mode, 'witness_item_bytes': lengths, 'added_wu': added})
            weight = tx['weight']
            check(weight == base + sum_added, 'independent weight calculation')
            receipt = call('testmempoolaccept', [raw])[0]
            check(receipt.get('allowed'), (depth, name, receipt))
            check(round(receipt['fees']['base'] * 100_000_000) == len(coins) * FEE_COIN_SAT, 'fee reconciliation')
            check(receipt['vsize'] == tx['vsize'] == (weight + 3) // 4, 'Core virtual size')
            cap = base + 460
            row = {'depth_fixture': depth, 'profile': name, 'base_wu': base, 'weight_wu': weight, 'vsize': tx['vsize'], 'sponsors': sizes, 'sponsor_total_wu': sum_added, 'r5_weight_fits': weight <= 4000, 'r6_weight_cap_wu': cap, 'r6_headroom_wu': cap - weight, 'r6_weight_fits': weight <= cap, 'core_allowed': True, 'fee_sat': len(coins) * FEE_COIN_SAT, 'txid': tx['txid'], 'wtxid': tx['hash']}
            records.append(row)
            if depth == 15 and name == 'two_attachable':
                mine_hex = raw
    check(len(records) == 16 * len(PROFILES) and mine_hex is not None, 'incomplete matrix')
    mined_txid = call('sendrawtransaction', mine_hex)
    block_hash = call('generatetoaddress', 1, miner)[0]
    check(mined_txid in call('getblock', block_hash)['tx'], 'missing mined spend')
    check(mined_txid == next(r['txid'] for r in records if r['depth_fixture'] == 15 and r['profile'] == 'two_attachable'), 'mined fixture identity')
    by_profile = {}
    for name in PROFILES:
        rows = [row for row in records if row['profile'] == name]
        headroom = [row['r6_headroom_wu'] for row in rows]
        by_profile[name] = {'r6_fit_count': sum(row['r6_weight_fits'] for row in rows), 'depths': len(rows), 'r6_headroom_wu_min': min(headroom), 'r6_headroom_wu_max': max(headroom)}
    return {'status': 'PASS', 'core': info['subversion'], 'draft_sha256': hashlib.sha256(DRAFT.read_bytes()).hexdigest(), 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'scope': 'Core 28 wallet signatures, transaction weight and regtest admission. Inert P2WSH script bytes stand in for the depth-dependent escrow witness. Depth labels describe sizes. Ownership, priority proofs, reachable block depths and covenant enforcement require separate checks. Each fee quote is an alternative spend of confirmed coins.', 'profiles': by_profile, 'mined_profile': 'two_attachable', 'mined_depth_fixture': 15, 'mined_txid': mined_txid, 'block_hash': block_hash, 'records': records}


def main():
    binary = shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('bitcoind is required on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-r6-signatures-') as temp, tempfile.TemporaryFile() as log:
        directory = Path(temp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(directory, port)
        # The miner funds the fixtures before the fresh node has fee estimates.
        args = [binary, '-regtest', '-listen=0', '-connect=0', '-dnsseed=0', '-server=1', '-fallbackfee=0.00010000', '-printtoconsole=1', f'-rpcport={port}', f'-datadir={directory}']
        process = subprocess.Popen(args, stdout=log, stderr=subprocess.STDOUT)
        try:
            deadline = time.monotonic() + 60
            while time.monotonic() < deadline:
                if process.poll() is not None:
                    log.seek(0)
                    raise RuntimeError(log.read().decode(errors='replace')[-3000:])
                try:
                    node.call('getblockchaininfo')
                    break
                except (FileNotFoundError, URLError, RuntimeError):
                    time.sleep(0.15)
            else:
                raise TimeoutError('isolated node startup')
            result = measure(node)
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as stream:
        temporary = Path(stream.name)
        json.dump(result, stream, indent=2, allow_nan=False)
        stream.write('\n')
    try:
        check(json.loads(temporary.read_bytes()) == result, 'dataset round trip')
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'status': result['status'], 'core': result['core'], 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(), 'profiles': result['profiles'], 'mined_txid': result['mined_txid']}))


if __name__ == '__main__':
    main()

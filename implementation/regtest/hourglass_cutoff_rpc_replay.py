"""Measure getblockstats precision at the Hourglass fee cutoff on isolated regtest."""
import base64
import hashlib
import http.client
import json
import os
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'hourglass_cutoff_rpc_replay.json'
RATE = 3
STATS = ['blockhash', 'minfeerate', 'totalfee', 'txs']


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sats(value):
    amount = Decimal(str(value)) * 100_000_000
    require(amount == amount.to_integral_value(), 'fractional satoshi in RPC amount')
    return int(amount)


class Rpc:
    def __init__(self, port, datadir):
        self.port = port
        self.cookie = datadir / 'regtest' / '.cookie'

    def call(self, method, *params, wallet=False):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        headers = {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'}
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params})
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=60)
        try:
            conn.request('POST', '/wallet/precision' if wallet else '/', body, headers)
            response = conn.getresponse()
            reply = json.loads(response.read(), parse_float=Decimal)
            if reply['error'] is not None:
                raise RuntimeError(f'{method}: {reply["error"]}')
            require(response.status == 200, f'{method}: HTTP {response.status}')
            return reply['result']
        finally:
            conn.close()


def signed_payment(rpc, coin, script, fee):
    # One input, empty scriptSig, final sequence, one 34-byte output and locktime zero.
    outpoint = bytes.fromhex(coin['txid'])[::-1] + struct.pack('<I', coin['vout'])
    value = sats(coin['amount']) - fee
    stripped = (struct.pack('<I', 2) + b'\x01' + outpoint + b'\x00' + b'\xff' * 4
                + b'\x01' + struct.pack('<Q', value) + bytes([len(script)]) + script + bytes(4))
    signed = rpc.call('signrawtransactionwithwallet', stripped.hex(), wallet=True)
    require(signed['complete'], 'wallet did not sign the fixture input')
    tx = rpc.call('decoderawtransaction', signed['hex'])
    wire_size = len(bytes.fromhex(signed['hex']))
    weight = 3 * len(stripped) + wire_size
    require((tx['size'], tx['weight'], tx['vsize']) == (wire_size, weight, (weight + 3) // 4),
            'signed wire sizes disagree with Core')
    return signed['hex'], tx


def block_stats(rpc, block):
    by_hash = rpc.call('getblockstats', block['hash'], STATS)
    by_height = rpc.call('getblockstats', block['height'], STATS)
    require(by_hash == by_height and by_hash['blockhash'] == block['hash'],
            'hash and height did not identify the same statistics')
    require(by_hash['txs'] == len(block['tx']), 'getblockstats transaction count mismatch')
    return by_hash


def mine_case(rpc, address, coin, label, script, offset):
    _, probe = signed_payment(rpc, coin, script, 1000)
    target_fee = RATE * probe['vsize'] + offset
    raw, tx = signed_payment(rpc, coin, script, target_fee)
    require(tx['vsize'] == probe['vsize'], 'resigning changed the target vsize')
    block_hash = rpc.call('generateblock', address, [raw])['hash']
    block = rpc.call('getblock', block_hash, 3)
    stats = block_stats(rpc, block)
    require(stats['txs'] == 2, 'expected coinbase and exactly one measured payment')
    payment = block['tx'][1]
    require(payment['txid'] == tx['txid'] and payment['hash'] == tx['hash'], 'wrong mined payment')
    require(len(payment['vin']) == len(payment['vout']) == 1, 'unexpected payment shape')
    inp, out = payment['vin'][0], payment['vout'][0]
    require((inp['txid'], inp['vout']) == (coin['txid'], coin['vout']), 'wrong spent outpoint')
    require(inp['prevout']['scriptPubKey']['hex'] == coin['scriptPubKey'], 'wrong spent script')
    require(out['scriptPubKey']['hex'] == script.hex(), 'wrong funding script')
    spent = sats(inp['prevout']['value'])
    paid = sats(out['value'])
    fee = spent - paid
    require(spent == sats(coin['amount']), 'undo data disagrees with the wallet input value')
    require(fee == target_fee == sats(payment['fee']) == stats['totalfee'], 'fee cross-check failed')
    require(payment['vsize'] == tx['vsize'] and fee - RATE * payment['vsize'] == offset,
            'mined payment missed the requested boundary')
    return {'funding_script': label, 'script_hex': script.hex(), 'offset_sat': offset,
            'height': block['height'], 'block_hash': block_hash, 'txid': tx['txid'],
            'prevout_sat': spent, 'output_sat': paid, 'fee_sat': fee,
            'weight_wu': tx['weight'], 'vsize': tx['vsize'],
            'minfeerate_sat_per_vb': stats['minfeerate'], 'block_totalfee_sat': stats['totalfee'],
            'exact_at_or_below': fee <= RATE * tx['vsize'],
            'block_min_at_or_below': stats['minfeerate'] <= RATE}


def benchmark(rpc):
    rpc.call('createwallet', 'precision')
    address = rpc.call('getnewaddress', '', 'bech32m', wallet=True)
    tr_script = bytes.fromhex(rpc.call('getaddressinfo', address, wallet=True)['scriptPubKey'])
    require(len(tr_script) == 34 and tr_script[:2] == b'\x51\x20', 'expected Taproot miner address')
    tag = hashlib.sha256(b'TapLeaf').digest()
    leaf = hashlib.sha256(tag + tag + bytes.fromhex('c00151')).digest()
    scripts = {'taproot': tr_script, 'p2mr': b'\x52\x20' + leaf}
    rpc.call('generatetoaddress', 110, address)
    coins = sorted(rpc.call('listunspent', 101, wallet=True), key=lambda c: (c['txid'], c['vout']))
    require(len(coins) >= 6, 'expected six independent mature coinbase outputs')
    rows = []
    for label, script in scripts.items():
        for offset in (-1, 0, 1):
            rows.append(mine_case(rpc, address, coins[len(rows)], label, script, offset))
    control_hash = rpc.call('generateblock', address, [])['hash']
    control = block_stats(rpc, rpc.call('getblock', control_hash, 2))
    require(control['txs'] == 1 and control['totalfee'] == 0, 'invalid coinbase-only control')
    comparisons = {}
    for label in scripts:
        group = [r for r in rows if r['funding_script'] == label]
        require([r['exact_at_or_below'] for r in group] == [True, True, False], 'wrong fee ordering')
        require(len({r['vsize'] for r in group}) == 1, 'different denominators within comparison')
        comparisons[label] = {
            'opposite_exact_decisions_with_same_reported_minimum': [
                [low['offset_sat'], high['offset_sat']] for low in group for high in group
                if low['exact_at_or_below'] and not high['exact_at_or_below']
                and low['minfeerate_sat_per_vb'] == high['minfeerate_sat_per_vb']],
            'misclassified_offsets_using_block_minimum': [r['offset_sat'] for r in group
                if r['block_min_at_or_below'] != r['exact_at_or_below']]}
    return {'bitcoin_core': rpc.call('getnetworkinfo')['subversion'], 'chain': 'regtest',
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'cutoff_sat_per_vb': RATE, 'payments': rows, 'coinbase_only': control,
            'comparisons': comparisons,
            'scope': 'Direct block generation isolates the fee comparison. Each measured block has one payment. Relay, miner pickup, P2MR spending and deployment readiness are outside this fixture.'}


def run():
    with tempfile.TemporaryDirectory(prefix='sitoshi-cutoff-') as work:
        datadir = Path(work)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        rpc = Rpc(port, datadir)
        args = [os.environ.get('BITCOIND', 'bitcoind'), '-regtest', '-server=1', '-listen=0',
                '-connect=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0',
                f'-datadir={datadir}', f'-rpcport={port}']
        proc = subprocess.Popen(args)
        try:
            deadline = time.monotonic() + 60
            while True:
                if proc.poll() is not None:
                    raise RuntimeError(f'isolated bitcoind exited with {proc.returncode}')
                try:
                    info = rpc.call('getblockchaininfo')
                    break
                except (OSError, http.client.HTTPException, RuntimeError) as exc:
                    if time.monotonic() >= deadline:
                        raise RuntimeError('isolated RPC failed to start') from exc
                    time.sleep(0.1)
            require(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected fresh regtest')
            return benchmark(rpc)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


if __name__ == '__main__':
    result = run()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, mode='w', encoding='utf-8', delete=False) as out:
        pending = Path(out.name)
    try:
        pending.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n', encoding='utf-8')
        require(json.loads(pending.read_text(encoding='utf-8')) == result, 'dataset round-trip failed')
        os.replace(pending, DATASET)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'bitcoin_core': result['bitcoin_core'], 'comparisons': result['comparisons'],
                      'coinbase_only': result['coinbase_only'], 'payments': result['payments']}, sort_keys=True))
    print('PASS', DATASET.relative_to(ROOT))

"""Measure child-pays-for-parent mining for one unchanged Taproot sweep on regtest."""
import argparse
import base64
import hashlib
import http.client
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path


SAT = 100_000_000
DEPOSITS = 13
DEPOSIT_SAT = 100_000
PAYMENT_SAT = 1_000_000
PARENT_FEE = 2_400
MINING_RATE = 5
TARGET_RATE = 6
ROOT = Path(__file__).resolve().parents[2]
VERIFY = 'python3 implementation/regtest/sweep_change_child_mining.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def btc(sats):
    return format(Decimal(sats) / SAT, '.8f')


def sat(amount):
    value = Decimal(str(amount)) * SAT
    require(value == value.to_integral_value(), f'fractional satoshi: {amount}')
    return int(value)


class RPC:
    def __init__(self, port, cookie):
        self.port = port
        self.cookie = cookie

    def call(self, method, params=(), wallet=None):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=60)
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params})
        try:
            conn.request('POST', '/wallet/' + wallet if wallet else '/', body, {
                'Content-Type': 'application/json', 'Authorization': 'Basic ' + auth})
            response = conn.getresponse()
            raw = response.read()
            if response.status in (401, 403):
                raise RuntimeError(f'{method}: HTTP {response.status}')
            reply = json.loads(raw, parse_float=Decimal)
            if reply.get('error'):
                raise RuntimeError(f'{method}: {reply["error"]}')
            return reply['result']
        finally:
            conn.close()


@contextmanager
def node(binary):
    with tempfile.TemporaryDirectory(prefix='sitoshi-change-child-') as directory:
        with socket.socket() as port_picker:
            port_picker.bind(('127.0.0.1', 0))
            port = port_picker.getsockname()[1]
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0',
                '-printtoconsole=0', '-rpcbind=127.0.0.1', f'-rpcport={port}',
                f'-datadir={directory}', f'-blockmintxfee={btc(MINING_RATE * 1000)}',
                '-minrelaytxfee=0.00001000', '-incrementalrelayfee=0.00001000']
        with (Path(directory) / 'startup.log').open('w+') as log:
            proc = subprocess.Popen(args, stdout=log, stderr=log)
            rpc = RPC(port, Path(directory) / 'regtest' / '.cookie')
            try:
                deadline = time.monotonic() + 60
                while True:
                    if proc.poll() is not None:
                        log.seek(0)
                        raise RuntimeError('bitcoind startup failed: ' + log.read()[-2000:])
                    try:
                        chain = rpc.call('getblockchaininfo')['chain']
                        break
                    except (OSError, RuntimeError) as exc:
                        if time.monotonic() >= deadline:
                            raise RuntimeError('bitcoind startup timed out') from exc
                        time.sleep(0.1)
                require(chain == 'regtest', 'unexpected chain')
                yield rpc
            finally:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


def address(rpc, wallet):
    return rpc.call('getnewaddress', ['', 'bech32m'], wallet)


def script(rpc, addr, wallet):
    return rpc.call('getaddressinfo', [addr], wallet)['scriptPubKey']


def mine(rpc, addr):
    block_hash, = rpc.call('generatetoaddress', [1, addr])
    block = rpc.call('getblock', [block_hash, 1])
    return {'hash': block_hash, 'height': block['height'], 'transactions': block['tx'][1:]}


def fund(rpc, miner):
    deposits = [address(rpc, 'sweep') for _ in range(DEPOSITS)]
    wanted = {script(rpc, addr, 'sweep') for addr in deposits}
    require(len(wanted) == DEPOSITS, 'deposit scripts must be distinct')
    funding = rpc.call('sendmany', {'dummy': '', 'amounts': {a: btc(DEPOSIT_SAT) for a in deposits},
                                    'fee_rate': '10'}, 'miner')
    block = mine(rpc, miner)
    require(block['transactions'] == [funding], f'funding block: {block}')
    tx = rpc.call('getrawtransaction', [funding, True, block['hash']])
    rows = []
    for out in tx['vout']:
        spk = out['scriptPubKey']['hex']
        if spk not in wanted:
            continue
        index = out['n']
        utxo = rpc.call('gettxout', [funding, index])
        require(utxo is not None and utxo['confirmations'] == 1, f'missing confirmed deposit {index}')
        require(utxo['scriptPubKey']['hex'] == spk and out['scriptPubKey']['type'] == 'witness_v1_taproot',
                f'funding script mismatch at {index}')
        require(sat(out['value']) == sat(utxo['value']) == DEPOSIT_SAT, f'funding value mismatch at {index}')
        rows.append({'txid': funding, 'vout': index, 'script_hex': spk, 'sats': sat(utxo['value'])})
    require(len(rows) == DEPOSITS and {r['script_hex'] for r in rows} == wanted,
            f'{funding}: matched {len(rows)} outputs for {len(wanted)} deposit scripts')
    return block, rows


def signed(rpc, inputs, outputs):
    unsigned = rpc.call('createrawtransaction', [inputs, outputs, 0, True])
    result = rpc.call('signrawtransactionwithwallet', [unsigned], 'sweep')
    require(result['complete'], f'incomplete transaction: {result.get("errors")}')
    raw = result['hex']
    return raw, rpc.call('decoderawtransaction', [raw])


def submit(rpc, raw, tx, fee):
    require(rpc.call('sendrawtransaction', [raw]) == tx['txid'], 'broadcast txid mismatch')
    entry = rpc.call('getmempoolentry', [tx['txid']])
    require(sat(entry['fees']['base']) == fee and entry['vsize'] == tx['vsize'],
            'Core mempool fee or virtual size differs from the signed fixture')


def attempt(rpc, miner, name, expected_pool, expected_mined):
    before = sorted(rpc.call('getrawmempool'))
    require(before == sorted(expected_pool), f'{name}: mempool before mining {before}')
    block = mine(rpc, miner)
    after = sorted(rpc.call('getrawmempool'))
    require(block['transactions'] == expected_mined, f'{name}: block membership {block}')
    require(after == sorted(set(before) - set(expected_mined)), f'{name}: mempool after mining {after}')
    return {'attempt': name, 'mempool_before': before, 'block': block, 'mempool_after': after}


def exercise(rpc):
    for wallet in ('miner', 'sweep'):
        rpc.call('createwallet', [wallet])
    miner = address(rpc, 'miner')
    rpc.call('generatetoaddress', [101, miner])
    funding_block, rows = fund(rpc, miner)
    inputs = [{'txid': row['txid'], 'vout': row['vout']} for row in rows]
    change = address(rpc, 'sweep')
    change_script = script(rpc, change, 'sweep')
    recipient = address(rpc, 'miner')
    total = sum(r['sats'] for r in rows)
    change_sat = total - PAYMENT_SAT - PARENT_FEE
    parent_raw, parent = signed(rpc, inputs, [{recipient: btc(PAYMENT_SAT)}, {change: btc(change_sat)}])
    require([(i['txid'], i['vout']) for i in parent['vin']] == [(i['txid'], i['vout']) for i in inputs],
            'signed parent did not spend the funded outpoints in order')
    require(total - sum(sat(o['value']) for o in parent['vout']) == PARENT_FEE, 'parent fee mismatch')
    change_out, = [o for o in parent['vout'] if o['scriptPubKey']['hex'] == change_script]
    require(sat(change_out['value']) == change_sat, 'change amount mismatch')
    pid = parent['txid']
    submit(rpc, parent_raw, parent, PARENT_FEE)
    first = attempt(rpc, miner, 'parent alone', [pid], [])
    child_input = [{'txid': pid, 'vout': change_out['n']}]
    child_address = address(rpc, 'sweep')

    def child(fee):
        raw, tx = signed(rpc, child_input, [{child_address: btc(change_sat - fee)}])
        vin, = tx['vin']
        out, = tx['vout']
        require((vin['txid'], vin['vout']) == (pid, change_out['n']) and vin['sequence'] < 0xfffffffe,
                'child must signal replacement and spend only the parent change')
        require(change_sat - sat(out['value']) == fee, 'child fee mismatch')
        return raw, tx

    low_fee = 4_000 - PARENT_FEE
    low_raw, low = child(low_fee)
    low_size = parent['vsize'] + low['vsize']
    require(PARENT_FEE < MINING_RATE * parent['vsize'] and 4_000 < MINING_RATE * low_size,
            'low-fee fixtures must be below the mining floor')
    submit(rpc, low_raw, low, low_fee)
    second = attempt(rpc, miner, 'first child', [pid, low['txid']], [])
    high_fee = TARGET_RATE * low_size - PARENT_FEE
    high_raw, high = child(high_fee)
    high_size = parent['vsize'] + high['vsize']
    require(PARENT_FEE + high_fee == TARGET_RATE * high_size, 'replacement missed its measured fee target')
    submit(rpc, high_raw, high, high_fee)
    third = attempt(rpc, miner, 'replacement child', [pid, high['txid']], [pid, high['txid']])
    block_hash = third['block']['hash']
    for raw, tx in ((parent_raw, parent), (high_raw, high)):
        require(rpc.call('getrawtransaction', [tx['txid'], False, block_hash]) == raw,
                'mined bytes differ from the bytes initially submitted')
    return {'schema': 'sitoshi/sweep-change-child-mining/1', 'verify_cmd': VERIFY,
            'scope': 'Standard Taproot key-path spends on isolated regtest. Sitoshi signer approval is outside this fixture.',
            'core': rpc.call('getnetworkinfo')['subversion'], 'block_min_sat_per_vb': MINING_RATE,
            'incremental_relay_sat_per_kvb': sat(rpc.call('getmempoolinfo')['incrementalrelayfee']),
            'funding_block': funding_block, 'funding_outputs': rows,
            'parent': {'txid': pid, 'wtxid': parent['hash'], 'fee_sat': PARENT_FEE, 'vsize': parent['vsize'],
                       'change_vout': change_out['n'], 'change_sat': change_sat, 'mined_bytes_match': True},
            'children': [{'txid': tx['txid'], 'fee_sat': fee, 'vsize': tx['vsize'],
                          'package_fee_sat': PARENT_FEE + fee, 'package_vsize': parent['vsize'] + tx['vsize']}
                         for tx, fee in ((low, low_fee), (high, high_fee))],
            'attempts': [first, second, third]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bitcoind', default=os.environ.get('BITCOIND', 'bitcoind'))
    args = parser.parse_args()
    binary = shutil.which(args.bitcoind)
    require(binary is not None, 'set BITCOIND to the installed Bitcoin Core daemon')
    with node(binary) as rpc:
        data = exercise(rpc)
    output = ROOT / 'benchmarks' / 'sweep_change_child_mining.json'
    payload = (json.dumps(data, indent=2, sort_keys=True) + '\n').encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=output.parent, delete=False) as temp:
        temp.write(payload)
    os.replace(temp.name, output)
    print(json.dumps({'result': 'PASS', 'core': data['core'], 'parent': data['parent'],
                      'children': data['children'], 'mined_transaction_counts': [
                          len(a['block']['transactions']) for a in data['attempts']],
                      'dataset': str(output.relative_to(ROOT)), 'sha256': hashlib.sha256(payload).hexdigest()}))


if __name__ == '__main__':
    main()

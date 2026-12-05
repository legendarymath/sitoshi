"""Measure child-pays-for-parent pickup of an Hourglass canary fixture on stock Core."""

import base64
import hashlib
import json
import os
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


COIN = 100_000_000
VALUE = 2 * COIN
FLOOR = 10  # sat/vB
# Public regtest fixture scalar 1, compressed secp256k1 generator.
PUB = bytes.fromhex('0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
P2PK = b'\x21' + PUB + b'\xac'
WPKH = b'\x00\x14' + hashlib.new('ripemd160', hashlib.sha256(PUB).digest()).digest()
OUT = Path(__file__).resolve().parents[2] / 'benchmarks/hourglass_canary_package_pickup.json'


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def fixture_wif():
    payload = b'\xef' + (1).to_bytes(32, 'big') + b'\x01'
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    number = int.from_bytes(payload + checksum, 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    digits = []
    while number:
        number, digit = divmod(number, 58)
        digits.append(alphabet[digit])
    return ''.join(reversed(digits))


def sat(amount):
    value = Decimal(str(amount)) * COIN
    require(value == value.to_integral_value(), 'nonintegral satoshi amount')
    return int(value)


@contextmanager
def node():
    with tempfile.TemporaryDirectory(prefix='sitoshi-canary-package-') as directory:
        root = Path(directory)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [os.environ.get('BITCOIND') or 'bitcoind', '-regtest', '-server=1',
                f'-datadir={root}', f'-rpcport={port}', '-listen=0', '-connect=0',
                '-listenonion=0', '-dnsseed=0', '-printtoconsole=1',
                '-minrelaytxfee=0.00001000', f'-blockmintxfee={Decimal(FLOOR) * 1000 / COIN:.8f}']
        log = root / 'console.log'
        with log.open('wb') as stream:
            process = subprocess.Popen(args, stdout=stream, stderr=subprocess.STDOUT)
            try:
                def rpc(method, *params):
                    cookie = (root / 'regtest/.cookie').read_bytes().strip()
                    auth = 'Basic ' + base64.b64encode(cookie).decode('ascii')
                    data = json.dumps({'id': 1, 'method': method, 'params': params}).encode()
                    request = Request(f'http://127.0.0.1:{port}/', data=data,
                                      headers={'Authorization': auth, 'Content-Type': 'application/json'})
                    try:
                        with urlopen(request, timeout=30) as response:
                            body = json.load(response, parse_float=Decimal)
                    except HTTPError as exc:
                        raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
                    if body.get('error'):
                        raise RuntimeError(f'{method}: {body["error"]}')
                    return body['result']

                deadline = time.monotonic() + 45
                while True:
                    if process.poll() is not None:
                        raise RuntimeError(log.read_text(errors='replace')[-3000:])
                    try:
                        chain = rpc('getblockchaininfo')['chain']
                        break
                    except (FileNotFoundError, URLError, RuntimeError) as exc:
                        if time.monotonic() >= deadline:
                            raise RuntimeError('regtest RPC startup timed out') from exc
                        time.sleep(0.1)
                require(chain == 'regtest', 'unexpected RPC network')
                yield rpc
            finally:
                if process.poll() is None:
                    process.terminate()
                    try:
                        process.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait()


def submit(rpc, prev_txid, index, outputs):
    # All fixture counts and script lengths fit the one-byte CompactSize encoding.
    raw = bytearray(struct.pack('<iB', 2, 1))
    raw.extend(bytes.fromhex(prev_txid)[::-1])
    raw.extend(struct.pack('<IBI', index, 0, 0xffffffff))
    raw.append(len(outputs))
    for amount, script in outputs:
        require(0 < amount and len(script) < 253, 'unsupported fixture output')
        raw.extend(struct.pack('<QB', amount, len(script)))
        raw.extend(script)
    raw.extend(struct.pack('<I', 0))
    signed = rpc('signrawtransactionwithkey', raw.hex(), [fixture_wif()])
    require(signed['complete'], f'incomplete fixture signature: {signed.get("errors")}')
    return rpc('sendrawtransaction', signed['hex'])


def template(rpc):
    block = rpc('getblocktemplate', {'rules': ['segwit']})
    return {'parent': block['previousblockhash'], 'txids': [tx['txid'] for tx in block['transactions']]}


def exercise(rpc):
    descriptor = rpc('getdescriptorinfo', f'wpkh({PUB.hex()})')['descriptor']
    address = rpc('deriveaddresses', descriptor)[0]
    first = rpc('generatetoaddress', 101, address)[0]
    coinbase = rpc('getblock', first, 2)['tx'][0]
    reward, = [out for out in coinbase['vout'] if out['scriptPubKey']['hex'] == WPKH.hex()]
    change = sat(reward['value']) - 3 * VALUE - 10_000
    funding = submit(rpc, coinbase['txid'], reward['n'], [(VALUE, P2PK)] * 3 + [(change, WPKH)])
    tip = rpc('generatetoaddress', 1, address)[0]
    require(funding in rpc('getblock', tip)['tx'], 'funding transaction did not confirm')

    ids = {}
    fees = {'sponsored_parent': 400, 'unassisted_parent': 400, 'high_fee_control': 4000}
    for index, (name, fee) in enumerate(fees.items()):
        ids[name] = submit(rpc, funding, index, [(VALUE - fee, WPKH)])
    initial_pool = sorted(rpc('getrawmempool'))
    require(set(initial_pool) == set(ids.values()), 'initial mempool differs from fixture')
    before = template(rpc)
    require(before['txids'] == [ids['high_fee_control']], f'unexpected baseline template: {before}')

    fees['child'] = 4000
    ids['child'] = submit(rpc, ids['sponsored_parent'], 0, [(VALUE - fees['sponsored_parent'] - fees['child'], WPKH)])
    final_pool = sorted(rpc('getrawmempool'))
    require(set(final_pool) == set(ids.values()), 'mempool lost a fixture transaction')
    stats = {}
    for name, txid in ids.items():
        entry = rpc('getmempoolentry', txid)
        fee, size = sat(entry['fees']['base']), entry['vsize']
        require(fee == fees[name], f'{name} fee differs from signed fixture')
        stats[name] = {'txid': txid, 'fee_sat': fee, 'vbytes': size, 'depends': entry['depends']}
    parent, child = stats['sponsored_parent'], stats['child']
    require(child['depends'] == [parent['txid']], 'child does not spend the intended parent')
    for name in ('sponsored_parent', 'unassisted_parent'):
        require(stats[name]['fee_sat'] < FLOOR * stats[name]['vbytes'], f'{name} meets floor alone')
    control = stats['high_fee_control']
    require(control['fee_sat'] > FLOOR * control['vbytes'], 'positive control below floor')
    package_fee = parent['fee_sat'] + child['fee_sat']
    package_size = parent['vbytes'] + child['vbytes']
    require(package_fee > FLOOR * package_size, 'package below configured floor')

    # Core caches templates briefly after a mempool change. Keep the chain tip fixed.
    deadline = time.monotonic() + 30
    while True:
        after = template(rpc)
        require(before['parent'] == after['parent'] == tip, 'chain tip changed during comparison')
        if ids['child'] in after['txids']:
            break
        if time.monotonic() >= deadline:
            raise AssertionError(f'child absent after template refresh: {after}, package {package_fee}/{package_size}')
        time.sleep(0.25)
    expected = {ids[name] for name in ('sponsored_parent', 'child', 'high_fee_control')}
    require(set(after['txids']) == expected, f'unexpected post-child template: {after}')
    blockhash = rpc('generatetoaddress', 1, address)[0]
    block = rpc('getblock', blockhash)
    mined = block['tx'][1:]
    require(block['previousblockhash'] == tip and set(mined) == expected, f'unexpected mined block: {mined}')
    for order in (after['txids'], mined):
        require(order.index(parent['txid']) < order.index(child['txid']), 'child precedes parent')
    remaining = rpc('getrawmempool')
    require(remaining == [ids['unassisted_parent']], f'unexpected remaining mempool: {remaining}')
    return {'bitcoin_core': rpc('getnetworkinfo')['subversion'], 'network': 'regtest',
            'scope': 'Stock Core template selection for P2PK-to-P2WPKH withdrawals. Hourglass activation and miner population pickup are outside this fixture.',
            'mining_floor_sat_per_vb': FLOOR, 'withdrawal_prevout_sat': VALUE,
            'transactions': stats, 'package_fee_sat': package_fee, 'package_vbytes': package_size,
            'mempool_before_child': initial_pool, 'mempool_after_child': final_pool,
            'template_before_child': before, 'template_after_child': after,
            'mined_block': blockhash, 'mined_non_coinbase_txids': mined, 'remaining_mempool': remaining}


def main():
    with node() as rpc:
        result = exercise(rpc)
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    OUT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=OUT.parent, delete=False, encoding='utf-8') as stream:
        staged = Path(stream.name)
        json.dump(result, stream, indent=2, sort_keys=True)
        stream.write('\n')
    staged.replace(OUT)
    print(json.dumps({'bitcoin_core': result['bitcoin_core'], 'package_fee_sat': result['package_fee_sat'],
                      'package_vbytes': result['package_vbytes'], 'mined': [name for name, tx in result['transactions'].items() if tx['txid'] in result['mined_non_coinbase_txids']]}))
    print('PASS benchmarks/hourglass_canary_package_pickup.json')


if __name__ == '__main__':
    main()

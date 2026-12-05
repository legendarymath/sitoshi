"""Recover the R15 fee-and-local-relay predicate from partial observation records.

All fixture transactions spend confirmed coins and have no mempool ancestors.
A retained positive means this observer saw the transaction before mining. A
missing record leaves delivery unknown. The block and its spent outputs are
available when constructing the receipt. Miner receipt is outside this test.
"""
import base64
import hashlib
import itertools
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import ExitStack, contextmanager
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks/hourglass_r15_partial_relay_receipt.json'
MIN_VSIZE = 141


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def sats(amount):
    scaled = Decimal(str(amount)) * 100_000_000
    require(scaled == scaled.to_integral_value(), 'fractional satoshi from Core')
    return int(scaled)


def unused_ports(count):
    with ExitStack() as stack:
        sockets = [stack.enter_context(socket.socket()) for _ in range(count)]
        for sock in sockets:
            sock.bind(('127.0.0.1', 0))
        return [sock.getsockname()[1] for sock in sockets]


class Core:
    def __init__(self, directory, port):
        self.directory = directory
        self.url = f'http://127.0.0.1:{port}'

    def call(self, method, *params, wallet=None):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        auth = base64.b64encode(cookie).decode('ascii')
        suffix = '/wallet/' + quote(wallet, safe='') if wallet else '/'
        body = json.dumps(dict(jsonrpc='1.0', id='receipt', method=method, params=params)).encode()
        request = Request(self.url + suffix, body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(request, timeout=60) as response:
                reply = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode(errors="replace")}') from exc
        if reply['error'] is not None:
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']


def wait_for(check, label, seconds=75):
    stop = time.monotonic() + seconds
    while time.monotonic() < stop:
        if check():
            return
        time.sleep(0.15)
    raise TimeoutError(label)


@contextmanager
def node(directory, rpc_port, peer_port=None):
    directory.mkdir()
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        raise FileNotFoundError('bitcoind is required')
    args = [binary, '-regtest', f'-datadir={directory}', f'-rpcport={rpc_port}', '-server=1',
            '-connect=0', '-dnsseed=0', '-discover=0', '-listenonion=0', '-printtoconsole=0',
            '-acceptnonstdtxn=1', '-fallbackfee=0.0001']
    if peer_port is None:
        args.append('-listen=0')
    else:
        args.extend(['-listen=1', f'-port={peer_port}', f'-bind=127.0.0.1:{peer_port}'])
    core = Core(directory, rpc_port)
    with (directory / 'stderr.log').open('w') as log:
        process = subprocess.Popen(args, stdout=log, stderr=log)
        try:
            def ready():
                if process.poll() is not None:
                    details = (directory / 'stderr.log').read_text(errors='replace')
                    raise RuntimeError(f'bitcoind exited {process.returncode}: {details[-2500:]}')
                try:
                    return core.call('getblockchaininfo')['chain'] == 'regtest'
                except (OSError, URLError, RuntimeError):
                    return False
            wait_for(ready, 'regtest RPC startup')
            yield core
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def p2mr_script():
    tag = hashlib.sha256(b'TapLeaf').digest()
    leaf = bytes.fromhex('c00151')
    return b'\x52\x20' + hashlib.sha256(tag + tag + leaf).digest()


def signed_payment(wallet, coin, destinations, multiple, offset):
    # Fixed-width Taproot key-path signatures let the second pass set the fee
    # using Core's measured vsize. Every output script in this fixture is 34 B.
    def sign(fee):
        outpoint = bytes.fromhex(coin['txid'])[::-1] + struct.pack('<I', coin['vout'])
        raw = struct.pack('<i', 2) + b'\x01' + outpoint + bytes.fromhex('00feffffff')
        values = [sats(coin['amount']) - fee - 10_000 * (len(destinations) - 1)]
        values.extend([10_000] * (len(destinations) - 1))
        raw += bytes([len(destinations)])
        for value, script in zip(values, destinations):
            require(len(script) == 34 and value > 0, 'fixture output')
            raw += struct.pack('<QB', value, len(script)) + script
        result = wallet('signrawtransactionwithwallet', (raw + bytes(4)).hex())
        require(result['complete'], 'incomplete wallet signature')
        return result['hex'], wallet('decoderawtransaction', result['hex'])
    _, trial = sign(1000)
    target_fee = multiple * trial['vsize'] + offset
    raw, final = sign(target_fee)
    require(final['vsize'] == trial['vsize'], 'vsize changed after fee adjustment')
    return raw, final['txid'], target_fee


def mine_fixture(sender, observer, peer_port):
    sender.call('addnode', f'127.0.0.1:{peer_port}', 'onetry')
    wait_for(lambda: observer.call('getconnectioncount') == 1, 'isolated peer connection')
    sender.call('createwallet', 'payer')
    def wallet(method, *args):
        return sender.call(method, *args, wallet='payer')
    def taproot():
        addr = wallet('getnewaddress', '', 'bech32m')
        return bytes.fromhex(wallet('getaddressinfo', addr)['scriptPubKey'])
    mining_address = wallet('getnewaddress', '', 'bech32m')
    tip = sender.call('generatetoaddress', 106, mining_address)[-1]
    wait_for(lambda: observer.call('getbestblockhash') == tip, 'observer initial sync')
    coins = wallet('listunspent', 101)
    require(len(coins) >= 3, 'three mature independent coinbases required')
    cases = [('small_p2mr', [p2mr_script()], 2, 1),
             ('eligible_p2mr', [p2mr_script(), taproot()], 4, -1),
             ('eligible_taproot', [taproot(), taproot()], 4, 1)]
    expected = {}
    for coin, (name, scripts, multiplier, offset) in zip(coins, cases):
        raw, txid, fee = signed_payment(wallet, coin, scripts, multiplier, offset)
        require(sender.call('sendrawtransaction', raw) == txid, 'broadcast txid mismatch')
        expected[txid] = (name, fee, coin, scripts)
    wait_for(lambda: set(observer.call('getrawmempool')) == set(expected), 'peer relay before mining')
    for txid in expected:
        entry = observer.call('getmempoolentry', txid)
        require(entry['depends'] == [] and entry['ancestorcount'] == 1, 'unconfirmed dependency')
    blockhash = observer.call('generatetoaddress', 1, mining_address)[0]
    block = observer.call('getblock', blockhash, 3)
    require({tx['txid'] for tx in block['tx'][1:]} == set(expected), 'fixture block membership')
    rows = []
    for tx in block['tx'][1:]:
        name, target, coin, scripts = expected[tx['txid']]
        vin, = tx['vin']
        require((vin['txid'], vin['vout']) == (coin['txid'], coin['vout']), 'wrong outpoint')
        prevout = vin['prevout']
        require(prevout['generated'] and prevout['height'] < block['height'], 'unconfirmed prevout')
        require([v['scriptPubKey']['hex'] for v in tx['vout']] == [s.hex() for s in scripts], 'wrong funding script')
        fee = sats(prevout['value']) - sum(sats(out['value']) for out in tx['vout'])
        require(fee == target == sats(tx['fee']), 'fee reconstruction mismatch')
        require((tx['vsize'] >= MIN_VSIZE) == name.startswith('eligible_'), 'size control failed')
        rows.append(dict(name=name, txid=tx['txid'], vsize=tx['vsize'], fee_sat=fee,
                         weight_wu=tx['weight'], observed_before_mining=True))
    return blockhash, sorted(rows, key=lambda row: row['name'])


def minimum_rate(rows):
    return min((Fraction(r['fee_sat'], r['vsize']) for r in rows if r['vsize'] >= MIN_VSIZE), default=None)


def classify(known_min, possible_min, price):
    if known_min is not None and known_min < price:
        return 'present'
    if possible_min is None or possible_min >= price:
        return 'absent'
    return 'unresolved'


def encode_rate(value):
    return None if value is None else [value.numerator, value.denominator]


def replay(rows):
    # The oracle scans individual transactions for each completed delivery log.
    # The receipt evaluator reads just two minima and uses strict comparison.
    rates = sorted({Fraction(r['fee_sat'], r['vsize']) for r in rows})
    prices = {Fraction(i) for i in range(2, 1001)} | set(rates)
    prices.update((a + b) / 2 for a, b in zip(rates, rates[1:]))
    all_ids = set(range(len(rows)))
    masks = []
    compared = 0
    for flags in itertools.product((False, True), repeat=len(rows)):
        known = {i for i in all_ids if flags[i]}
        unknown = sorted(all_ids - known)
        completions = [known | {i for i, seen in zip(unknown, extra) if seen}
                       for extra in itertools.product((False, True), repeat=len(unknown))]
        known_min = minimum_rate(rows[i] for i in known)
        possible_min = minimum_rate(rows)
        counts = dict(present=0, absent=0, unresolved=0)
        for price in prices:
            outcomes = {any(rows[i]['vsize'] >= MIN_VSIZE and
                            rows[i]['fee_sat'] * price.denominator < rows[i]['vsize'] * price.numerator
                            for i in delivered) for delivered in completions}
            oracle = 'unresolved' if len(outcomes) == 2 else ('present' if True in outcomes else 'absent')
            actual = classify(known_min, possible_min, price)
            require(actual == oracle, f'receipt disagrees with oracle at {flags}, {price}')
            counts[actual] += 1
            compared += 1
        masks.append(dict(retained=[rows[i]['name'] for i in sorted(known)],
                          known_min_sat_per_vb=encode_rate(known_min),
                          possible_min_sat_per_vb=encode_rate(possible_min),
                          at_4_sat_per_vb=classify(known_min, possible_min, Fraction(4)),
                          counts=counts))
    return dict(mask_results=masks, distinct_quotes=len(prices), comparisons=compared)


def main():
    rpc_a, rpc_b, peer = unused_ports(3)
    with tempfile.TemporaryDirectory(prefix='sitoshi-r15-receipt-') as tmp:
        with node(Path(tmp) / 'sender', rpc_a) as a, node(Path(tmp) / 'observer', rpc_b, peer) as b:
            version = b.call('getnetworkinfo')['subversion']
            blockhash, rows = mine_fixture(a, b, peer)
    results = replay(rows)
    require({r['at_4_sat_per_vb'] for r in results['mask_results']} == {'present', 'unresolved'}, 'missing-log controls')
    small = [row for row in rows if row['name'] == 'small_p2mr']
    for control in ([], small):
        control_results = replay(control)
        require(all(r['counts']['absent'] == control_results['distinct_quotes'] for r in control_results['mask_results']),
                'empty or undersized control produced fee evidence')
    dataset = dict(schema=1, core=version, block_hash=blockhash, minimum_vsize=MIN_VSIZE,
                   scope='One peer observer. Missing observations modeled after capture. Exact fees known for all block transactions. All parents confirmed. P2MR funding only. Regtest accepts nonstandard transactions.',
                   source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                   rows=rows, controls=['empty candidate set', 'undersized P2MR funding only'], **results)
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=OUTPUT.parent, prefix=OUTPUT.stem + '.', delete=False) as fp:
        temp = Path(fp.name)
        try:
            json.dump(dataset, fp, indent=2, sort_keys=True, allow_nan=False)
            fp.write('\n')
        except BaseException:
            fp.close()
            temp.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temp.read_text()) == dataset, 'dataset failed JSON round-trip')
        os.replace(temp, OUTPUT)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps(dict(core=version, rows=rows, comparisons=results['comparisons'],
                          at_4=[(r['retained'], r['at_4_sat_per_vb']) for r in results['mask_results']]), sort_keys=True))
    print('PASS', OUTPUT.relative_to(ROOT))


if __name__ == '__main__':
    main()

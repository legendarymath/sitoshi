"""Measure signer transport for native Taproot funding bodies, full and stripped."""
import base64
import hashlib
import http.client
import io
import json
import os
from pathlib import Path
import platform
import random
import shutil
import socket
import statistics
import subprocess
import tempfile
import time
from decimal import Decimal


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_funding_witness_projection.json'
VERIFY = 'python3 implementation/regtest/sweep_funding_witness_projection.py'
SAT = 100_000_000
TRIALS = 12


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def exact(stream, size):
    data = stream.read(size)
    require(len(data) == size, 'short read')
    return data


def compact(stream, first=None):
    prefix = exact(stream, 1) if first is None else first
    tag = prefix[0]
    if tag < 253:
        return tag, prefix
    width, minimum = {253: (2, 253), 254: (4, 65536), 255: (8, 2**32)}[tag]
    tail = exact(stream, width)
    value = int.from_bytes(tail, 'little')
    require(value >= minimum, 'noncanonical CompactSize')
    return value, prefix + tail


def unsigned_global(encoded):
    # Core builds the PSBT. Its v0 unsigned transaction preserves scriptSig here
    # because every funding input spends a native SegWit output with empty scriptSig.
    stream = io.BytesIO(base64.b64decode(encoded, validate=True))
    require(exact(stream, 5) == bytes.fromhex('70736274ff'), 'PSBT magic')
    found = []
    while True:
        size, _ = compact(stream)
        if size == 0:
            break
        key = exact(stream, size)
        length, _ = compact(stream)
        value = exact(stream, length)
        if key == bytes(1):
            found.append(value)
    require(len(found) == 1, 'PSBT unsigned transaction')
    return found[0]


def recover(body, expected_txid, requested):
    require(0 < len(body) <= 4_000_000, 'wire envelope')
    rank = {vout: i for i, vout in enumerate(requested)}
    require(len(rank) == len(requested) and len(rank) > 0, 'request list')
    stream = io.BytesIO(body)
    digest = hashlib.sha256()
    committed = 0

    def commit(data):
        nonlocal committed
        committed += len(data)
        require(committed <= 1_000_000, 'stripped envelope')
        digest.update(data)
        return data

    def skip(length, hashed):
        while length:
            chunk = exact(stream, min(length, 4096))
            if hashed:
                commit(chunk)
            length -= len(chunk)

    def count(first=None, hashed=True):
        value, encoding = compact(stream, first)
        if hashed:
            commit(encoding)
        return value

    commit(exact(stream, 4))
    first = exact(stream, 1)
    witness = first == bytes(1)
    if witness:
        require(exact(stream, 1) == bytes([1]), 'witness flag')
    inputs = count(None if witness else first)
    require(inputs > 0, 'empty inputs')
    for _ in range(inputs):
        commit(exact(stream, 36))
        skip(count(), True)
        commit(exact(stream, 4))
    outputs = count()
    require(min(rank) >= 0 and max(rank) < outputs, 'requested vout')
    records = [None] * len(rank)
    for vout in range(outputs):
        amount = int.from_bytes(commit(exact(stream, 8)), 'little')
        width = count()
        if vout in rank:
            require(width == 34, 'selected script width')
            script = commit(exact(stream, width))
            require(script[:2] == bytes.fromhex('5120'), 'selected script type')
            records[rank[vout]] = (amount, script[2:])
        else:
            skip(width, True)
    if witness:
        for _ in range(inputs):
            for _ in range(count(hashed=False)):
                skip(count(hashed=False), False)
    commit(exact(stream, 4))
    require(stream.tell() == len(body), 'trailing bytes')
    txid = hashlib.sha256(digest.digest()).digest()[::-1].hex()
    require(txid == expected_txid, 'funding txid')
    return records, stream.tell(), committed


class Node:
    def __init__(self, directory):
        self.directory = directory
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        if not binary:
            candidates = [p for base in ('/workspace/sitoshi', '/opt', '/usr/local') for pattern in ('bin/bitcoind', 'bitcoin*/bin/bitcoind') for p in Path(base).glob(pattern)]
            require(len(candidates) > 0, 'bitcoind binary unavailable')
            binary = str(sorted(candidates)[0])
        self.process = subprocess.Popen([binary, '-regtest', '-server=1', '-listen=0', '-dnsseed=0', '-listenonion=0', '-printtoconsole=0', f'-datadir={directory}', f'-rpcport={self.port}'])

    def rpc(self, method, args=(), wallet=False):
        cookie = (self.directory / 'regtest/.cookie').read_bytes().strip()
        auth = 'Basic ' + base64.b64encode(cookie).decode('ascii')
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=60)
        try:
            conn.request('POST', '/wallet/funding' if wallet else '/', json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': list(args)}), {'Authorization': auth, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read(), parse_float=Decimal)
            if reply['error']:
                raise RuntimeError(str(reply['error']))
            return reply['result']
        finally:
            conn.close()

    def ready(self):
        deadline = time.monotonic() + 45
        while self.process.poll() is None and time.monotonic() < deadline:
            try:
                return self.rpc('getnetworkinfo')['subversion']
            except (OSError, RuntimeError, http.client.HTTPException):
                time.sleep(0.1)
        raise RuntimeError('private regtest node failed to start')

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def sats(amount):
    value = Decimal(amount) * SAT
    require(value == value.to_integral_value(), 'fractional satoshi')
    return int(value)


def funding(node, coins, destinations, miner):
    inputs = [{'txid': coin['txid'], 'vout': coin['vout']} for coin in coins]
    amounts = [1_000_000 + i for i in range(len(destinations) - 1)]
    amounts.append(sum(sats(c['amount']) for c in coins) - sum(amounts) - 30_000)
    outputs = [{address: format(Decimal(amount) / SAT, '.8f')} for address, amount in zip(destinations, amounts)]
    unsigned = node.rpc('createrawtransaction', [inputs, outputs])
    signed = node.rpc('signrawtransactionwithwallet', [unsigned], True)
    require(signed['complete'], 'incomplete funding signatures')
    txid = node.rpc('sendrawtransaction', [signed['hex']])
    block = node.rpc('generatetoaddress', [1, miner])[0]
    mined = node.rpc('getrawtransaction', [txid, True, block])
    require(mined['in_active_chain'] and mined['txid'] == txid and mined['hex'] == signed['hex'], 'mined readback')
    require(len(mined['vin']) == len(coins) and all(v['scriptSig']['hex'] == '' and v.get('txinwitness') for v in mined['vin']), 'native witness funding inputs')
    full = bytes.fromhex(mined['hex'])
    bare = unsigned_global(node.rpc('converttopsbt', [mined['hex'], True, True]))
    require(bare == bytes.fromhex(unsigned), 'Core unsigned serialization mismatch')
    stripped_view = node.rpc('decoderawtransaction', [bare.hex(), False])
    require(stripped_view['txid'] == txid and stripped_view['hash'] == txid and mined['hash'] != txid, 'Core funding identities')
    require(len(full) == mined['size'] and 3 * len(bare) + len(full) == mined['weight'], 'Core weight readback')
    require([sats(v['value']) for v in mined['vout']] == amounts, 'Core output amounts')
    return txid, block, mined, {'full': full, 'stripped': bare}


def must_refuse(body, txid, request, expected):
    try:
        recover(body, txid, request)
    except ValueError as error:
        require(str(error) == expected, f'expected {expected}, received {error}')
        return
    raise ValueError(f'missing refusal: {expected}')


def measure(node):
    core = node.ready()
    node.rpc('createwallet', ['funding'])
    def address():
        return node.rpc('getnewaddress', ['', 'bech32m'], True)
    miner = address()
    node.rpc('generatetoaddress', [190, miner])
    coins = sorted(node.rpc('listunspent', [101], True), key=lambda coin: (coin['txid'], coin['vout']))
    require(len(coins) >= 81, 'mature funding coins')
    destinations = [address() for _ in range(64)]
    rows = []
    fixtures = []
    start = 0
    refusals = 0
    for n in (1, 16, 64):
        txid, block, mined, bodies = funding(node, coins[start:start+n], destinations, miner)
        start += n
        fixtures.append({'input_count': n, 'txid': txid, 'wtxid': mined['hash'], 'blockhash': block, 'weight_wu': mined['weight'], 'full_hex': bodies['full'].hex(), 'stripped_hex': bodies['stripped'].hex()})
        order = list(range(64))
        random.Random(103000 + n).shuffle(order)
        for selected in (1, 64):
            request = order[:selected]
            oracle = [(sats(mined['vout'][i]['value']), bytes.fromhex(mined['vout'][i]['scriptPubKey']['hex'])[2:]) for i in request]
            samples = {mode: [] for mode in bodies}
            for trial in range(-1, TRIALS):
                for mode in (('full', 'stripped') if trial % 2 == 0 else ('stripped', 'full')):
                    body = bodies[mode]
                    t0 = time.thread_time_ns()
                    records, consumed, committed = recover(body, txid, request)
                    elapsed = time.thread_time_ns() - t0
                    require(records == oracle and consumed == len(body) and committed == len(bodies['stripped']), 'signer readback')
                    if trial >= 0:
                        samples[mode].append(elapsed)
            rows.append({'inputs': n, 'outputs': 64, 'selected_vouts': request, 'full_transport_bytes': len(bodies['full']), 'stripped_transport_bytes': len(bodies['stripped']), 'transport_bytes_saved': len(bodies['full']) - len(bodies['stripped']), 'txid_preimage_bytes_each_mode': len(bodies['stripped']), 'lookup_thread_cpu_ns': samples, 'median_thread_cpu_ns': {k: statistics.median(v) for k, v in samples.items()}})
        for body in bodies.values():
            changed = body[:-1] + bytes([body[-1] ^ 1])
            for candidate, request, reason in [(changed, [0], 'funding txid'), (body[:-1], [0], 'short read'), (body + bytes(1), [0], 'trailing bytes'), (body, [0, 0], 'request list'), (body, [64], 'requested vout')]:
                must_refuse(candidate, txid, request, reason)
                refusals += 1
    return {'result': 'PASS', 'core': core, 'python': platform.python_version(), 'machine': platform.machine(), 'verify_cmd': VERIFY, 'scope': 'Native Taproot funding input fixtures. Signer checks selected outputs against a separately supplied expected txid. Inclusion is established by the fixture node. CPU samples cover in-memory signer parsing and txid hashing only. Host projection, RPC, transport latency and signature verification are outside the timer.', 'refusal_checks': refusals, 'fixtures': fixtures, 'rows': rows}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-funding-projection-') as temp:
        node = Node(Path(temp))
        try:
            report = measure(node)
        finally:
            node.close()
    require(len(report['rows']) == 6 and report['refusal_checks'] == 30, 'incomplete benchmark')
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as handle:
        json.dump(report, handle, indent=2, allow_nan=False)
        handle.write('\n')
    os.replace(handle.name, DATASET)
    summary = [{k: row[k] for k in ('inputs', 'full_transport_bytes', 'stripped_transport_bytes', 'transport_bytes_saved', 'median_thread_cpu_ns')} | {'selected': len(row['selected_vouts'])} for row in report['rows']]
    print(json.dumps({'result': 'PASS', 'core': report['core'], 'dataset': str(DATASET.relative_to(ROOT)), 'refusals': report['refusal_checks'], 'summary': summary}))


if __name__ == '__main__':
    main()

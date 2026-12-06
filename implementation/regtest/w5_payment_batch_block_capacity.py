"""Mine W5-sized payments on a private stock Core regtest node.

The witness items are opaque byte fixtures. Stock Core accepts the witness-v2
carrier. This experiment tests serialization and UTXO consumption. It does not
exercise a W5 signature interpreter. Each payment has its own input and output,
including in the batched case. Funding and payments conserve value exactly.
"""
import base64
import hashlib
import json
import os
import secrets
import shutil
import socket
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from decimal import Decimal
from pathlib import Path


CAP = 4_000_000
VALUE = 10_000
DATASET = Path('benchmarks/w5_payment_batch_block_capacity.json')
# Public key bytes, signature bytes, T2150 physical WU and charged WU.
SCHEMES = {'FA': (897, 666, 2049, 2049), 'ML': (1312, 2420, 4218, 4387),
           'SLH': (32, 7856, 8372, 28585)}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def le(n, width):
    return n.to_bytes(width, 'little')


def compact(n):
    if n < 253:
        return le(n, 1)
    if n <= 0xffff:
        return b'\xfd' + le(n, 2)
    if n <= 0xffffffff:
        return b'\xfe' + le(n, 4)
    return b'\xff' + le(n, 8)


def field(data):
    return compact(len(data)) + data


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def v2(label):
    return b'\x52\x20' + hashlib.sha256(label).digest()


def txin(txid, index):
    return bytes.fromhex(txid)[::-1] + le(index, 4) + b'\x00' + b'\xff' * 4


def txout(value, script):
    return le(value, 8) + field(script)


def serialize(inputs, outputs, witnesses=None):
    body = compact(len(inputs)) + b''.join(inputs) + compact(len(outputs)) + b''.join(outputs)
    stripped = le(2, 4) + body + le(0, 4)
    if witnesses is None:
        return stripped, 4 * len(stripped)
    check(len(witnesses) == len(inputs), 'missing input witness')
    raw = le(2, 4) + b'\x00\x01' + body + b''.join(witnesses) + le(0, 4)
    return raw, 3 * len(stripped) + len(raw)


def payment(funder, indices, scheme):
    pk_bytes, sig_bytes, single_wu, _ = SCHEMES[scheme]
    inputs, outputs, witnesses = [], [], []
    for index in indices:
        label = scheme.encode() + le(index, 4)
        inputs.append(txin(funder, index))
        outputs.append(txout(VALUE, v2(b'destination' + label)))
        sig = hashlib.shake_256(b'size-fixture/sig' + label).digest(sig_bytes)
        key = hashlib.shake_256(b'size-fixture/key' + label).digest(pk_bytes)
        # Inert 34-byte leaf. No signature authority is attributed to these bytes.
        leaf = b'\x20' + hashlib.sha256(key).digest() + b'\x6a'
        control = b'\xc1' + hashlib.shake_256(b'path' + label).digest(64)
        witnesses.append(b'\x04' + b''.join(field(item) for item in (sig, key, leaf, control)))
    raw, weight = serialize(inputs, outputs, witnesses)
    # Version, locktime and two one-byte counts weigh 40 WU. Marker/flag add 2.
    check(weight == len(inputs) * (single_wu - 42) + 42, 'serialized W5 layout differs')
    return raw, weight


def cost(n, batch, scheme, fixed_frame):
    txs = (n + batch - 1) // batch
    charged_single = SCHEMES[scheme][3]
    return fixed_frame + 4 * len(compact(1 + txs)) + n * (charged_single - 42) + 42 * txs


def limit(batch, scheme, frame):
    low, high = 0, CAP // (SCHEMES[scheme][3] - 42) + 1
    while high - low > 1:
        mid = (high + low) // 2
        if cost(mid, batch, scheme, frame) <= CAP:
            low = mid
        else:
            high = mid
    return low


class Node:
    def __init__(self, directory):
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        check(binary, 'bitcoind is required on the RunPod')
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        password = secrets.token_hex(24)
        self.url = 'http://127.0.0.1:' + str(port)
        self.auth = 'Basic ' + base64.b64encode(('bench:' + password).encode()).decode()
        self.http = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        self.process = subprocess.Popen([binary, '-regtest', '-server=1', '-listen=0', '-connect=0',
            '-dnsseed=0', '-printtoconsole=0', '-datadir=' + directory, '-rpcbind=127.0.0.1',
            '-rpcallowip=127.0.0.1', '-rpcport=' + str(port), '-rpcuser=bench', '-rpcpassword=' + password],
            stdout=subprocess.DEVNULL)

    def rpc(self, method, *params):
        payload = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        request = urllib.request.Request(self.url, payload, {'Content-Type': 'application/json',
                                                            'Authorization': self.auth})
        try:
            with self.http.open(request, timeout=120) as response:
                reply = json.load(response, parse_float=Decimal)
        except urllib.error.HTTPError as error:
            detail = error.read().decode(errors='replace')[:1200]
            raise RuntimeError(f'{method} HTTP {error.code}: {detail}') from error
        if reply.get('error'):
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']

    def ready(self):
        deadline = time.monotonic() + 45
        while True:
            check(self.process.poll() is None, 'private bitcoind exited at startup')
            try:
                info = self.rpc('getblockchaininfo')
                break
            except (OSError, RuntimeError):
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.15)
        check(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected fresh regtest chain')

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def mine(node, descriptor, transactions):
    return node.rpc('generateblock', descriptor, [raw.hex() for raw in transactions])['hash']


def inspect_block(node, block_hash, records):
    info = node.rpc('getblock', block_hash, 1)
    wire = bytes.fromhex(node.rpc('getblock', block_hash, 0))
    coinbase = node.rpc('getrawtransaction', info['tx'][0], True, block_hash)
    count = compact(len(records) + 1)
    check(node.rpc('getbestblockhash') == block_hash, 'block did not become active')
    check(info['nTx'] == len(records) + 1, 'unexpected transactions in block')
    check(hash256(wire[:80])[::-1].hex() == block_hash, 'header mismatch')
    rebuilt = wire[:80] + count + bytes.fromhex(coinbase['hex']) + b''.join(raw for raw, _ in records)
    check(wire == rebuilt and info['size'] == len(wire), 'Core block bytes differ from submitted bytes')
    fixed = 80 * 4 + coinbase['weight']
    frame = fixed + 4 * len(count)
    check(frame + sum(weight for _, weight in records) == info['weight'], 'Core block weight mismatch')
    return {'height': info['height'], 'block_hash': block_hash, 'block_bytes': len(wire),
            'core_weight_WU': info['weight'], 'fixed_frame_WU': fixed, 'frame_WU': frame,
            'coinbase_WU': coinbase['weight'], 'transaction_count_bytes': len(count)}


def experiment(node):
    descriptor = node.rpc('getdescriptorinfo', 'raw(51)')['descriptor']
    hashes = node.rpc('generatetodescriptor', 101, descriptor)
    coinbase = node.rpc('getblock', hashes[0], 2)['tx'][0]
    check(coinbase['vout'][0]['scriptPubKey']['hex'] == '51', 'unexpected mining destination')
    coin_value = int(Decimal(coinbase['vout'][0]['value']) * 100_000_000)
    cells = [(scheme, batch) for scheme in SCHEMES for batch in (1, 16)]
    reserved, next_index = {}, 1  # Output zero funds the framing calibration.
    for scheme, batch in cells:
        reserved[scheme, batch] = next_index
        next_index += limit(batch, scheme, 0)
    change = coin_value - next_index * VALUE
    check(change > 0, 'funding coin too small')
    outputs = [txout(VALUE, v2(b'fund' + le(i, 4))) for i in range(next_index)]
    funding, _ = serialize([txin(coinbase['txid'], 0)], outputs + [txout(change, b'\x51')])
    funder = hash256(funding)[::-1].hex()
    mine(node, descriptor, [funding])
    probe = payment(funder, [0], 'FA')
    calibration = inspect_block(node, mine(node, descriptor, [probe[0]]), [probe])
    fixed = calibration['fixed_frame_WU']
    rows = []
    for scheme, batch in cells:
        start = reserved[scheme, batch]
        n = limit(batch, scheme, fixed)
        records = [payment(funder, range(start + i, start + min(i + batch, n)), scheme)
                   for i in range(0, n, batch)]
        block_hash = mine(node, descriptor, [raw for raw, _ in records])
        row = inspect_block(node, block_hash, records)
        debit = SCHEMES[scheme][3] - SCHEMES[scheme][2]
        charged = row['core_weight_WU'] + n * debit
        observed_fixed = row['fixed_frame_WU']
        next_cost = cost(n + 1, batch, scheme, observed_fixed)
        check(charged == cost(n, batch, scheme, observed_fixed), 'modeled and measured framing disagree')
        check(charged <= CAP < next_cost, 'whole-payment boundary moved under mined coinbase')
        check(node.rpc('gettxout', funder, start) is None, 'first funding output remains unspent')
        check(node.rpc('gettxout', funder, start + n - 1) is None, 'last funding output remains unspent')
        row.update(scheme=scheme, batch_limit=batch, payments=n, payment_transactions=len(records),
                   modeled_charge_WU=charged, spare_charged_WU=CAP-charged,
                   modeled_one_more_payment_WU=next_cost, extra_charge_per_input_WU=debit)
        rows.append(row)
    gain = {scheme: next(r['payments'] for r in rows if r['scheme'] == scheme and r['batch_limit'] == 16)
                    - next(r['payments'] for r in rows if r['scheme'] == scheme and r['batch_limit'] == 1)
            for scheme in SCHEMES}
    return {'status': 'PASS', 'bitcoin_core': node.rpc('getnetworkinfo')['subversion'],
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'scope': 'Direct-mined stock witness-v2 size fixtures. W5 per-input surcharges applied offline. One funded input and one destination per payment. No mempool or PQ signature validation.',
            'weight_limit_WU': CAP, 'calibration': calibration, 'rows': rows,
            'additional_payments_per_block_at_batch_16': gain}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-w5-batch-') as directory:
        node = Node(directory)
        try:
            node.ready()
            result = experiment(node)
        finally:
            node.close()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent,
                                     prefix=DATASET.stem + '.', delete=False) as handle:
        staged = Path(handle.name)
        json.dump(result, handle, indent=2, sort_keys=True)
        handle.write('\n')
    try:
        check(json.loads(staged.read_text(encoding='utf-8')) == result, 'dataset round trip failed')
        os.replace(staged, DATASET)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET), 'bitcoin_core': result['bitcoin_core'],
                      'payments': [[r['scheme'], r['batch_limit'], r['payments']] for r in result['rows']],
                      'additional_payments': result['additional_payments_per_block_at_batch_16'],
                      'dataset_sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest()}))


if __name__ == '__main__':
    main()

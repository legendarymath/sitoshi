"""Measure deposit batching with Bitcoin Core regtest and dumptxoutset."""
import base64
import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from decimal import Decimal
from pathlib import Path


COUNT = 256
DEPOSIT = 100_000
FEE_PER_DEPOSIT = 1_000
FIELD = 2**256 - 2**32 - 977
GENERATOR = (int('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798', 16),
             int('483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8', 16))
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'pq_deposit_utxo_snapshot_batches.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash_id(data):
    return sha(sha(data))[::-1].hex()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    raise ValueError('count outside fixture range')


def field(data):
    return compact(len(data)) + data


def deposit_scripts():
    scripts = {name: [] for name in ('p2wpkh', 'p2tr', 'p2mr')}
    leaf_tag = sha(b'TapLeaf')
    gx, gy = GENERATOR
    x, y = GENERATOR
    for _ in range(COUNT):
        require((y*y - x*x*x - 7) % FIELD == 0, 'fixture point off curve')
        key = x.to_bytes(32, 'big')
        compressed = bytes([2 + (y & 1)]) + key
        key_hash = hashlib.new('ripemd160', sha(compressed)).digest()
        leaf = b'\x20' + key + b'\xac'
        root = sha(leaf_tag + leaf_tag + b'\xc0' + field(leaf))
        scripts['p2wpkh'].append(b'\x00\x14' + key_hash)
        scripts['p2tr'].append(b'\x51\x20' + key)
        scripts['p2mr'].append(b'\x52\x20' + root)
        if x == gx:
            slope = 3*x*x * pow(2*y, -1, FIELD)
        else:
            slope = (y-gy) * pow(x-gx, -1, FIELD)
        next_x = (slope*slope - x - gx) % FIELD
        x, y = next_x, (slope*(x-next_x) - y) % FIELD
    for name, outputs in scripts.items():
        require(len(set(outputs)) == COUNT, 'duplicate deposit script in ' + name)
    return scripts


def spend(outpoints, outputs):
    version = struct.pack('<I', 2)
    inputs = compact(len(outpoints)) + b''.join(
        bytes.fromhex(txid)[::-1] + struct.pack('<I', index) + b'\x00' + b'\xff'*4
        for txid, index in outpoints)
    payments = compact(len(outputs)) + b''.join(
        struct.pack('<Q', amount) + field(script) for amount, script in outputs)
    locktime = bytes(4)
    stripped = version + inputs + payments + locktime
    # Every funding output is native P2WSH with the one-byte witness script OP_TRUE.
    witness = b'\x01\x01\x51' * len(outpoints)
    raw = version + b'\x00\x01' + inputs + payments + witness + locktime
    return {'hex': raw.hex(), 'txid': hash_id(stripped), 'wtxid': hash_id(raw),
            'weight': 3*len(stripped) + len(raw), 'wire_bytes': len(raw)}


class Node:
    def __init__(self, directory, executable):
        self.directory = directory
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            self.port = probe.getsockname()[1]
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        self.process = subprocess.Popen([
            executable, '-regtest', '-server', '-listen=0', '-connect=0', '-discover=0',
            '-dnsseed=0', '-persistmempool=0', '-printtoconsole=0',
            '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={self.port}',
            f'-datadir={directory}'], stdout=subprocess.DEVNULL)

    def rpc(self, method, *params):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        body = json.dumps({'jsonrpc': '1.0', 'id': 'snapshot', 'method': method,
                           'params': params}).encode()
        request = urllib.request.Request(f'http://127.0.0.1:{self.port}/', data=body,
            headers={'Authorization': 'Basic ' + base64.b64encode(cookie).decode(),
                     'Content-Type': 'application/json'})
        try:
            with self.opener.open(request, timeout=90) as response:
                reply = json.load(response, parse_float=Decimal)
        except urllib.error.HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if reply.get('error'):
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']

    def ready(self):
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            if self.process.poll() is not None:
                raise RuntimeError(f'bitcoind exited {self.process.returncode} during startup')
            try:
                return self.rpc('getnetworkinfo')['subversion']
            except (OSError, RuntimeError):
                time.sleep(0.15)
        raise TimeoutError('regtest RPC startup')

    def close(self):
        if self.process.poll() is None:
            try:
                self.rpc('stop')
                self.process.wait(timeout=30)
            except (OSError, RuntimeError, subprocess.TimeoutExpired):
                self.process.terminate()
                self.process.wait(timeout=30)


def snapshot(node, label, tip):
    path = node.directory / (label + '.dat')
    info = node.rpc('dumptxoutset', str(path))
    require(info['base_hash'] == tip, 'snapshot tip differs from mined tip')
    data = path.read_bytes()
    path.unlink()
    return {'bytes': len(data), 'coins': info['coins_written'], 'sha256': sha(data).hex()}


def satoshis(output):
    return int(Decimal(str(output['value'])) * 100_000_000)


def run(node):
    version = node.ready()
    scripts = deposit_scripts()
    fund_script = b'\x00\x20' + sha(b'\x51')
    descriptor = node.rpc('getdescriptorinfo', f'raw({fund_script.hex()})')['descriptor']
    address = node.rpc('deriveaddresses', descriptor)[0]
    first = node.rpc('generatetoaddress', 101, address)[0]
    coinbase = node.rpc('getblock', first, 2)['tx'][0]
    funding_coin = next(o for o in coinbase['vout'] if o['scriptPubKey']['hex'] == fund_script.hex())
    unit = DEPOSIT + FEE_PER_DEPOSIT
    change = satoshis(funding_coin) - unit*COUNT - 1_000
    require(change > 0, 'insufficient fixture subsidy')
    parent = spend([(coinbase['txid'], funding_coin['n'])],
                   [(unit, fund_script)]*COUNT + [(change, fund_script)])
    anchor = node.rpc('generateblock', address, [parent['hex']])['hash']
    parent_block = node.rpc('getblock', anchor, 2)
    require([t['txid'] for t in parent_block['tx'][1:]] == [parent['txid']], 'funding block mismatch')
    base = snapshot(node, 'base', anchor)
    rows = []
    for name, destinations in scripts.items():
        for batch in (COUNT, 16, 1):
            require(node.rpc('getbestblockhash') == anchor, 'starting UTXO set changed')
            payments = []
            for start in range(0, COUNT, batch):
                points = [(parent['txid'], i) for i in range(start, start + batch)]
                payments.append(spend(points, [(DEPOSIT, s) for s in destinations[start:start+batch]]))
            # An explicit generateblock transaction list isolates each alternative from the mempool.
            tip = node.rpc('generateblock', address, [t['hex'] for t in payments])['hash']
            block = node.rpc('getblock', tip, 2)
            mined = block['tx'][1:]
            require(block['previousblockhash'] == anchor, 'wrong parent')
            require([(t['txid'], t['hash'], t['weight']) for t in mined] ==
                    [(t['txid'], t['wtxid'], t['weight']) for t in payments], 'mined bytes differ')
            inputs = [(v['txid'], v['vout']) for t in mined for v in t['vin']]
            require(inputs == [(parent['txid'], i) for i in range(COUNT)], 'different funding inputs')
            outputs = [v for t in mined for v in t['vout']]
            require([(satoshis(v), v['scriptPubKey']['hex']) for v in outputs] ==
                    [(DEPOSIT, s.hex()) for s in destinations], 'different recipients or amounts')
            after = snapshot(node, f'{name}-{batch}', tip)
            require(after['coins'] == base['coins'] + 1, 'expected only one net new coinbase output')
            rows.append({'output_form': name, 'deposits_per_transaction': batch,
                         'payment_transactions': len(mined), 'tip': tip, 'snapshot': after,
                         'snapshot_bytes_minus_funding_tip': after['bytes'] - base['bytes'],
                         'payment_weight_wu': sum(t['weight'] for t in mined),
                         'payment_wire_bytes': sum(t['size'] for t in mined),
                         'coinbase_weight_wu': block['tx'][0]['weight'],
                         'total_fee_sat': unit*COUNT - sum(map(satoshis, outputs))})
            node.rpc('invalidateblock', tip)
    require(node.rpc('getbestblockhash') == anchor, 'final rollback tip differs')
    require(snapshot(node, 'restored', anchor) == base, 'funding snapshot failed byte-exact rollback')
    for batch in (COUNT, 16, 1):
        weights = {r['output_form']: r['payment_weight_wu'] for r in rows
                   if r['deposits_per_transaction'] == batch}
        require(weights['p2mr'] == weights['p2tr'], '32-byte output weight mismatch')
        require(weights['p2tr'] - weights['p2wpkh'] == 4*12*COUNT, 'program length accounting')
    require({r['total_fee_sat'] for r in rows} == {COUNT*FEE_PER_DEPOSIT}, 'fee mismatch')
    comparison = {}
    for name in scripts:
        by_batch = {r['deposits_per_transaction']: r for r in rows if r['output_form'] == name}
        comparison[name] = {
            'singleton_minus_full_batch_snapshot_bytes': by_batch[1]['snapshot']['bytes'] - by_batch[COUNT]['snapshot']['bytes'],
            'singleton_minus_full_batch_payment_wu': by_batch[1]['payment_weight_wu'] - by_batch[COUNT]['payment_weight_wu']}
    return {'status': 'PASS', 'bitcoin_core': version, 'source_sha256': sha(Path(__file__).read_bytes()).hex(),
            'deposits': COUNT, 'recipient_sat': DEPOSIT, 'funding_tip': anchor, 'base_snapshot': base,
            'scope': 'Bitcoin Core UTXO export file size and mined payment serialization. P2MR uses OP_2 PUSH32 with one fixture CHECKSIG leaf. PQ spend validation, release approval and LevelDB disk usage are outside this measurement.',
            'comparison': comparison, 'rows': rows}


def main():
    executable = shutil.which('bitcoind')
    require(executable is not None, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-deposit-snapshots-') as directory:
        node = Node(Path(directory), executable)
        try:
            result = run(node)
        finally:
            node.close()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    encoded = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as temp:
        temp.write(encoded)
        temporary_path = temp.name
    try:
        os.replace(temporary_path, DATASET)
    finally:
        Path(temporary_path).unlink(missing_ok=True)
    require(sha(DATASET.read_bytes()) == sha(encoded), 'dataset write mismatch')
    print(json.dumps({'status': 'PASS', 'bitcoin_core': result['bitcoin_core'],
                      'dataset': str(DATASET.relative_to(ROOT)), 'sha256': sha(encoded).hex(),
                      'comparison': result['comparison']}))


if __name__ == '__main__':
    main()

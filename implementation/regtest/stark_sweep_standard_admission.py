"""Measure Core standard mempool admission for the four Turn 375 witness shapes."""

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import ProxyHandler, Request, build_opener


VALUE = 10_000_000
FEE = 1_000_000
LIMIT = 400_000
PROOF_LENGTHS = {1: 527_844, 2: 578_212}
REPORT = 'benchmarks/stark_sweep_standard_admission.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def vector(data):
    return compact(len(data)) + data


def serialize(inputs, outputs, stacks=None):
    vin = compact(len(inputs)) + b''.join(bytes.fromhex(txid)[::-1] + struct.pack('<I', index) + b'\x00' + struct.pack('<I', 0xfffffffd) for txid, index in inputs)
    vout = compact(len(outputs)) + b''.join(struct.pack('<Q', value) + vector(script) for value, script in outputs)
    version = struct.pack('<I', 2)
    locktime = bytes(4)
    if stacks is None:
        return version + vin + vout + locktime
    require(len(inputs) == len(stacks), 'witness stack count differs from input count')
    witness = b''.join(compact(len(items)) + b''.join(vector(item) for item in items) for items in stacks)
    return version + b'\x00\x01' + vin + vout + witness + locktime


class Core:
    def __init__(self, directory, port):
        self.url = f'http://127.0.0.1:{port}'
        self.cookie = directory / 'regtest' / '.cookie'
        self.http = build_opener(ProxyHandler({}))

    def call(self, method, *params, wallet=False):
        endpoint = self.url + ('/wallet/' + quote('admission') if wallet else '/')
        body = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': params}).encode()
        token = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        request = Request(endpoint, data=body, headers={'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
        try:
            with self.http.open(request, timeout=60) as response:
                result = json.loads(response.read(), parse_float=Decimal)
        except HTTPError as error:
            with error:
                result = json.loads(error.read(), parse_float=Decimal)
        if result.get('error') is not None:
            raise RuntimeError(f'{method}: {result["error"]}')
        return result['result']

    def sign(self, raw):
        signed = self.call('signrawtransactionwithwallet', raw.hex(), wallet=True)
        require(signed['complete'], 'wallet did not finish signing')
        return signed['hex']

    def admission(self, raw_hex):
        decoded = self.call('decoderawtransaction', raw_hex)
        result, = self.call('testmempoolaccept', [raw_hex], 0)
        require(result['txid'] == decoded['txid'] and result['wtxid'] == decoded['hash'], 'RPC transaction identity mismatch')
        row = {'weight_wu': decoded['weight'], 'vsize': decoded['vsize'], 'allowed': result['allowed'], 'reject_reason': result.get('reject-reason')}
        if row['allowed']:
            require(result['vsize'] == decoded['vsize'], 'admission and decoding disagree on vsize')
            require(result['fees']['base'] * 100_000_000 == FEE, 'unexpected accepted fee')
        else:
            require(bool(row['reject_reason']), 'missing policy rejection reason')
        return row


def measure(core):
    info = core.call('getnetworkinfo')
    require(core.call('getblockchaininfo')['chain'] == 'regtest', 'private regtest required')
    core.call('createwallet', 'admission')
    address = core.call('getnewaddress', '', 'bech32m', wallet=True)
    pay = bytes.fromhex(core.call('getaddressinfo', address, wallet=True)['scriptPubKey'])
    require(len(pay) == 34 and pay[:2] == b'\x51\x20', 'Taproot control output required')
    core.call('generatetoaddress', 101, address)
    coin = next(c for c in core.call('listunspent', 1, wallet=True) if c['spendable'] and c['amount'] * 100_000_000 > 3 * VALUE + 2000)
    amount = int(coin['amount'] * 100_000_000)
    programs = [b'\x52\x20' + hashlib.sha256(f'sitoshi/admission/{i}'.encode()).digest() for i in range(2)]
    outputs = [(VALUE, p) for p in programs] + [(VALUE, pay), (amount - 3 * VALUE - 2000, pay)]
    funding = core.sign(serialize([(coin['txid'], coin['vout'])], outputs))
    txid = core.call('decoderawtransaction', funding)['txid']
    block = core.call('generateblock', address, [funding])['hash']
    require(txid in core.call('getblock', block, 1)['tx'], 'fixture funding was not mined')
    for index, (value, script) in enumerate(outputs[:3]):
        prevout = core.call('gettxout', txid, index)
        require(prevout['scriptPubKey']['hex'] == script.hex() and prevout['value'] * 100_000_000 == value, 'funding prevout mismatch')

    def destinations(n):
        half = (n * VALUE - FEE) // 2
        return [(half, pay), (n * VALUE - FEE - half, pay)]

    control = core.admission(core.sign(serialize([(txid, 2)], destinations(1))))
    require(control['allowed'], f'signed Taproot positive control failed: {control}')

    def shape(n, lengths):
        inputs = [(txid, i) for i in range(n)]
        outputs = destinations(n)
        stacks = [[bytes(length) for length in lengths]] + [[] for _ in range(n - 1)]
        base = serialize(inputs, outputs)
        raw = serialize(inputs, outputs, stacks)
        return raw, 3 * len(base) + len(raw)

    def probe(n, lengths):
        raw, weight = shape(n, lengths)
        row = core.admission(raw.hex())
        require(row['weight_wu'] == weight, 'Core and independent BIP-141 weights differ')
        row.update(inputs=n, stripped_bytes=len(serialize([(txid, i) for i in range(n)], destinations(n))), total_bytes=len(raw), witness_item_bytes=[lengths] + [[] for _ in range(n - 1)])
        return row

    def size_rejection(row):
        return 'tx-size' in (row['reject_reason'] or '')

    def check_below_limit(row):
        reason = (row['reject_reason'] or '').lower()
        require(row['allowed'] or 'witness' in reason or 'nonstandard' in reason, f'unexplained below-limit refusal: {row}')
        require(not size_rejection(row), f'unexpected size refusal: {row}')

    sweeps = {}
    boundaries = []
    for n, proof_size in PROOF_LENGTHS.items():
        tree = probe(n, [1312, 2420, 32 if n == 1 else 33])
        require(tree['weight_wu'] == {1: 4322, 2: 4488}[n], 'tree framing differs from Turn 375')
        check_below_limit(tree)
        proof = probe(n, [proof_size])
        require(size_rejection(proof), f'expected a standard transaction size refusal: {proof}')
        if n == 2:
            require(proof['weight_wu'] == 578_933, 'two-input proof framing differs from Turn 375')
        sweeps[f'tree_{n}'] = tree
        sweeps[f'stark_{n}'] = proof
        anchor_length = 90_000
        _, anchor_weight = shape(n, [anchor_length])
        for target in (LIMIT - 1, LIMIT, LIMIT + 1):
            length = anchor_length + target - anchor_weight
            require(len(compact(length)) == len(compact(anchor_length)), 'CompactSize width changed during calibration')
            row = probe(n, [length])
            require(row['weight_wu'] == target, 'calibrated boundary weight mismatch')
            if target > LIMIT:
                require(size_rejection(row), f'missing size refusal above the boundary: {row}')
            else:
                check_below_limit(row)
            boundaries.append(row)
    require(core.call('getrawmempool') == [], 'admission probes modified the mempool')
    return {'schema': 'sitoshi/stark-sweep-standard-admission/1', 'core': info['subversion'], 'core_version': info['version'], 'chain': 'regtest', 'acceptnonstdtxn': False, 'fee_sat_per_candidate': FEE, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'control': control, 'sweeps': sweeps, 'boundaries': boundaries, 'scope': 'Local testmempoolaccept with standardness enforced and the RPC maximum fee rate disabled. Future-version inputs carry length-matched opaque items. The Taproot control carries a real wallet signature. Results describe this node policy and witness framing. Peer propagation, STARK verification time and PQ consensus validation require separate measurements.'}


def run():
    executable = shutil.which('bitcoind') or os.environ.get('BITCOIND')
    require(bool(executable), 'bitcoind must be on PATH or supplied through BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-standard-admission-') as temp:
        directory = Path(temp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        core = Core(directory, port)
        args = [executable, '-regtest', f'-datadir={directory}', f'-rpcport={port}', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-acceptnonstdtxn=0', '-printtoconsole=0']
        process = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
        try:
            deadline = time.monotonic() + 45
            while True:
                require(process.poll() is None, 'private bitcoind exited during startup')
                try:
                    core.call('getblockchaininfo')
                    break
                except (FileNotFoundError, URLError, ConnectionError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            return measure(core)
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
    parser.add_argument('--output', type=Path, default=Path(REPORT))
    destination = parser.parse_args().output
    report = run()
    payload = json.dumps(report, indent=2, sort_keys=True) + '\n'
    require(json.loads(payload) == report, 'report did not survive JSON round trip')
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=destination.parent, delete=False) as output:
        temporary = Path(output.name)
        try:
            output.write(payload)
            output.flush()
            os.fsync(output.fileno())
        except BaseException:
            output.close()
            temporary.unlink(missing_ok=True)
            raise
    try:
        os.replace(temporary, destination)
    finally:
        temporary.unlink(missing_ok=True)
    print(payload, end='')


if __name__ == '__main__':
    main()

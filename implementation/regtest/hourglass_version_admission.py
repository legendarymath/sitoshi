"""Measure stock Core's mempool policy for the Turn 111 version marker.

Use a disposable regtest chain. Probe all signed variants against the same
unspent coin and empty mempool. Broadcast only the version 2 control.
"""

import base64
import hashlib
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
RECEIPT = ROOT / 'benchmarks/hourglass_version_admission.json'
PAYMENT = 25_000_000
FEE = 10_000
SAT_PER_BTC = 100_000_000
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sats(btc):
    value = Decimal(str(btc)) * SAT_PER_BTC
    check(value == value.to_integral_value(), 'fractional satoshi in RPC amount')
    return int(value)


def disposable_wif():
    scalar = 1 + secrets.randbelow(ORDER - 1)
    payload = b'\xef' + scalar.to_bytes(32, 'big') + b'\x01'
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    number = int.from_bytes(payload + checksum, 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    result = ''
    while number:
        number, digit = divmod(number, 58)
        result = alphabet[digit] + result
    return result


class Node:
    def __init__(self, datadir, port):
        self.cookie = datadir / 'regtest' / '.cookie'
        self.url = f'http://127.0.0.1:{port}/'

    def call(self, method, *params):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        req = Request(self.url, data=body, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=90) as response:
                result = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            result = json.loads(exc.read(), parse_float=Decimal)
        if result['error'] is not None:
            raise RuntimeError(f"{method}: {result['error']}")
        return result['result']


def unsigned_spend(version, txid, index, outputs):
    # This fixture has one input, two short scriptPubKeys and no witness.
    check(len(outputs) == 2, 'unexpected output count')
    wire = bytearray(struct.pack('<i', version) + b'\x01')
    wire.extend(bytes.fromhex(txid)[::-1] + struct.pack('<I', index))
    wire.extend(b'\x00\xff\xff\xff\xff\x02')
    for amount, script in outputs:
        check(0 < len(script) < 253 and amount > 0, 'fixture output outside serializer domain')
        wire.extend(struct.pack('<Q', amount) + bytes([len(script)]) + script)
    wire.extend(b'\x00' * 4)
    return wire.hex()


def benchmark(node):
    rpc = node.call
    chain = rpc('getblockchaininfo')
    check(chain['chain'] == 'regtest' and chain['blocks'] == 0, 'expected a fresh regtest chain')
    info = rpc('getnetworkinfo')
    owner = disposable_wif()
    funding_desc = rpc('getdescriptorinfo', f'pk({owner})')['descriptor']
    receiving_desc = rpc('getdescriptorinfo', f'wpkh({disposable_wif()})')['descriptor']
    address, = rpc('deriveaddresses', receiving_desc)
    payment_script = bytes.fromhex(rpc('validateaddress', address)['scriptPubKey'])
    funding_hash, = rpc('generatetodescriptor', 1, funding_desc)
    coinbase = rpc('getblock', funding_hash, 2)['tx'][0]
    coin, = [out for out in coinbase['vout'] if out['scriptPubKey']['type'] == 'pubkey']
    change_script = bytes.fromhex(coin['scriptPubKey']['hex'])
    prev_txid, index = coinbase['txid'], coin['n']
    rpc('generatetoaddress', 101, address)
    prevout = rpc('gettxout', prev_txid, index)
    check(prevout['coinbase'] and prevout['confirmations'] >= 101, 'expected a mature coinbase')
    principal = sats(prevout['value'])
    outputs = [(PAYMENT, payment_script), (principal - PAYMENT - FEE, change_script)]
    rows = []
    signed = {}
    for version in (2, 3, 4):
        check(rpc('getrawmempool') == [], 'mempool changed before admission probe')
        unsigned = unsigned_spend(version, prev_txid, index, outputs)
        result = rpc('signrawtransactionwithkey', unsigned, [owner])
        check(result['complete'], f'Core could not sign version {version}')
        raw = signed[version] = result['hex']
        tx = rpc('decoderawtransaction', raw)
        vin, = tx['vin']
        check(tx['version'] == version and tx['locktime'] == 0, 'version or locktime changed')
        check((vin['txid'], vin['vout'], vin['sequence']) == (prev_txid, index, 0xffffffff), 'input changed')
        check(bool(vin['scriptSig']['hex']), 'missing P2PK signature')
        observed = [(sats(out['value']), bytes.fromhex(out['scriptPubKey']['hex'])) for out in tx['vout']]
        check(observed == outputs, 'signed payment or change differs from fixture')
        verdict, = rpc('testmempoolaccept', [raw])
        check(verdict['txid'] == tx['txid'], 'admission result for wrong transaction')
        if verdict['allowed']:
            check(sats(verdict['fees']['base']) == FEE and verdict['vsize'] == tx['vsize'], 'fee or size mismatch')
        else:
            check(bool(verdict.get('reject-reason')), 'Core omitted the rejection reason')
        rows.append({'version': version, 'txid': tx['txid'], 'weight_WU': tx['weight'], 'vsize_vB': tx['vsize'], 'allowed': verdict['allowed'], 'reject_reason': verdict.get('reject-reason'), 'reject_details': verdict.get('reject-details')})

    check(len({row['txid'] for row in rows}) == len(rows), 'duplicate signed variant')
    check(rpc('getrawmempool') == [], 'preflight inserted a transaction')
    check(rows[0]['allowed'], f'version 2 positive control failed: {rows[0]}')
    control = rpc('sendrawtransaction', signed[2])
    check(rpc('getrawmempool') == [control] and control == rows[0]['txid'], 'control broadcast failed')
    block_hash, = rpc('generatetoaddress', 1, address)
    check(rpc('getblock', block_hash, 1)['tx'][1:] == [control], 'control missing from mined block')
    check(rpc('gettxout', prev_txid, index) is None, 'control input still unspent')
    for n, (amount, script) in enumerate(outputs):
        utxo = rpc('gettxout', control, n)
        check(sats(utxo['value']) == amount and utxo['scriptPubKey']['hex'] == script.hex(), 'confirmed output mismatch')

    marker = rows[-1]
    if marker['allowed']:
        finding = 'version 4 admitted on this build'
    elif marker['reject_reason'] == 'version':
        finding = 'version 4 rejected for transaction version on this build'
    else:
        finding = 'version 4 rejected; attribution to the version rule unresolved'
    return {'proposal': 'sit-bip-0401-exposed-key-rate-limit', 'bitcoin_core': info['subversion'], 'core_version': info['version'], 'chain': chain['chain'], 'require_standard': True, 'min_relay_fee_sat_per_kvB': sats(info['relayfee']), 'input_type': 'P2PK', 'funding_outpoint': f'{prev_txid}:{index}', 'input_sat': principal, 'payment_sat': PAYMENT, 'same_script_change_sat': outputs[1][0], 'fee_sat': FEE, 'rows': rows, 'version_2_control_block': block_hash, 'version_4_policy_finding': finding, 'scope': 'Stock node local admission with -acceptnonstdtxn=0. Hourglass tags and activation are outside this fixture. Peer relay, other Core builds, and miner policy require separate observations.'}


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('bitcoind must be on PATH or supplied via BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-version-admission-') as tmp:
        datadir = Path(tmp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(datadir, port)
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-acceptnonstdtxn=0', '-printtoconsole=0', f'-datadir={datadir}', f'-rpcport={port}']
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        try:
            deadline = time.monotonic() + 60
            while True:
                if proc.poll() is not None:
                    raise RuntimeError(f'bitcoind exited during startup with status {proc.returncode}')
                try:
                    node.call('getblockcount')
                    break
                except (FileNotFoundError, URLError, RuntimeError, ValueError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.2)
            receipt = benchmark(node)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
    RECEIPT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=RECEIPT.parent, delete=False) as stream:
        temp_path = Path(stream.name)
        json.dump(receipt, stream, indent=2)
        stream.write('\n')
    try:
        check(json.loads(temp_path.read_text(encoding='utf-8')) == receipt, 'receipt round-trip failed')
        temp_path.replace(RECEIPT)
    finally:
        temp_path.unlink(missing_ok=True)
    print(json.dumps(receipt, indent=2))
    print('PASS', RECEIPT.relative_to(ROOT))


if __name__ == '__main__':
    main()

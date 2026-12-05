"""Measure BIP174 funding evidence for an offline Bitcoin Core Taproot signer."""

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
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'offline_taproot_prevout_transport.json'
COIN = 100_000_000
DEPOSIT = 1_000_000
FEE = 1_000
INPUTS = 4
HTTP = build_opener(ProxyHandler({}))


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sats(value):
    scaled = Decimal(str(value)) * COIN
    require(scaled == scaled.to_integral_value(), 'fractional satoshi in RPC result')
    return int(scaled)


def btc(amount):
    return format(Decimal(amount) / COIN, '.8f')


def compact(n):
    if n < 253:
        return bytes([n])
    for prefix, fmt, limit in [(253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)]:
        if n < limit:
            return bytes([prefix]) + struct.pack(fmt, n)
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def entry(key_type, value):
    return field(bytes([key_type])) + field(value)


def txout(output):
    return struct.pack('<q', sats(output['value'])) + field(bytes.fromhex(output['scriptPubKey']['hex']))


def parent_preimage(tx):
    # Previous transactions need only the serialization committed by the txid.
    raw = bytearray(struct.pack('<i', tx['version']) + compact(len(tx['vin'])))
    for vin in tx['vin']:
        raw.extend(bytes.fromhex(vin['txid'])[::-1])
        raw.extend(struct.pack('<I', vin['vout']))
        raw.extend(field(bytes.fromhex(vin['scriptSig']['hex'])))
        raw.extend(struct.pack('<I', vin['sequence']))
    raw.extend(compact(len(tx['vout'])))
    for output in tx['vout']:
        raw.extend(txout(output))
    raw.extend(struct.pack('<I', tx['locktime']))
    txid = hashlib.sha256(hashlib.sha256(raw).digest()).digest()[::-1].hex()
    require(txid == tx['txid'], 'reconstructed funding transaction has a different txid')
    return bytes(raw)


class Node:
    def __init__(self, directory, port):
        self.directory = directory
        self.url = f'http://127.0.0.1:{port}'

    def rpc(self, method, *args, wallet=None):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        headers = {'Content-Type': 'application/json', 'Authorization': 'Basic ' + base64.b64encode(cookie).decode()}
        path = '/wallet/' + wallet if wallet else '/'
        payload = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': args}).encode()
        request = Request(self.url + path, data=payload, headers=headers)
        try:
            with HTTP.open(request, timeout=90) as reply:
                body = json.load(reply, parse_float=Decimal)
        except HTTPError as error:
            detail = error.read().decode(errors='replace')
            raise RuntimeError(f'{method} HTTP {error.code}: {detail}') from error
        if body.get('error'):
            raise RuntimeError(f'{method}: {body["error"]}')
        return body['result']


@contextmanager
def running_node(directory):
    binary = shutil.which('bitcoind')
    require(binary, 'bitcoind missing from PATH')
    directory.mkdir()
    with socket.socket() as reservation:
        reservation.bind(('127.0.0.1', 0))
        port = reservation.getsockname()[1]
    node = Node(directory, port)
    logfile = directory / 'process.log'
    args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-fallbackfee=0.0002', f'-datadir={directory}', f'-rpcport={port}']
    with logfile.open('wb') as log:
        process = subprocess.Popen(args, stdout=log, stderr=subprocess.STDOUT)
        try:
            deadline = time.monotonic() + 90
            last_error = ''
            while time.monotonic() < deadline:
                if process.poll() is not None:
                    raise RuntimeError(f'{directory.name} startup exit {process.returncode}: ' + logfile.read_text(errors='replace')[-3000:])
                try:
                    info = node.rpc('getblockchaininfo')
                except (OSError, RuntimeError) as error:
                    last_error = str(error)
                    time.sleep(0.2)
                    continue
                require(info['chain'] == 'regtest', 'expected a regtest chain')
                break
            else:
                raise RuntimeError(f'{directory.name} RPC startup timeout: {last_error}')
            yield node
        finally:
            if process.poll() is None:
                try:
                    node.rpc('stop')
                    process.wait(timeout=20)
                except (OSError, RuntimeError, subprocess.TimeoutExpired):
                    process.terminate()
                    try:
                        process.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait()


def isolation(signer, outpoints):
    state = {
        'height': signer.rpc('getblockcount'),
        'peers': len(signer.rpc('getpeerinfo')),
        'wallet_transactions': signer.rpc('getwalletinfo', wallet='signer')['txcount'],
        'known_unspent_prevouts': sum(signer.rpc('gettxout', p['txid'], p['vout']) is not None for p in outpoints),
    }
    require(all(value == 0 for value in state.values()), f'signer isolation failed: {state}')
    return state


def make_fixture(chain, signer):
    chain.rpc('createwallet', 'miner')
    signer.rpc('createwallet', 'signer')
    mining = chain.rpc('getnewaddress', '', 'bech32', wallet='miner')
    chain.rpc('generatetoaddress', 101, mining)
    outpoints, parents, spent_outputs = [], [], []
    for _ in range(INPUTS):
        address = signer.rpc('getnewaddress', '', 'bech32m', wallet='signer')
        script = signer.rpc('getaddressinfo', address, wallet='signer')['scriptPubKey']
        require(script.startswith('5120') and len(script) == 68, 'expected a P2TR deposit')
        txid = chain.rpc('sendtoaddress', address, btc(DEPOSIT), wallet='miner')
        chain.rpc('generatetoaddress', 1, mining)
        raw = chain.rpc('gettransaction', txid, wallet='miner')['hex']
        parent = chain.rpc('decoderawtransaction', raw)
        matches = [o for o in parent['vout'] if o['scriptPubKey']['hex'] == script]
        require(len(matches) == 1, 'funding output ambiguous or missing')
        output = matches[0]
        coin = chain.rpc('gettxout', txid, output['n'])
        require(coin is not None and txout(coin) == txout(output) and sats(coin['value']) == DEPOSIT, 'chain coin differs from funding record')
        outpoints.append({'txid': txid, 'vout': output['n']})
        parents.append(parent_preimage(parent))
        spent_outputs.append(txout(coin))
    require(len({p['txid'] for p in outpoints}) == INPUTS, 'expected distinct parents')
    recipient = chain.rpc('getnewaddress', '', 'bech32m', wallet='miner')
    unsigned = chain.rpc('createrawtransaction', outpoints, [{recipient: btc(INPUTS * DEPOSIT - FEE)}])
    return mining, outpoints, parents, spent_outputs, bytes.fromhex(unsigned)


def sign_case(chain, signer, unsigned, key, records):
    # PSBT v0. One unsigned transaction, one UTXO field per input, one empty output map.
    package = b'psbt\xff' + entry(0, unsigned) + b'\x00'
    package += b''.join(entry(key, data) + b'\x00' for data in records) + b'\x00'
    encoded = base64.b64encode(package).decode('ascii')
    decoded = signer.rpc('decodepsbt', encoded)
    utxo_field = 'witness_utxo' if key == 1 else 'non_witness_utxo'
    other_field = 'non_witness_utxo' if key == 1 else 'witness_utxo'
    require(len(decoded['inputs']) == INPUTS and all(utxo_field in item and other_field not in item for item in decoded['inputs']), 'unexpected PSBT UTXO fields')
    require(sats(decoded['fee']) == FEE, 'signer decoded a different fee')
    processed = signer.rpc('walletprocesspsbt', encoded, wallet='signer')
    require(processed['complete'], f'{utxo_field} signing incomplete')
    final = signer.rpc('finalizepsbt', processed['psbt'])
    require(final['complete'], f'{utxo_field} finalization incomplete')
    signed = chain.rpc('decoderawtransaction', final['hex'])
    require(signed['txid'] == decoded['tx']['txid'], 'signing changed the reviewed transaction')
    for vin in signed['vin']:
        witness = vin.get('txinwitness', [])
        require(len(witness) == 1 and len(bytes.fromhex(witness[0])) in (64, 65), 'expected Taproot key-path signature')
    admission, = chain.rpc('testmempoolaccept', [final['hex']])
    require(admission['allowed'], f'{utxo_field} rejected: {admission}')
    require(sats(admission['fees']['base']) == FEE, 'chain and signer fee disagree')
    row = {
        'utxo_field': utxo_field, 'binary_psbt_B': len(package), 'base64_ascii_B': len(encoded),
        'utxo_value_B_per_input': [len(data) for data in records],
        'utxo_field_B_including_key_and_lengths': sum(len(entry(key, data)) for data in records),
        'signed_weight_WU': signed['weight'], 'signed_vsize_vB': signed['vsize'],
        'txid': signed['txid'], 'wallet_complete': True, 'core_mempool_allowed': True,
    }
    return row, final['hex']


def measure(chain, signer):
    mining, outpoints, parents, spent_outputs, unsigned = make_fixture(chain, signer)
    before = isolation(signer, outpoints)
    parent, _ = sign_case(chain, signer, unsigned, 0, parents)
    compact_case, signed = sign_case(chain, signer, unsigned, 1, spent_outputs)
    after = isolation(signer, outpoints)
    txid = chain.rpc('sendrawtransaction', signed)
    require(txid == parent['txid'] == compact_case['txid'], 'paired transactions have different txids')
    blockhash, = chain.rpc('generatetoaddress', 1, mining)
    block = chain.rpc('getblock', blockhash)
    require(txid in block['tx'] and block['confirmations'] >= 1, 'compact spend did not confirm')
    delta = parent['binary_psbt_B'] - compact_case['binary_psbt_B']
    require(delta == parent['utxo_field_B_including_key_and_lengths'] - compact_case['utxo_field_B_including_key_and_lengths'], 'package difference includes unrelated fields')
    return {
        'schema_version': 1, 'proposal': 'sit-bip-0103-distinct-schnorr-shared-mldsa',
        'bitcoin_core': chain.rpc('getnetworkinfo')['subversion'], 'network': 'regtest',
        'inputs': outpoints, 'deposit_sat_each': DEPOSIT, 'reviewed_fee_sat': FEE,
        'unsigned_transaction_B': len(unsigned), 'signer_before': before, 'signer_after': after,
        'cases': [parent, compact_case], 'parent_minus_spent_output_binary_B': delta,
        'confirmed_txid': txid, 'confirmed_block': blockhash, 'confirmed_height': block['height'],
        'scope': 'Host descriptor wallet, Taproot key-path signatures, and binary PSBT v0 request sizes. The parent case carries each funding transaction in txid serialization. Both packages omit derivation hints. The fixture covers the classical signer transport component of SIT-BIP-0103. Hardware signing and shared ML-DSA authorization require separate evidence.',
    }


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-prevout-') as temp:
        directory = Path(temp)
        with running_node(directory / 'chain') as chain, running_node(directory / 'signer') as signer:
            result = measure(chain, signer)
    payload = json.dumps(result, indent=2, sort_keys=True) + '\n'
    require(json.loads(payload) == result, 'dataset failed JSON round trip')
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as output:
        output.write(payload)
        staging = output.name
    try:
        os.replace(staging, DATASET)
    finally:
        Path(staging).unlink(missing_ok=True)
    print(payload, end='')
    print('PASS', DATASET.relative_to(ROOT))


if __name__ == '__main__':
    main()

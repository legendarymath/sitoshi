"""Quote a committed P2A reserve from signed bytes and reconcile it with a mined fee."""

import base64
import hashlib
import http.client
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


RESERVE_SAT = 12_600
SAT_PER_BTC = 100_000_000
P2A = bytes.fromhex('51024e73')
CHILD_MARKER = b'CR2'


def sats(value):
    scaled = Decimal(value) * SAT_PER_BTC
    if scaled != scaled.to_integral_value():
        raise ValueError(f'Fractional satoshi in RPC amount {value}')
    return int(scaled)


def small_count(n):
    if not 0 <= n < 253:
        raise ValueError('Fixture requires a one-byte CompactSize')
    return bytes([n])


def transaction(prev_txid, prev_vout, outputs):
    """Serialize the unsigned, one-input version-3 transaction used by this fixture."""
    vin = bytes.fromhex(prev_txid)[::-1] + struct.pack('<I', prev_vout)
    vin += b'\x00' + struct.pack('<I', 0xfffffffd)
    body = bytearray(struct.pack('<i', 3) + b'\x01' + vin + small_count(len(outputs)))
    for value, script in outputs:
        body.extend(struct.pack('<Q', value) + small_count(len(script)) + script)
    body.extend(struct.pack('<I', 0))
    return bytes(body)


def relay_fee(rate_sat_kvb, vbytes):
    """Wallet quote rounded up to whole satoshis at the specified exact rate."""
    return (rate_sat_kvb * vbytes + 999) // 1000


class Node:
    def __init__(self, directory, port):
        self.cookie = directory / 'regtest' / '.cookie'
        self.port = port

    def call(self, method, *params, wallet=False):
        token = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=60)
        try:
            conn.request('POST', '/wallet/surveyor' if wallet else '/',
                         json.dumps({'jsonrpc': '1.0', 'id': 'survey', 'method': method, 'params': params}),
                         {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read(), parse_float=Decimal)
        finally:
            conn.close()
        if reply['error'] is not None:
            raise RuntimeError(f"{method}: {reply['error']}")
        return reply['result']


def check_quote(node):
    call = node.call
    network = call('getnetworkinfo')
    assert call('getblockchaininfo')['chain'] == 'regtest'
    call('createwallet', 'surveyor')
    source = call('getnewaddress', '', 'bech32', wallet=True)
    source_script = call('getaddressinfo', source, wallet=True)['scriptPubKey']
    call('generatetoaddress', 101, source)
    funds = call('listunspent', 101, 9999999, [source], wallet=True)
    coin = next(c for c in funds if c['spendable'] and c['scriptPubKey'] == source_script)
    assert bytes.fromhex(source_script)[:2] == b'\x00\x14'
    destination = call('getnewaddress', '', 'bech32m', wallet=True)
    destination_script = bytes.fromhex(call('getaddressinfo', destination, wallet=True)['scriptPubKey'])
    opening = transaction(coin['txid'], coin['vout'],
                          [(sats(coin['amount']) - RESERVE_SAT, destination_script), (RESERVE_SAT, P2A)])
    signed = call('signrawtransactionwithwallet', opening.hex(), wallet=True)
    assert signed['complete'], signed.get('errors')
    parent_hex = signed['hex']
    parent = call('decoderawtransaction', parent_hex)
    assert parent['vout'][1]['scriptPubKey']['hex'] == P2A.hex()
    assert sats(parent['vout'][1]['value']) == RESERVE_SAT
    assert sum(sats(out['value']) for out in parent['vout']) == sats(coin['amount'])

    marker_output = b'\x6a' + bytes([len(CHILD_MARKER)]) + CHILD_MARKER
    child_bytes = transaction(parent['txid'], 1, [(0, marker_output)])
    child = call('decoderawtransaction', child_bytes.hex())
    child_txid = hashlib.sha256(hashlib.sha256(child_bytes).digest()).digest()[::-1].hex()
    assert child['txid'] == child_txid == child['hash']
    assert len(child_bytes) == child['size'] == child['vsize'] == 65
    assert child['weight'] == 4 * len(child_bytes)
    assert child['vin'][0]['txid'] == parent['txid'] and child['vin'][0]['vout'] == 1

    # Freeze the quote before submitting either transaction. Round vsize per transaction.
    package_vb = (parent['weight'] + 3) // 4 + (child['weight'] + 3) // 4
    max_rate = RESERVE_SAT * 1000 // package_vb
    affordable = relay_fee(max_rate, package_vb)
    above_budget = relay_fee(max_rate + 1, package_vb)
    assert affordable <= RESERVE_SAT < above_budget
    assert call('getrawmempool') == []
    result = call('submitpackage', [parent_hex, child_bytes.hex()])
    assert result.get('package_msg') == 'success', result
    ids = [parent['txid'], child_txid]
    assert set(call('getrawmempool')) == set(ids), result
    entries = [call('getmempoolentry', txid) for txid in ids]
    assert [entry['vsize'] for entry in entries] == [parent['vsize'], child['vsize']]
    assert sum(entry['vsize'] for entry in entries) == package_vb
    paid = [sats(entry['fees']['base']) for entry in entries]
    assert paid == [0, RESERVE_SAT], paid
    block_hash = call('generatetoaddress', 1, source)[0]
    assert call('getblock', block_hash, 1)['tx'][1:] == ids
    mined_fee = call('getblockstats', block_hash, ['totalfee'])['totalfee']
    assert mined_fee == sum(paid) == RESERVE_SAT
    print(json.dumps({'core': network['subversion'], 'chain': 'regtest',
                      'fixture': 'P2WPKH opening, committed P2A reserve, zero-value CR2 data output',
                      'node_relay_sat_kvb': sats(network['relayfee']), 'parent_weight': parent['weight'],
                      'child_stripped_bytes': len(child_bytes), 'parent_vb': parent['vsize'],
                      'child_vb': child['vsize'], 'package_vb': package_vb, 'max_rate_sat_kvb': max_rate,
                      'required_at_max_sat': affordable, 'required_one_rate_unit_above_sat': above_budget,
                      'mempool_fees_sat': paid, 'mined_fee_sat': mined_fee, 'block': block_hash,
                      'txids_in_mined_order': ids}, sort_keys=True))


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('Set BITCOIND to the installed bitcoind executable')
    with tempfile.TemporaryDirectory(prefix='surveyor-reserve-') as temp:
        directory = Path(temp)
        with socket.socket() as listener:
            listener.bind(('127.0.0.1', 0))
            port = listener.getsockname()[1]
        node = Node(directory, port)
        args = [binary, '-regtest', f'-datadir={directory}', f'-rpcport={port}', '-server=1',
                '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', '-printtoconsole=0',
                '-minrelaytxfee=0.00001000', '-blockmintxfee=0.00001000']
        process = subprocess.Popen(args)
        ready = False
        try:
            deadline = time.monotonic() + 60
            while time.monotonic() < deadline:
                if process.poll() is not None:
                    raise RuntimeError(f'Isolated bitcoind exited at startup with {process.returncode}')
                try:
                    node.call('getblockchaininfo')
                    ready = True
                    break
                except (OSError, RuntimeError, http.client.HTTPException):
                    time.sleep(0.1)
            if not ready:
                raise RuntimeError('Isolated regtest RPC did not become ready')
            check_quote(node)
        finally:
            if process.poll() is None:
                if ready:
                    try:
                        node.call('stop')
                    except (OSError, RuntimeError, http.client.HTTPException):
                        process.terminate()
                else:
                    process.terminate()
                try:
                    process.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


if __name__ == '__main__':
    main()

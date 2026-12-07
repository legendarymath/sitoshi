"""SIT-BIP-0501 deployment annex. Run on an isolated Bitcoin Core regtest.

Question: does attaching an evidence input to an owner's transaction impose a
recovery condition on an existing BIP84 funding output?

The fixture funds two ordinary wallet deposits and a separate experimental
carrier in one confirmed transaction. The same wallet authorizes both payments
with SIGHASH_ALL. The first spends an ordinary deposit alone. The second spends
the other deposit plus the carrier. Both pay the same destination, transfer the
same amount and pay the same fee. The carrier contributes part of the principal
in the second arm. The report gives each input value explicitly.

Carrier wire fixture: native OP_3 PUSH32 <regtest fixture identifier>. Spending
scriptSig is empty. Witness is CompactSize(2), CompactSize(195), public bytes,
CompactSize(29999), opaque bytes. This annex assigns no Bitcoin witness version.
The fields are deterministic length fixtures. Core exercises existing witness
version handling. A future upgraded verifier would additionally need the actual
seed-to-payment relation, canonical public fields and a proof-work charge.

A rule conditional only on the presence of the second input reaches only that
spend path. Wallets must not label an existing deposit recovery-protected on
the strength of an optional carrier. A funding-time commitment or a separately
specified spend-time rule needs its own applicability and property-rights review.
"""
import base64
import hashlib
import http.client
import io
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

SAT = 100_000_000
PUBLIC = hashlib.shake_256(b'SIT-0501/regtest/public-length-fixture').digest(195)
PROOF = hashlib.shake_256(b'SIT-0501/regtest/opaque-length-fixture').digest(29_999)
PROGRAM = '5320' + hashlib.sha256(b'SIT-0501/regtest/carrier-boundary/v1').hexdigest()


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def take(stream, n):
    value = stream.read(n)
    if len(value) != n:
        raise ValueError('short transaction')
    return value


def count(stream):
    marker = take(stream, 1)[0]
    if marker < 253:
        return marker
    value = int.from_bytes(take(stream, {253: 2, 254: 4, 255: 8}[marker]), 'little')
    if compact(value)[0] != marker:
        raise ValueError('noncanonical CompactSize')
    return value


def field(value):
    return compact(len(value)) + value


def witness(items):
    return compact(len(items)) + b''.join(field(item) for item in items)


def attach_carrier(raw_hex):
    raw = bytes.fromhex(raw_hex)
    stream = io.BytesIO(raw)
    take(stream, 4)
    assert take(stream, 2) == b'\x00\x01' and count(stream) == 2
    for _ in range(2):
        take(stream, 36)
        assert count(stream) == 0
        take(stream, 4)
    for _ in range(count(stream)):
        take(stream, 8)
        take(stream, count(stream))
    owner_items = [take(stream, count(stream)) for _ in range(count(stream))]
    assert len(owner_items) == 2 and owner_items[0][-1] == 1 and len(owner_items[1]) == 33
    carrier_start = stream.tell()
    assert count(stream) == 0
    locktime = take(stream, 4)
    assert not stream.read(1)
    return (raw[:carrier_start] + witness([PUBLIC, PROOF]) + locktime).hex()


def amount(sats):
    return format(Decimal(sats) / SAT, '.8f')


def satoshis(btc):
    value = Decimal(str(btc)) * SAT
    assert value == value.to_integral_value()
    return int(value)


def run(directory):
    binary = shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('bitcoind is required')
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    proc = subprocess.Popen([binary, '-regtest', '-datadir=' + directory,
                             '-server=1', '-listen=0', '-connect=0', '-dnsseed=0',
                             '-discover=0', '-rpcbind=127.0.0.1', '-rpcport=' + str(port),
                             '-printtoconsole=0'], stdout=subprocess.DEVNULL)
    cookie = Path(directory, 'regtest', '.cookie')

    def rpc(method, params=(), wallet=False):
        auth = base64.b64encode(cookie.read_bytes().strip()).decode()
        conn = http.client.HTTPConnection('127.0.0.1', port, timeout=90)
        try:
            conn.request('POST', '/wallet/owner' if wallet else '/',
                         json.dumps({'jsonrpc': '1.0', 'id': 'annex', 'method': method, 'params': params}),
                         {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read(), parse_float=Decimal)
            if reply['error']:
                raise RuntimeError(f'{method}: {reply["error"]}')
            return reply['result']
        finally:
            conn.close()

    def address():
        return rpc('getnewaddress', ['', 'bech32'], True)

    def spend_ref(txid, n):
        return {'txid': txid, 'vout': n}

    def confirm(raw, mining_address):
        tx = rpc('decoderawtransaction', [raw])
        previous = rpc('getbestblockhash')
        block_hash = rpc('generateblock', [mining_address, [raw]])['hash']
        block = rpc('getblock', [block_hash, 2])
        assert rpc('getbestblockhash') == block_hash and block['previousblockhash'] == previous
        assert len(block['tx']) == 2 and block['tx'][1]['hash'] == tx['hash']
        assert block['tx'][1]['txid'] == tx['txid'] and block['weight'] <= 4_000_000
        assert rpc('gettxout', [tx['txid'], 0, False]) is not None
        return tx, block['weight']

    try:
        deadline = time.monotonic() + 60
        while True:
            if proc.poll() is not None:
                raise RuntimeError(f'bitcoind exited {proc.returncode} during startup')
            try:
                assert rpc('getblockchaininfo')['chain'] == 'regtest'
                break
            except (OSError, RuntimeError, http.client.HTTPException):
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.1)
        rpc('createwallet', ['owner'])
        mine, ordinary, assisted, destination = [address() for _ in range(4)]
        for addr in (ordinary, assisted):
            info = rpc('getaddressinfo', [addr], True)
            path = info['hdkeypath'].replace("'", 'h')
            assert info['scriptPubKey'].startswith('0014') and path.startswith('m/84h/1h/0h/0/')
        rpc('generatetoaddress', [101, mine])
        source = next(u for u in rpc('listunspent', [100], True) if u['spendable'])
        carrier_address = rpc('decodescript', [PROGRAM])['address']
        deposit, carrier_value, fee = 2_000_000, 100_000, 12_000
        change = satoshis(source['amount']) - 2 * deposit - fee
        assert change > 0
        outputs = [{ordinary: amount(deposit)}, {assisted: amount(deposit - carrier_value)},
                   {carrier_address: amount(carrier_value)}, {address(): amount(change)}]
        funding_raw = rpc('createrawtransaction', [[spend_ref(source['txid'], source['vout'])], outputs])
        funding_signed = rpc('signrawtransactionwithwallet', [funding_raw], True)
        assert funding_signed['complete']
        funding, funding_block_wu = confirm(funding_signed['hex'], mine)
        fid = funding['txid']
        assert funding['vout'][2]['scriptPubKey']['hex'] == PROGRAM
        fixtures = [('ordinary', [0]), ('carrier', [1, 2])]
        rows = []
        for label, indices in fixtures:
            refs = [spend_ref(fid, i) for i in indices]
            for ref in refs:
                assert rpc('gettxout', [fid, ref['vout'], False]) is not None
            unsigned = rpc('createrawtransaction', [refs, [{destination: amount(deposit - fee)}]])
            signed = rpc('signrawtransactionwithwallet', [unsigned, [], 'ALL'], True)
            if label == 'ordinary':
                assert signed['complete']
                full = signed['hex']
            else:
                full = attach_carrier(signed['hex'])
            tx, block_wu = confirm(full, mine)
            assert [v['vout'] for v in tx['vin']] == indices
            assert all(v['txid'] == fid and v['scriptSig']['hex'] == '' for v in tx['vin'])
            owner = [bytes.fromhex(x) for x in tx['vin'][0]['txinwitness']]
            assert len(owner) == 2 and owner[0][-1] == 1 and len(owner[1]) == 33
            assert len(tx['vout']) == 1 and tx['vout'][0]['scriptPubKey']['address'] == destination
            values = [satoshis(funding['vout'][i]['value']) for i in indices]
            assert sum(values) - satoshis(tx['vout'][0]['value']) == fee
            assert all(rpc('gettxout', [fid, i, False]) is None for i in indices)
            if label == 'ordinary':
                assert all(rpc('gettxout', [fid, i, False]) is not None for i in (1, 2))
            else:
                assert tx['vin'][1]['txinwitness'] == [PUBLIC.hex(), PROOF.hex()]
            witness_bytes = 2 + sum(len(witness([bytes.fromhex(x) for x in v['txinwitness']])) for v in tx['vin'])
            stripped = len(bytes.fromhex(full)) - witness_bytes
            assert tx['weight'] == 4 * stripped + witness_bytes and tx['vsize'] == (tx['weight'] + 3) // 4
            rows.append({'path': label, 'input_sat': values, 'payment_sat': deposit - fee,
                         'fee_sat': fee, 'owner_signature_B_including_hashtype': len(owner[0]),
                         'stripped_B': stripped, 'witness_B_including_marker_flag': witness_bytes,
                         'tx_WU': tx['weight'], 'block_WU_including_coinbase': block_wu})
        assert rows[1]['stripped_B'] - rows[0]['stripped_B'] == 41
        signature_delta = rows[1]['owner_signature_B_including_hashtype'] - rows[0]['owner_signature_B_including_hashtype']
        carrier_stack = len(witness([PUBLIC, PROOF]))
        assert rows[1]['tx_WU'] - rows[0]['tx_WU'] == 4 * 41 + carrier_stack + signature_delta
        print(json.dumps({'status': 'verified', 'core_version': rpc('getnetworkinfo')['version'],
                          'funding_tx_WU_shared_fixture': funding['weight'], 'funding_block_WU': funding_block_wu,
                          'carrier_funding_output_WU': 4 * (8 + len(field(bytes.fromhex(PROGRAM)))),
                          'carrier_spend_stack_B': carrier_stack, 'payments': rows,
                          'scope': 'Stock Core block acceptance and BIP141 transport costs. The proof bytes are synthetic. Upgraded validation, owner precedence, and proof CPU remain open.'}))
    finally:
        if proc.poll() is None:
            try:
                rpc('stop')
            except (OSError, RuntimeError, http.client.HTTPException):
                proc.terminate()
            try:
                proc.wait(timeout=30)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='sit0501-carrier-') as tmp:
        run(os.path.abspath(tmp))

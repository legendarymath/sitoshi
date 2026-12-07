"""Measure the transaction and block overhead omitted from T2408's 10+33 panel.

Run from the repository root. Starts its own regtest node, wallet and datadir.
The transport uses experimental leaf version 0xfe, a 33-byte commitment script
and a depth-zero control block. Core checks the Taproot opening. The independent
PQ check uses a BIP341 script-path default sighash with the experimental leaf.
Results apply to this explicit wire layout. Direct mining measures block fit.
"""
import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from base64 import b64encode
from contextlib import ExitStack, contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

import oqs


OV = 'OV-Ip'
QR = 'QRUOV-1q31L3-aes'
CONTROL = 'ML-DSA-44'
FLOORS = {OV: 321441, QR: 23802}
LIMIT = 4_000_000
VALUE = 1_000_000
FEE = 1000
LEAF_VERSION = 0xfe
FIELD = 2**256 - 2**32 - 977
ORDER = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
GX = 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
NUMS = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')
OUT = Path('benchmarks/ovip_q31_mined_first_spend_boundary.json')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def compact(n):
    if n < 253:
        return bytes([n])
    for prefix, fmt, top in [(253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)]:
        if n < top:
            return bytes([prefix]) + struct.pack(fmt, n)
    raise ValueError('CompactSize overflow')


def item(data):
    return compact(len(data)) + data


def lift(x):
    y2 = (x**3 + 7) % FIELD
    y = pow(y2, (FIELD + 1) // 4, FIELD)
    require(y * y % FIELD == y2, 'invalid public point')
    return x, FIELD - y if y & 1 else y


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % FIELD == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, FIELD)
    else:
        slope = (v - y) * pow((u - x) % FIELD, -1, FIELD)
    slope %= FIELD
    xx = (slope * slope - x - u) % FIELD
    return xx, (slope * (x - xx) - y) % FIELD


def opening(alg, pk):
    commitment = tagged('Sitoshi/Regtest/FirstSpend', item(alg.encode('ascii')) + pk)
    script = b'\x20' + commitment
    leaf = tagged('TapLeaf', bytes([LEAF_VERSION]) + item(script))
    k = int.from_bytes(tagged('TapTweak', NUMS + leaf), 'big')
    require(k < ORDER, 'invalid TapTweak')
    q = lift(int.from_bytes(NUMS, 'big'))
    g = lift(GX)
    while k:
        if k & 1:
            q = add(q, g)
        g = add(g, g)
        k >>= 1
    require(q is not None, 'point at infinity')
    spk = b'\x51\x20' + q[0].to_bytes(32, 'big')
    return spk, script, bytes([LEAF_VERSION | (q[1] & 1)]) + NUMS, leaf


def outpoint(txid, index):
    return bytes.fromhex(txid)[::-1] + struct.pack('<I', index)


def output(value, script):
    return struct.pack('<Q', value) + item(script)


def digest(prev, value, spk, dest, leaf, sequence=0xffffffff, version=2, lock=0):
    fields = [b'\x00\x00', struct.pack('<iI', version, lock), sha(prev),
              sha(struct.pack('<Q', value)), sha(item(spk)), sha(struct.pack('<I', sequence)),
              sha(dest), b'\x02', bytes(4), leaf, b'\x00', b'\xff' * 4]
    return tagged('TapSighash', b''.join(fields))


def sign_spend(row, funding, pay_script):
    prev = outpoint(funding, row['index'])
    dest = output(VALUE - FEE, pay_script)
    msg = digest(prev, VALUE, row['spk'], dest, row['leaf'])
    sig = row['signer'].sign(msg)
    stack = [row['pk'], sig, row['script'], row['cb']]
    return (struct.pack('<i', 2) + b'\x00\x01\x01' + prev + b'\x00' + b'\xff' * 4
            + b'\x01' + dest + compact(len(stack)) + b''.join(map(item, stack)) + bytes(4))


def sats(amount):
    exact = Decimal(str(amount)) * 100_000_000
    require(exact == int(exact), 'fractional satoshi')
    return int(exact)


def check_decoded(tx, row, funding, pay_script, verifier):
    require(len(tx['vin']) == len(tx['vout']) == 1, 'unexpected transaction shape')
    vin, vout = tx['vin'][0], tx['vout'][0]
    require((vin['txid'], vin['vout']) == (funding, row['index']), 'outpoint mismatch')
    require(vin['scriptSig']['hex'] == '', 'nonempty scriptSig')
    pk, sig, script, cb = map(bytes.fromhex, vin['txinwitness'])
    spk, expected_script, expected_cb, leaf = opening(row['alg'], pk)
    require((spk, script, cb) == (row['spk'], expected_script, expected_cb), 'opening mismatch')
    value = sats(vout['value'])
    dest_script = bytes.fromhex(vout['scriptPubKey']['hex'])
    require((value, dest_script) == (VALUE - FEE, pay_script), 'payment mismatch')
    prev = outpoint(vin['txid'], vin['vout'])
    args = (leaf, vin['sequence'], tx['version'], tx['locktime'])
    msg = digest(prev, VALUE, spk, output(value, dest_script), *args)
    require(verifier.verify(msg, sig, pk), 'PQ verification failed')
    changed = digest(prev, VALUE, spk, output(value + 1, dest_script), *args)
    require(not verifier.verify(changed, sig, pk), 'changed payment passed verification')
    payload = len(pk) + len(sig)
    framed = len(item(pk)) + len(item(sig))
    witness = 2 + len(compact(4)) + framed + len(item(script)) + len(item(cb))
    require(tx['weight'] == (tx['size'] - witness) * 4 + witness, 'Core weight disagreement')
    return {'algorithm': row['alg'], 'funding_vout': row['index'], 'txid': tx['txid'],
            'wtxid': tx['hash'], 'weight_wu': tx['weight'], 'pk_B': len(pk), 'sig_B': len(sig),
            'pq_payload_B': payload, 'pq_items_B': framed}


class RPC:
    def __init__(self, port, cookie):
        self.port, self.cookie = port, cookie

    def __call__(self, method, *params, wallet=False):
        auth = b64encode(self.cookie.read_bytes().strip()).decode()
        path = '/wallet/boundary' if wallet else '/'
        req = Request(f'http://127.0.0.1:{self.port}{path}',
                      data=json.dumps({'id': 1, 'method': method, 'params': params}).encode(),
                      headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=180) as res:
                reply = json.load(res, parse_float=Decimal)
        except HTTPError as err:
            raise RuntimeError(method + ': ' + err.read().decode(errors='replace')[:1200]) from err
        if reply.get('error'):
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']


@contextmanager
def regtest():
    binary = shutil.which('bitcoind')
    require(binary, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='ovip-q31-boundary-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        rpc = RPC(port, Path(tmp) / 'regtest' / '.cookie')
        proc = subprocess.Popen([binary, '-regtest', '-datadir=' + tmp, '-listen=0',
                                 '-connect=0', '-discover=0', '-dnsseed=0', '-server=1',
                                 '-printtoconsole=0', '-fallbackfee=0.0002',
                                 '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-rpcport=' + str(port)])
        try:
            for _ in range(240):
                require(proc.poll() is None, 'private regtest node exited during start')
                try:
                    rpc('getblockcount')
                    break
                except (FileNotFoundError, URLError, RuntimeError, ConnectionError):
                    time.sleep(0.25)
            else:
                raise TimeoutError('private regtest startup timed out')
            require(rpc('getblockchaininfo')['chain'] == 'regtest', 'wrong chain')
            yield rpc
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def mine(rpc, address, rows):
    result = rpc('generateblock', address, [r['raw'].hex() for r in rows])
    block = rpc('getblock', result['hash'], 2)
    require(block['confirmations'] >= 1 and 'coinbase' in block['tx'][0]['vin'][0], 'unconfirmed block')
    require([tx['txid'] for tx in block['tx'][1:]] == [r['receipt']['txid'] for r in rows],
            'unexpected block membership or order')
    base = block['weight'] - sum(tx['weight'] for tx in block['tx'][1:])
    require(base == (80 + len(compact(len(block['tx'])))) * 4 + block['tx'][0]['weight'],
            'block envelope mismatch')
    return block, base


def panel(rows, base):
    reads = [r['receipt'] for r in rows]
    wire = base + sum(r['weight_wu'] for r in reads)
    floors = sum(FLOORS[r['algorithm']] for r in reads)
    result = {'qr_count': sum(r['algorithm'] == QR for r in reads), 'ov_count': 10,
              'floors_only_wu': floors, 'whole_block_wire_wu': wire}
    for credit, name in [('pq_payload_B', 'payload_credit_wu'), ('pq_items_B', 'item_credit_wu')]:
        result[name] = wire + sum(max(0, FLOORS[r['algorithm']] - r[credit]) for r in reads)
    require(wire <= result['item_credit_wu'] <= result['payload_credit_wu'], 'charge ordering')
    return result


def run():
    with regtest() as rpc, ExitStack() as handles:
        rpc('createwallet', 'boundary')
        address = rpc('getnewaddress', '', 'bech32m', wallet=True)
        pay_script = bytes.fromhex(rpc('getaddressinfo', address, wallet=True)['scriptPubKey'])
        rpc('generatetoaddress', 101, address)
        verifiers = {a: handles.enter_context(oqs.Signature(a)) for a in (CONTROL, OV, QR)}
        rows, amounts = [], {}
        for alg in [CONTROL] + [OV] * 10 + [QR] * 33:
            signer = handles.enter_context(oqs.Signature(alg))
            pk = signer.generate_keypair()
            spk, script, cb, leaf = opening(alg, pk)
            addr = rpc('decodescript', spk.hex())['address']
            require(addr not in amounts, 'duplicate funded address')
            amounts[addr] = VALUE / 100_000_000
            rows.append(dict(alg=alg, pk=pk, signer=signer, spk=spk, script=script, cb=cb, leaf=leaf))
        funding = rpc('sendmany', '', amounts, wallet=True)
        rpc('generatetoaddress', 1, address)
        funded = rpc('gettransaction', funding, wallet=True)
        require(funded['confirmations'] >= 1, 'funding was not mined')
        outputs = rpc('decoderawtransaction', funded['hex'])['vout']
        by_script = {v['scriptPubKey']['hex']: v for v in outputs}
        for row in rows:
            vout = by_script[row['spk'].hex()]
            require(sats(vout['value']) == VALUE, 'unexpected funding amount')
            row['index'] = vout['n']
            row['raw'] = sign_spend(row, funding, pay_script)
            tx = rpc('decoderawtransaction', row['raw'].hex())
            require(tx['size'] == len(row['raw']), 'serializer size mismatch')
            row['receipt'] = check_decoded(tx, row, funding, pay_script, verifiers[row['alg']])
        control, base = mine(rpc, address, rows[:1])
        control_receipt = check_decoded(control['tx'][1], rows[0], funding, pay_script, verifiers[CONTROL])
        require(control_receipt == rows[0]['receipt'], 'mined ML-DSA control mismatch')
        ov, qr = rows[1:11], rows[11:]
        panels = [panel(ov + qr[:n], base) for n in range(len(qr) + 1)]
        require(panels[-1]['floors_only_wu'] == 3_999_876, 'T2408 anchor mismatch')
        require(panels[-1]['floors_only_wu'] + FLOORS[QR] > LIMIT, 'QR search truncated')
        maximum = {}
        for name in ['floors_only_wu', 'payload_credit_wu', 'item_credit_wu']:
            weights = [p[name] for p in panels]
            require(all(a < b for a, b in zip(weights, weights[1:])), 'nonmonotone panel')
            maximum[name] = max(p['qr_count'] for p in panels if p[name] <= LIMIT)
        n = maximum['payload_credit_wu']
        chosen = ov + qr[:n]
        block, actual_base = mine(rpc, address, chosen)
        require(actual_base == base, 'coinbase/header calibration changed between adjacent blocks')
        require(block['weight'] == panels[n]['whole_block_wire_wu'], 'mined block weight mismatch')
        for tx, row in zip(block['tx'][1:], chosen):
            actual = check_decoded(tx, row, funding, pay_script, verifiers[row['alg']])
            require(actual == row['receipt'], 'mined PQ record differs from candidate')
        return {'status': 'PASS', 'core': rpc('getnetworkinfo')['subversion'],
                'liboqs': oqs.oqs_version(), 'source_sha256': sha(Path(__file__).read_bytes()).hex(),
                'funding_txid': funding, 'first_spend_floors_wu': FLOORS,
                'control_block': control['hash'], 'control_receipt': control_receipt,
                'mixed_block': block['hash'], 'mined_block_weight_wu': block['weight'],
                'measured_header_count_coinbase_wu': base, 'max_qr_with_ten_ov': maximum,
                'mined_qr_with_ten_ov': n, 'panels': panels,
                'candidates': [r['receipt'] for r in rows[1:]],
                'accounting': 'Core block WU + sum(max(0, first-spend floor minus credited bytes)). Payload credit counts key and signature bytes. Item credit also counts their CompactSize prefixes. The stack count, leaf and control block remain in wire weight.',
                'scope': 'One input and one P2TR output per payment, fresh independent keys, depth-zero experimental 0xfe leaf. Core validates funding and the Taproot opening. liboqs checks authorization against the decoded payment. Only the payload-credit maximum was mined. Other prefixes use decoded signed transactions and the measured block envelope. No default-relay, cross-CPU or deployed PQ-consensus claim.'}


def main():
    report = run()
    OUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=OUT.parent, encoding='utf-8', delete=False) as tmp:
        path = Path(tmp.name)
        try:
            json.dump(report, tmp, indent=2, allow_nan=False)
            tmp.write('\n')
        except BaseException:
            path.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(path.read_text()) == report, 'dataset round-trip failed')
        os.replace(path, OUT)
    finally:
        path.unlink(missing_ok=True)
    n = report['mined_qr_with_ten_ov']
    print(json.dumps({'status': 'PASS', 'dataset': str(OUT), 'mixed_block': report['mixed_block'],
                      'max_qr_with_ten_ov': report['max_qr_with_ten_ov'],
                      'block_envelope_wu': report['measured_header_count_coinbase_wu'],
                      'mined': report['panels'][n], 'price_only_endpoint': report['panels'][-1]}))


if __name__ == '__main__':
    main()

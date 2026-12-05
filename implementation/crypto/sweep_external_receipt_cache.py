"""External receipt storage for the two-alternative Turn 402 fixture.

Run with a Bitcoin Core regtest binary, bitcoin-cli and liboqs-python.
The signer owns one fee budget for one exact set of funded inputs. The
fixture derives fees from Core's funded outputs. General sweep admission
belongs to the 0102/0103 gates. ML-DSA authenticates the storage fixture.

Each completed approval retains a hash of the exact signed bytes in a
keyed journal. The device model assumes one writer and an atomic protected
update of BOTH generation and journal tag. Recovery can refuse service.
The external cache may withhold or substitute any bytes. The secure head,
device key, flash controller and counter endurance require board testing.
"""
import hashlib
import hmac
import json
import os
from pathlib import Path
import secrets
import socket
import struct
import subprocess
import sys
import tempfile
from contextlib import contextmanager
from decimal import Decimal

import oqs


SLOT = 8192
CAP = 10280
N = 32
COIN = 100000000
DOMAIN = b'Sitoshi/sweep-external-receipt/v1\x00'


class Unavailable(Exception):
    pass


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def digest(data):
    return hashlib.sha256(data).digest()


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode('ascii')


def sats(value):
    amount = Decimal(str(value)) * COIN
    require(amount == int(amount), 'fractional satoshi')
    return int(amount)


class ProtectedDevice:
    def __init__(self):
        # Trusted enrollment only. A missing slot never initiates enrollment.
        self.key = secrets.token_bytes(32)
        self.head = None
        self.slots = [b'', b'']
        self.record_sizes = []

    def commit(self, state):
        generation = 0 if self.head is None else self.head[0] + 1
        payload = canonical(state)
        frame = struct.pack('>QI', generation, len(payload)) + payload
        tag = hmac.digest(self.key, DOMAIN + b'journal' + frame, 'sha256')
        record = frame + tag
        require(len(record) <= SLOT, 'local journal full')
        self.slots[generation % 2] = record.ljust(SLOT, b'\xff')
        self.record_sizes.append(len(record))
        # One atomic nonrollback operation in this model.
        self.head = (generation, tag)

    def read(self):
        generation, expected = self.head
        slot = self.slots[generation % 2]
        if len(slot) != SLOT:
            raise Unavailable('journal missing')
        stored, length = struct.unpack('>QI', slot[:12])
        if stored != generation or length > SLOT - 44:
            raise Unavailable('journal header')
        end = 12 + length
        tag = hmac.digest(self.key, DOMAIN + b'journal' + slot[:end], 'sha256')
        if not hmac.compare_digest(tag, expected) or not hmac.compare_digest(tag, slot[end:end + 32]):
            raise Unavailable('journal authentication')
        return json.loads(slot[12:end])


class ReceiptStore:
    def __init__(self, device, directory):
        self.device = device
        self.directory = directory

    def recover(self, row):
        if row['receipt'] is None:
            raise Unavailable('reservation pending')
        try:
            blob = (self.directory / row['receipt']).read_bytes()
        except FileNotFoundError as exc:
            raise Unavailable('receipt missing') from exc
        if digest(blob).hex() != row['receipt']:
            raise Unavailable('receipt mismatch')
        return blob

    def issue(self, family, raw, fee, sign, observe=lambda phase: None):
        state = self.device.read()
        if family != state['family'] or not 0 <= fee <= state['cap']:
            raise Unavailable('outside enrolled fee authorization')
        request = digest(DOMAIN + b'request' + bytes.fromhex(family) + struct.pack('>Q', fee) + raw).hex()
        rows = state['rows']
        if request in rows:
            return self.recover(rows[request])
        # All rows spend the identical, nonempty input set. Only one can mine.
        row = {'fee': fee, 'receipt': None}
        rows[request] = row
        self.device.commit(state)
        observe('reserved')
        blob = sign(bytes.fromhex(request), raw)
        name = digest(blob).hex()
        with (self.directory / name).open('wb') as target:
            target.write(blob)
            target.flush()
            os.fsync(target.fileno())
        observe('cached')
        row['receipt'] = name
        self.device.commit(state)
        return self.recover(row)


@contextmanager
def regtest(directory):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    options = ['-regtest', '-datadir=' + str(directory), '-rpcport=' + str(port)]
    with (directory / 'node.log').open('wb') as log:
        node = subprocess.Popen(['bitcoind', *options, '-listen=0', '-connect=0', '-discover=0', '-fallbackfee=0.00020000'], stdout=log, stderr=log)
        def rpc(*args):
            args = [json.dumps(x) if isinstance(x, (dict, list)) else str(x) for x in args]
            return subprocess.check_output(['bitcoin-cli', *options, *args], text=True, timeout=90).strip()
        try:
            rpc('-rpcwait', '-rpcwaittimeout=45', 'getblockchaininfo')
            rpc('createwallet', 'receipt')
            yield rpc
        finally:
            if node.poll() is None:
                try:
                    rpc('stop')
                    node.wait(timeout=30)
                finally:
                    if node.poll() is None:
                        node.kill()
                        node.wait()


def run(rpc, cache):
    def obj(*args):
        return json.loads(rpc(*args), parse_float=Decimal)
    def address():
        return rpc('getnewaddress', '', 'bech32m')
    miner = address()
    rpc('generatetoaddress', 101, miner)
    addresses = {address(): '0.01000000' for _ in range(N)}
    require(len(addresses) == N, 'duplicate deposit address')
    funding = rpc('sendmany', '', addresses)
    rpc('generatetoaddress', 1, miner)
    coins = sorted((c for c in obj('listunspent') if c['txid'] == funding and c.get('address') in addresses), key=lambda c: c['vout'])
    require(len(coins) == N and len({c['address'] for c in coins}) == N, 'funded deposits')
    inputs = [{'txid': c['txid'], 'vout': c['vout']} for c in coins]
    total = sum(sats(c['amount']) for c in coins)
    family = digest(canonical(inputs)).hex()
    destination = address()
    device = ProtectedDevice()
    device.commit({'cap': CAP, 'family': family, 'rows': {}})
    store = ReceiptStore(device, cache)
    calls = {'core_wallet': 0, 'ml_dsa': 0}
    phase_results = []
    requests = []
    originals = []
    admission = []

    def no_sign(*args):
        raise RuntimeError('recovery reached a signing provider')

    def refused(action, expected):
        try:
            action()
        except Unavailable as exc:
            require(str(exc) == expected, f'expected {expected}, observed {exc}')
            return
        raise RuntimeError('unexpected admission: ' + expected)

    with oqs.Signature('ML-DSA-44') as pq:
        public_key = pq.generate_keypair()
        def sign(request, raw):
            calls['core_wallet'] += 1
            signed = obj('signrawtransactionwithwallet', raw.hex())
            require(signed['complete'], 'incomplete Schnorr signing')
            tx = bytes.fromhex(signed['hex'])
            decoded = obj('decoderawtransaction', tx.hex())
            require(decoded['txid'] == obj('decoderawtransaction', raw.hex())['txid'], 'changed transaction')
            require(len(decoded['vin']) == N and all(len(i['txinwitness']) == 1 and len(bytes.fromhex(i['txinwitness'][0])) == 64 for i in decoded['vin']), 'key-path witnesses')
            policy = obj('testmempoolaccept', [tx.hex()])[0]
            require(policy.get('allowed') is True, str(policy))
            admission.append(decoded['hash'])
            message = DOMAIN + b'signed' + request + tx
            calls['ml_dsa'] += 1
            signature = pq.sign(message)
            require(pq.verify(message, signature, public_key), 'detached receipt verification')
            return struct.pack('>I', len(tx)) + tx + signature

        for fee in (6000, CAP, CAP + 1):
            value = format(Decimal(total - fee) / COIN, '.8f')
            raw = bytes.fromhex(rpc('createrawtransaction', inputs, {destination: value}))
            decoded = obj('decoderawtransaction', raw.hex())
            actual_inputs = [{'txid': i['txid'], 'vout': i['vout']} for i in decoded['vin']]
            actual_family = digest(canonical(actual_inputs)).hex()
            actual_fee = total - sum(sats(v['value']) for v in decoded['vout'])
            require(actual_family == family and actual_fee == fee, 'reviewed inputs or fee differ')
            args = (actual_family, raw, actual_fee)
            if fee > CAP:
                refused(lambda: store.issue(*args, no_sign), 'outside enrolled fee authorization')
                continue
            def observe(phase):
                reopened = ReceiptStore(device, cache)
                refused(lambda: reopened.issue(*args, no_sign), 'reservation pending')
                require(max(r['fee'] for r in device.read()['rows'].values()) == fee, 'pending fee reservation')
                phase_results.append([fee, phase])
            originals.append(store.issue(*args, sign, observe))
            requests.append(args)

    require(len(set(admission)) == 2 and calls == {'core_wallet': 2, 'ml_dsa': 2}, 'signing baseline')
    reopened = ReceiptStore(device, cache)
    head = device.head
    slots = tuple(device.slots)
    recovered = []
    for i, args in enumerate(requests):
        blob = reopened.issue(*args, no_sign)
        require(blob == originals[i], 'exact receipt recovery')
        tx_length = struct.unpack('>I', blob[:4])[0]
        tx, signature = blob[4:4 + tx_length], blob[4 + tx_length:]
        require(obj('decoderawtransaction', tx.hex())['hash'] == admission[i], 'wtxid mismatch')
        require(len(signature) == 2420, 'ML-DSA-44 width')
        recovered.append({'wtxid': admission[i], 'tx_bytes': len(tx), 'receipt_bytes': len(blob)})
        path = cache / digest(blob).hex()
        path.unlink()
        refused(lambda: reopened.issue(*args, no_sign), 'receipt missing')
        path.write_bytes(originals[1 - i])
        refused(lambda: reopened.issue(*args, no_sign), 'receipt mismatch')
        path.write_bytes(blob)
        require(reopened.issue(*args, no_sign) == blob, 'exact recovery after cache restoration')
    require(device.head == head and tuple(device.slots) == slots, 'cache recovery changed device state')
    require(sorted(r['fee'] for r in device.read()['rows'].values()) == [6000, CAP], 'lost fee reservation')
    # Check the protected head against a missing current slot on cold open.
    active = head[0] % 2
    saved = device.slots[active]
    device.slots[active] = b''
    refused(lambda: ReceiptStore(device, cache).issue(*requests[0], no_sign), 'journal missing')
    device.slots[active] = saved
    require(len(phase_results) == 4, 'pending boundaries')
    print(json.dumps({'schema': 'sitoshi/sweep-external-receipt-cache/1', 'core_version': obj('getnetworkinfo')['version'], 'liboqs': oqs.oqs_version(), 'inputs_per_alternative': N, 'recovered': recovered, 'cache_bytes_for_both': sum(len(x) for x in originals), 'peak_encoded_journal_bytes_per_slot': max(device.record_sizes), 'allocated_flash_slots_bytes': 2 * SLOT, 'protected_head_encoded_bytes': len(struct.pack('>Q', head[0]) + head[1]), 'device_mac_key_bytes_separate': len(device.key), 'protected_updates_excluding_enrollment': head[0], 'reserved_alternative_fees_sat': [6000, CAP], 'compatible_peak_sat': CAP, 'pending_retry_refusals': phase_results, 'signing_calls': calls, 'recovery_signing_calls': 0, 'scope': 'Core key-path spends plus detached ML-DSA receipts; single fixed input family; modeled atomic protected head; cache availability and physical recovery unqualified'}, sort_keys=True))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='sitoshi-receipt-') as temporary:
        root = Path(temporary)
        node_dir = root / 'node'
        node_dir.mkdir()
        cache_dir = root / 'receipts'
        cache_dir.mkdir()
        with regtest(node_dir) as rpc:
            run(rpc, cache_dir)

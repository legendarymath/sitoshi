"""Measure independent literal-key payments in private Bitcoin Core regtest blocks.

The v2 witness programs are opaque carriers to stock Core. The harness enforces
key commitments and signatures under a fixture-specific payment digest. Results
apply to this transaction layout. The two MAYO charge counts are separate upper
bounds; combining them with physical capacity does not implement SIT-BIP-0002.
"""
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
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener

import oqs


LIMIT = 4_000_000
DEPOSIT = 50_000
FEE = 500
ALGORITHMS = ('MAYO-2', 'Falcon-padded-512')
DEST = Path(__file__).resolve().parents[2] / 'benchmarks' / 'pq_fresh_key_payment_block_capacity.json'
DIGEST_DOMAIN = b'Sitoshi/fresh-key-capacity/fixture-v1\x00'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def txid(stripped):
    return sha(sha(stripped))[::-1].hex()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def field(data):
    return compact(len(data)) + data


def program(commitment):
    require(len(commitment) == 32, 'witness program length')
    return b'\x52\x20' + commitment


def output(value, script):
    return struct.pack('<Q', value) + field(script)


def transaction(parent, index, outputs, witness):
    outpoint = bytes.fromhex(parent)[::-1] + struct.pack('<I', index)
    vin = b'\x01' + outpoint + b'\x00' + b'\xff' * 4
    body = vin + compact(len(outputs)) + b''.join(outputs)
    version, lock = struct.pack('<I', 2), bytes(4)
    stack = compact(len(witness)) + b''.join(field(item) for item in witness)
    return version + body + lock, version + b'\x00\x01' + body + stack + lock


def weight(stripped, raw):
    return 3 * len(stripped) + len(raw)


def block_weight(count, payment_wu, coinbase_wu):
    return 4 * (80 + len(compact(count + 1))) + coinbase_wu + count * payment_wu


def capacity(payment_wu, coinbase_wu):
    count = LIMIT // payment_wu
    while block_weight(count, payment_wu, coinbase_wu) > LIMIT:
        count -= 1
    return count


class Node:
    def __init__(self, directory):
        self.directory = Path(directory)
        self.opener = build_opener(ProxyHandler({}))
        with socket.socket() as reservation:
            reservation.bind(('127.0.0.1', 0))
            self.port = reservation.getsockname()[1]
        binary = shutil.which('bitcoind')
        require(binary, 'bitcoind missing from PATH')
        self.proc = subprocess.Popen([binary, '-regtest', '-server=1', '-listen=0',
            '-connect=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0',
            '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={self.port}',
            f'-datadir={directory}'], stdout=subprocess.DEVNULL)

    def rpc(self, method, *params):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        auth = base64.b64encode(cookie).decode('ascii')
        data = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method,
                           'params': params}, separators=(',', ':')).encode()
        request = Request(f'http://127.0.0.1:{self.port}/', data=data,
                          headers={'Content-Type': 'application/json', 'Authorization': 'Basic ' + auth})
        try:
            with self.opener.open(request, timeout=100) as reply:
                result = json.load(reply)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read(1000).decode(errors="replace")}') from exc
        require(result.get('error') is None, str(result.get('error')))
        return result['result']

    def ready(self):
        deadline = time.monotonic() + 35
        while time.monotonic() < deadline:
            require(self.proc.poll() is None, 'private bitcoind exited during startup')
            try:
                if self.rpc('getblockchaininfo')['chain'] == 'regtest':
                    return
            except (OSError, URLError, RuntimeError):
                time.sleep(0.1)
        raise TimeoutError('private regtest RPC did not become ready')

    def close(self):
        if self.proc.poll() is None:
            try:
                self.rpc('stop')
            except Exception:
                self.proc.terminate()
            try:
                self.proc.wait(timeout=15)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait()


def fresh_key(alg):
    with oqs.Signature(alg) as signer:
        public = signer.generate_keypair()
        return public, signer.export_secret_key()


def signed_payment(alg, verifier, keys, parent, index, receiver):
    public, secret = keys
    outputs = [output(DEPOSIT - FEE, receiver)]
    prevout = output(DEPOSIT, program(sha(public)))
    stripped, _ = transaction(parent, index, outputs, [])
    digest = sha(DIGEST_DOMAIN + stripped + prevout)
    with oqs.Signature(alg, secret_key=secret) as signer:
        signature = signer.sign(digest)
    require(verifier.verify(digest, signature, public), 'payment signature failed')
    _, raw = transaction(parent, index, outputs, [signature, public])
    return stripped, raw, signature, digest


def mine_panel(node, alg, source_hash, address, receiver):
    rpc = node.rpc
    coinbase = rpc('getblock', source_hash, 2)['tx'][0]
    source = next(v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == receiver.hex())
    # These early regtest coinbases have a whole-BTC subsidy and no fees.
    require(source['value'] == 50, 'unexpected funding coinbase amount')
    with oqs.Signature(alg) as verifier:
        pk_len = verifier.details['length_public_key']
        sig_len = verifier.details['length_signature']
        dummy = transaction('00' * 32, 0, [output(DEPOSIT - FEE, receiver)],
                            [bytes(sig_len), bytes(pk_len)])
        expected_wu = weight(*dummy)
        keys = [fresh_key(alg) for _ in range(1 + LIMIT // expected_wu)]
        require(len({pk for pk, _ in keys}) == len(keys), 'funding public key repeated')
        deposits = [output(DEPOSIT, program(sha(pk))) for pk, _ in keys]
        change = 5_000_000_000 - DEPOSIT * len(keys) - FEE
        require(change > 0, 'insufficient coinbase funding')
        deposits.append(output(change, receiver))
        base, fund = transaction(coinbase['txid'], source['n'], deposits, [b'fund'])
        parent = txid(base)
        fund_hash = rpc('generateblock', address, [fund.hex()])['hash']
        require(rpc('getblock', fund_hash, 1)['tx'][1:] == [parent], 'funding txid mismatch')

        # Calibrate the coinbase using a block that actually has a witness spend.
        pilot_base, pilot_raw, pilot_sig, pilot_digest = signed_payment(alg, verifier, keys[0], parent, 0, receiver)
        pk = keys[0][0]
        require(not verifier.verify(sha(pilot_digest), pilot_sig, pk), 'digest control accepted')
        info = rpc('decoderawtransaction', pilot_raw.hex())
        require(info['txid'] == txid(pilot_base) and info['weight'] == expected_wu,
                'Core disagrees with the payment serializer')
        require(info['vin'][0]['txinwitness'] == [pilot_sig.hex(), pk.hex()], 'Core witness mismatch')
        pilot_hash = rpc('generateblock', address, [pilot_raw.hex()])['hash']
        pilot = rpc('getblock', pilot_hash, 2)
        cb_wu = pilot['tx'][0]['weight']
        require(pilot['weight'] == block_weight(1, expected_wu, cb_wu), 'pilot block accounting')
        n = capacity(expected_wu, cb_wu)
        require(0 < n < len(keys), 'funded output count')
        raw_list, ids = [], []
        example = None
        for index in range(1, n + 1):
            stripped, raw, sig, digest = signed_payment(alg, verifier, keys[index], parent, index, receiver)
            require(weight(stripped, raw) == expected_wu, 'variable payment weight')
            raw_list.append(raw.hex())
            ids.append(txid(stripped))
            if index == 1:
                example = {'parent': parent, 'vout': index, 'public_key': keys[index][0].hex(),
                           'signature': sig.hex(), 'digest': digest.hex(), 'txid': ids[-1]}
        mined = rpc('generateblock', address, raw_list)['hash']
        block = rpc('getblock', mined, 1)
        require(block['tx'][1:] == ids, 'mined transaction list differs from signed list')
        actual_cb = rpc('getrawtransaction', block['tx'][0], True, mined)['weight']
        require(block['weight'] == block_weight(n, expected_wu, actual_cb), 'mined block accounting')
        require(n == capacity(expected_wu, actual_cb), 'capacity changed after coinbase calibration')
        charges = (765, 3981) if alg == 'MAYO-2' else (1446,)
        return {'algorithm': alg, 'public_key_bytes': pk_len, 'signature_bytes': sig_len,
                'payment_wu': expected_wu, 'payments': n, 'verified_signatures_in_block': len(ids),
                'block_hash': mined, 'block_wu': block['weight'], 'block_bytes': block['size'],
                'stripped_block_bytes': block['strippedsize'], 'coinbase_wu': actual_cb,
                'remaining_wu': LIMIT - block['weight'],
                'with_one_more_payment_wu': block_weight(n + 1, expected_wu, actual_cb),
                'charge_only_check_caps': {str(c): LIMIT // c for c in charges},
                'receiver_script': receiver.hex(), 'signed_example': example}


def check_dataset(data):
    require([r['algorithm'] for r in data['rows']] == list(ALGORITHMS), 'missing panel')
    for row in data['rows']:
        ex = row['signed_example']
        pk, sig = bytes.fromhex(ex['public_key']), bytes.fromhex(ex['signature'])
        require((len(pk), len(sig)) == (row['public_key_bytes'], row['signature_bytes']), 'field lengths')
        outputs = [output(DEPOSIT - FEE, bytes.fromhex(row['receiver_script']))]
        base, raw = transaction(ex['parent'], ex['vout'], outputs, [sig, pk])
        digest = sha(DIGEST_DOMAIN + base + output(DEPOSIT, program(sha(pk))))
        require(digest.hex() == ex['digest'] and txid(base) == ex['txid'], 'signed example changed')
        with oqs.Signature(row['algorithm']) as verifier:
            require(verifier.verify(digest, sig, pk), 'archived signature failed')
        n, w, cb = row['payments'], weight(base, raw), row['coinbase_wu']
        require(n == row['verified_signatures_in_block'] and w == row['payment_wu'], 'payment count or weight')
        require(row['block_wu'] == 3 * row['stripped_block_bytes'] + row['block_bytes'], 'BIP141 weight')
        require(block_weight(n, w, cb) == row['block_wu'] <= LIMIT, 'measured block weight')
        require(block_weight(n + 1, w, cb) == row['with_one_more_payment_wu'] > LIMIT, 'maximality')
        require(row['remaining_wu'] == LIMIT - row['block_wu'], 'remaining weight')
        expected = (765, 3981) if row['algorithm'] == 'MAYO-2' else (1446,)
        require(row['charge_only_check_caps'] == {str(c): LIMIT // c for c in expected}, 'charge counts')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true', help='check archived examples and block arithmetic')
    args = parser.parse_args()
    if args.replay:
        data = json.loads(DEST.read_text())
        check_dataset(data)
    else:
        with tempfile.TemporaryDirectory(prefix='pq-fresh-key-') as directory:
            node = Node(directory)
            try:
                node.ready()
                receiver = program(sha(b'Sitoshi/fresh-key-capacity/regtest-receiver'))
                address = node.rpc('decodescript', receiver.hex())['address']
                sources = node.rpc('generatetoaddress', 103, address)
                data = {'schema': 1, 'chain': 'regtest', 'core': node.rpc('getnetworkinfo')['subversion'],
                        'liboqs': oqs.oqs_version(), 'source_sha256': sha(Path(__file__).read_bytes()).hex(),
                        'scope': 'Literal public-key and signature witness fields in independent opaque v2 spends. Core validates block framing. liboqs validates fixture payment digests. Candidate charge caps are arithmetic only.',
                        'rows': [mine_panel(node, alg, sources[i], address, receiver) for i, alg in enumerate(ALGORITHMS)]}
            finally:
                node.close()
        check_dataset(data)
        with tempfile.NamedTemporaryFile('w', dir=DEST.parent, delete=False, suffix='.tmp') as stream:
            json.dump(data, stream, indent=2)
            stream.write('\n')
            temporary = stream.name
        os.replace(temporary, DEST)
    print(json.dumps({'status': 'PASS', 'mode': 'archive replay' if args.replay else 'fresh Core blocks',
                      'dataset': DEST.name, 'dataset_sha256': sha(DEST.read_bytes()).hex(),
                      'rows': [{k: v for k, v in row.items() if k not in ('signed_example', 'receiver_script')}
                               for row in data['rows']]}))


if __name__ == '__main__':
    main()

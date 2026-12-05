"""Compare timely enrollment openings for one funded regtest outpoint.

The legacy signer deliberately approves every claim. The sponsor timestamps a
hash of the signed claim. The reviewer learns its opening separately. Bitcoin
Core supplies the active chain and verifies the legacy message signatures.
This is a wallet evidence test for commit-reveal migration.
"""
import base64
import hashlib
import itertools
import json
import os
import secrets
import shutil
import socket
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen

import oqs


DOMAIN = b'Sitoshi/Survey/MigrationOpening/v1\x00'
ALGORITHM = 'ML-DSA-44'


def sha(data):
    return hashlib.sha256(data).digest()


def legacy_wif():
    order = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
    secret = (secrets.randbelow(order - 1) + 1).to_bytes(32, 'big')
    payload = b'\xef' + secret + b'\x01'
    value = int.from_bytes(payload + sha(sha(payload))[:4], 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    digits = []
    while value:
        value, digit = divmod(value, 58)
        digits.append(alphabet[digit])
    return ''.join(reversed(digits))


class Node:
    def __init__(self, root, port):
        self.cookie = root / 'regtest' / '.cookie'
        self.url = f'http://127.0.0.1:{port}'

    def call(self, method, *params, wallet=False):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        body = json.dumps({'jsonrpc': '1.0', 'id': 'survey', 'method': method, 'params': params}).encode()
        req = Request(self.url + ('/wallet/sponsor' if wallet else '/'), data=body,
                      headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=30) as response:
                result = json.load(response)
        except HTTPError as error:
            result = json.loads(error.read())
        if result['error']:
            raise RuntimeError(f'{method}: {result["error"]}')
        return result['result']


@dataclass(frozen=True)
class Opening:
    public_key: bytes
    nonce: bytes
    approval: bytes

    def message(self, context):
        return context + sha(self.public_key) + self.nonce

    def commitment(self, context):
        return sha(self.message(context) + self.approval)


def enroll(node, wif, context, pk):
    nonce = secrets.token_bytes(32)
    message = context + sha(pk) + nonce
    approval = node.call('signmessagewithprivkey', wif, message.hex())
    return Opening(pk, nonce, base64.b64decode(approval, validate=True))


def publish(node, digest):
    funded = node.call('walletcreatefundedpsbt', [], [{'data': digest.hex()}], 0,
                       {'fee_rate': 2}, wallet=True)
    signed = node.call('walletprocesspsbt', funded['psbt'], wallet=True)
    final = node.call('finalizepsbt', signed['psbt'])
    assert final['complete']
    return node.call('sendrawtransaction', final['hex'])


@dataclass(frozen=True)
class Receipt:
    txid: str
    block: str
    proof: str

    @classmethod
    def read(cls, node, txid, block):
        return cls(txid, block, node.call('gettxoutproof', [txid], block))


def timely(node, address, context, cutoff, opening, receipt):
    header = node.call('getblockheader', receipt.block)
    height = header['height']
    if height > cutoff or node.call('getblockhash', height) != receipt.block:
        return False
    raw = bytes.fromhex(receipt.proof)
    if len(raw) < 80 or sha(sha(raw[:80]))[::-1].hex() != receipt.block:
        return False
    if node.call('verifytxoutproof', receipt.proof) != [receipt.txid]:
        return False
    tx = node.call('getrawtransaction', receipt.txid, True, receipt.block)
    expected = '6a20' + opening.commitment(context).hex()
    if not any(v['scriptPubKey']['hex'] == expected for v in tx['vout']):
        return False
    signature = base64.b64encode(opening.approval).decode()
    return node.call('verifymessage', address, signature, opening.message(context).hex())


def classify(validated_keys):
    distinct = set(validated_keys)
    if not distinct:
        return 'no timely opening supplied'
    if len(distinct) == 1:
        return 'one distinct key disclosed'
    return 'conflicting keys disclosed'


def run(node):
    node.call('createwallet', 'sponsor')
    miner = node.call('getnewaddress', wallet=True)
    node.call('generatetoaddress', 105, miner)
    wif = legacy_wif()
    descriptor = node.call('getdescriptorinfo', f'pkh({wif})')['descriptor']
    address, = node.call('deriveaddresses', descriptor)
    funding = node.call('sendtoaddress', address, 1, wallet=True)
    funding_block, = node.call('generatetoaddress', 1, miner)
    tx = node.call('getrawtransaction', funding, True, funding_block)
    out, = [v for v in tx['vout'] if v['scriptPubKey'].get('address') == address]
    assert out['value'] == 1 and out['scriptPubKey']['type'] == 'pubkeyhash'
    genesis = bytes.fromhex(node.call('getblockhash', 0))[::-1]
    context = DOMAIN + genesis + bytes.fromhex(funding)[::-1] + out['n'].to_bytes(4, 'little')

    with oqs.Signature(ALGORITHM) as first, oqs.Signature(ALGORITHM) as second:
        a, b = first.generate_keypair(), second.generate_keypair()
        assert a != b and len(a) == len(b) == 1312
        openings = [enroll(node, wif, context, pk) for pk in (a, a, b, b)]
        assert len({o.commitment(context) for o in openings}) == len(openings)
        early_ids = [publish(node, o.commitment(context)) for o in openings[:3]]
        early_block, = node.call('generatetoaddress', 1, miner)
        cutoff = node.call('getblockheader', early_block)['height']
        late_id = publish(node, openings[3].commitment(context))
        late_block, = node.call('generatetoaddress', 1, miner)
        receipts = [Receipt.read(node, t, early_block) for t in early_ids]
        receipts.append(Receipt.read(node, late_id, late_block))
        challenge = b'Sitoshi/Survey/Possession/v1\x00' + context + secrets.token_bytes(32)
        for signer, own, other in ((first, a, b), (second, b, a)):
            sig = signer.sign(challenge)
            assert len(sig) == 2420 and signer.verify(challenge, sig, own)
            assert not signer.verify(challenge, sig, other)

    tip = node.call('getbestblockhash')
    accepted = [timely(node, address, context, cutoff, o, r) for o, r in zip(openings, receipts)]
    assert accepted == [True, True, True, False]
    assert timely(node, address, context, cutoff + 1, openings[3], receipts[3])
    assert not timely(node, address, context, cutoff, openings[2], receipts[0])
    swapped = Receipt(receipts[0].txid, early_block, receipts[2].proof)
    assert not timely(node, address, context, cutoff, openings[0], swapped)

    def review(indices):
        return classify(openings[i].public_key for i in indices if accepted[i])

    observations = {label: review(indices) for label, indices in {
        'late_only': [3], 'first_opening': [0], 'repeat_same_key': [0, 1],
        'first_and_late': [0, 3], 'both_timely_keys': [0, 2],
        'all_openings': [0, 1, 2, 3]}.items()}
    assert observations['late_only'] == 'no timely opening supplied'
    assert all(observations[k] == 'one distinct key disclosed' for k in
               ('first_opening', 'repeat_same_key', 'first_and_late'))
    assert observations['both_timely_keys'] == 'conflicting keys disclosed'
    assert all(review(order) == 'conflicting keys disclosed'
               for order in itertools.permutations(range(len(openings))))
    assert node.call('getbestblockhash') == tip
    assert node.call('gettxout', funding, out['n']) is not None
    sizes = [{'txid': r.txid, 'block': r.block,
              'carrier_vbytes': node.call('getrawtransaction', r.txid, True, r.block)['vsize'],
              'proof_bytes': len(bytes.fromhex(r.proof))} for r in receipts]
    return {'core': node.call('getnetworkinfo')['subversion'], 'algorithm': ALGORITHM,
            'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'cutoff_height': cutoff,
            'review_tip': tip, 'timely_in_submission_order': accepted, 'observations': observations,
            'carriers': sizes, 'scope': 'One active regtest chain. Both approvals were intentional. A singleton describes the supplied openings. Core verifies inclusion and Bitcoin message signatures. The classification is wallet code. Carrier vbytes include sponsor funding and change.'}


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('Set BITCOIND to the Core executable or add bitcoind to PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-survey-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(Path(tmp), port)
        proc = subprocess.Popen([binary, '-regtest', '-server=1', '-daemon=0', '-listen=0',
                                 '-connect=0', '-dnsseed=0', '-printtoconsole=0', '-fallbackfee=0.0002',
                                 f'-datadir={tmp}', f'-rpcport={port}'])
        try:
            deadline = time.monotonic() + 60
            while True:
                if proc.poll() is not None:
                    raise RuntimeError(f'Private regtest node exited with {proc.returncode}')
                try:
                    node.call('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.15)
            report = run(node)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
        print(json.dumps(report, indent=2))
        print('PASS timely duplicate, competing key, late opening, possession and inclusion controls')


if __name__ == '__main__':
    main()

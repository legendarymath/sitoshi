"""Measure what a confirmed Bitcoin enrollment receipt authenticates.

The fixture designates one block as the enrollment window. A verifier knows
its hash and the funded legacy outpoint. The sponsor can timestamp arbitrary
bytes. Only the legacy owner can approve before the cutoff in this experiment.
All keys are disposable. No seed, private key or RPC credential is reported.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen

import oqs


PROFILE = 'ML-DSA-44'
DOMAIN = b'Sitoshi/enrollment-receipt/test-v1\x00'
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'


def sha(data):
    return hashlib.sha256(data).digest()


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def disposable_wif():
    scalar = secrets.randbelow(ORDER - 1) + 1
    body = b'\xef' + scalar.to_bytes(32, 'big') + b'\x01'
    number = int.from_bytes(body + sha(sha(body))[:4], 'big')
    digits = []
    while number:
        number, remainder = divmod(number, 58)
        digits.append(ALPHABET[remainder])
    return ''.join(reversed(digits))


class Node:
    def __init__(self, directory):
        self.directory = Path(directory)
        with socket.socket() as reservation:
            reservation.bind(('127.0.0.1', 0))
            self.port = reservation.getsockname()[1]
        self.process = None

    def __enter__(self):
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        if not binary:
            raise RuntimeError('bitcoind executable unavailable')
        self.process = subprocess.Popen([
            binary, '-regtest', '-server=1', '-listen=0', '-connect=0',
            '-discover=0', '-fallbackfee=0.0002', '-printtoconsole=0',
            f'-datadir={self.directory}', f'-rpcport={self.port}',
        ], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        try:
            for _ in range(300):
                if self.process.poll() is not None:
                    raise RuntimeError('isolated regtest node exited during startup')
                try:
                    self.rpc('getblockchaininfo')
                    return self
                except (FileNotFoundError, URLError, RuntimeError, ConnectionError):
                    time.sleep(0.1)
            raise RuntimeError('isolated regtest node did not become ready')
        except BaseException:
            self.__exit__(None, None, None)
            raise

    def __exit__(self, *_):
        if self.process.poll() is None:
            try:
                self.rpc('stop')
            except Exception:
                self.process.terminate()
            try:
                self.process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()

    def rpc(self, method, *params, wallet=False):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        auth = base64.b64encode(cookie).decode('ascii')
        url = f'http://127.0.0.1:{self.port}/'
        if wallet:
            url += 'wallet/' + quote('sponsor')
        payload = json.dumps({'id': 1, 'method': method, 'params': params}).encode()
        request = Request(url, data=payload, headers={
            'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json',
        })
        try:
            with urlopen(request, timeout=30) as response:
                result = json.load(response)
        except HTTPError as error:
            result = json.loads(error.read())
        if result.get('error'):
            raise RuntimeError(f"{method}: {result['error']['code']} {result['error']['message']}")
        return result['result']


def claim(genesis, txid, vout, public_key):
    return (DOMAIN + b'claim\x00' + bytes.fromhex(genesis)[::-1]
            + bytes.fromhex(txid)[::-1] + vout.to_bytes(4, 'little')
            + PROFILE.encode('ascii') + b'\x00' + sha(public_key))


def approval_message(statement):
    return 'Sitoshi enrollment fixture v1 ' + sha(statement).hex()


def commitment(mode, statement, approval):
    if mode == 'claim_only':
        return sha(DOMAIN + b'unsigned\x00' + statement)
    if mode != 'signed_envelope':
        raise ValueError('unknown receipt mode')
    signature = base64.b64decode(approval, validate=True)
    check(len(signature) == 65, 'Core compact message signature width')
    return sha(DOMAIN + b'signed\x00' + statement + signature)


def publish(node, digest):
    raw = node.rpc('createrawtransaction', [], [{'data': digest.hex()}])
    funded = node.rpc('fundrawtransaction', raw, wallet=True)
    signed = node.rpc('signrawtransactionwithwallet', funded['hex'], wallet=True)
    check(signed['complete'], 'sponsor signature')
    txid = node.rpc('sendrawtransaction', signed['hex'])
    return txid, signed['hex']


def inclusion(node, published, block):
    txid, raw = published
    proof = node.rpc('gettxoutproof', [txid], block)
    return {'raw_tx': raw, 'proof': proof}


def receipt_checks(node, receipt, cutoff, mode, statement, approval, addr):
    proof = bytes.fromhex(receipt['proof'])
    header_hash = sha(sha(proof[:80]))[::-1].hex()
    included = node.rpc('verifytxoutproof', receipt['proof'])
    tx = node.rpc('decoderawtransaction', receipt['raw_tx'])
    expected_script = '6a20' + commitment(mode, statement, approval).hex()
    return {
        'in_designated_block': header_hash == cutoff,
        'transaction_in_proof': tx['txid'] in included,
        'commitment_in_transaction': any(
            out['scriptPubKey']['hex'] == expected_script for out in tx['vout']),
        'legacy_approval_valid': node.rpc('verifymessage', addr, approval,
                                           approval_message(statement)),
    }


def run(node):
    node.rpc('createwallet', 'sponsor')
    miner = node.rpc('getnewaddress', wallet=True)
    node.rpc('generatetoaddress', 101, miner)
    wif = disposable_wif()
    descriptor = node.rpc('getdescriptorinfo', f'pkh({wif})')['descriptor']
    owner = node.rpc('deriveaddresses', descriptor)[0]
    script = node.rpc('validateaddress', owner)['scriptPubKey']
    funding = node.rpc('sendtoaddress', owner, 1, wallet=True)
    funding_block = node.rpc('generatetoaddress', 1, miner)[0]
    outputs = node.rpc('getrawtransaction', funding, True, funding_block)['vout']
    matching = [out['n'] for out in outputs if out['scriptPubKey']['hex'] == script]
    check(len(matching) == 1, 'unique funded legacy output')
    vout = matching[0]
    genesis = node.rpc('getblockhash', 0)

    with oqs.Signature(PROFILE) as honest, oqs.Signature(PROFILE) as rival:
        honest_pk, rival_pk = honest.generate_keypair(), rival.generate_keypair()
        check(honest_pk != rival_pk, 'independent PQ enrollments')
        a = claim(genesis, funding, vout, honest_pk)
        b = claim(genesis, funding, vout, rival_pk)
        early_signature = node.rpc('signmessagewithprivkey', wif, approval_message(a))
        early_signed = publish(node, commitment('signed_envelope', a, early_signature))
        early_bare = publish(node, commitment('claim_only', b, None))
        cutoff = node.rpc('generatetoaddress', 1, miner)[0]
        signed_receipt = inclusion(node, early_signed, cutoff)
        bare_receipt = inclusion(node, early_bare, cutoff)

        # The rival first receives the shared legacy signing authority here.
        late_signature = node.rpc('signmessagewithprivkey', wif, approval_message(b))
        late = publish(node, commitment('signed_envelope', b, late_signature))
        later_block = node.rpc('generatetoaddress', 1, miner)[0]
        late_receipt = inclusion(node, late, later_block)
        challenge = DOMAIN + b'possession\x00' + secrets.token_bytes(32)
        signatures = [honest.sign(challenge), rival.sign(challenge)]
        check(honest.verify(challenge, signatures[0], honest_pk), 'honest PQ possession')
        check(rival.verify(challenge, signatures[1], rival_pk), 'rival PQ possession')
        check(not honest.verify(challenge, signatures[1], honest_pk), 'PQ key substitution')

    def evaluate(receipt, mode, statement, signature):
        return receipt_checks(node, receipt, cutoff, mode, statement, signature, owner)

    cases = {
        'early_signed_owner': evaluate(signed_receipt, 'signed_envelope', a, early_signature),
        'early_claim_late_approval': evaluate(bare_receipt, 'claim_only', b, late_signature),
        'bare_receipt_as_signed': evaluate(bare_receipt, 'signed_envelope', b, late_signature),
        'late_signed_rival': evaluate(late_receipt, 'signed_envelope', b, late_signature),
        'rival_approval_on_owner_claim': evaluate(signed_receipt, 'signed_envelope', a, late_signature),
    }
    swapped = {'raw_tx': late_receipt['raw_tx'], 'proof': signed_receipt['proof']}
    cases['unrelated_early_proof'] = evaluate(swapped, 'signed_envelope', b, late_signature)
    failures = {name: sorted(k for k, value in row.items() if not value)
                for name, row in cases.items()}
    check(failures == {
        'early_signed_owner': [], 'early_claim_late_approval': [],
        'bare_receipt_as_signed': ['commitment_in_transaction'],
        'late_signed_rival': ['in_designated_block'],
        'rival_approval_on_owner_claim': ['commitment_in_transaction', 'legacy_approval_valid'],
        'unrelated_early_proof': ['transaction_in_proof'],
    }, f'unexpected receipt controls: {failures}')
    utxo = node.rpc('gettxout', funding, vout)
    check(utxo and utxo['scriptPubKey']['hex'] == script, 'enrolled outpoint still unspent')
    sizes = {}
    for label, receipt in [('early_signed', signed_receipt), ('early_claim_only', bare_receipt),
                           ('late_signed', late_receipt)]:
        tx = node.rpc('decoderawtransaction', receipt['raw_tx'])
        sizes[label] = {'raw_transaction_B': tx['size'], 'carrier_vB': tx['vsize'],
                        'txoutproof_B': len(bytes.fromhex(receipt['proof'])),
                        'op_return_script_B': [len(bytes.fromhex(o['scriptPubKey']['hex']))
                            for o in tx['vout'] if o['scriptPubKey']['type'] == 'nulldata']}
    return {'core': node.rpc('getnetworkinfo')['subversion'], 'pq_profile': PROFILE,
            'source_sha256': sha(Path(__file__).read_bytes()).hex(),
            'pq_challenge_signature_B': list(map(len, signatures)),
            'cutoff_block': cutoff, 'subsequent_block': later_block,
            'receipt_checks': cases, 'measured_sizes': sizes,
            'scope': 'One designated active-chain block and one exposed-to-both P2PKH signing key after cutoff. The sponsor pays for publication. A receipt alone cannot identify the compromise height, exclude another timely signed enrollment, or enforce the migration on legacy spends. Carrier sizes include sponsor inputs and change.'}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='sitoshi-enrollment-') as directory, Node(directory) as node:
        report = run(node)
    print(json.dumps(report, indent=2, sort_keys=True))
    print('PASS enrollment timing, legacy and PQ possession, header and transaction binding')

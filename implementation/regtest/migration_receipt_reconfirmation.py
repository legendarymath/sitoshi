"""Check migration deadline semantics across regtest block replacements.

Run from the repository with python3 implementation/regtest/migration_receipt_reconfirmation.py.
Requires bitcoind with wallet support and liboqs-python. All keys are fresh regtest keys.
"""
import base64
import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen

import oqs


ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks' / 'migration_receipt_reconfirmation.json'
DOMAIN = b'Sitoshi/regtest/signed-migration-receipt/v1\x00'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode('ascii')


class RpcError(Exception):
    def __init__(self, method, error):
        self.code = error['code']
        super().__init__(f"{method} [{self.code}] {error['message']}")


class Node:
    def __init__(self, directory):
        self.directory = directory
        self.cookie = directory / 'regtest' / '.cookie'
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.url = f'http://127.0.0.1:{port}'
        binary = shutil.which(os.environ.get('BITCOIND', 'bitcoind'))
        require(binary, 'bitcoind missing from PATH and BITCOIND')
        self.process = subprocess.Popen([
            binary, '-regtest', f'-datadir={directory}', f'-rpcport={port}', '-server=1',
            '-listen=0', '-connect=0', '-discover=0', '-fallbackfee=0.0002', '-printtoconsole=0'
        ], stdin=subprocess.DEVNULL)

    def rpc(self, method, *params, wallet=None):
        suffix = '' if wallet is None else '/wallet/' + quote(wallet, safe='')
        token = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        req = Request(self.url + suffix, data=canonical({'method': method, 'params': params, 'id': 1}),
                      headers={'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=40) as response:
                reply = json.load(response)
        except HTTPError as error:
            reply = json.loads(error.read())
        if reply.get('error') is not None:
            raise RpcError(method, reply['error'])
        return reply['result']

    def ready(self):
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            require(self.process.poll() is None, 'bitcoind exited during startup')
            try:
                require(self.rpc('getblockchaininfo')['chain'] == 'regtest', 'expected private regtest')
                return
            except RpcError as exc:
                if exc.code != -28:
                    raise
            except (FileNotFoundError, URLError, ConnectionError):
                pass
            time.sleep(0.15)
        raise TimeoutError('private regtest startup')

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def proof_header_hash(proof_hex):
    raw = bytes.fromhex(proof_hex)
    require(len(raw) > 80, 'short merkle proof')
    first = hashlib.sha256(raw[:80]).digest()
    return hashlib.sha256(first).digest()[::-1].hex()


def evaluate(node, proof, txid, cutoff, designated_hash):
    block_hash = proof_header_hash(proof)
    header = node.rpc('getblockheader', block_hash)
    error_code = None
    try:
        matched = node.rpc('verifytxoutproof', proof)
    except RpcError as exc:
        if exc.code != -5 or header['confirmations'] != -1:
            raise
        matched = []
        error_code = exc.code
    included = matched == [txid]
    active = header['confirmations'] > 0
    return {'proof_block': block_hash, 'proof_height': header['height'], 'active': active,
            'best_tip': node.rpc('getbestblockhash'), 'core_verified_txid': included,
            'core_error_code': error_code, 'proof_bytes': len(bytes.fromhex(proof)),
            'by_height': included and active and header['height'] <= cutoff,
            'by_designated_hash': included and active and block_hash == designated_hash}


def run(node):
    rpc = node.rpc
    for wallet in ('owner', 'sponsor'):
        rpc('createwallet', wallet)
    miner = rpc('getnewaddress', wallet='sponsor')
    owner = rpc('getnewaddress', '', 'legacy', wallet='owner')
    rpc('generatetoaddress', 101, miner)
    funding = rpc('sendtoaddress', owner, 1, wallet='sponsor')
    rpc('generatetoaddress', 1, miner)
    funding_raw = rpc('gettransaction', funding, wallet='sponsor')['hex']
    outputs = rpc('decoderawtransaction', funding_raw)['vout']
    indexes = [o['n'] for o in outputs if o['scriptPubKey'].get('address') == owner]
    require(len(indexes) == 1, 'expected one enrollment deposit')
    index = indexes[0]
    with oqs.Signature('ML-DSA-44') as signer:
        key = signer.generate_keypair()
    require(len(key) == 1312, 'unexpected ML-DSA-44 public key width')
    claim = {'domain': 'Sitoshi/regtest/migration-claim/v1', 'genesis': rpc('getblockhash', 0),
             'txid': funding, 'vout': index, 'algorithm': 'ML-DSA-44', 'public_key_hex': key.hex()}
    message = canonical(claim).decode('ascii')
    approval = rpc('signmessage', owner, message, wallet='owner')
    require(rpc('verifymessage', owner, approval, message), 'legacy approval failed')
    commitment = hashlib.sha256(DOMAIN + canonical({'claim': claim, 'approval': approval})).hexdigest()
    unsigned = rpc('createrawtransaction', [], [{'data': commitment}])
    funded = rpc('fundrawtransaction', unsigned, wallet='sponsor')['hex']
    signed = rpc('signrawtransactionwithwallet', funded, wallet='sponsor')
    require(signed['complete'], 'incomplete sponsor signature')
    raw = signed['hex']
    carrier = rpc('decoderawtransaction', raw)
    scripts = [o['scriptPubKey']['hex'] for o in carrier['vout']]
    require(scripts.count('6a20' + commitment) == 1, 'signed claim missing from carrier')
    txid = rpc('sendrawtransaction', raw)
    require(carrier['txid'] == txid, 'carrier txid mismatch')
    cutoff = rpc('getblockcount') + 1
    proofs = {}
    observations = {}

    def mine(include):
        payout = rpc('getnewaddress', wallet='sponsor')
        transactions = []
        if include:
            transactions.append(txid if txid in rpc('getrawmempool') else raw)
        block_hash = rpc('generateblock', payout, transactions)['hash']
        block = rpc('getblock', block_hash, 1)
        require(block['tx'][1:] == ([txid] if include else []), 'unexpected generated block contents')
        if include:
            proof = rpc('gettxoutproof', [txid], block_hash)
            require(proof_header_hash(proof) == block_hash, 'proof header mismatch')
            proofs[block_hash] = proof
        return block_hash

    original = mine(True)

    def check(label, block_hash, active, height_ok, hash_ok):
        row = evaluate(node, proofs[block_hash], txid, cutoff, original)
        actual = [row[k] for k in ('active', 'core_verified_txid', 'by_height', 'by_designated_hash')]
        require(actual == [active, active, height_ok, hash_ok], f'{label}: {row}')
        observations[label] = row

    check('original_at_cutoff', original, True, True, True)
    rpc('invalidateblock', original)
    check('original_after_disconnect', original, False, False, False)
    same = mine(True)
    require(same != original and rpc('getblockhash', cutoff) == same, 'same-height control failed')
    check('fresh_proof_at_same_height', same, True, True, False)
    check('original_proof_after_same_height_reconfirmation', original, False, False, False)
    rpc('invalidateblock', same)
    empty = mine(False)
    require(rpc('getblockhash', cutoff) == empty, 'expected empty replacement at cutoff')
    late = mine(True)
    require(rpc('getblockhash', cutoff + 1) == late, 'late inclusion height mismatch')
    check('fresh_proof_one_block_late', late, True, False, False)
    check('same_height_proof_after_late_reconfirmation', same, False, False, False)
    check('original_proof_after_late_reconfirmation', original, False, False, False)
    require(rpc('gettxout', funding, index)['scriptPubKey']['address'] == owner, 'deposit lost')
    require(rpc('verifymessage', owner, approval, message), 'legacy approval changed')
    return {'schema_version': 1, 'bitcoin_core': rpc('getnetworkinfo')['subversion'],
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'claim': claim, 'legacy_address': owner, 'legacy_approval': approval,
            'carrier_hex': raw, 'carrier_txid': txid, 'carrier_vbytes': carrier['vsize'],
            'commitment_hex': commitment, 'cutoff_height_inclusive': cutoff,
            'designated_block': original, 'empty_cutoff_replacement': empty,
            'proof_hex_by_block': proofs, 'observations': observations,
            'scope': 'Stock Core active-chain inclusion for a signed regtest claim. Deadline rules run in the benchmark. The fixture tests publication timing. Owner disputes, cutoff selection and consensus enforcement remain open.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-enrollment-') as temp:
        node = Node(Path(temp))
        try:
            node.ready()
            report = run(node)
        finally:
            node.close()
    OUTPUT.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as out:
        json.dump(report, out, indent=2, sort_keys=True)
        out.write('\n')
        temporary = Path(out.name)
    try:
        temporary.replace(OUTPUT)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'core': report['bitcoin_core'], 'carrier_vbytes': report['carrier_vbytes'],
                      'observations': report['observations']}, sort_keys=True))
    print('PASS benchmarks/migration_receipt_reconfirmation.json')


if __name__ == '__main__':
    main()

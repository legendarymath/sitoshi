"""Recover S22 funding provenance for two live UTXOs after pruning their bodies.

Run from the repository root with Bitcoin Core 28 bitcoind on PATH.
The fixed public test seed is for this isolated regtest only.
"""
import base64
import hashlib
import hmac
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import contextmanager
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_pruned_funding_origin.json'
VERIFY = 'python3 implementation/regtest/sweep_pruned_funding_origin.py'
SEED = b'Sitoshi S22 pruned history public regtest seed'
LAST = 1023


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sha256d(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def txid(raw):
    return sha256d(bytes.fromhex(raw))[::-1].hex()


def master_key():
    material = hmac.digest(b'Bitcoin seed', SEED, 'sha512')
    payload = bytes.fromhex('04358394') + bytes(9) + material[32:] + b'\x00' + material[:32]
    value = int.from_bytes(payload + sha256d(payload)[:4], 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    digits = []
    while value:
        value, index = divmod(value, 58)
        digits.append(alphabet[index])
    return ''.join(reversed(digits))


class RPCError(Exception):
    def __init__(self, detail):
        super().__init__(detail['message'])
        self.code = detail['code']


class Node:
    def __init__(self, directory):
        self.directory = directory
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]

    def call(self, method, *params, wallet=False):
        cookie = (self.directory / 'regtest/.cookie').read_bytes().strip()
        url = f'http://127.0.0.1:{self.port}/' + ('wallet/fixture' if wallet else '')
        data = json.dumps({'id': 's22', 'method': method, 'params': params}).encode()
        req = Request(url, data=data, headers={'Content-Type': 'application/json', 'Authorization': 'Basic ' + base64.b64encode(cookie).decode()})
        try:
            with urlopen(req, timeout=120) as response:
                result = json.load(response)
        except HTTPError as exc:
            with exc:
                result = json.load(exc)
        if result['error'] is not None:
            raise RPCError(result['error'])
        return result['result']

    @contextmanager
    def running(self, wallets):
        binary = shutil.which('bitcoind')
        check(binary, 'bitcoind missing from PATH')
        args = [binary, '-regtest', f'-datadir={self.directory}', f'-rpcport={self.port}', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-listen=0', '-connect=0', '-dnsseed=0', '-server=1', '-prune=1', '-fastprune=1', '-txindex=0', '-keypool=4']
        if not wallets:
            args.append('-disablewallet=1')
        with (self.directory / 'startup.log').open('ab') as log:
            process = subprocess.Popen(args, stdout=log, stderr=log)
            try:
                deadline = time.monotonic() + 45
                while True:
                    check(process.poll() is None, 'bitcoind exited: ' + (self.directory / 'startup.log').read_text(errors='replace')[-800:])
                    try:
                        self.call('getblockchaininfo')
                        break
                    except RPCError as err:
                        if err.code != -28:
                            raise
                    except (FileNotFoundError, URLError, ConnectionError):
                        pass
                    check(time.monotonic() < deadline, 'bitcoind startup timed out')
                    time.sleep(0.1)
                yield
            finally:
                if process.poll() is None:
                    try:
                        self.call('stop')
                    except (OSError, RPCError, ValueError):
                        process.terminate()
                    try:
                        process.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait()


def recover_policy(node):
    descriptors = []
    branches = []
    for branch in (0, 1):
        desc = node.call('getdescriptorinfo', f'tr({master_key()}/{branch}/*)')['descriptor']
        addresses = node.call('deriveaddresses', desc, [0, LAST])
        check(len(addresses) == LAST + 1, 'incomplete branch')
        descriptors.append({'desc': desc, 'range': [0, LAST]})
        branches.append(addresses)
    owned = set(branches[0]) | set(branches[1])
    check(len(owned) == 2 * (LAST + 1), 'descriptor overlap')
    return descriptors, branches, owned


def sign_and_confirmable(node, unsigned):
    signed = node.call('signrawtransactionwithwallet', unsigned, wallet=True)
    check(signed['complete'], 'wallet signature incomplete')
    ident = node.call('sendrawtransaction', signed['hex'])
    check(txid(unsigned) == ident, 'unsigned serialization differs from the mined txid preimage')
    return ident, signed['hex']


def fixture(node):
    node.call('createwallet', 'fixture')
    miner = node.call('getnewaddress', '', 'bech32m', wallet=True)
    node.call('generatetoaddress', 102, miner)
    _, branches, _ = recover_policy(node)
    leaf = f'tr({master_key()}/1/{LAST})'
    info = node.call('getdescriptorinfo', leaf)
    imported = node.call('importdescriptors', [{'desc': leaf + '#' + info['checksum'], 'timestamp': 'now'}], wallet=True)
    check(imported[0]['success'], 'fixture wallet could not import the owned source key')
    external = node.call('getnewaddress', '', 'bech32m', wallet=True)
    sources = [external, branches[1][LAST]]
    raw = node.call('createrawtransaction', [], [{a: 0.5} for a in sources])
    parent = node.call('fundrawtransaction', raw, {'fee_rate': 2}, wallet=True)['hex']
    parent_id, parent_signed = sign_and_confirmable(node, parent)
    parent_block = node.call('generatetoaddress', 1, miner)[0]
    outs = node.call('decoderawtransaction', parent, False)['vout']
    stripped = {parent_id: parent}
    signed = {parent_id: parent_signed}
    deposits = {}
    for label, source, dest in zip(('external', 'wallet'), sources, (branches[0][LAST], branches[1][0])):
        indices = [o['n'] for o in outs if o['scriptPubKey'].get('address') == source]
        check(len(indices) == 1, 'ambiguous source outpoint')
        child = node.call('createrawtransaction', [{'txid': parent_id, 'vout': indices[0]}], [{dest: 0.49998}])
        ident, wire = sign_and_confirmable(node, child)
        stripped[ident] = child
        signed[ident] = wire
        deposits[label] = ident
    child_block = node.call('generatetoaddress', 1, miner)[0]
    for ident, wire in signed.items():
        block = parent_block if ident == parent_id else child_block
        check(node.call('getrawtransaction', ident, False, block) == wire, 'archived bytes differ from confirmed transaction')
    return miner, deposits, parent_id, stripped, signed, [parent_block, child_block]


class ReceiptError(Exception):
    pass


def body(node, archive, ident):
    raw = archive.get(ident)
    if raw is None:
        raise ReceiptError('missing transaction')
    if txid(raw) != ident:
        raise ReceiptError('transaction ID mismatch')
    return node.call('decoderawtransaction', raw, False)


def review(node, utxo, archive, owned):
    try:
        deposit = body(node, archive, utxo['txid'])
        dest = deposit['vout'][utxo['vout']]['scriptPubKey']
        check(dest['hex'] == utxo['scriptPubKey'] and dest.get('address') in owned, 'deposit does not match recovered UTXO')
        inputs = []
        for vin in deposit['vin']:
            parent = body(node, archive, vin['txid'])
            prevout = parent['vout'][vin['vout']]
            inputs.append({'vout': vin['vout'], 'owned': prevout['scriptPubKey'].get('address') in owned})
        return {'decision': 'self-funded deposit' if any(row['owned'] for row in inputs) else 'eligible', 'inputs': inputs}
    except ReceiptError as err:
        return {'decision': str(err)}


def scan_and_review(node, deposits, archive):
    descriptors, _, owned = recover_policy(node)
    scan = node.call('scantxoutset', 'start', descriptors)
    check(scan['success'], 'UTXO scan incomplete')
    coins = {(coin['txid'], coin['vout']): coin for coin in scan['unspents']}
    check(set(coins) == {(ident, 0) for ident in deposits.values()}, 'restored UTXO set mismatch')
    return {name: review(node, coins[ident, 0], archive, owned) for name, ident in deposits.items()}


def pruned_evidence(node, block):
    header = node.call('getblockheader', block)
    check(header['confirmations'] > 0, 'historical block left active chain')
    try:
        node.call('getblock', block, 0)
    except RPCError as err:
        check('pruned' in str(err).lower(), f'unexpected block retrieval failure: {err}')
        return {'hash': block, 'height': header['height'], 'rpc_code': err.code, 'error': str(err)}
    raise AssertionError('historical block body still available')


def run(directory):
    node = Node(directory)
    with node.running(wallets=True):
        version = node.call('getnetworkinfo')['version']
        miner, deposits, parent_id, archive, signed, blocks = fixture(node)
        before = scan_and_review(node, deposits, archive)
        check(before['external']['decision'] == 'eligible', 'external source refused')
        check(before['wallet']['decision'] == 'self-funded deposit', 'owned source missed')
        check(before['external']['inputs'][0]['vout'] != before['wallet']['inputs'][0]['vout'], 'expected distinct parent outputs')
        node.call('generatetoaddress', 750, miner)
        node.call('pruneblockchain', node.call('getblockcount') - 300)
    with node.running(wallets=False):
        info = node.call('getblockchaininfo')
        check(info['pruned'], 'node did not enable pruning')
        removed = [pruned_evidence(node, block) for block in blocks]
        after = scan_and_review(node, deposits, archive)
        check(after == before, 'restored decision differs')
        missing = dict(archive)
        del missing[parent_id]
        swapped = dict(archive)
        swapped[parent_id] = archive[deposits['external']]
        controls = {}
        for name, receipts, expected in [('seed_only', {}, 'missing transaction'), ('missing_parent', missing, 'missing transaction'), ('substituted_parent', swapped, 'transaction ID mismatch')]:
            controls[name] = scan_and_review(node, deposits, receipts)
            check(all(row['decision'] == expected for row in controls[name].values()), name)
    sizes = {ident: {'stripped': len(bytes.fromhex(raw)), 'signed': len(bytes.fromhex(signed[ident]))} for ident, raw in archive.items()}
    totals = {kind: sum(row[kind] for row in sizes.values()) for kind in ('stripped', 'signed')}
    check(totals['signed'] > totals['stripped'], 'expected witness-bearing transactions')
    return {'schema': 'sitoshi/sweep-pruned-funding-origin/1', 'core_version': version, 'verify_cmd': VERIFY, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'scope': 'S22 funding-origin evidence for native Taproot regtest UTXOs. The local Core chainstate anchors the unspent outpoints. This run covers deposit enrollment only and does not execute the R8 ML-DSA signer.', 'range_inclusive_per_branch': [0, LAST], 'deposit_txids': deposits, 'shared_origin_txid': parent_id, 'prune_height': info['pruneheight'], 'pruned_blocks': removed, 'before_pruning': before, 'after_restart': after, 'controls': controls, 'transaction_bytes': sizes, 'deduplicated_body_bytes': totals, 'stripped_bytes_without_parent_deduplication': totals['stripped'] + sizes[parent_id]['stripped']}


def main():
    with tempfile.TemporaryDirectory(prefix='s22-pruned-origin-') as tmp:
        report = run(Path(tmp))
    encoded = (json.dumps(report, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as output:
        path = Path(output.name)
        output.write(encoded)
    try:
        os.replace(path, DATASET)
    finally:
        path.unlink(missing_ok=True)
    check(DATASET.read_bytes() == encoded, 'dataset readback failed')
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(encoded).hexdigest(), 'core_version': report['core_version'], 'decisions': report['after_restart'], 'historical_blocks_pruned': len(report['pruned_blocks']), 'archive_bytes': report['deduplicated_body_bytes']}, sort_keys=True))


if __name__ == '__main__':
    main()

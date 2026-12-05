"""Check S22's fixed recognition window against ordinary Core address issuance."""

import base64
import hashlib
import hmac
import http.client
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.parse import quote


LIMIT = 1024
BRANCHES = ('receive', 'change')
ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fixture_root():
    # Public regtest fixture. The same seed is reconstructed on each call.
    seed = hashlib.sha256(b'Sitoshi S22 descriptor issuance fixture v1').digest()
    master = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    payload = bytes.fromhex('04358394') + bytes(9) + master[32:] + b'\x00' + master[:32]
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    number = int.from_bytes(payload + checksum, 'big')
    digits = []
    while number:
        number, digit = divmod(number, 58)
        digits.append(ALPHABET[digit])
    # The testnet extended-private-key version has a nonzero first byte.
    return ''.join(reversed(digits))


class RpcError(Exception):
    def __init__(self, error):
        super().__init__(error['message'])
        self.code = error['code']


class Node:
    def __init__(self, directory, port):
        self.cookie = directory / 'regtest' / '.cookie'
        self.port = port

    def call(self, method, *params, wallet=None):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        path = '/' if wallet is None else '/wallet/' + quote(wallet, safe='')
        body = json.dumps({'jsonrpc': '1.0', 'id': 's22', 'method': method, 'params': params})
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=60)
        try:
            conn.request('POST', path, body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            response = conn.getresponse()
            raw = response.read()
            if response.status not in (200, 400, 404, 500):
                raise RuntimeError(f'{method} returned HTTP {response.status}')
            result = json.loads(raw)
            if result.get('error'):
                raise RpcError(result['error'])
            return result['result']
        finally:
            conn.close()


def descriptors(node):
    root = fixture_root()
    result = {}
    for branch, name in enumerate(BRANCHES):
        expression = f'tr({root}/86h/1h/0h/{branch}/*)'
        info = node.call('getdescriptorinfo', expression)
        require(info['isrange'] and info['hasprivatekeys'], 'unexpected fixture descriptor')
        result[name] = expression + '#' + info['checksum']
    return result


def wallet_cursors(node, wallet):
    entries = node.call('listdescriptors', wallet=wallet)['descriptors']
    active = [entry for entry in entries if entry['active']]
    require(len(active) == len(BRANCHES), 'unexpected active descriptor count')
    result = {}
    for entry in active:
        name = 'change' if entry['internal'] else 'receive'
        next_index = entry.get('next_index', entry.get('next'))
        require(isinstance(next_index, int), 'missing descriptor cursor')
        result[name] = {'next_index': next_index, 'range': entry['range']}
    require(set(result) == set(BRANCHES), 'missing receive or change descriptor')
    return result


def issue(node, wallet, branch):
    if branch == 'change':
        return node.call('getrawchangeaddress', 'bech32m', wallet=wallet)
    return node.call('getnewaddress', '', 'bech32m', wallet=wallet)


def trial(node):
    version = node.call('getnetworkinfo')['version']
    require(node.call('getblockchaininfo')['chain'] == 'regtest', 'regtest required')
    wallet = 's22_issuance'
    node.call('createwallet', wallet, False, True, '', False, True)
    imported = descriptors(node)
    requests = [{'desc': imported[name], 'active': True, 'internal': name == 'change',
                 'timestamp': 'now', 'range': [0, LIMIT - 1], 'next_index': LIMIT - 2}
                for name in BRANCHES]
    results = node.call('importdescriptors', requests, wallet=wallet)
    require(len(results) == len(requests) and all(row['success'] for row in results), 'descriptor import failed')

    # This recognition set uses only the public fixture seed, the declared paths
    # and the R8 bound. It receives no address list or cursor from the wallet.
    restored = descriptors(node)
    known = set()
    expected = {}
    for name, desc in restored.items():
        addresses = node.call('deriveaddresses', desc, [0, LIMIT - 1])
        require(len(addresses) == LIMIT, 'incomplete seed-derived branch')
        known.update(addresses)
        expected[name] = dict(enumerate(addresses[-2:], start=LIMIT - 2))
        # A separate one-index derivation is an oracle for the boundary probe.
        # Its result never enters the signer's recognition set.
        outside, = node.call('deriveaddresses', desc, [LIMIT, LIMIT])
        expected[name][LIMIT] = outside
    require(len(known) == LIMIT * len(BRANCHES), 'duplicate fixture address')
    require(all(expected[name][LIMIT] not in known for name in BRANCHES), 'boundary fixture collision')

    initial = wallet_cursors(node, wallet)
    observations = []
    reload_receipt = None
    for index in (LIMIT - 2, LIMIT - 1, LIMIT):
        if index == LIMIT - 1:
            before = wallet_cursors(node, wallet)
            node.call('unloadwallet', wallet)
            node.call('loadwallet', wallet)
            after = wallet_cursors(node, wallet)
            require(all(before[b]['next_index'] == after[b]['next_index'] == index for b in BRANCHES),
                    'issuance cursor changed across reload')
            reload_receipt = {'before': before, 'after': after}
        for name in BRANCHES:
            cursor = wallet_cursors(node, wallet)[name]
            require(cursor['next_index'] == index, 'wallet cursor differs from requested test index')
            row = {'branch': name, 'index': index, 'cursor_before': cursor}
            try:
                address = issue(node, wallet, name)
            except RpcError as exc:
                # Wallet keypool exhaustion is a meaningful boundary outcome.
                # Startup, wallet, descriptor and transport errors must fail the test.
                if index != LIMIT or exc.code != -12:
                    raise
                row.update(issued=False, rpc_error_code=exc.code, rpc_message=str(exc), recognized=None)
            else:
                require(address == expected[name][index], 'wallet issued a different derivation')
                info = node.call('getaddressinfo', address, wallet=wallet)
                script = bytes.fromhex(info['scriptPubKey'])
                require(info['ismine'] and len(script) == 34 and script[:2] == b'\x51\x20',
                        'issued address is not a wallet-owned Taproot output')
                recognized = address in known
                require(recognized == (index < LIMIT), 'bounded recognition disagrees with fixture index')
                row.update(issued=True, recognized=recognized, script_pubkey=script.hex())
            row['cursor_after'] = wallet_cursors(node, wallet)[name]
            if row['issued']:
                require(row['cursor_after']['next_index'] == index + 1, 'successful issuance did not advance cursor')
            observations.append(row)

    outside = [row['branch'] for row in observations if row['issued'] and not row['recognized']]
    return {'schema': 'sitoshi/s22-descriptor-issuance/1', 'core_version': version,
            'configured_keypool_target': 1, 'recognition_range_inclusive': [0, LIMIT - 1],
            'recognized_addresses': len(known), 'initial': initial, 'wallet_reload': reload_receipt,
            'issuance': observations, 'branches_issuing_beyond_window': outside,
            'scope': 'One BIP86 regtest account, active receive and change descriptors. Canonical addresses identify witness programs on this network. The trial checks Core issuance and seed-only recognition. It does not exercise the 0102 script generator, approve enrollment, or spend funds.'}


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(binary, 'bitcoind must be on PATH or supplied in BITCOIND')
    with tempfile.TemporaryDirectory(prefix='s22-issuance-') as temporary:
        directory = Path(temporary)
        with socket.socket() as available:
            available.bind(('127.0.0.1', 0))
            port = available.getsockname()[1]
        node = Node(directory, port)
        args = [binary, '-regtest', f'-datadir={directory}', f'-rpcport={port}', '-listen=0',
                '-connect=0', '-dnsseed=0', '-discover=0', '-keypool=1', '-printtoconsole=0']
        proc = subprocess.Popen(args, stdin=subprocess.DEVNULL)
        try:
            deadline = time.monotonic() + 60
            while True:
                if proc.poll() is not None:
                    raise RuntimeError(f'isolated bitcoind exited with code {proc.returncode}')
                try:
                    node.call('getblockchaininfo')
                    break
                except RpcError as exc:
                    if exc.code != -28:
                        raise
                except OSError:
                    pass
                if time.monotonic() >= deadline:
                    raise TimeoutError('isolated bitcoind did not become ready')
                time.sleep(0.1)
            receipt = trial(node)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
        print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()

"""Check funding receipt recovery across two confirmed witness encodings.

Each fixture block has exactly two transactions. Given that known shape, an
already authenticated header, and a signed funding copy held by the wallet,
the raw coinbase supplies the remaining data for both commitment checks.
The byte count reported here applies only to this fixture shape.
"""
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


def require(condition, message):
    if not condition:
        raise ValueError(message)


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def take(stream, size):
    value = stream.read(size)
    require(len(value) == size, 'truncated transaction')
    return value


def compact(stream):
    prefix = take(stream, 1)[0]
    if prefix < 253:
        return prefix
    width, minimum = {253: (2, 253), 254: (4, 65536), 255: (8, 1 << 32)}[prefix]
    value = int.from_bytes(take(stream, width), 'little')
    require(value >= minimum, 'nonminimal CompactSize')
    return value


def parse_one_input(raw):
    stream = io.BytesIO(raw)
    version = take(stream, 4)
    require(take(stream, 2) == b'\x00\x01', 'expected a witness transaction')
    body_start = stream.tell()
    require(compact(stream) == 1, 'fixture requires exactly one input')
    prevout = take(stream, 36)
    take(stream, compact(stream))
    take(stream, 4)
    scripts = []
    for _ in range(compact(stream)):
        take(stream, 8)
        scripts.append(take(stream, compact(stream)))
    body_end = stream.tell()
    witness = [take(stream, compact(stream)) for _ in range(compact(stream))]
    locktime = take(stream, 4)
    require(not stream.read(1), 'trailing transaction bytes')
    return version + raw[body_start:body_end] + locktime, prevout, scripts, witness


def read_receipt(header, coinbase, candidate):
    require(len(header) == 80, 'invalid header length')
    cb_body, cb_prevout, scripts, cb_witness = parse_one_input(coinbase)
    require(cb_prevout == bytes(32) + b'\xff' * 4, 'expected a coinbase input')
    require(len(cb_witness) == 1 and len(cb_witness[0]) == 32, 'invalid coinbase reserved value')
    prefix = bytes.fromhex('6a24aa21a9ed')
    commitments = [s[6:38] for s in scripts if len(s) >= 38 and s.startswith(prefix)]
    require(commitments, 'missing witness commitment')
    funding_body = parse_one_input(candidate)[0]
    txid_match = hash256(hash256(cb_body) + hash256(funding_body)) == header[36:68]
    witness_root = hash256(bytes(32) + hash256(candidate))
    witness_match = hash256(witness_root + cb_witness[0]) == commitments[-1]
    return {'txid_inclusion': txid_match, 'signed_copy_confirmed': txid_match and witness_match}


class Node:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.url = f'http://127.0.0.1:{port}'
        self.cookie = Path(directory) / 'regtest' / '.cookie'
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        require(binary, 'bitcoind is required on PATH or in BITCOIND')
        self.proc = subprocess.Popen([binary, '-regtest', f'-datadir={directory}', f'-rpcport={port}', '-listen=0', '-discover=0', '-connect=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

    def rpc(self, method, *params, wallet=False):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        req = Request(self.url + ('/wallet/survey' if wallet else '/'), data=body, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=60) as response:
                reply = json.load(response)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        require(reply['error'] is None, str(reply['error']))
        return reply['result']

    def ready(self):
        deadline = time.monotonic() + 60
        while time.monotonic() < deadline:
            require(self.proc.poll() is None, 'bitcoind exited during startup')
            try:
                return self.rpc('getblockchaininfo')
            except (FileNotFoundError, URLError, RuntimeError):
                time.sleep(0.1)
        raise RuntimeError('regtest startup timed out')

    def close(self):
        if self.proc.poll() is None:
            self.proc.terminate()
        try:
            self.proc.wait(timeout=15)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()


def mine_copy(node, address, raw, txid):
    block = node.rpc('generateblock', address, [raw.hex()])['hash']
    require(node.rpc('getbestblockhash') == block, 'fixture block did not become active')
    info = node.rpc('getblock', block, 1)
    require(len(info['tx']) == 2 and info['tx'][1] == txid, 'unexpected block shape')
    require(node.rpc('getrawtransaction', txid, False, block) == raw.hex(), 'Core mined a different encoding')
    header = bytes.fromhex(node.rpc('getblockheader', block, False))
    require(hash256(header)[::-1].hex() == block, 'header identity mismatch')
    coinbase = bytes.fromhex(node.rpc('getrawtransaction', info['tx'][0], False, block))
    return block, header, coinbase


def run(node):
    require(node.ready()['chain'] == 'regtest', 'expected isolated regtest')
    node.rpc('createwallet', 'survey')
    address = node.rpc('getnewaddress', '', 'bech32m', wallet=True)
    node.rpc('generatetoaddress', 101, address)
    coin = node.rpc('listunspent', 101, 9999999, [address], wallet=True)[0]
    require(coin['amount'] == 50, 'unexpected mature coinbase amount')
    destination = node.rpc('getnewaddress', '', 'bech32m', wallet=True)
    template = node.rpc('createrawtransaction', [{'txid': coin['txid'], 'vout': coin['vout']}], [{destination: 49.9999}])
    copies = {}
    for mode in ('DEFAULT', 'ALL'):
        result = node.rpc('signrawtransactionwithwallet', template, [], mode, wallet=True)
        require(result['complete'], 'wallet did not sign')
        copies[mode] = bytes.fromhex(result['hex'])
    default, explicit = (parse_one_input(copies[key]) for key in ('DEFAULT', 'ALL'))
    require(default[0] == explicit[0], 'funding body changed')
    require([len(x) for x in default[3]] == [64] and [len(x) for x in explicit[3]] == [65], 'unexpected Schnorr widths')
    require(explicit[3][0][-1] == 1, 'expected SIGHASH_ALL')
    txid = hash256(default[0])[::-1].hex()
    old = mine_copy(node, address, copies['DEFAULT'], txid)
    node.rpc('invalidateblock', old[0])
    current = mine_copy(node, address, copies['ALL'], txid)
    require(old[1][4:36] == current[1][4:36] and old[0] != current[0], 'expected sibling blocks')
    require(node.rpc('getblockheader', old[0])['confirmations'] == -1, 'old branch still active')
    checks = []
    for selected, (block, header, cb) in [('DEFAULT', old), ('ALL', current)]:
        for offered, raw in copies.items():
            result = read_receipt(header, cb, raw)
            require(result['txid_inclusion'], 'shared funding body lost inclusion')
            require(result['signed_copy_confirmed'] == (offered == selected), 'wrong witness attribution')
            checks.append({'block': block, 'mined': selected, 'offered': offered, **result})
    stale = read_receipt(current[1], old[2], copies['DEFAULT'])
    require(not stale['txid_inclusion'] and not stale['signed_copy_confirmed'], 'old receipt accepted under new header')
    print(json.dumps({'result': 'PASS', 'core': node.rpc('getnetworkinfo')['subversion'], 'funding_txid': txid, 'stripped_funding_bytes': len(default[0]), 'signed_bytes': {k: len(v) for k, v in copies.items()}, 'coinbase_bytes_supplied': {'original': len(old[2]), 'replacement': len(current[2])}, 'active_tip': current[0], 'checks': checks, 'old_coinbase_under_active_header': stale, 'scope': 'Two-transaction blocks with Core-authenticated headers. A receipt for the disconnected block remains historical evidence only.'}, sort_keys=True))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='sitoshi-witness-receipt-') as directory:
        node = Node(directory)
        try:
            run(node)
        finally:
            node.close()

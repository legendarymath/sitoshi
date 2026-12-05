"""Measure Bitcoin Core funding inclusion proofs against a known active block header."""
import hashlib
import io
import json
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from base64 import b64encode
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'sweep_funding_block_multiproof.json'
N = 64


def check(ok, message):
    if not ok:
        raise ValueError(message)


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def offline(proof, anchor, expected):
    stream = io.BytesIO(proof)

    def take(n):
        check(0 <= n <= len(proof) - stream.tell(), 'truncated proof')
        return stream.read(n)

    def compact():
        tag = take(1)[0]
        if tag < 253:
            return tag
        width = {253: 2, 254: 4, 255: 8}[tag]
        value = int.from_bytes(take(width), 'little')
        check(value >= {2: 253, 4: 65536, 8: 1 << 32}[width], 'noncanonical length')
        return value

    header = take(80)
    check(hash256(header)[::-1].hex() == anchor, 'wrong block')
    leaves = int.from_bytes(take(4), 'little')
    check(1 <= leaves <= 1000000, 'unexpected tree width')
    count = compact()
    check(1 <= count <= leaves and count * 32 <= len(proof) - stream.tell(), 'hash count')
    hashes = [take(32) for _ in range(count)]
    flags = take(compact())
    check(stream.tell() == len(proof), 'trailing proof bytes')
    bits_used = hashes_used = parents = 0
    matches = []

    def visit(height, pos):
        nonlocal bits_used, hashes_used, parents
        check(bits_used < len(flags) * 8, 'missing flag')
        descend = (flags[bits_used // 8] >> (bits_used % 8)) & 1
        bits_used += 1
        if height == 0 or not descend:
            check(hashes_used < len(hashes), 'missing hash')
            value = hashes[hashes_used]
            hashes_used += 1
            if height == 0 and descend:
                matches.append((pos, value[::-1].hex()))
            return value
        left = visit(height - 1, pos * 2)
        if ((pos * 2 + 1) << (height - 1)) < leaves:
            right = visit(height - 1, pos * 2 + 1)
            check(left != right, 'duplicate sibling')
        else:
            right = left
        parents += 1
        return hash256(left + right)

    root = visit((leaves - 1).bit_length(), 0)
    check(root == header[36:68], 'wrong Merkle root')
    check(hashes_used == count and (bits_used + 7) // 8 == len(flags), 'unused proof data')
    check(matches == expected, 'wrong funding selection')
    return {'bytes': len(proof), 'parent_hashes': parents, 'tree_leaves': leaves}


def layouts():
    for size in (1, 4, 16, 32, N):
        adjacent = list(range(1, size + 1))
        yield 'adjacent', adjacent
        if 1 < size < N:
            yield 'spread', [1 + i * (N - 1) // (size - 1) for i in range(size)]


def replay(data):
    block = data['block_hash']
    ids = data['block_txids']
    check(len(ids) == N + 1 and len(set(ids)) == len(ids), 'fixture membership')
    singles = data['individual_proofs_hex']
    check(len(singles) == N, 'individual proof inventory')
    one = {}
    for pos in range(1, N + 1):
        one[pos] = offline(bytes.fromhex(singles[pos - 1]), block, [(pos, ids[pos])])
        check(one[pos]['tree_leaves'] == len(ids), 'individual tree width')
    cases = list(layouts())
    check(len(data['groups']) == len(cases), 'group inventory')
    rows = []
    for group, (layout, positions) in zip(data['groups'], cases):
        check((group['layout'], group['positions']) == (layout, positions), 'layout mismatch')
        expected = [(p, ids[p]) for p in positions]
        multi = offline(bytes.fromhex(group['proof_hex']), block, expected)
        check(multi['tree_leaves'] == len(ids), 'group tree width')
        separate = sum(one[p]['bytes'] for p in positions)
        separate_hashes = sum(one[p]['parent_hashes'] for p in positions)
        if len(positions) == 1:
            check(group['proof_hex'] == singles[positions[0] - 1], 'singleton byte parity')
        rows.append({'layout': layout, 'selected': len(positions), 'individual_bytes': separate,
                     'group_bytes': multi['bytes'], 'bytes_saved': separate - multi['bytes'],
                     'repeated_header_bytes': 80 * (len(positions) - 1),
                     'individual_parent_hashes': separate_hashes, 'group_parent_hashes': multi['parent_hashes']})
    control = bytes.fromhex(singles[0])
    damaged = bytearray(control)
    damaged[85] ^= 1  # First supplied hash in this singleton fixture, after its one-byte count.
    check(control[84] < 253, 'unexpected control encoding')
    for blob, anchor, want, reason in [
        (control, '00' * 32, [(1, ids[1])], 'wrong block'),
        (control, block, [(2, ids[2])], 'wrong funding selection'),
        (bytes(damaged), block, [(1, ids[1])], 'wrong Merkle root')]:
        try:
            offline(blob, anchor, want)
        except ValueError as error:
            check(str(error) == reason, 'unexpected control failure: ' + str(error))
        else:
            raise ValueError('control accepted: ' + reason)
    return rows


def collect(call):
    rpc = lambda method, *args: call('', method, *args)
    rpc('createwallet', 'funding')
    wallet = lambda method, *args: call('/wallet/funding', method, *args)
    miner = wallet('getnewaddress', '', 'bech32')
    rpc('generatetoaddress', N + 102, miner)
    coins = wallet('listunspent', 101)
    check(len(coins) >= N, 'insufficient independent mature outputs')
    submitted = set()
    for coin in coins[:N]:
        address = wallet('getnewaddress', '', 'bech32m')
        amount = Decimal(str(coin['amount'])) - Decimal('0.00002000')
        raw = rpc('createrawtransaction', [{'txid': coin['txid'], 'vout': coin['vout']}], {address: format(amount, '.8f')})
        signed = wallet('signrawtransactionwithwallet', raw)
        check(signed['complete'], 'incomplete funding signature')
        submitted.add(rpc('sendrawtransaction', signed['hex']))
    block = rpc('generatetoaddress', 1, miner)[0]
    ids = rpc('getblock', block, 1)['tx']
    check(len(ids) == N + 1 and set(ids[1:]) == submitted, 'unexpected mined block')

    def proof(positions):
        wanted = [ids[pos] for pos in positions]
        encoded = rpc('gettxoutproof', wanted, block)
        check(rpc('verifytxoutproof', encoded) == wanted, 'Core membership disagreement')
        return encoded

    return {'schema': 'sitoshi/sweep-funding-block-multiproof/1', 'network': rpc('getblockchaininfo')['chain'],
            'core': rpc('getnetworkinfo')['subversion'], 'block_hash': block, 'block_txids': ids,
            'individual_proofs_hex': [proof([pos]) for pos in range(1, N + 1)],
            'groups': [{'layout': layout, 'positions': pos, 'proof_hex': proof(pos)} for layout, pos in layouts()],
            'scope': 'Confirmed txid membership given a trusted header. Excludes funding bodies, header synchronization, UTXO status and RPC framing. Parent hashes exclude the header hash.'}


def run_node():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        candidates = [path for base in ('/opt', '/workspace/sitoshi', '/usr/local') for pattern in ('bitcoin*/bin/bitcoind', 'bin/bitcoind') for path in Path(base).glob(pattern)]
        check(bool(candidates), 'set BITCOIND to the regtest executable')
        binary = str(sorted(candidates)[0])
    with tempfile.TemporaryDirectory(prefix='sweep-proof-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cookie = Path(tmp) / 'regtest' / '.cookie'

        def call(route, method, *args):
            auth = b64encode(cookie.read_bytes().strip()).decode()
            body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': args}).encode()
            req = Request(f'http://127.0.0.1:{port}{route}', data=body, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(req, timeout=30) as result:
                    reply = json.load(result)
            except HTTPError as error:
                raise RuntimeError(method + ': ' + error.read().decode()) from error
            if reply.get('error'):
                raise RuntimeError(method + ': ' + str(reply['error']))
            return reply['result']

        proc = subprocess.Popen([binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-listenonion=0', '-printtoconsole=0', '-datadir=' + tmp, '-rpcport=' + str(port)])
        try:
            deadline = time.monotonic() + 45
            while True:
                check(proc.poll() is None, 'regtest exited during startup')
                try:
                    check(call('', 'getblockchaininfo')['chain'] == 'regtest', 'unexpected chain')
                    break
                except (OSError, URLError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            return collect(call)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def main():
    if sys.argv[1:] == ['--replay']:
        data = json.loads(DATA.read_text())
        check(data['rows'] == replay(data), 'archived metrics disagree')
    else:
        check(len(sys.argv) == 1, 'usage: sweep_funding_block_multiproof.py [--replay]')
        data = run_node()
        data['rows'] = replay(data)
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', dir=DATA.parent, delete=False) as out:
            json.dump(data, out, indent=2)
            out.write('\n')
        stage = Path(out.name)
        try:
            saved = json.loads(stage.read_text())
            check(saved['rows'] == replay(saved), 'serialized replay mismatch')
            stage.replace(DATA)
        finally:
            stage.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'core': data['core'], 'dataset': str(DATA.relative_to(ROOT)), 'rows': data['rows']}))


if __name__ == '__main__':
    main()

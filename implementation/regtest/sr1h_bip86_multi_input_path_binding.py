"""Fund mixed BIP-86 paths and check SIGHASH_DEFAULT against Bitcoin Core.

Run from the repository root. The fixed seed is public regtest fixture data.
The trusted account anchors stand in for outputs of a future private proof.
"""
import base64
import hashlib
import hmac
import json
import os
from pathlib import Path
import platform
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
from collections import namedtuple
from urllib.error import HTTPError, URLError
from urllib.request import Request, build_opener, ProxyHandler


P = 2**256 - 2**32 - 977
N = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
G = (int('79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798', 16),
     int('483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8', 16))
HARD = 1 << 31
SEED = b'Sitoshi public regtest only / SR1H mixed path benchmark / v1'
PANELS = (1, 4, 16, 64)
Coin = namedtuple('Coin', 'txid_le vout sats script sequence')
DATASET = Path('benchmarks/sr1h_bip86_multi_input_path_binding.json')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(name, data):
    tag = sha(name.encode('ascii'))
    return sha(tag + tag + data)


def be32(i):
    return i.to_bytes(32, 'big')


def le32(i):
    return struct.pack('<I', i)


def le64(i):
    return struct.pack('<Q', i)


def compact(i):
    if i < 253:
        return bytes([i])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if i < 1 << (8 * width):
            return bytes([marker]) + i.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    if x == u:
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    z = (slope * slope - x - u) % P
    return z, (slope * (x - z) - y) % P


def mul(k, point=G):
    result = None
    while k:
        if k & 1:
            result = add(result, point)
        point = add(point, point)
        k >>= 1
    return result


def compressed(point):
    return bytes([2 + (point[1] & 1)]) + be32(point[0])


def even_lift(x):
    require(0 <= x < P, 'x range')
    square = (pow(x, 3, P) + 7) % P
    y = pow(square, (P + 1) // 4, P)
    require(y * y % P == square, 'invalid x-only point')
    return x, y if y % 2 == 0 else P - y


def hd_split(key, message):
    digest = hmac.digest(key, message, 'sha512')
    return int.from_bytes(digest[:32], 'big'), digest[32:]


def private_hop(node, index):
    secret, chain = node
    require(HARD <= index < 2 * HARD, 'hardened fixture index')
    offset, next_chain = hd_split(chain, b'\x00' + be32(secret) + struct.pack('>I', index))
    child = (offset + secret) % N
    require(offset < N and child != 0, 'invalid fixture private child')
    return child, next_chain


def public_hop(node, index):
    point, chain = node
    require(0 <= index < HARD, 'ordinary index')
    offset, next_chain = hd_split(chain, compressed(point) + struct.pack('>I', index))
    require(offset < N, 'invalid fixture public offset')
    child = add(point, mul(offset))
    require(child is not None, 'invalid fixture public child')
    return child, next_chain


def output_script(anchor, branch, leaf):
    require(branch in (0, 1), 'BIP-86 branch')
    point, _ = public_hop(public_hop(anchor, branch), leaf)
    internal = even_lift(point[0])
    tweak = int.from_bytes(tagged('TapTweak', be32(internal[0])), 'big')
    require(tweak < N, 'TapTweak overflow')
    output = add(internal, mul(tweak))
    require(output is not None, 'invalid Taproot output')
    return b'\x51\x20' + be32(output[0])


def master_tprv(master):
    secret, chain = master
    payload = bytes.fromhex('04358394') + bytes(9) + chain + b'\x00' + be32(secret)
    value = int.from_bytes(payload + sha(sha(payload))[:4], 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    chars = []
    while value:
        value, digit = divmod(value, 58)
        chars.append(alphabet[digit])
    return ''.join(reversed(chars))


def outpoint(coin):
    return coin.txid_le + le32(coin.vout)


def txout(output):
    sats, script = output
    return le64(sats) + field(script)


def unsigned_tx(coins, outputs):
    inputs = b''.join(outpoint(c) + b'\x00' + le32(c.sequence) for c in coins)
    return le32(2) + compact(len(coins)) + inputs + compact(len(outputs)) + b''.join(map(txout, outputs)) + le32(0)


def common(coins, outputs, version=2, locktime=0):
    # Epoch 0, SIGHASH_DEFAULT, key-path spend, no annex. Components are single SHA256.
    parts = (b''.join(map(outpoint, coins)), b''.join(le64(c.sats) for c in coins),
             b''.join(field(c.script) for c in coins), b''.join(le32(c.sequence) for c in coins),
             b''.join(map(txout, outputs)))
    return bytes(2) + le32(version) + le32(locktime) + b''.join(map(sha, parts)) + b'\x00'


def sighashes(coins, outputs, share):
    prefix = common(coins, outputs) if share else None
    return [tagged('TapSighash', (prefix if share else common(coins, outputs)) + le32(i))
            for i in range(len(coins))]


def signature_ok(script, digest, signature):
    require(len(script) == 34 and script[:2] == b'\x51\x20', 'expected P2TR prevout')
    require(len(signature) == 64, 'expected key-path SIGHASH_DEFAULT')
    key = script[2:]
    r, s = int.from_bytes(signature[:32], 'big'), int.from_bytes(signature[32:], 'big')
    if r >= P or s >= N:
        return False
    e = int.from_bytes(tagged('BIP0340/challenge', signature[:32] + key + digest), 'big') % N
    point = add(mul(s), mul((-e) % N, even_lift(int.from_bytes(key, 'big'))))
    return point is not None and point[1] % 2 == 0 and point[0] == r


def statement(anchors, path, coin, position, digest):
    account, branch, leaf = path
    require(account in anchors, 'unknown account')
    anchor = anchors[account]
    require(output_script(anchor, branch, leaf) == coin.script, 'path differs from spent output')
    data = (le32(HARD + account) + compressed(anchor[0]) + anchor[1] + le32(branch) + le32(leaf)
            + outpoint(coin) + le32(position) + digest)
    return tagged('Sitoshi/SR1H/regtest/path-payment/v1', data)


def time_panel(coins, outputs, expected):
    loops = max(2, 256 // len(coins))
    samples = []
    for trial in range(12):
        times = {}
        for share in ((False, True) if trial % 2 == 0 else (True, False)):
            start = time.process_time_ns()
            for _ in range(loops):
                actual = sighashes(coins, outputs, share)
            elapsed = time.process_time_ns() - start
            require(actual == expected, 'timed digests changed')
            times['shared' if share else 'direct'] = elapsed
        samples.append(times)
    return {'sweeps_per_sample': loops, 'paired_process_ns': samples,
            'median_paired_shared_over_direct': statistics.median(x['shared'] / x['direct'] for x in samples)}


class Node:
    def __init__(self, directory):
        self.directory = Path(directory)
        self.opener = build_opener(ProxyHandler({}))
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        binary = shutil.which('bitcoind')
        require(binary is not None, 'bitcoind missing from PATH')
        self.process = subprocess.Popen([binary, '-regtest', '-server=1', '-daemon=0', '-listen=0',
            '-connect=0', '-discover=0', '-dnsseed=0', '-fallbackfee=0.0002', '-printtoconsole=0',
            '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={self.port}', f'-datadir={directory}'])

    def rpc(self, method, *params, wallet=False):
        url = f'http://127.0.0.1:{self.port}' + ('/wallet/bench' if wallet else '/')
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        request = Request(url, json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode(),
                          {'Authorization': 'Basic ' + base64.b64encode(cookie).decode(), 'Content-Type': 'application/json'})
        try:
            with self.opener.open(request, timeout=90) as reply:
                body = json.load(reply)
        except HTTPError as exc:
            body = json.loads(exc.read())
        if body.get('error'):
            raise RuntimeError(f"{method}: {body['error']}")
        return body['result']

    def ready(self):
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            require(self.process.poll() is None, 'isolated bitcoind exited during startup')
            try:
                info = self.rpc('getblockchaininfo')
            except (FileNotFoundError, URLError, RuntimeError):
                time.sleep(0.1)
                continue
            require(info['chain'] == 'regtest', 'unexpected chain')
            return
        raise TimeoutError('regtest startup')

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def wallet_fixture(node):
    rpc = node.rpc
    rpc('createwallet', 'bench')
    master = hd_split(b'Bitcoin seed', SEED)
    require(0 < master[0] < N, 'invalid master fixture')
    root = master_tprv(master)
    coin_node = private_hop(private_hop(master, HARD + 86), HARD + 1)
    anchors, addresses, imports = {}, {}, []
    for account in (0, 7):
        secret, chain = private_hop(coin_node, HARD + account)
        anchors[account] = (mul(secret), chain)
        for branch in (0, 1):
            body = f'tr({root}/86h/1h/{account}h/{branch}/*)'
            desc = body + '#' + rpc('getdescriptorinfo', body)['checksum']
            imports.append({'desc': desc, 'timestamp': 'now', 'active': False, 'internal': bool(branch), 'range': [0, 15]})
            for leaf, address in enumerate(rpc('deriveaddresses', desc, [0, 15])):
                addresses[account, branch, leaf] = address
    imported = rpc('importdescriptors', imports, wallet=True)
    require(len(imported) == 4 and all(x['success'] for x in imported), f'descriptor import: {imported}')
    paths = [(a, b, i) for i in range(16) for a in (0, 7) for b in (0, 1)]
    faucet = rpc('getnewaddress', '', 'bech32m', wallet=True)
    rpc('generatetoaddress', 101, faucet)
    funding = rpc('sendmany', '', {addresses[p]: 0.01 for p in paths}, wallet=True)
    block = rpc('generatetoaddress', 1, faucet)[0]
    decoded = rpc('getrawtransaction', funding, True, block)
    by_script = {out['scriptPubKey']['hex']: out['n'] for out in decoded['vout']}
    coins = []
    for position, path in enumerate(paths):
        account, branch, leaf = path
        expected = output_script(anchors[account], branch, leaf)
        index = by_script[expected.hex()]
        utxo = rpc('gettxout', funding, index)
        require(utxo and utxo['scriptPubKey']['hex'] == expected.hex() and utxo['value'] == 0.01, 'funded UTXO mismatch')
        coins.append(Coin(bytes.fromhex(funding)[::-1], index, 1000000, expected, 0xfffffffd - position % 2))
    require(len(set(c.vout for c in coins)) == len(paths), 'duplicate funded output')
    destinations = []
    for _ in range(2):
        address = rpc('getnewaddress', '', 'bech32m', wallet=True)
        destinations.append(bytes.fromhex(rpc('getaddressinfo', address, wallet=True)['scriptPubKey']))
    return anchors, paths, coins, destinations


def check_changes(anchors, paths, coins, outputs, digests):
    acct, branch, leaf = paths[-1]
    rejected = []
    for label, wrong in [('branch', (acct, 1 - branch, leaf)), ('account', (7 - acct, branch, leaf)),
                         ('leaf', (acct, branch, leaf ^ 1))]:
        try:
            statement(anchors, wrong, coins[-1], len(coins) - 1, digests[-1])
        except ValueError as exc:
            require(str(exc) == 'path differs from spent output', 'unexpected rejection reason')
            rejected.append(label)
        else:
            raise ValueError('accepted wrong ' + label)
    # Alter the last input or output and check every input digest, including input zero.
    last = coins[-1]
    changed = {}
    variants = {'prev_txid': last._replace(txid_le=sha(last.txid_le)), 'prev_index': last._replace(vout=last.vout ^ 1),
                'amount': last._replace(sats=last.sats - 1), 'script': last._replace(script=outputs[0][1]),
                'sequence': last._replace(sequence=last.sequence ^ 1)}
    prefixes = {k: common(coins[:-1] + [v], outputs) for k, v in variants.items()}
    prefixes.update(output_amount=common(coins, [outputs[0], (outputs[1][0] - 1, outputs[1][1])]),
                    output_script=common(coins, [outputs[0], (outputs[1][0], outputs[0][1])]),
                    version=common(coins, outputs, version=1), locktime=common(coins, outputs, locktime=1))
    if len(coins) > 1:
        prefixes['input_order'] = common(coins[::-1], outputs)
    for name, prefix in prefixes.items():
        changed[name] = sum(tagged('TapSighash', prefix + le32(i)) != d for i, d in enumerate(digests))
        require(changed[name] == len(coins), 'missing sighash commitment: ' + name)
    require(len(set(digests)) == len(coins), 'missing input-position binding')
    return {'rejected_path_labels': rejected, 'changed_input_digests': changed}


def run(node):
    node.ready()
    anchors, paths, funded, scripts = wallet_fixture(node)
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = []
    for size in PANELS:
        coins = funded[:size]
        spendable = sum(c.sats for c in coins) - (size + 1) * 500
        outputs = [(spendable // 3, scripts[0]), (spendable - spendable // 3, scripts[1])]
        raw = unsigned_tx(coins, outputs)
        signed = node.rpc('signrawtransactionwithwallet', raw.hex(), [], 'DEFAULT', wallet=True)
        require(signed['complete'], 'Core signing incomplete')
        accepted = node.rpc('testmempoolaccept', [signed['hex']])[0]
        require(accepted['allowed'], f'Core mempool result: {accepted}')
        tx = node.rpc('decoderawtransaction', signed['hex'])
        require(bytes.fromhex(tx['txid'])[::-1] == sha(sha(raw)), 'Core stripped serialization mismatch')
        digests = sighashes(coins, outputs, True)
        require(digests == sighashes(coins, outputs, False), 'shared/direct mismatch')
        witnesses = [v['txinwitness'] for v in tx['vin']]
        require(len(witnesses) == size and all(len(w) == 1 for w in witnesses), 'unexpected witness structure')
        statements = []
        for i, coin in enumerate(coins):
            require(signature_ok(coin.script, digests[i], bytes.fromhex(witnesses[i][0])), f'Core signature mismatch at {i}')
            statements.append(statement(anchors, paths[i], coin, i, digests[i]).hex())
        checks = check_changes(anchors, paths[:size], coins, outputs, digests)
        rows.append({'inputs': size, 'outputs': len(outputs), 'core_signed_hex': signed['hex'], 'txid': tx['txid'],
                     'weight_wu': tx['weight'], 'core_mempool_allowed': accepted['allowed'], 'signatures_verified': len(witnesses),
                     'payment_digests': [d.hex() for d in digests], 'statement_digests': statements,
                     'binding_checks': checks, 'timing': time_panel(coins, outputs, digests)})
    return {'status': 'PASS', 'core_version': node.rpc('getnetworkinfo')['subversion'], 'cpu_affinity': [cpu],
            'python': platform.python_version(), 'machine': platform.machine(), 'source_sha256': sha(Path(__file__).read_bytes()).hex(),
            'account_anchors': {str(a): {'compressed_pubkey': compressed(p).hex(), 'chain_code': c.hex()} for a, (p, c) in anchors.items()},
            'funded_inputs': [{'path': p, 'txid': c.txid_le[::-1].hex(), 'vout': c.vout, 'amount_sat': c.sats,
                               'script_hex': c.script.hex()} for p, c in zip(paths, funded)], 'panels': rows,
            'scope': 'Public regtest adapter with fixture-authenticated account anchors. CPU covers Python full-transaction sighash construction. The private path circuit, serialized PQ recovery proof and consensus verification cost remain open.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sr1h-paths-') as directory:
        node = Node(directory)
        try:
            result = run(node)
        finally:
            node.close()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False, encoding='utf-8') as out:
        temporary = Path(out.name)
        json.dump(result, out, sort_keys=True, indent=2, allow_nan=False)
        out.write('\n')
    try:
        require(json.loads(temporary.read_text()) == json.loads(json.dumps(result)), 'dataset round trip')
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'status': result['status'], 'dataset': str(DATASET), 'sha256': sha(DATASET.read_bytes()).hex(),
                      'panels': [{'inputs': r['inputs'], 'weight_wu': r['weight_wu'], 'core_signatures_verified': r['signatures_verified'],
                                  'median_shared_over_direct': r['timing']['median_paired_shared_over_direct']} for r in result['panels']]}))


if __name__ == '__main__':
    main()

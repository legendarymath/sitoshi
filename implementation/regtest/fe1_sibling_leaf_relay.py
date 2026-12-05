"""Measure stock Core policy and block acceptance for equal-depth Taproot siblings."""
import argparse
import base64
import hashlib
import json
import os
import socket
import struct
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from contextlib import contextmanager
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'fe1_sibling_leaf_relay.json'
VERSIONS = (0xc0, 0xc2, 0xc4)
SATOSHIS = 1_000_000
FEE = 1000
P = 2**256 - 2**32 - 977
N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
G = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
     0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def small_item(data):
    check(len(data) < 253, 'fixture exceeds one-byte CompactSize')
    return bytes([len(data)]) + data


def branch(a, b):
    return tagged('TapBranch', min(a, b) + max(a, b))


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    num, den = (3*x*x, 2*y) if a == b else (v-y, u-x)
    slope = num * pow(den % P, -1, P) % P
    nx = (slope*slope - x - u) % P
    return nx, (slope*(x - nx) - y) % P


def generator_multiple(k):
    result = None
    point = G
    while k:
        if k & 1:
            result = add(result, point)
        point = add(point, point)
        k >>= 1
    return result


def tree():
    preimage = sha(b'Sitoshi public regtest sibling fixture v1')
    script = b'\xa8\x20' + sha(preimage) + b'\x87'
    leaves = [tagged('TapLeaf', bytes([v]) + small_item(script)) for v in VERSIONS]
    leaves.append(tagged('TapLeaf', b'\xc0\x01\x00'))
    pairs = [branch(*leaves[:2]), branch(*leaves[2:])]
    merkle_root = branch(*pairs)
    internal = G[0].to_bytes(32, 'big')
    tweak = int.from_bytes(tagged('TapTweak', internal + merkle_root), 'big')
    check(tweak < N, 'invalid TapTweak')
    output = generator_multiple((1 + tweak) % N)
    check(output is not None, 'invalid tweaked point')
    spk = b'\x51\x20' + output[0].to_bytes(32, 'big')
    controls = []
    for i, version in enumerate(VERSIONS):
        sibling, upper = leaves[i ^ 1], pairs[1 - i // 2]
        check(branch(branch(leaves[i], sibling), upper) == merkle_root, 'bad path')
        controls.append(bytes([version | (output[1] & 1)]) + internal + sibling + upper)
    return preimage, script, spk, controls


def spend(outpoint, version_index):
    preimage, script, spk, controls = tree()
    prev = bytes.fromhex(outpoint['txid'])[::-1] + struct.pack('<I', outpoint['vout'])
    body = b'\x01' + prev + b'\x00\xff\xff\xff\xff'
    body += b'\x01' + struct.pack('<Q', SATOSHIS - FEE) + small_item(spk)
    stack = [preimage, script, controls[version_index]]
    version, lock = struct.pack('<I', 2), bytes(4)
    stripped = version + body + lock
    full = version + b'\x00\x01' + body + bytes([len(stack)]) + b''.join(map(small_item, stack)) + lock
    return {'raw': full.hex(), 'txid': sha(sha(stripped))[::-1].hex(),
            'wtxid': sha(sha(full))[::-1].hex(), 'weight': 3*len(stripped) + len(full),
            'bytes': len(full), 'stack': [x.hex() for x in stack]}


class Rpc:
    def __init__(self, port, cookie):
        self.url = f'http://127.0.0.1:{port}'
        self.cookie = cookie
        self.client = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def call(self, method, *args, wallet=False):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        payload = json.dumps({'jsonrpc': '1.0', 'id': 'sibling', 'method': method, 'params': args}).encode()
        request = urllib.request.Request(self.url + ('/wallet/fixture' if wallet else ''), payload,
                                         {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with self.client.open(request, timeout=60) as response:
                result = json.load(response)
        except urllib.error.HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()[:1000]}') from exc
        if result.get('error'):
            raise RuntimeError(f"{method}: {result['error']}")
        return result['result']


@contextmanager
def node(datadir):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    datadir.mkdir()
    args = ['bitcoind', '-regtest', f'-datadir={datadir}', f'-rpcport={port}', '-server=1',
            '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', '-acceptnonstdtxn=0',
            '-fallbackfee=0.00002000', '-printtoconsole=0']
    # Use Core's default standardness policy explicitly because regtest permits nonstandard transactions.
    with (datadir / 'startup.log').open('wb') as log:
        proc = subprocess.Popen(args, stdout=log, stderr=log)
        rpc = Rpc(port, datadir / 'regtest' / '.cookie')
        try:
            deadline = time.monotonic() + 40
            while True:
                if proc.poll() is not None:
                    raise RuntimeError((datadir / 'startup.log').read_text(errors='replace')[-2000:])
                try:
                    info = rpc.call('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            check(info['chain'] == 'regtest' and info['blocks'] == 0, 'fresh regtest required')
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc.call('stop')
                except (OSError, RuntimeError):
                    proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def prepare(rpc):
    rpc.call('createwallet', 'fixture')
    miner = rpc.call('getnewaddress', wallet=True)
    rpc.call('generatetoaddress', 104, miner)
    spk = tree()[2].hex()
    recipient = rpc.call('decodescript', spk)['address']
    outpoints = []
    for _ in VERSIONS:
        txid = rpc.call('sendtoaddress', recipient, SATOSHIS / 100_000_000, wallet=True)
        raw = rpc.call('gettransaction', txid, wallet=True)['hex']
        outs = rpc.call('decoderawtransaction', raw)['vout']
        matches = [out['n'] for out in outs if out['scriptPubKey']['hex'] == spk]
        check(len(matches) == 1, 'ambiguous funding output')
        outpoints.append({'txid': txid, 'vout': matches[0]})
    rpc.call('generatetoaddress', 1, miner)
    return miner, outpoints


def assess(rpc, outpoints):
    check(len(outpoints) == len(VERSIONS) and len({(o['txid'], o['vout']) for o in outpoints}) == 3,
          'three distinct confirmed outpoints required')
    rows = []
    for outpoint in outpoints:
        coin = rpc.call('gettxout', outpoint['txid'], outpoint['vout'])
        check(coin and coin['confirmations'] >= 1 and coin['scriptPubKey']['hex'] == tree()[2].hex()
              and round(coin['value'] * 100_000_000) == SATOSHIS, 'funding mismatch')
        group = []
        for i, version in enumerate(VERSIONS):
            s = spend(outpoint, i)
            decoded = rpc.call('decoderawtransaction', s['raw'])
            check((decoded['txid'], decoded['hash'], decoded['weight'], decoded['size']) ==
                  (s['txid'], s['wtxid'], s['weight'], s['bytes']), 'Core serialization disagreement')
            check(decoded['vin'][0]['txinwitness'] == s['stack'], 'witness mismatch')
            result, = rpc.call('testmempoolaccept', [s['raw']])
            check(result['txid'] == s['txid'] and result['wtxid'] == s['wtxid'], 'policy identity mismatch')
            reason = result.get('reject-reason', '')
            detail = result.get('reject-details', '')
            check(result['allowed'] == (version == 0xc0), f'unexpected policy result: {result}')
            if not result['allowed']:
                explanation = (reason + ' ' + detail).lower()
                check('taproot version' in explanation or 'discourage_upgradable_taproot_version' in explanation,
                      f'policy rejection did not identify the leaf version: {result}')
            group.append({'leaf': hex(version), 'txid': s['txid'], 'wtxid': s['wtxid'],
                          'weight': s['weight'], 'bytes': s['bytes'], 'allowed': result['allowed'],
                          'reject_reason': reason, 'reject_details': detail})
        check(len({(r['txid'], r['weight'], r['bytes']) for r in group}) == 1, 'unmatched siblings')
        check(len({r['wtxid'] for r in group}) == 3, 'witness identities repeated')
        rows.append(group)
    return rows


def check_mined(rpc, blockhash, outpoints):
    block = rpc.call('getblock', blockhash, 2)
    expected = [spend(outpoint, i) for i, outpoint in enumerate(outpoints)]
    check(len(block['tx']) == len(expected) + 1, 'unexpected block transactions')
    for tx, s in zip(block['tx'][1:], expected):
        check((tx['txid'], tx['hash'], tx['weight'], tx['vin'][0]['txinwitness']) ==
              (s['txid'], s['wtxid'], s['weight'], s['stack']), 'mined witness mismatch')
    check(rpc.call('verifychain', 4, 1), 'Core failed its tip disconnect/reconnect check')
    return {'hash': blockhash, 'height': block['height'], 'weight': block['weight'],
            'wtxids': [s['wtxid'] for s in expected]}


def capture(rpc):
    miner, outpoints = prepare(rpc)
    rows = assess(rpc, outpoints)
    selected = [spend(outpoint, i)['raw'] for i, outpoint in enumerate(outpoints)]
    tip = rpc.call('generateblock', miner, selected)['hash']
    mined = check_mined(rpc, tip, outpoints)
    blocks = [rpc.call('getblock', rpc.call('getblockhash', h), 0) for h in range(1, mined['height']+1)]
    return {'format': 1, 'core': rpc.call('getnetworkinfo')['subversion'],
            'policy': 'regtest -acceptnonstdtxn=0', 'outpoints': outpoints, 'fee_sat': FEE,
            'rows': rows, 'mined': mined, 'blocks_hex': blocks,
            'scope': 'Stock Core carrier policy and block validation. SHA256 preimage fixture. No PQ authorization or upgraded-node reference rule is exercised.'}


def replay(rpc, receipt):
    check(receipt['format'] == 1 and receipt['fee_sat'] == FEE, 'unknown receipt')
    blocks = receipt['blocks_hex']
    check(len(blocks) == receipt['mined']['height'] and len(blocks) >= 2, 'bad recorded chain length')
    for raw in blocks[:-1]:
        check(rpc.call('submitblock', raw) is None, 'funding chain rejected')
    rows = assess(rpc, receipt['outpoints'])
    check(rows == receipt['rows'], 'policy or serialization results changed on replay')
    check(rpc.call('submitblock', blocks[-1]) is None, 'candidate block rejected on replay')
    tip = rpc.call('getbestblockhash')
    check(check_mined(rpc, tip, receipt['outpoints']) == receipt['mined'], 'replay tip mismatch')
    return rpc.call('getnetworkinfo')['subversion']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        directory = Path(work)
        if args.replay:
            receipt = json.loads(DATA.read_text())
        else:
            with node(directory / 'producer') as rpc:
                receipt = capture(rpc)
        with node(directory / 'validator') as rpc:
            validator = replay(rpc, receipt)
    if not args.replay:
        receipt['replay_core'] = validator
        DATA.parent.mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as f:
            tmp = Path(f.name)
            json.dump(receipt, f, indent=2)
            f.write('\n')
        try:
            os.replace(tmp, DATA)
        finally:
            tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)),
                      'sha256': sha(DATA.read_bytes()).hex(), 'validator': validator,
                      'policy': receipt['rows'][0], 'confirmed': receipt['mined']}))


if __name__ == '__main__':
    main()

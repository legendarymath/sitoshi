"""Measure the private/public BIP-86 derivation boundary using a funded Core wallet.

The synthetic seed is public and exclusively for a newly created regtest chain.
Both derivations cache their common prefixes. The split publishes the compressed
account point and chain code, exposing both receive and change descendants.
No seed proof is produced or accepted by this program.
"""
import argparse
import base64
from collections import Counter
from decimal import Decimal
import hashlib
import hmac
import json
import os
from pathlib import Path
import platform
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import ProxyHandler, Request, build_opener


P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
HARD = 1 << 31
WIDTH = 8
SEED = hashlib.sha512(b'Sitoshi SR1 public regtest account batch v1').digest()
B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def word(n):
    return n.to_bytes(32, 'big')


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if x == u else (v-y) * pow((u-x) % P, -1, P)) % P
    z = (slope*slope - x - u) % P
    return z, (slope*(x-z) - y) % P


def mul(k, point=G):
    out = None
    while k:
        if k & 1:
            out = add(out, point)
        point = add(point, point)
        k >>= 1
    return out


def compressed(point):
    return bytes([2 + (point[1] & 1)]) + word(point[0])


def tap_output(point):
    x, y = point
    even = (x, y if y % 2 == 0 else P-y)
    tweak = int.from_bytes(tagged('TapTweak', word(x)), 'big')
    check(tweak < N, 'invalid TapTweak')
    output = add(even, mul(tweak))
    check(output is not None, 'taproot point at infinity')
    return b'\x51\x20' + word(output[0])


def mac(key, data, counts, label):
    counts[label] += 1
    digest = hmac.digest(key, data, 'sha512')
    return int.from_bytes(digest[:32], 'big'), digest[32:]


def master(counts):
    scalar, chain = mac(b'Bitcoin seed', SEED, counts, 'private_master')
    check(0 < scalar < N, 'invalid master scalar')
    return scalar, chain


def private_child(node, index, counts):
    scalar, chain = node
    hard = index >= HARD
    prefix = b'\x00' + word(scalar) if hard else compressed(mul(scalar))
    delta, next_chain = mac(chain, prefix + struct.pack('>I', index), counts,
                            'private_hardened' if hard else 'private_suffix')
    child = (scalar + delta) % N
    check(delta < N and child != 0, 'invalid private child in fixture')
    return child, next_chain


def public_child(node, index, counts):
    check(0 <= index < HARD, 'public derivation requires a nonhardened index')
    point, chain = node
    delta, next_chain = mac(chain, compressed(point) + struct.pack('>I', index), counts, 'public_suffix')
    check(delta < N, 'invalid public child offset')
    child = add(point, mul(delta))
    check(child is not None, 'invalid public child in fixture')
    return child, next_chain


def account(counts):
    root = master(counts)
    node = root
    for index in (86, 1, 0):
        node = private_child(node, HARD + index, counts)
    return root, node


def derive(split):
    counts = Counter()
    root, private_account = account(counts)
    public_account = mul(private_account[0]), private_account[1]
    parent = public_account if split else private_account
    descend = public_child if split else private_child
    scripts = {}
    for branch in (0, 1):
        branch_key = descend(parent, branch, counts)
        for index in range(WIDTH):
            leaf, _ = descend(branch_key, index, counts)
            scripts[branch, index] = tap_output(leaf if split else mul(leaf))
    return root, public_account, scripts, dict(counts)


def root_tprv(root):
    scalar, chain = root
    payload = bytes.fromhex('04358394') + bytes(9) + chain + b'\x00' + word(scalar)
    raw = payload + sha(sha(payload))[:4]
    value = int.from_bytes(raw, 'big')
    digits = ''
    while value:
        value, digit = divmod(value, 58)
        digits = B58[digit] + digits
    return '1' * (len(raw) - len(raw.lstrip(b'\x00'))) + digits


class Rpc:
    def __init__(self, port, datadir):
        self.url = 'http://127.0.0.1:' + str(port)
        self.cookie = datadir / 'regtest' / '.cookie'
        self.http = build_opener(ProxyHandler({}))

    def call(self, method, *params, wallet=None):
        url = self.url if wallet is None else self.url + '/wallet/' + quote(wallet, safe='')
        token = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        message = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        req = Request(url, message, {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
        try:
            with self.http.open(req, timeout=30) as response:
                result = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            content = exc.read().decode(errors='replace')
            raise RuntimeError(method + ' failed: ' + content[:500]) from exc
        if result.get('error'):
            raise RuntimeError(str(result['error']))
        return result['result']


def sats(value):
    number = Decimal(str(value)) * 100_000_000
    check(number == number.to_integral_value(), 'fractional satoshi')
    return int(number)


def vector(data):
    check(len(data) < 253, 'fixture requires single-byte CompactSize')
    return bytes([len(data)]) + data


def default_sighashes(tx, prevouts):
    outpoints, amounts, scripts, sequences, outputs = (bytearray() for _ in range(5))
    for item in tx['vin']:
        ref = (item['txid'], item['vout'])
        amount, script = prevouts[ref]
        outpoints.extend(bytes.fromhex(ref[0])[::-1] + struct.pack('<I', ref[1]))
        amounts.extend(struct.pack('<Q', amount))
        scripts.extend(vector(script))
        sequences.extend(struct.pack('<I', item['sequence']))
    for item in tx['vout']:
        outputs.extend(struct.pack('<Q', sats(item['value'])) + vector(bytes.fromhex(item['scriptPubKey']['hex'])))
    # Epoch, SIGHASH_DEFAULT, version, locktime, five component hashes, spend_type.
    common = bytes(2) + struct.pack('<iI', tx['version'], tx['locktime'])
    common += b''.join(sha(part) for part in (outpoints, amounts, scripts, sequences, outputs)) + bytes(1)
    return [tagged('TapSighash', common + struct.pack('<I', i)) for i in range(len(tx['vin']))]


def valid_signature(script, digest, signature):
    check(len(script) == 34 and script[:2] == b'\x51\x20', 'expected P2TR')
    check(len(signature) == 64, 'expected SIGHASH_DEFAULT signature')
    key = script[2:]
    x = int.from_bytes(key, 'big')
    rhs = (pow(x, 3, P) + 7) % P
    y = pow(rhs, (P+1)//4, P)
    check(x < P and y*y % P == rhs, 'invalid output point')
    point = (x, y if y % 2 == 0 else P-y)
    r = int.from_bytes(signature[:32], 'big')
    s = int.from_bytes(signature[32:], 'big')
    if r >= P or s >= N:
        return False
    e = int.from_bytes(tagged('BIP0340/challenge', signature[:32] + key + digest), 'big') % N
    recovered = add(mul(s), mul((-e) % N, point))
    return recovered is not None and recovered[1] % 2 == 0 and recovered[0] == r


def experiment(rpc):
    check(rpc.call('getblockchaininfo')['chain'] == 'regtest', 'expected regtest')
    core_version = rpc.call('getnetworkinfo')['subversion']
    root, pub, scripts, split_counts = derive(True)
    root2, pub2, private_scripts, private_counts = derive(False)
    check((root, pub, scripts) == (root2, pub2, private_scripts), 'derivations disagree')
    check(len(set(scripts.values())) == 2*WIDTH, 'duplicate outputs')
    suffix_calls = 2 * (WIDTH+1)
    check(private_counts == {'private_master': 1, 'private_hardened': 3, 'private_suffix': suffix_calls}, 'private count')
    check(split_counts == {'private_master': 1, 'private_hardened': 3, 'public_suffix': suffix_calls}, 'split count')
    # Flip just the chain code and hold the compressed account point fixed.
    other_chain = bytes([pub[1][0] ^ 1]) + pub[1][1:]
    other_branch = public_child((pub[0], other_chain), 0, Counter())
    other_leaf = public_child(other_branch, 0, Counter())
    check(tap_output(other_leaf[0]) not in scripts.values(), 'wrong account chain code matched fixture')

    rpc.call('createwallet', 'miner')
    rpc.call('createwallet', 'owner', False, True)
    mining = rpc.call('getnewaddress', wallet='miner')
    rpc.call('generatetoaddress', 101, mining)
    addresses = {}
    for branch in (0, 1):
        descriptor = f'tr({root_tprv(root)}/86h/1h/0h/{branch}/*)'
        descriptor += '#' + rpc.call('getdescriptorinfo', descriptor)['checksum']
        imported = rpc.call('importdescriptors', [{'desc': descriptor, 'timestamp': 'now', 'range': [0, WIDTH-1]}], wallet='owner')
        check(imported[0]['success'], 'private descriptor import failed')
        derived = rpc.call('deriveaddresses', descriptor, [0, WIDTH-1])
        check(len(derived) == WIDTH, 'incomplete Core range')
        for index, addr in enumerate(derived):
            actual = rpc.call('validateaddress', addr)
            check(bytes.fromhex(actual['scriptPubKey']) == scripts[branch, index], 'Core descriptor mismatch')
            addresses[addr] = scripts[branch, index]

    funding_id = rpc.call('sendmany', '', {addr: '0.01000000' for addr in addresses}, wallet='miner')
    funded_block = rpc.call('generatetoaddress', 1, mining)[0]
    funding = rpc.call('getrawtransaction', funding_id, True, funded_block)
    prevouts = {}
    paths_by_script = {script: list(path) for path, script in scripts.items()}
    for output in funding['vout']:
        script = bytes.fromhex(output['scriptPubKey']['hex'])
        if script not in paths_by_script:
            continue
        ref = funding_id, output['n']
        coin = rpc.call('gettxout', *ref)
        check(coin and coin['confirmations'] == 1 and sats(coin['value']) == 1_000_000, 'funding coin missing')
        check(bytes.fromhex(coin['scriptPubKey']['hex']) == script, 'UTXO script mismatch')
        prevouts[ref] = (sats(coin['value']), script)
    check(len(prevouts) == len(scripts) and {s for _, s in prevouts.values()} == set(scripts.values()), 'funded path set')
    inputs = [{'txid': txid, 'vout': vout} for txid, vout in sorted(prevouts)]
    payment = sum(amount for amount, _ in prevouts.values()) - 10_000
    recipient = rpc.call('getnewaddress', wallet='miner')
    raw = rpc.call('createrawtransaction', inputs, [{recipient: format(Decimal(payment) / 100_000_000, '.8f')}])
    signed = rpc.call('signrawtransactionwithwallet', raw, [], 'DEFAULT', wallet='owner')
    check(signed['complete'], 'incomplete wallet spend')
    wire = signed['hex']
    decoded = rpc.call('decoderawtransaction', wire)
    check(len(decoded['vin']) == len(prevouts), 'wrong input count')
    digests = default_sighashes(decoded, prevouts)
    check(len(set(digests)) == len(prevouts), 'input index binding')
    changed = dict(prevouts)
    first = next(iter(changed))
    amount, script = changed[first]
    changed[first] = amount + 1, script
    wrong_digests = default_sighashes(decoded, changed)
    rows = []
    for i, item in enumerate(decoded['vin']):
        ref = item['txid'], item['vout']
        amount, script = prevouts[ref]
        check(item['scriptSig']['hex'] == '' and len(item['txinwitness']) == 1, 'expected annex-free key spend')
        sig = bytes.fromhex(item['txinwitness'][0])
        check(valid_signature(script, digests[i], sig), 'BIP-340 payment signature failed')
        check(not valid_signature(script, wrong_digests[i], sig), 'changed prevout amount accepted')
        rows.append({'path_suffix': paths_by_script[script], 'funding_vout': ref[1], 'amount_sat': amount,
                     'script_pub_key': script.hex(), 'sighash': digests[i].hex(), 'signature_bytes': len(sig)})
    admitted = rpc.call('testmempoolaccept', [wire])[0]
    check(admitted['allowed'], 'Core mempool rejected signed sweep: ' + str(admitted.get('reject-reason')))
    txid = rpc.call('sendrawtransaction', wire)
    mined_block = rpc.call('generatetoaddress', 1, mining)[0]
    check(txid in rpc.call('getblock', mined_block)['tx'], 'sweep missing from block')
    check(all(rpc.call('gettxout', *ref) is None for ref in prevouts), 'funding coin still unspent')
    total = len(bytes.fromhex(wire))
    check((decoded['weight'] - total) % 3 == 0, 'stripped size not integral')
    stripped = (decoded['weight'] - total)//3
    witness_serialization = 2 + sum(1 + len(vector(bytes.fromhex(item['txinwitness'][0]))) for item in decoded['vin'])
    check(total - stripped == witness_serialization, 'witness byte accounting')
    return {'schema': 1, 'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
            'core': core_version, 'machine': platform.machine(), 'python': platform.python_version(),
            'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'account_path': "m/86'/1'/0'",
            'all_private_hmac_calls': private_counts, 'public_suffix_hmac_calls': split_counts,
            'account_point_chain_bytes': len(compressed(pub[0]) + pub[1]), 'funded_paths': rows,
            'funding_txid': funding_id, 'sweep_txid': txid, 'sweep_block': mined_block, 'sweep_hex': wire,
            'sweep_weight_wu': decoded['weight'], 'sweep_total_bytes': total, 'sweep_stripped_bytes': stripped,
            'witness_bytes_including_marker_flag': witness_serialization, 'changed_amount_rejections': len(rows),
            'scope': 'Plaintext seed to account derivation. The public suffix discloses the account point and chain code. Core verifies standard Taproot payments. Seed-proof composition, proof bytes, privacy and recovery authorization under quantum attack remain open.'}


def run():
    exe = shutil.which('bitcoind')
    check(exe, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='sr1-bip86-') as directory:
        datadir = Path(directory)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        rpc = Rpc(port, datadir)
        args = [exe, '-regtest', '-server', '-listen=0', '-connect=0', '-listenonion=0', '-dnsseed=0',
                '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}', f'-datadir={datadir}',
                '-fallbackfee=0.0002', '-printtoconsole=0']
        node = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        try:
            deadline = time.monotonic() + 45
            while time.monotonic() < deadline:
                check(node.poll() is None, 'isolated bitcoind exited during startup')
                try:
                    rpc.call('getblockcount')
                    break
                except (FileNotFoundError, URLError, RuntimeError, ConnectionError):
                    time.sleep(0.2)
            else:
                raise RuntimeError('regtest RPC startup timed out')
            return experiment(rpc)
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, required=True)
    target = parser.parse_args().output
    report = run()
    target.parent.mkdir(parents=True, exist_ok=True)
    temp_path = None
    try:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=target.parent, delete=False) as stream:
            temp_path = Path(stream.name)
            json.dump(report, stream, indent=2, sort_keys=True)
            stream.write('\n')
        check(json.loads(temp_path.read_text(encoding='utf-8')) == report, 'dataset round-trip failed')
        os.replace(temp_path, target)
    finally:
        if temp_path is not None:
            temp_path.unlink(missing_ok=True)
    summary = {k: report[k] for k in ('status', 'core', 'all_private_hmac_calls', 'public_suffix_hmac_calls',
                                        'sweep_weight_wu', 'witness_bytes_including_marker_flag', 'changed_amount_rejections')}
    summary.update(funded_paths=len(report['funded_paths']), dataset=str(target), dataset_sha256=sha(target.read_bytes()).hex())
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    main()

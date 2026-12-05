"""Measure carriage of a verified SR-1 opening in a signed regtest annex."""
import base64
import contextlib
import hashlib
import json
import os
import re
import runpy
import secrets
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from decimal import Decimal
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
SOURCE = Path('implementation/crypto/sr1_native_bitpacked_opening.py')
DATASET = ROOT / 'benchmarks/sr1_annex_block_receipt.json'
BLOCK_LIMIT = 4_000_000
FEE = 800_000
SHA256 = hashlib.sha256


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return SHA256(data).digest()


def json_objects(text):
    decoder = json.JSONDecoder()
    for match in re.finditer(r'(?m)^\s*\{', text):
        try:
            obj, _ = decoder.raw_decode(text, match.end() - 1)
        except ValueError:
            continue
        if isinstance(obj, dict):
            yield obj


def capture_worker(mirror, scratch):
    # This worker runs only in a private source copy. Snapshot native outputs at
    # subprocess boundaries, before the upstream temporary directories close.
    # Also retain bytes if the producer hashes an in-memory serialization.
    original_run = subprocess.run
    candidates = {}

    def remember(data):
        if 1_000_000 <= len(data) <= BLOCK_LIMIT:
            key = SHA256(data).hexdigest()
            if key not in candidates:
                candidates[key] = bytes(data)

    def observed_hash(data=b'', *args, **kwargs):
        remember(data)
        return SHA256(data, *args, **kwargs)

    def snapshot():
        for path in scratch.rglob('*'):
            if path.is_file() and not path.is_symlink() and 1_000_000 <= path.stat().st_size <= BLOCK_LIMIT:
                remember(path.read_bytes())

    def observed_run(*args, **kwargs):
        snapshot()
        result = original_run(*args, **kwargs)
        snapshot()
        return result

    os.chdir(mirror)
    os.environ['TMPDIR'] = str(scratch)
    tempfile.tempdir = str(scratch)
    source = mirror / SOURCE
    sys.path.insert(0, str(source.parent))
    sys.argv = [str(source)]
    transcript = mirror / 'producer.stdout'
    with transcript.open('w', encoding='utf-8') as log, contextlib.redirect_stdout(log), patch.object(hashlib, 'sha256', observed_hash), patch.object(subprocess, 'run', observed_run):
        try:
            runpy.run_path(str(source), run_name='__main__')
        except SystemExit as exc:
            if exc.code not in (None, 0):
                raise
    reports = list(json_objects(transcript.read_text(encoding='utf-8')))
    for path in (mirror / 'benchmarks').glob('*.json'):
        obj = json.loads(path.read_text())
        if isinstance(obj, dict):
            reports.append(obj)
    passed = [r for r in reports if r.get('status') == 'PASS' and 'proof_sha256' in r and 'proof_bytes' in r]
    require(passed, 'Producer emitted no PASS receipt with proof length and digest. Output tail: ' + transcript.read_text()[-600:])
    identities = {(r['proof_sha256'], int(r['proof_bytes'])) for r in passed}
    require(len(identities) == 1, 'Producer returned conflicting proof identities')
    key, size = identities.pop()
    require(key in candidates, f'No captured bytes match producer digest {key}; observed {len(candidates)} candidates')
    proof = candidates[key]
    require(len(proof) == size and SHA256(proof).hexdigest() == key, 'Captured proof failed identity check')
    (mirror / 'verified.bin').write_bytes(proof)
    provenance = {'producer': SOURCE.as_posix(), 'source_sha256': SHA256(source.read_bytes()).hexdigest(), 'proof_sha256': key, 'proof_bytes': size, 'producer_status': 'PASS'}
    (mirror / 'identity.json').write_text(json.dumps(provenance))


def produce(work):
    mirror = work / 'source'
    scratch = work / 'producer-tmp'
    scratch.mkdir()
    mirror.mkdir()
    shutil.copytree(ROOT / 'implementation', mirror / 'implementation', ignore=shutil.ignore_patterns('target', '__pycache__', '.git'))
    (mirror / 'specs').symlink_to(ROOT / 'specs', target_is_directory=True)
    (mirror / 'benchmarks').mkdir()
    subprocess.run([sys.executable, str(Path(__file__).resolve()), '--capture', str(mirror), str(scratch)], check=True, timeout=240)
    proof = (mirror / 'verified.bin').read_bytes()
    identity = json.loads((mirror / 'identity.json').read_text())
    require(len(proof) == identity['proof_bytes'] and SHA256(proof).hexdigest() == identity['proof_sha256'], 'Worker handoff mismatch')
    return proof, identity


# BIP340 signing for an ephemeral regtest key. The funding script directly
# commits to its x-only output key. No wallet or private-key import is needed.
P = 2**256 - 2**32 - 977
N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
G = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798, 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)


def add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if a == b else (v-y) * pow(u-x, -1, P)) % P
    rx = (slope*slope - x - u) % P
    return rx, (slope*(x-rx) - y) % P


def multiply(k):
    point, step = None, G
    while k:
        if k & 1:
            point = add(point, step)
        step = add(step, step)
        k >>= 1
    return point


def tagged(name, data):
    prefix = digest(name.encode())
    return digest(prefix + prefix + data)


def word(x):
    return x.to_bytes(32, 'big')


def sign(secret, pub, message):
    masked = bytes(a ^ b for a, b in zip(word(secret), tagged('BIP0340/aux', bytes(32))))
    nonce = int.from_bytes(tagged('BIP0340/nonce', masked + pub + message), 'big') % N
    require(nonce != 0, 'Zero signing nonce')
    x, y = multiply(nonce)
    if y & 1:
        nonce = N - nonce
    challenge = int.from_bytes(tagged('BIP0340/challenge', word(x) + pub + message), 'big') % N
    return word(x) + word((nonce + challenge*secret) % N)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def item(data):
    return compact(len(data)) + data


def transaction(secret, pub, prevout, amount, annex):
    version = struct.pack('<I', 2)
    locktime = bytes(4)
    sequence = bytes.fromhex('ffffffff')
    script = b'\x51\x20' + pub
    txout = struct.pack('<Q', amount - FEE) + item(script)
    body = b'\x01' + prevout + b'\x00' + sequence + b'\x01' + txout
    stripped = version + body + locktime
    parts = [b'\x00\x00', version, locktime, digest(prevout), digest(struct.pack('<Q', amount)), digest(item(script)), digest(sequence), digest(txout), bytes([int(annex is not None)]), bytes(4)]
    if annex is not None:
        parts.append(digest(item(annex)))
    signature = sign(secret, pub, tagged('TapSighash', b''.join(parts)))
    stack = [signature] if annex is None else [signature, annex]
    raw = version + b'\x00\x01' + body + compact(len(stack)) + b''.join(item(x) for x in stack) + locktime
    return stripped, raw


class Node:
    def __init__(self, path, port):
        self.path = path
        self.port = port

    def rpc(self, name, *params):
        cookie = (self.path / 'regtest/.cookie').read_bytes().strip()
        payload = json.dumps({'id': 1, 'method': name, 'params': params}).encode()
        req = urllib.request.Request(f'http://127.0.0.1:{self.port}/', data=payload, headers={'Authorization': 'Basic ' + base64.b64encode(cookie).decode(), 'Content-Type': 'application/json'})
        try:
            with urllib.request.urlopen(req, timeout=60) as response:
                reply = json.load(response, parse_float=Decimal)
        except urllib.error.HTTPError as exc:
            raise RuntimeError(f'{name}: {exc.read(1200).decode(errors="replace")}') from exc
        require(reply.get('error') is None, f'{name}: {reply.get("error")}')
        return reply['result']


@contextlib.contextmanager
def node(path):
    path.mkdir()
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    client = Node(path, port)
    args = ['bitcoind', '-regtest', '-server', '-listen=0', '-connect=0', '-dnsseed=0', '-persistmempool=0', '-printtoconsole=0', f'-datadir={path}', f'-rpcport={port}']
    with (path / 'startup.log').open('wb') as log:
        proc = subprocess.Popen(args, stdout=log, stderr=log)
        try:
            for _ in range(300):
                if proc.poll() is not None:
                    raise RuntimeError('Core exited during startup: ' + (path / 'startup.log').read_text()[-800:])
                try:
                    require(client.rpc('getblockchaininfo')['chain'] == 'regtest', 'Unexpected chain')
                    break
                except (OSError, RuntimeError):
                    time.sleep(0.1)
            else:
                raise TimeoutError('Core RPC startup timed out')
            yield client
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def block_info(client, block_hash, parent, expected_wtxid):
    block = client.rpc('getblock', block_hash, 2)
    require(client.rpc('getbestblockhash') == block_hash and block['confirmations'] == 1, 'Block did not activate')
    require(block['previousblockhash'] == parent and len(block['tx']) == 2, 'Unexpected block parent or contents')
    spend = block['tx'][1]
    require(spend['hash'] == expected_wtxid, 'Block witness transaction mismatch')
    require(block['weight'] <= BLOCK_LIMIT, 'Block exceeded consensus weight')
    return {'hash': block_hash, 'parent': parent, 'height': block['height'], 'weight_wu': block['weight'], 'size_bytes': block['size']}, spend


def compare(work, proof, identity):
    secret = secrets.randbelow(N-1) + 1
    x, y = multiply(secret)
    pub = word(x)
    if y & 1:
        secret = N - secret
    annex = b'\x50' + proof
    with node(work / 'ordinary-node') as a, node(work / 'annex-node') as b:
        descriptor = a.rpc('getdescriptorinfo', 'rawtr(' + pub.hex() + ')')['descriptor']
        address, = a.rpc('deriveaddresses', descriptor)
        history = a.rpc('generatetoaddress', 101, address)
        for h in history:
            require(b.rpc('submitblock', a.rpc('getblock', h, 0)) is None, 'Funding history replay failed')
        parent = history[-1]
        require(b.rpc('getbestblockhash') == parent, 'Funding tips differ')
        funding = a.rpc('getblock', history[0], 2)['tx'][0]
        script_hex = '5120' + pub.hex()
        output, = [v for v in funding['vout'] if v['scriptPubKey']['hex'] == script_hex]
        amount = int(output['value'] * 100_000_000)
        outpoint = bytes.fromhex(funding['txid'])[::-1] + struct.pack('<I', output['n'])
        variants, raw_hex, stripped_forms = {}, {}, []
        for name, extra in [('ordinary', None), ('proof', annex)]:
            stripped, raw = transaction(secret, pub, outpoint, amount, extra)
            stripped_forms.append(stripped)
            raw_hex[name] = raw.hex()
            decoded = a.rpc('decoderawtransaction', raw_hex[name])
            txid = digest(digest(stripped))[::-1].hex()
            wtxid = digest(digest(raw))[::-1].hex()
            require((decoded['txid'], decoded['hash']) == (txid, wtxid), 'Core and local transaction IDs differ')
            require(decoded['weight'] == len(stripped)*3 + len(raw), 'Core and local transaction weights differ')
            policy, = a.rpc('testmempoolaccept', [raw_hex[name]])
            variants[name] = {'txid': txid, 'wtxid': wtxid, 'size_bytes': decoded['size'], 'weight_wu': decoded['weight'], 'vsize': decoded['vsize'], 'default_policy_allowed': policy['allowed'], 'reject_reason': policy.get('reject-reason'), 'reject_details': policy.get('reject-details')}
        require(stripped_forms[0] == stripped_forms[1], 'Stripped payments differ')
        require(variants['ordinary']['default_policy_allowed'], 'Ordinary payment failed default policy: ' + str(variants['ordinary']))
        require(variants['ordinary']['wtxid'] != variants['proof']['wtxid'], 'Witness IDs unexpectedly match')
        ordinary_hash = a.rpc('generateblock', address, [raw_hex['ordinary']])['hash']
        ordinary_block, _ = block_info(a, ordinary_hash, parent, variants['ordinary']['wtxid'])
        annex_hash = b.rpc('generateblock', address, [raw_hex['proof']])['hash']
        annex_block, _ = block_info(b, annex_hash, parent, variants['proof']['wtxid'])
        # Restore A to the shared parent so submitblock has to connect B's block.
        a.rpc('invalidateblock', ordinary_hash)
        require(a.rpc('getbestblockhash') == parent, 'Ordinary node did not return to shared parent')
        require(a.rpc('submitblock', b.rpc('getblock', annex_hash, 0)) is None, 'Annex block replay failed')
        replay, spend = block_info(a, annex_hash, parent, variants['proof']['wtxid'])
        require(replay == annex_block, 'Replayed block measurements disagree')
        witness = spend['vin'][0]['txinwitness']
        require(len(witness) == 2 and len(bytes.fromhex(witness[0])) == 64, 'Unexpected mined witness layout')
        require(bytes.fromhex(witness[1]) == annex, 'Proof bytes changed during block replay')
        return {'status': 'PASS', 'scope': 'Schnorr-authorized regtest carriage of the producer fixture. Core treats the opening as annex data. The producer uses its own public payment context.', 'producer': identity, 'core_subversions': [n.rpc('getnetworkinfo')['subversion'] for n in (a, b)], 'funding_txid': funding['txid'], 'funding_vout': output['n'], 'input_sats': amount, 'fee_sats_each': FEE, 'annex_bytes_including_tag': len(annex), 'variants': variants, 'blocks': {'ordinary': ordinary_block, 'proof': annex_block}, 'extra_transaction_wu': variants['proof']['weight_wu'] - variants['ordinary']['weight_wu'], 'extra_block_wu': annex_block['weight_wu'] - ordinary_block['weight_wu'], 'proof_block_remaining_wu': BLOCK_LIMIT - annex_block['weight_wu'], 'replay_tip': replay['hash'], 'replayed_proof_sha256': SHA256(bytes.fromhex(witness[1])[1:]).hexdigest()}


def main():
    if len(sys.argv) == 4 and sys.argv[1] == '--capture':
        capture_worker(Path(sys.argv[2]), Path(sys.argv[3]))
        return
    require(len(sys.argv) == 1, 'Run without arguments')
    with tempfile.TemporaryDirectory(prefix='sr1-annex-receipt-') as directory:
        work = Path(directory)
        proof, identity = produce(work)
        result = compare(work, proof, identity)
    require(result['replayed_proof_sha256'] == identity['proof_sha256'], 'Final receipt digest mismatch')
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, prefix='.sr1-annex-', delete=False) as tmp:
        staged = Path(tmp.name)
        json.dump(result, tmp, indent=2, sort_keys=True)
        tmp.write('\n')
    try:
        require(json.loads(staged.read_text()) == result, 'Dataset round trip failed')
        os.replace(staged, DATASET)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()

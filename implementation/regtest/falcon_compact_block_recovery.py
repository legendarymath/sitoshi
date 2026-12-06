"""Measure missing-transaction response payloads on one freshly mined regtest block.

The experimental response is limited to this fixture's one-input, one-output
Taproot transactions. Core authorizes the Schnorr key-path spend and commits to
its annex. liboqs independently checks the Falcon signature carried inside it.
No custom P2P message is sent. Sizes exclude common network headers, the initial
compact block, its request, and any negotiation. Zero misses sends no response.
"""
import base64
import hashlib
import http.client
import io
import json
import os
from pathlib import Path
import platform
import secrets
import shutil
import socket
import subprocess
import tempfile
import time
import zlib

import oqs

COUNT = 256
SCHEME = 'Falcon-padded-512'
MARK = b'\x50SF01'
SIG_LEN = 666
PK_LEN = 897
P = 2**256 - 2**32 - 977
ORDER = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
G = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
     0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)
VERSION = (2).to_bytes(4, 'little')
LOCK = bytes(4)
SEQ = bytes.fromhex('ffffffff')
RESULT = Path('benchmarks/falcon_compact_block_recovery.json')


def require(test, detail):
    if not test:
        raise ValueError(detail)


def sha(data):
    return hashlib.sha256(data).digest()


def double(data):
    return sha(sha(data))


def tag(name, data):
    prefix = sha(name.encode('ascii'))
    return sha(prefix + prefix + data)


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    return b'\xfe' + n.to_bytes(4, 'little')


def field(data):
    return cs(len(data)) + data


def read(stream, n):
    data = stream.read(n)
    require(len(data) == n, 'truncated fixture')
    return data


def read_size(stream, maximum):
    lead = read(stream, 1)
    width = {253: 2, 254: 4, 255: 8}.get(lead[0], 0)
    tail = read(stream, width)
    n = int.from_bytes(tail, 'little') if width else lead[0]
    require(n <= maximum and cs(n) == lead + tail, 'invalid CompactSize')
    return n


def point_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    rx = (slope * slope - x - u) % P
    return rx, (slope * (x - rx) - y) % P


def multiply(k):
    result, addend = None, G
    while k:
        if k & 1:
            result = point_add(result, addend)
        addend = point_add(addend, addend)
        k >>= 1
    return result


def be32(n):
    return n.to_bytes(32, 'big')


class RegtestKey:
    # Variable-time fixture signer. Generate a fresh disposable key each run.
    def __init__(self):
        d = secrets.randbelow(ORDER - 1) + 1
        x, y = multiply(d)
        self.d = ORDER - d if y & 1 else d
        self.pub = be32(x)
        self.script = b'\x51\x20' + self.pub

    def sign(self, digest):
        aux = tag('BIP0340/aux', secrets.token_bytes(32))
        masked = bytes(a ^ b for a, b in zip(be32(self.d), aux))
        k = int.from_bytes(tag('BIP0340/nonce', masked + self.pub + digest), 'big') % ORDER
        require(k != 0, 'zero BIP340 nonce')
        x, y = multiply(k)
        if y & 1:
            k = ORDER - k
        r = be32(x)
        e = int.from_bytes(tag('BIP0340/challenge', r + self.pub + digest), 'big') % ORDER
        return r + be32((k + e * self.d) % ORDER)


def output(amount, script):
    return amount.to_bytes(8, 'little') + field(script)


def signed_tx(key, prev, amount, outputs, annex=None):
    body = (b'\x00' + VERSION + LOCK + sha(prev) + sha(amount.to_bytes(8, 'little'))
            + sha(field(key.script)) + sha(SEQ) + sha(b''.join(outputs))
            + bytes([int(annex is not None)]) + bytes(4))
    if annex is not None:
        body += sha(field(annex))
    auth = key.sign(tag('TapSighash', b'\x00' + body))
    prefix = VERSION + b'\x00\x01\x01' + prev + b'\x00' + SEQ + cs(len(outputs)) + b''.join(outputs)
    if annex is None:
        return prefix + b'\x01' + field(auth) + LOCK
    return prefix + b'\x02' + field(auth) + field(annex) + LOCK


def transcode_one(stream, restoring):
    # Parse only the declared fixture grammar. Read the entire signed transaction
    # from the response, including the Schnorr signature needed for its wtxid.
    header = read(stream, 7)
    require(header == VERSION + b'\x00\x01\x01', 'fixture transaction header')
    outpoint = read(stream, 36)
    middle = read(stream, 6)
    require(middle == b'\x00' + SEQ + b'\x01', 'input script or output count')
    amount = read(stream, 8)
    script = read(stream, read_size(stream, 34))
    require(len(script) == 34 and script[:2] == b'\x51\x20', 'fixture output script')
    require(read(stream, 2) == b'\x02\x40', 'fixture witness stack')
    auth = read(stream, 64)
    annex = read(stream, read_size(stream, len(MARK) + PK_LEN + SIG_LEN))
    require(annex.startswith(MARK), 'annex domain')
    cut = len(MARK) + PK_LEN
    sig = annex[cut:]
    if restoring:
        require(0 < len(sig) <= SIG_LEN and sig[-1] != 0, 'noncanonical short fixture')
        sig = sig.ljust(SIG_LEN, b'\x00')
    else:
        require(len(sig) == SIG_LEN, 'padded signature length')
        sig = sig.rstrip(b'\x00')
        require(bool(sig), 'empty Falcon encoding')
    lock = read(stream, 4)
    require(lock == LOCK, 'fixture locktime')
    return (header + outpoint + middle + amount + field(script) + b'\x02\x40'
            + auth + field(annex[:cut] + sig) + lock)


def encode_response(block_id, txs):
    encoded = bytearray(b'\x01' + block_id + cs(len(txs)))
    for tx in txs:
        stream = io.BytesIO(tx)
        encoded.extend(transcode_one(stream, False))
        require(not stream.read(1), 'encoder left transaction bytes')
    return bytes(encoded)


def restore_response(payload, block_id, expected_count):
    stream = io.BytesIO(payload)
    require(read(stream, 1) == b'\x01' and read(stream, 32) == block_id, 'response identity')
    require(read_size(stream, COUNT) == expected_count, 'response count')
    txs = [transcode_one(stream, True) for _ in range(expected_count)]
    require(not stream.read(1), 'trailing response bytes')
    return txs


def merkle(leaves):
    while len(leaves) > 1:
        if len(leaves) & 1:
            leaves = leaves + leaves[-1:]
        leaves = [double(leaves[i] + leaves[i + 1]) for i in range(0, len(leaves), 2)]
    return leaves[0]


def bitcoind_binary():
    binary = shutil.which('bitcoind')
    if binary:
        return binary
    for root in (Path('/workspace/sitoshi'), Path('/opt'), Path('/workspace')):
        for pattern in ('bitcoin*/bin/bitcoind', 'tools/bitcoin*/bin/bitcoind', 'bitcoin*/src/bitcoind'):
            for candidate in sorted(root.glob(pattern)):
                if candidate.is_file() and os.access(candidate, os.X_OK):
                    return str(candidate)
    raise RuntimeError('bitcoind executable unavailable')


class Core:
    def __init__(self, datadir):
        self.cookie = Path(datadir, 'regtest', '.cookie')
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            self.port = probe.getsockname()[1]
        args = [bitcoind_binary(), '-regtest', '-datadir=' + datadir, '-server=1',
                '-rpcport=' + str(self.port), '-listen=0', '-connect=0', '-listenonion=0',
                '-dnsseed=0', '-discover=0', '-disablewallet', '-printtoconsole=0']
        self.process = subprocess.Popen(args)

    def rpc(self, method, *params):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=120)
        try:
            body = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': params})
            conn.request('POST', '/', body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            result = json.loads(conn.getresponse().read())
        finally:
            conn.close()
        if result['error']:
            raise RuntimeError(f"{method}: {result['error']}")
        return result['result']

    def ready(self):
        deadline = time.monotonic() + 60
        while time.monotonic() < deadline:
            require(self.process.poll() is None, 'private bitcoind exited during startup')
            try:
                info = self.rpc('getblockchaininfo')
            except (OSError, RuntimeError, http.client.HTTPException):
                time.sleep(0.15)
                continue
            require(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected fresh regtest')
            return
        raise TimeoutError('private Core RPC startup')

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def run(core):
    key = RegtestKey()
    desc = 'raw(' + key.script.hex() + ')'
    chain = core.rpc('generatetodescriptor', 101, desc)
    coin = core.rpc('getblock', chain[0], 2)['tx'][0]
    source = next(v for v in coin['vout'] if v['scriptPubKey']['hex'] == key.script.hex())
    prev = bytes.fromhex(coin['txid'])[::-1] + source['n'].to_bytes(4, 'little')
    coin_sats = int(round(source['value'] * 100000000))
    piece = (coin_sats - 10000) // COUNT
    funding = signed_tx(key, prev, coin_sats, [output(piece, key.script)] * COUNT)
    funded = core.rpc('generateblock', desc, [funding.hex()])['hash']
    funding_id = bytes.fromhex(core.rpc('getblock', funded, 1)['tx'][1])[::-1]
    txs = []
    signature_lengths = []
    keys = set()
    with oqs.Signature(SCHEME) as verifier:
        for i in range(COUNT):
            prev = funding_id + i.to_bytes(4, 'little')
            dest = output(piece - 1000, key.script)
            msg = tag('Sitoshi/regtest/FalconRelay', prev + dest)
            with oqs.Signature(SCHEME) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(msg)
            require(len(pk) == PK_LEN and len(sig) == SIG_LEN, 'liboqs fixture sizes')
            require(verifier.verify(msg, sig, pk), 'Falcon verification')
            require(not verifier.verify(sha(msg), sig, pk), 'Falcon message binding')
            keys.add(pk)
            signature_lengths.append(len(sig.rstrip(b'\x00')))
            txs.append(signed_tx(key, prev, piece, [dest], MARK + pk + sig))
    require(len(keys) == COUNT, 'expected independently keyed disclosures')
    block_hash = core.rpc('generateblock', desc, [tx.hex() for tx in txs])['hash']
    block_id = bytes.fromhex(block_hash)[::-1]
    raw = bytes.fromhex(core.rpc('getblock', block_hash, 0))
    decoded = core.rpc('getblock', block_hash, 2)
    cb, *spends = decoded['tx']
    require([tx['hash'] for tx in spends] == [double(tx)[::-1].hex() for tx in txs], 'Core wtxids')
    coinbase = bytes.fromhex(core.rpc('getrawtransaction', cb['txid'], False, block_hash))
    reserved = bytes.fromhex(cb['vin'][0]['txinwitness'][0])
    require(len(reserved) == 32, 'coinbase witness reserved value')
    commitment = double(merkle([bytes(32)] + [double(tx) for tx in txs]) + reserved)
    commits = [bytes.fromhex(v['scriptPubKey']['hex']) for v in cb['vout']]
    commits = [s[6:38] for s in commits if len(s) >= 38 and s.startswith(bytes.fromhex('6a24aa21a9ed'))]
    require(commits and commits[-1] == commitment, 'BIP141 witness commitment')
    # Deterministic miss selection within this real block. A response returns
    # the selected transactions in block order, just as a receiver requests them.
    order = sorted(range(COUNT), key=lambda i: sha(block_id + i.to_bytes(4, 'little')))
    rows = []
    for count in (0, 1, 16, 64, 252, 253, COUNT):
        indices = sorted(order[:count])
        missing = [txs[i] for i in indices]
        if count:
            stock = block_id + cs(count) + b''.join(missing)
            compact = encode_response(block_id, missing)
            received = restore_response(compact, block_id, count)
            require(received == missing, 'independent decoder mismatch')
            if count == 1:
                for broken in (compact[:-1], compact + b'\x00', b'\x02' + compact[1:]):
                    try:
                        restore_response(broken, block_id, count)
                    except ValueError:
                        continue
                    raise ValueError('accepted invalid response framing')
        else:
            stock, compact, received = b'', b'', []
        wanted = set(indices)
        cached = {i: tx for i, tx in enumerate(txs) if i not in wanted}
        cached.update(zip(indices, received))
        rebuilt = raw[:80] + cs(COUNT + 1) + coinbase + b''.join(cached[i] for i in range(COUNT))
        require(rebuilt == raw and double(rebuilt[:80]) == block_id, 'reconstructed Core block')
        stock_z = len(zlib.compress(stock, 1)) if count else 0
        compact_z = len(zlib.compress(compact, 1)) if count else 0
        expected_delta = sum(SIG_LEN - signature_lengths[i] for i in indices) - int(bool(count))
        require(len(stock) - len(compact) == expected_delta, 'response byte accounting')
        rows.append({'missing': count, 'stock_payload_B': len(stock), 'short_payload_B': len(compact),
                     'saved_B': expected_delta, 'stock_zlib1_B': stock_z, 'short_zlib1_B': compact_z,
                     'saved_after_zlib1_B': stock_z - compact_z, 'reconstructed_block_matches': True})
    return {'status': 'PASS', 'core': core.rpc('getnetworkinfo')['subversion'], 'liboqs': oqs.oqs_version(),
            'python': platform.python_version(), 'zlib': zlib.ZLIB_RUNTIME_VERSION, 'scheme': SCHEME,
            'block_hash': block_hash, 'raw_block_sha256': sha(raw).hex(), 'raw_block_B': len(raw),
            'core_block_WU': decoded['weight'], 'witness_commitment': commitment.hex(),
            'independent_falcon_keys': len(keys), 'verified_core_wtxids': len(spends),
            'short_signature_lengths_B_in_block_order': signature_lengths, 'rows': rows,
            'scope': 'Offline BIP152 v2 response serialization for mined Taproot annex fixtures. One Schnorr funding key, independent disclosed Falcon keys, uniform transaction shape. Miss counts are controlled inputs. zlib level 1 is a comparison codec. Core validates Schnorr and the annex commitment. liboqs validates the Falcon digest.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-falcon-relay-') as datadir:
        core = Core(datadir)
        try:
            core.ready()
            data = run(core)
        finally:
            core.close()
    RESULT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=RESULT.parent, delete=False, encoding='utf-8') as out:
        tmp = Path(out.name)
        json.dump(data, out, indent=2)
        out.write('\n')
    try:
        os.replace(tmp, RESULT)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': data['status'], 'dataset': str(RESULT), 'core': data['core'],
                      'verified_core_wtxids': data['verified_core_wtxids'], 'rows': data['rows']}))


if __name__ == '__main__':
    main()

"""Measure SLH-DSA relay bytes for missing transactions in a mined regtest block.

The stock comparator serializes the BIP152 version-2 blocktxn payload. The two
experimental payload types use the same block hash, count and transaction order.
A sender can select stock blocktxn when it is smaller. Payload lengths exclude
transport envelopes and the identical request. There is no P2P negotiation test.

The homogeneous fixture uses a private regtest witness-v2 output committing to
SHA256(pk). Core checks the block and its witness commitment. liboqs separately
checks a fixture digest binding the stripped spend, previous amount and script.
These fixtures do not implement the SIT-BIP-0002 script interpreter or sighash.
"""
import base64
import hashlib
import io
import json
import os
import platform
import random
import shutil
import socket
import struct
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from concurrent.futures import ProcessPoolExecutor
from decimal import Decimal
from importlib import metadata
from pathlib import Path

import oqs


COUNT, WALLETS = 256, 8
SIG, NODE, HEIGHT, WOTS = 7856, 16, 9, 560
FIELD = WOTS + NODE * HEIGHT
WHOLE = 0x8000
VERSION = struct.pack('<I', 2)
LOCK = bytes(4)
MARKER = b'\x00\x01'
PAYOUT = b'\x00\x20' + hashlib.sha256(b'\x51').digest()
VALUE, FEE = 100000, 1000
SEED = 2068
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/slh128s_compact_block_missing_payments.json'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def txhash(data):
    return sha(sha(data))[::-1].hex()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def vector(data):
    return compact(len(data)) + data


def body(prev, index, outputs):
    inp = prev + struct.pack('<I', index) + b'\x00' + b'\xff' * 4
    outs = b''.join(struct.pack('<Q', value) + vector(script) for value, script in outputs)
    return b'\x01' + inp + compact(len(outputs)) + outs


def stripped(parts):
    return VERSION + parts + LOCK


def witnessed(parts, items):
    return VERSION + MARKER + parts + compact(len(items)) + b''.join(map(vector, items)) + LOCK


# Every child has one fixed-width input and one 34-byte output script. The
# experimental reader uses the fixture grammar alone to locate the top field.
PREFIX = len(VERSION + MARKER + body(bytes(32), 0, [(0, PAYOUT)]) + b'\x02' + compact(SIG)) + SIG - FIELD
TAIL = 1 + 32 + len(LOCK)


def field(raw):
    check(len(raw) == PREFIX + FIELD + TAIL, 'unexpected carrier length')
    return raw[PREFIX:PREFIX + FIELD]


def nodes(top):
    return tuple(top[i:i + NODE] for i in range(WOTS, FIELD, NODE))


def algorithm():
    for name in oqs.get_enabled_sig_mechanisms():
        key = ''.join(c for c in name.lower() if c.isalnum())
        if key in ('slhdsasha2128s', 'slhdsapuresha2128s'):
            return name
    raise RuntimeError('liboqs pure SLH-DSA-SHA2-128s is required')


def sign_wallet(job):
    alg, secret, public, requests = job
    with oqs.Signature(alg, secret_key=secret) as signer:
        result = []
        for pos, digest in requests:
            signature = signer.sign(digest)
            check(len(signature) == SIG and signer.verify(digest, signature, public), 'stock signature')
            result.append((pos, signature))
        return result


class Core:
    def __init__(self, directory):
        self.directory = Path(directory)
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        self.url = f'http://127.0.0.1:{port}/'
        binary = shutil.which('bitcoind')
        check(binary, 'bitcoind missing from PATH')
        self.proc = subprocess.Popen([binary, '-regtest', f'-datadir={directory}', f'-rpcport={port}', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-listen=0', '-networkactive=0', '-server=1', '-printtoconsole=0'], stdin=subprocess.DEVNULL)

    def rpc(self, method, *params):
        cookie = (self.directory / 'regtest/.cookie').read_bytes().strip()
        data = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        req = urllib.request.Request(self.url, data, {'Authorization': 'Basic ' + base64.b64encode(cookie).decode(), 'Content-Type': 'application/json'})
        try:
            with urllib.request.urlopen(req, timeout=45) as response:
                answer = json.load(response)
        except urllib.error.HTTPError as error:
            raise RuntimeError(f'{method}: {error.read(2048).decode(errors="replace")}') from error
        check(answer.get('error') is None, str(answer.get('error')))
        return answer['result']

    def ready(self):
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline and self.proc.poll() is None:
            try:
                info = self.rpc('getblockchaininfo')
            except (OSError, RuntimeError):
                time.sleep(0.15)
                continue
            check(info['chain'] == 'regtest', 'private regtest required')
            return
        raise RuntimeError('private regtest daemon did not start')

    def close(self):
        if self.proc.poll() is None:
            try:
                self.rpc('stop')
            except (OSError, RuntimeError):
                self.proc.terminate()
            try:
                self.proc.wait(timeout=15)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait()


def mine_corpus(core, alg):
    public, secrets = [], []
    for _ in range(WALLETS):
        with oqs.Signature(alg) as signer:
            public.append(signer.generate_keypair())
            secrets.append(signer.export_secret_key())
    check(len(set(public)) == WALLETS and all(len(p) == 32 for p in public), 'wallet key panel')
    scripts = [b'\x52\x20' + sha(pk) for pk in public]
    address = core.rpc('decodescript', PAYOUT.hex())['address']
    first = core.rpc('generatetoaddress', 101, address)[0]
    coinbase = core.rpc('getblock', first, 2)['tx'][0]
    coin = next(v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == PAYOUT.hex())
    sats = int(Decimal(str(coin['value'])) * 100000000)
    funding_outputs = [(VALUE, scripts[i % WALLETS]) for i in range(COUNT)]
    change = sats - COUNT * VALUE - FEE
    check(change > 0, 'funding change')
    funding = body(bytes.fromhex(coinbase['txid'])[::-1], coin['n'], funding_outputs + [(change, PAYOUT)])
    core.rpc('generateblock', address, [witnessed(funding, [b'\x51']).hex()])
    prev = bytes.fromhex(txhash(stripped(funding)))[::-1]
    parts = [body(prev, i, [(VALUE - FEE, PAYOUT)]) for i in range(COUNT)]
    digests = [sha(b'Sitoshi/regtest/SLH-relay/v1\x00' + stripped(p) + struct.pack('<Q', VALUE) + vector(scripts[i % WALLETS])) for i, p in enumerate(parts)]
    jobs = [(alg, secrets[w], public[w], [(i, digests[i]) for i in range(w, COUNT, WALLETS)]) for w in range(WALLETS)]
    with ProcessPoolExecutor(max_workers=min(WALLETS, len(os.sched_getaffinity(0)))) as pool:
        signatures = dict(item for batch in pool.map(sign_wallet, jobs) for item in batch)
    raw = [witnessed(parts[i], [signatures[i], public[i % WALLETS]]) for i in range(COUNT)]
    mined = core.rpc('generateblock', address, [tx.hex() for tx in raw])['hash']
    block = core.rpc('getblock', mined, 2)
    check(len(block['tx']) == COUNT + 1 and block['weight'] <= 4000000, 'block shape or weight')
    for i, tx in enumerate(block['tx'][1:]):
        check(tx['hash'] == txhash(raw[i]) and tx['txid'] == txhash(stripped(parts[i])), 'mined identity or order')
        check(field(raw[i]) == signatures[i][-FIELD:], 'field location')
    with oqs.Signature(alg) as verifier:
        for w in range(WALLETS):
            check(not verifier.verify(digests[w + WALLETS], signatures[w], public[w]), 'changed payment accepted')
    return raw, bytes.fromhex(mined)[::-1], block['weight']


def encode(raw, missing, known, header):
    whole = {}
    by_height = [{} for _ in range(HEIGHT)]

    def index(pos, top):
        whole.setdefault(top, pos)
        for lookup, node in zip(by_height, nodes(top)):
            lookup.setdefault(node, pos)

    for pos, top in known.items():
        index(pos, top)
    out = bytearray(header)
    counts = {'whole': 0, 'node': 0, 'literal_node': 0}
    for pos in missing:
        tx = raw[pos]
        top = field(tx)
        out.extend(tx[:PREFIX])
        if top in whole:
            out.extend(struct.pack('<HH', WHOLE, whole[top]))
            counts['whole'] += 1
        else:
            auth = nodes(top)
            mask = sum(1 << h for h, node in enumerate(auth) if node in by_height[h])
            out.extend(struct.pack('<H', mask) + top[:WOTS])
            for h, node in enumerate(auth):
                if mask & (1 << h):
                    out.extend(struct.pack('<H', by_height[h][node]))
                    counts['node'] += 1
                else:
                    out.extend(node)
                    counts['literal_node'] += 1
        out.extend(tx[-TAIL:])
        index(pos, top)
    return bytes(out), counts


def decode(payload, missing, known, header):
    stream = io.BytesIO(payload)
    available = dict(known)

    def take(n):
        data = stream.read(n)
        check(len(data) == n, 'short response')
        return data

    def word():
        return int.from_bytes(take(2), 'little')

    def referenced():
        idx = word()
        check(idx in available, 'reference outside receiver context')
        return available[idx]

    check(take(len(header)) == header, 'response header')
    result = []
    for pos in missing:
        prefix = take(PREFIX)
        mask = word()
        if mask == WHOLE:
            top = referenced()
        else:
            check(mask < 1 << HEIGHT, 'unknown reference mask')
            top = bytearray(take(WOTS))
            for h in range(HEIGHT):
                if mask & (1 << h):
                    offset = WOTS + h * NODE
                    top.extend(referenced()[offset:offset + NODE])
                else:
                    top.extend(take(NODE))
            top = bytes(top)
        tail = take(TAIL)
        result.append(prefix + top + tail)
        available[pos] = top
    check(stream.read(1) == b'', 'trailing bytes')
    return result


def codec_selftest():
    a = bytes(PREFIX) + bytes(FIELD) + bytes(TAIL)
    b = bytearray(a)
    b[PREFIX] = 1
    b[PREFIX + WOTS] = 1
    corpus = [a, bytes(b), a]
    for missing, known in [([0, 1, 2], {}), ([1, 2], {0: field(a)})]:
        payload, counts = encode(corpus, missing, known, b'H')
        check(counts['whole'] == 1 and counts['node'] == HEIGHT - 1, 'whole and partial reference coverage')
        check(decode(payload, missing, known, b'H') == [corpus[i] for i in missing], 'codec fixture')
        try:
            decode(payload[:-1], missing, known, b'H')
        except ValueError:
            pass
        else:
            raise ValueError('truncation accepted')


def measure(raw, block_hash):
    shuffled = list(range(COUNT))
    random.Random(SEED).shuffle(shuffled)
    clustered = sorted(range(COUNT), key=lambda i: (i % WALLETS, i))
    seen, rows = {}, []
    for pattern, order in [('uniform', shuffled), ('wallet_clustered', clustered)]:
        for n in (1, 4, 16, 64, 128, 256):
            missing = tuple(sorted(order[:n]))
            if missing in seen:
                rows[seen[missing]]['patterns'].append(pattern)
                continue
            seen[missing] = len(rows)
            missing_set = set(missing)
            known = {i: field(tx) for i, tx in enumerate(raw) if i not in missing_set}
            header = block_hash + compact(n)
            expected = [raw[i] for i in missing]
            stock = header + b''.join(expected)
            row = {'patterns': [pattern], 'missing': n, 'known': COUNT - n, 'missing_payment_indices_zero_based': missing, 'stock_payload_bytes': len(stock)}
            for arm, cache in [('response_only', {}), ('mempool_assisted', known)]:
                payload, counts = encode(raw, missing, cache, header)
                restored = decode(payload, missing, cache, header)
                check(restored == expected, 'restored transactions differ from mined bytes')
                check(n == counts['whole'] + (counts['node'] + counts['literal_node']) // HEIGHT, 'reference accounting')
                saved = counts['whole'] * (FIELD - 4) + counts['node'] * (NODE - 2) - 2 * (n - counts['whole'])
                check(len(stock) - len(payload) == saved, 'independent wire accounting')
                row[arm] = dict(counts, payload_bytes=len(payload), selected_payload_bytes=min(len(payload), len(stock)), saved_with_stock_fallback=max(0, saved), reconstructed_wtxids=len(restored))
            if n == COUNT:
                check(row['response_only'] == row['mempool_assisted'], 'empty mempool contexts must agree')
            rows.append(row)
    return rows


def main():
    codec_selftest()
    alg = algorithm()
    with tempfile.TemporaryDirectory(prefix='sitoshi-slh-relay-') as directory:
        core = Core(directory)
        try:
            core.ready()
            core_version = core.rpc('getnetworkinfo')['subversion']
            raw, block_hash, weight = mine_corpus(core, alg)
        finally:
            core.close()
    rows = measure(raw, block_hash)
    report = {'status': 'PASS', 'algorithm': alg, 'bitcoin_core': core_version, 'machine': platform.machine(), 'liboqs': str(oqs.oqs_version()) if hasattr(oqs, 'oqs_version') and callable(oqs.oqs_version) else str(getattr(oqs, 'oqs_version', 'unknown')), 'python_binding': metadata.version('liboqs-python'), 'wallets': WALLETS, 'verified_payments': COUNT, 'shuffle_seed': SEED, 'block_hash': block_hash[::-1].hex(), 'mined_fixture_block_wu': weight, 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'scope': 'Serialized response payloads for one fresh randomized corpus. Correct mempool matches and negotiated message types assumed. Stock fallback uses the existing blocktxn message. The measured block contains witness-v2 regtest carriers. No P2P timing, consensus weight reduction or aggregate proof is inferred.', 'rows': rows}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, mode='w', encoding='utf-8', delete=False) as out:
        json.dump(report, out, indent=2, allow_nan=False)
        out.write('\n')
        temporary = out.name
    os.replace(temporary, DATASET)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': sha(DATASET.read_bytes()).hex(), 'columns': ['patterns', 'missing', 'stock_bytes', 'response_only_saved', 'mempool_assisted_saved'], 'rows': [[r['patterns'], r['missing'], r['stock_payload_bytes'], r['response_only']['saved_with_stock_fallback'], r['mempool_assisted']['saved_with_stock_fallback']] for r in rows]}))


if __name__ == '__main__':
    main()

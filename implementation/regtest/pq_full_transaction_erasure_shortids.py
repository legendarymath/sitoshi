"""Measure complete-transaction repair for the T2314 payment mix on private regtest.

Stock Core mines an unknown-witness-version carrier. liboqs checks the benchmark's
payment authorizations separately. The alternative relay is a wire serialization
experiment. No custom message is sent to Core. All sizes include Bitcoin v1 frames.
"""
import base64
import hashlib
import itertools
import json
import os
import platform
import random
import shutil
import socket
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from collections import Counter, defaultdict
from contextlib import contextmanager
from pathlib import Path

import oqs


Q31 = 'QRUOV-1q31L3-aes'
Q127 = 'QRUOV-1q127L3-aes'
MAYO = 'MAYO-2'
MAGIC = bytes.fromhex('fabfb5da')
MASK = (1 << 64) - 1
DEST = Path(__file__).resolve().parents[2] / 'benchmarks/pq_full_transaction_erasure_shortids.json'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def le(value, size):
    return value.to_bytes(size, 'little')


def sha(data):
    return hashlib.sha256(data).digest()


def h256(data):
    return sha(sha(data))


def cs(value):
    if value < 253:
        return bytes([value])
    for prefix, width in ((253, 2), (254, 4), (255, 8)):
        if value < 1 << (width * 8):
            return bytes([prefix]) + le(value, width)
    raise ValueError('CompactSize overflow')


def vector(data):
    return cs(len(data)) + data


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, count):
        end = self.pos + count
        check(end <= len(self.data), 'truncated field')
        result = self.data[self.pos:end]
        self.pos = end
        return result

    def size(self):
        tag = self.take(1)[0]
        if tag < 253:
            return tag
        width = {253: 2, 254: 4, 255: 8}[tag]
        value = int.from_bytes(self.take(width), 'little')
        check(cs(value)[0] == tag, 'noncanonical CompactSize')
        return value

    def blob(self):
        return self.take(self.size())

    def done(self):
        check(self.pos == len(self.data), 'trailing data')


def read_tx(reader):
    start = reader.pos
    version = reader.take(4)
    witness = reader.data[reader.pos:reader.pos + 2] == bytes([0, 1])
    if witness:
        reader.take(2)
    body = reader.pos
    n_inputs = reader.size()
    check(n_inputs > 0, 'empty input vector')
    for _ in range(n_inputs):
        reader.take(36)
        reader.blob()
        reader.take(4)
    outputs = []
    for _ in range(reader.size()):
        reader.take(8)
        outputs.append(reader.blob())
    end_outputs = reader.pos
    stacks = []
    if witness:
        for _ in range(n_inputs):
            stacks.append([reader.blob() for _ in range(reader.size())])
    locktime = reader.take(4)
    bare = version + reader.data[body:end_outputs] + locktime
    return reader.data[start:reader.pos], bare, outputs, stacks


def merkle(hashes):
    while len(hashes) > 1:
        if len(hashes) % 2:
            hashes = hashes + [hashes[-1]]
        hashes = [h256(hashes[i] + hashes[i + 1]) for i in range(0, len(hashes), 2)]
    return hashes[0]


def checked_block(header, txs):
    stripped = []
    commitment = reserved = None
    for index, tx in enumerate(txs):
        reader = Reader(tx)
        _, bare, outputs, stacks = read_tx(reader)
        reader.done()
        stripped.append(bare)
        if index == 0:
            candidates = [out[6:38] for out in outputs if len(out) >= 38 and out.startswith(bytes.fromhex('6a24aa21a9ed'))]
            check(candidates and len(stacks) == 1 and len(stacks[0]) == 1, 'coinbase commitment data')
            commitment, reserved = candidates[-1], stacks[0][0]
    check(merkle([h256(tx) for tx in stripped]) == header[36:68], 'txid Merkle root')
    witness_root = merkle([bytes(32)] + [h256(tx) for tx in txs[1:]])
    check(len(reserved) == 32 and h256(witness_root + reserved) == commitment, 'witness commitment')
    prefix = header + cs(len(txs))
    raw = prefix + b''.join(txs)
    weight = len(raw) + 3 * (len(prefix) + sum(map(len, stripped)))
    return raw, weight


def rot(x, n):
    return ((x << n) | (x >> (64 - n))) & MASK


def sipround(v):
    a, b, c, d = v
    a = (a + b) & MASK
    b = rot(b, 13) ^ a
    a = rot(a, 32)
    c = (c + d) & MASK
    d = rot(d, 16) ^ c
    a = (a + d) & MASK
    d = rot(d, 21) ^ a
    c = (c + b) & MASK
    return a, rot(b, 17) ^ c, rot(c, 32), d


def siphash(key, msg):
    k0 = int.from_bytes(key[:8], 'little')
    k1 = int.from_bytes(key[8:], 'little')
    a, b, c, d = (k0 ^ 0x736f6d6570736575, k1 ^ 0x646f72616e646f6d, k0 ^ 0x6c7967656e657261, k1 ^ 0x7465646279746573)
    end = len(msg) // 8 * 8
    words = [int.from_bytes(msg[i:i + 8], 'little') for i in range(0, end, 8)]
    words.append(((len(msg) & 255) << 56) | int.from_bytes(msg[end:], 'little'))
    for word in words:
        a, b, c, d = sipround(sipround((a, b, c, d ^ word)))
        a ^= word
    c ^= 255
    for _ in range(4):
        a, b, c, d = sipround((a, b, c, d))
    return a ^ b ^ c ^ d


def short_id(key, tx, width):
    return le(siphash(key, h256(tx)), 8)[:width]


def frame(command, payload):
    return MAGIC + command.encode('ascii').ljust(12, bytes(1)) + le(len(payload), 4) + h256(payload)[:4] + payload


def payload(wire, command):
    check(len(wire) >= 24 and wire[:4] == MAGIC, 'network frame')
    check(wire[4:16].rstrip(bytes(1)) == command.encode('ascii'), 'frame command')
    body = wire[24:]
    check(len(body) == int.from_bytes(wire[16:20], 'little') and h256(body)[:4] == wire[20:24], 'frame integrity')
    return Reader(body)


def gf_mul(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        a <<= 1
        if a & 256:
            a ^= 0x11d
        b >>= 1
    return product


MUL = [bytes(gf_mul(a, b) for b in range(256)) for a in range(256)]
INV = [0] + [row.index(1) for row in MUL[1:]]


def integer(data):
    return int.from_bytes(data, 'little')


def rows(records, second_size):
    first = second = 0
    for slot, record in records:
        first ^= integer(record)
        second ^= integer(record[:second_size].translate(MUL[slot]))
    return first, second


def sidecar(blockhash, txs):
    sizes = sorted(map(len, txs), reverse=True)
    longest = next(i for i, tx in enumerate(txs) if len(tx) == sizes[0])
    a, b = rows(enumerate(txs), sizes[1])
    return frame('siterase', blockhash + cs(longest) + vector(le(a, sizes[0])) + vector(le(b, sizes[1])))


def recover(compact, parity, cache):
    reader = payload(compact, 'sitcmpct')
    width = reader.take(1)[0]
    check(width in (4, 5, 6), 'identifier width')
    header, nonce = reader.take(80), reader.take(8)
    key = sha(header + nonce)[:16]
    count = reader.size()
    check(count == 256, 'fixture count')
    ids = [reader.take(width) for _ in range(count)]
    check(reader.size() == 1 and reader.size() == 0, 'prefilled coinbase')
    coinbase = read_tx(reader)[0]
    reader.done()
    buckets = defaultdict(list)
    for tx in cache:
        buckets[short_id(key, tx, width)].append(tx)
    frequency = Counter(ids)
    known = {i: buckets[sid][0] for i, sid in enumerate(ids) if frequency[sid] == 1 and len(buckets[sid]) == 1}
    missing = [i for i in range(count) if i not in known]
    if len(missing) > 2:
        return None
    repair = payload(parity, 'siterase')
    check(repair.take(32) == h256(header), 'repair block association')
    longest = repair.size()
    a, b = repair.blob(), repair.blob()
    repair.done()
    check(longest < count and 0 < len(b) <= len(a) <= 4_000_000, 'row dimensions')
    known_a, known_b = rows(known.items(), len(b))
    remainder = le(integer(a) ^ known_a, len(a))
    weighted = integer(b) ^ known_b
    if len(missing) == 1:
        first = missing[0]
        check(integer(remainder[:len(b)].translate(MUL[first])) == weighted, 'single repair consistency')
        recovered = [remainder]
    elif len(missing) == 2:
        first, second = missing
        numerator = weighted ^ integer(remainder[:len(b)].translate(MUL[second]))
        left = le(numerator, len(b)).translate(MUL[INV[first ^ second]])
        tail = remainder[len(b):] if first == longest else bytes(len(a) - len(b))
        left += tail
        recovered = [left, le(integer(remainder) ^ integer(left), len(a))]
    else:
        check(not any(remainder) and weighted == 0, 'cached parity consistency')
        recovered = []
    for slot, padded in zip(missing, recovered):
        record = Reader(padded)
        tx = read_tx(record)[0]
        check(not any(padded[record.pos:]), 'nonzero transaction padding')
        check(short_id(key, tx, width) == ids[slot], 'recovered transaction identifier')
        known[slot] = tx
    return checked_block(header, [coinbase] + [known[i] for i in range(count)])[0]


@contextmanager
def private_core():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    check(binary, 'bitcoind executable required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-fulltx-') as directory:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-disablewallet=1', '-printtoconsole=0', '-datadir=' + directory, '-rpcport=' + str(port), '-blockmaxweight=4000000']
        node = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cookie = Path(directory) / 'regtest/.cookie'

        def rpc(method, *params):
            data = json.dumps({'jsonrpc': '1.0', 'id': 'fulltx', 'method': method, 'params': params}).encode()
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            req = urllib.request.Request(f'http://127.0.0.1:{port}/', data, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urllib.request.urlopen(req, timeout=180) as response:
                    reply = json.load(response)
            except urllib.error.HTTPError as exc:
                raise RuntimeError(exc.read().decode()[:1500]) from exc
            if reply.get('error'):
                raise RuntimeError(str(reply['error']))
            return reply['result']

        try:
            for _ in range(200):
                check(node.poll() is None, 'private bitcoind exited during startup')
                try:
                    rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    time.sleep(0.1)
            else:
                raise RuntimeError('private Core RPC startup timeout')
            yield rpc
        finally:
            if node.poll() is None:
                try:
                    rpc('stop')
                except (OSError, RuntimeError):
                    node.terminate()
                try:
                    node.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def tx_parts(prevhash, index, outputs):
    txin = prevhash + le(index, 4) + bytes(1) + bytes.fromhex('ffffffff')
    txout = b''.join(le(amount, 8) + vector(script) for amount, script in outputs)
    return cs(1) + txin + cs(len(outputs)) + txout


def mine_fixture(rpc):
    names = [Q31] * 148 + [Q127] + [MAYO] * 107
    random.Random(2314).shuffle(names)
    secret_keys, public_keys, funds = [], [], []
    amount = 100_000
    for suite in names:
        with oqs.Signature(suite) as signer:
            pk = signer.generate_keypair()
            secret_keys.append(signer.export_secret_key())
        public_keys.append(pk)
        funds.append((amount, bytes.fromhex('5220') + sha(vector(suite.encode()) + pk)))
    check(len(set(public_keys)) == 256, 'independent keys')
    descriptor = rpc('getdescriptorinfo', 'raw(51)')['descriptor']
    first_block = rpc('generatetodescriptor', 101, descriptor)[0]
    coinbase = rpc('getblock', first_block, 1)['tx'][0]
    version, locktime = le(2, 4), bytes(4)
    # Return excess to a spendable output so funding does not donate the subsidy as a fee.
    initial = rpc('gettxout', coinbase, 0)
    initial_sats = round(initial['value'] * 100_000_000)
    change = initial_sats - amount * len(funds) - 1000
    check(change > 0, 'funding value')
    funding = version + tx_parts(bytes.fromhex(coinbase)[::-1], 0, funds + [(change, bytes([81]))]) + locktime
    rpc('generateblock', descriptor, [funding.hex()])
    funding_hash = h256(funding)
    tag = sha(b'Sitoshi/full-transaction-relay/payment/v1')
    fixtures = {}
    for i, (suite, pk, sk) in enumerate(zip(names, public_keys, secret_keys)):
        dest_script = bytes.fromhex('0020') + sha(b'regtest destination' + le(i, 4))
        body = tx_parts(funding_hash, i, [(amount - 1000, dest_script)])
        bare = version + body + locktime
        digest = sha(tag + tag + le(amount, 8) + vector(funds[i][1]) + bare)
        with oqs.Signature(suite, secret_key=sk) as signer:
            sig = signer.sign(digest)
        with oqs.Signature(suite) as verifier:
            check(verifier.verify(digest, sig, pk), 'fixture authorization ' + str(i))
        raw = version + bytes([0, 1]) + body + cs(2) + vector(pk) + vector(sig) + locktime
        fixtures[raw] = suite
    block_id = rpc('generateblock', descriptor, [tx.hex() for tx in fixtures])['hash']
    block = bytes.fromhex(rpc('getblock', block_id, 0))
    source = Reader(block)
    header = source.take(80)
    check(h256(header)[::-1].hex() == block_id, 'mined header identity')
    txs = [read_tx(source)[0] for _ in range(source.size())]
    source.done()
    check(len(txs) == 257 and set(txs[1:]) == set(fixtures), 'mined payment set')
    reserialized, weight = checked_block(header, txs)
    check(reserialized == block and weight == rpc('getblock', block_id, 1)['weight'] <= 4_000_000, 'Core block weight')
    return header, txs, [fixtures[tx] for tx in txs[1:]], block, weight


def stock_repair(blockhash, payments, missing):
    if not missing:
        return 0
    prev = -1
    indexes = bytearray()
    for slot in missing:
        index = slot + 1
        indexes.extend(cs(index - prev - 1))
        prev = index
    request = frame('getblocktxn', blockhash + cs(len(missing)) + indexes)
    reply = frame('blocktxn', blockhash + cs(len(missing)) + b''.join(payments[i] for i in missing))
    return len(request) + len(reply)


def run():
    check(siphash(bytes(range(16)), b'') == 0x726fdb47dd0e0e31, 'SipHash empty vector')
    check(siphash(bytes(range(16)), bytes(range(15))) == 0xa129ca6149be45e5, 'SipHash tail vector')
    check(siphash(bytes(range(16)), bytes(range(32))) == 0x7127512f72f27cce, 'SipHash wtxid-length vector')
    with private_core() as rpc:
        core = rpc('getnetworkinfo')['subversion']
        header, all_txs, names, block, weight = mine_fixture(rpc)
    payments = all_txs[1:]
    coinbase = all_txs[0]
    blockhash = h256(header)
    parity = sidecar(blockhash, payments)
    # Choose an intra-block-unambiguous nonce once, then use it for every width.
    for trial in range(1024):
        nonce = le(trial, 8)
        key = sha(header + nonce)[:16]
        hashes = [short_id(key, tx, 6) for tx in payments]
        if len({sid[:4] for sid in hashes}) == len(hashes):
            break
    else:
        raise RuntimeError('no intra-block-unambiguous fixture nonce')
    prefilled = cs(1) + cs(0) + coinbase

    def compact_body(width):
        return header + nonce + cs(len(payments)) + b''.join(sid[:width] for sid in hashes) + prefilled

    getdata = frame('getdata', cs(1) + le(4, 4) + blockhash)
    stock = frame('cmpctblock', compact_body(6))
    base = len(getdata) + len(stock)
    representatives = set([0, 255])
    for suite in (Q31, Q127, MAYO):
        positions = [i for i, name in enumerate(names) if name == suite]
        representatives.update((positions[0], positions[-1]))
    slots = sorted(representatives)
    cases = [()] + [(i,) for i in slots] + list(itertools.combinations(slots, 2))
    stock_cases = [{'missing': list(m), 'total_B': base + stock_repair(blockhash, payments, m)} for m in cases]
    # Charge the private protocol explicitly for requesting its response and width.
    # Both response frames are prepaid even for a receiver with a full cache.
    panels = []
    for width in (4, 5, 6):
        request = frame('sitgetcmpct', bytes([width]) + blockhash)
        compact = frame('sitcmpct', bytes([width]) + compact_body(width))
        for missing in cases:
            cache = [tx for i, tx in enumerate(payments) if i not in missing]
            check(recover(compact, parity, cache) == block, f'full block equality width={width} missing={missing}')
        check(recover(compact, parity, payments[3:]) is None, 'three misses must request fallback')
        total = len(request) + len(compact) + len(parity)
        panels.append({'short_id_B': width, 'request_B': len(request), 'compact_frame_B': len(compact), 'repair_frame_B': len(parity), 'total_B': total, 'margin_to_50000_B': 50_000 - total, 'fits': total <= 50_000, 'exact_block_reconstructions': len(cases), 'three_miss_fallback_required': True})
    check(panels[1]['total_B'] - panels[0]['total_B'] == len(payments) == panels[2]['total_B'] - panels[1]['total_B'], 'serialized width deltas')
    lengths = {suite: sorted({len(tx) for tx, name in zip(payments, names) if name == suite}) for suite in (Q31, Q127, MAYO)}
    return {'status': 'PASS', 'bitcoin_core': core, 'liboqs': oqs.oqs_version(), 'python': platform.python_version(), 'block_hash': blockhash[::-1].hex(), 'block_weight_WU': weight, 'block_B': len(block), 'payment_counts': dict(Counter(names)), 'full_transaction_sizes_B': lengths, 'compact_nonce': trial, 'stock_request_B': len(getdata), 'stock_compact_frame_B': len(stock), 'stock_cases': stock_cases, 'panels': panels, 'scope': 'Private Core mined unknown-v2 witness carriers. Authorizations use a benchmark-specific digest checked by liboqs. Both stock and experimental wire sizes are local serializations after negotiation. One flight means both response frames can follow the initial request without a receiver miss report. Cache contains genuine fixture transactions only. External mempool collisions, packet loss, fallback transfer cost and peer latency are unmeasured. QRUOV-q31-AES has no E4 price.'}


def main():
    result = run()
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent, suffix='.tmp', delete=False) as output:
        temporary = Path(output.name)
        try:
            json.dump(result, output, indent=2, allow_nan=False)
            output.write('\n')
        except BaseException:
            output.close()
            temporary.unlink(missing_ok=True)
            raise
    try:
        os.replace(temporary, DEST)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'status': result['status'], 'dataset': 'benchmarks/' + DEST.name, 'block_weight_WU': result['block_weight_WU'], 'stock_full_cache_B': result['stock_cases'][0]['total_B'], 'panels': result['panels']}))


if __name__ == '__main__':
    main()

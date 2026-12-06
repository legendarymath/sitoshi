"""Measure BIP152 v2 application-wire bytes for independent first-spend fixtures.

Stock regtest checks the block and transports the full witness. A separate liboqs
check enforces the experimental payment authorization. Witness v2 is an opaque
carrier here. The experiment makes no PQ activation or CPU-pricing claim.
"""
import base64
import hashlib
import http.client
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from collections import Counter
from contextlib import contextmanager
from itertools import combinations

import oqs

BUDGET = 50_000
LIMIT = 4_000_000
MAGIC = bytes.fromhex('fabfb5da')
MASK = (1 << 64) - 1
GEOMETRY = 'QRUOV-1q31L3-aes'
NAMED = 'QRUOV-1q127L3-aes'
FALCON = 'Falcon-padded-512'
ML = 'ML-DSA-44'
MAYO = 'MAYO-2'
ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks' / 'pq_compact_block_explicit_qruov.json'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def dsha(data):
    return sha(sha(data))


def u32(n):
    return struct.pack('<I', n)


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + u32(n)


def vec(data):
    return cs(len(data)) + data


def output(value, script):
    return struct.pack('<Q', value) + vec(script)


def transaction(prev, index, script_sig, outputs, witness=()):
    vin = b'\x01' + prev + u32(index) + vec(script_sig) + b'\xff' * 4
    body = vin + cs(len(outputs)) + b''.join(outputs)
    base = u32(2) + body + u32(0)
    if not witness:
        return base, base
    stack = cs(len(witness)) + b''.join(vec(x) for x in witness)
    return base, u32(2) + b'\x00\x01' + body + stack + u32(0)


def miner_destination():
    redeem = b'\x51'
    h = hashlib.new('ripemd160', sha(redeem)).digest()
    payload = b'\xc4' + h
    number = int.from_bytes(payload + dsha(payload)[:4], 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    address = ''
    while number:
        number, digit = divmod(number, 58)
        address = alphabet[digit] + address
    return address, b'\xa9\x14' + h + b'\x87'


@contextmanager
def node():
    exe = shutil.which('bitcoind')
    check(exe, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-cmpct-') as datadir:
        with socket.socket() as a, socket.socket() as b:
            a.bind(('127.0.0.1', 0))
            b.bind(('127.0.0.1', 0))
            peer_port, rpc_port = a.getsockname()[1], b.getsockname()[1]
        cookie = Path(datadir) / 'regtest' / '.cookie'
        args = [exe, '-regtest', '-datadir=' + datadir, '-server=1', '-listen=1', '-connect=0', '-dnsseed=0', '-discover=0', '-listenonion=0', '-disablewallet', '-bind=127.0.0.1:' + str(peer_port), '-rpcport=' + str(rpc_port), '-printtoconsole=0']
        proc = subprocess.Popen(args)

        def rpc(method, *params):
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            conn = http.client.HTTPConnection('127.0.0.1', rpc_port, timeout=90)
            try:
                conn.request('POST', '/', json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}), {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
                reply = json.loads(conn.getresponse().read())
                if reply['error']:
                    raise RuntimeError(str(reply['error']))
                return reply['result']
            finally:
                conn.close()

        try:
            deadline = time.monotonic() + 40
            while True:
                check(proc.poll() is None, 'isolated bitcoind exited during startup')
                try:
                    rpc('getblockcount')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() > deadline:
                        raise
                    time.sleep(0.1)
            yield rpc, peer_port
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                except (OSError, RuntimeError):
                    proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def rot(x, n):
    return ((x << n) | (x >> (64 - n))) & MASK


def siphash(key, msg):
    k0, k1 = struct.unpack('<QQ', key)
    a, b = k0 ^ 0x736f6d6570736575, k1 ^ 0x646f72616e646f6d
    c, d = k0 ^ 0x6c7967656e657261, k1 ^ 0x7465646279746573

    def rounds(a, b, c, d, count):
        for _ in range(count):
            a = (a + b) & MASK
            b = rot(b, 13) ^ a
            a = rot(a, 32)
            c = (c + d) & MASK
            d = rot(d, 16) ^ c
            a = (a + d) & MASK
            d = rot(d, 21) ^ a
            c = (c + b) & MASK
            b = rot(b, 17) ^ c
            c = rot(c, 32)
        return a, b, c, d

    end = len(msg) - len(msg) % 8
    words = [int.from_bytes(msg[i:i+8], 'little') for i in range(0, end, 8)]
    words.append((len(msg) << 56) | int.from_bytes(msg[end:], 'little'))
    for word in words:
        a, b, c, d = rounds(a, b, c, d ^ word, 2)
        a ^= word
    a, b, c, d = rounds(a, b, c ^ 255, d, 4)
    return a ^ b ^ c ^ d


class Peer:
    def __init__(self, sock):
        self.sock = sock

    def send(self, command, data):
        header = MAGIC + command.encode().ljust(12, b'\0') + u32(len(data)) + dsha(data)[:4]
        self.sock.sendall(header + data)
        return len(header) + len(data)

    def read(self, n):
        data = bytearray()
        while len(data) < n:
            chunk = self.sock.recv(n - len(data))
            check(chunk, 'peer disconnected')
            data.extend(chunk)
        return bytes(data)

    def receive(self, wanted):
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            hdr = self.read(24)
            check(hdr[:4] == MAGIC, 'regtest magic mismatch')
            length = int.from_bytes(hdr[16:20], 'little')
            check(length <= LIMIT, 'oversized peer response')
            data = self.read(length)
            check(dsha(data)[:4] == hdr[20:], 'peer checksum mismatch')
            command = hdr[4:16].rstrip(b'\0').decode()
            if command == wanted:
                return data
            if command == 'ping':
                self.send('pong', data)
            check(command != 'notfound', 'Core could not serve the requested object')
        raise TimeoutError(wanted)

    def handshake(self):
        addr = struct.pack('<Q', 0) + b'\0' * 10 + b'\xff\xff\x7f\x00\x00\x01' + b'\0\0'
        version = struct.pack('<iQq', 70016, 8, int(time.time())) + addr * 2 + secrets.token_bytes(8) + vec(b'/sitoshi-bench/') + u32(0) + b'\x00'
        self.send('version', version)
        remote = self.receive('version')
        check(int.from_bytes(remote[:4], 'little') >= 70016, 'peer version')
        self.send('wtxidrelay', b'')
        self.send('verack', b'')
        self.receive('verack')
        self.send('sendcmpct', b'\x00' + struct.pack('<Q', 2))


def indexes(positions):
    prev = -1
    encoded = bytearray()
    for pos in positions:
        check(pos > prev, 'unordered repair indexes')
        encoded.extend(cs(pos - prev - 1))
        prev = pos
    return bytes(encoded)


def extrema(sizes, maximize):
    # State cost pays actual transaction bytes and differential index bytes.
    # For equal cardinality all remaining message fields have constant length.
    choose = max if maximize else min
    states = {-1: (0, ())}
    for k in range(1, len(sizes) + 1):
        following = {}
        for pos in range(k, len(sizes) + 1):
            cost, prev = choose((cost + len(cs(pos - old - 1)), old) for old, (cost, _) in states.items() if old < pos)
            following[pos] = (cost + sizes[pos - 1], states[prev][1] + (pos,))
        states = following
        yield choose(states.values())


def repair_overhead(k):
    return 2 * (24 + 32 + len(cs(k))) if k else 0


def boundary(sizes, initial, maximize):
    last = ((), initial)
    for k, (cost, positions) in enumerate(extrema(sizes, maximize), 1):
        total = initial + repair_overhead(k) + cost
        if total > BUDGET:
            return [last, (positions, total)]
        last = positions, total
    return [last]


def self_test():
    check(siphash(bytes(range(16)), b'') == 0x726fdb47dd0e0e31, 'SipHash vector')
    check(len(indexes((253, 256))) == 4 and len(indexes((252, 256))) == 2, 'differential index boundary')
    sizes = [21, 8, 13, 21, 34, 8]
    for maximize in (False, True):
        for k, (cost, path) in enumerate(extrema(sizes, maximize), 1):
            exhaustive = [len(indexes(p)) + sum(sizes[i - 1] for i in p) for p in combinations(range(1, 7), k)]
            check(cost == (max if maximize else min)(exhaustive) and len(path) == k, 'extremum mismatch')
    sizes = [100] * 252 + [99] * 4
    check(next(extrema(sizes, False))[0] == 101, 'index bytes change cheapest singleton')


def make_payments(rpc, address, destination, coinbase_block, plan):
    block = rpc('getblock', coinbase_block, 2)
    cb = block['tx'][0]
    check(cb['vout'][0]['scriptPubKey']['hex'] == destination.hex(), 'unexpected funding coinbase')
    amount = 1_000_000
    records = []
    outs = []
    for name in plan:
        with oqs.Signature(name) as key:
            pk = key.generate_keypair()
            sk = key.export_secret_key()
        commitment = sha(vec(name.encode()) + pk)
        script = b'\x52\x20' + commitment
        outs.append(output(amount, script))
        records.append((name, pk, sk))
    check(len(set(outs)) == len(plan), 'duplicate funding commitment')
    # Return coinbase change. The first regtest subsidy epoch pays 50 BTC.
    check(cb['vout'][0]['value'] == 50, 'unexpected coinbase subsidy')
    outs.append(output(5_000_000_000 - amount * len(plan) - 1000, destination))
    funding, _ = transaction(bytes.fromhex(cb['txid'])[::-1], 0, b'\x01\x51', outs)
    fund_id = dsha(funding)
    rpc('generateblock', address, [funding.hex()])
    txs, weights, lengths = [], [], {}
    for i, (name, pk, sk) in enumerate(records):
        spend_outs = [output(amount - 1000, destination)]
        base, _ = transaction(fund_id, i, b'', spend_outs)
        digest = sha(b'Sitoshi/compact-block/fixture/v1\x00' + base + outs[i])
        with oqs.Signature(name, secret_key=sk) as signer:
            sig = signer.sign(digest)
        with oqs.Signature(name) as verifier:
            check(verifier.verify(digest, sig, pk), 'payment verification failed')
            check(not verifier.verify(sha(digest), sig, pk), 'changed digest accepted')
        _, raw = transaction(fund_id, i, b'', spend_outs, [sig, pk])
        txs.append(raw)
        weights.append(3 * len(base) + len(raw))
        lengths.setdefault(name, set()).add((len(pk), len(sig), len(raw)))
    return txs, weights, {name: sorted(values) for name, values in lengths.items()}


def measure(rpc, port, address, txs, weights, row):
    minimum = sum(weights) + 4 * (80 + len(cs(len(txs) + 1)))
    row['block_weight_lower_bound_excluding_coinbase_WU'] = minimum
    if minimum > LIMIT:
        row['outcome'] = 'EXCEEDS_BLOCK_LIMIT_BEFORE_COINBASE'
        return
    block_id = rpc('generateblock', address, [tx.hex() for tx in txs])['hash']
    meta = rpc('getblock', block_id, 1)
    full = bytes.fromhex(rpc('getblock', block_id, 0))
    coinbase = bytes.fromhex(rpc('getrawtransaction', meta['tx'][0], False, block_id))
    count = len(txs) + 1
    header = full[:80]
    block_hash = dsha(header)
    check(block_hash[::-1].hex() == block_id and meta['weight'] <= LIMIT, 'mined block identity or weight')
    check(header + cs(count) + coinbase + b''.join(txs) == full, 'Core block transaction order')
    with socket.create_connection(('127.0.0.1', port), timeout=30) as sock:
        peer = Peer(sock)
        peer.handshake()
        getdata_bytes = peer.send('getdata', cs(1) + u32(4) + block_hash)
        compact = peer.receive('cmpctblock')
        key = sha(compact[:88])[:16]
        shortids = [(siphash(key, dsha(tx)) & ((1 << 48) - 1)).to_bytes(6, 'little') for tx in txs]
        check(len(set(shortids)) == len(txs), 'BIP152 short-ID collision in independently signed corpus')
        expected = header + compact[80:88] + cs(len(txs)) + b''.join(shortids) + b'\x01\x00' + coinbase
        check(expected == compact, 'BIP152 v2 short IDs or prefilled coinbase mismatch')
        initial = getdata_bytes + 24 + len(compact)
        check(initial <= BUDGET, 'initial compact block exceeds budget')
        row.update(block_hash=block_id, core_weight_WU=meta['weight'], serialized_block_B=len(full), getdata_B=getdata_bytes, cmpctblock_B=24 + len(compact), outcomes={})
        sizes = list(map(len, txs))
        for label, maximize in [('any_positions', True), ('best_positions', False)]:
            receipts = []
            for positions, predicted in boundary(sizes, initial, maximize):
                missing = set(positions)
                cache = {sid: raw for i, (sid, raw) in enumerate(zip(shortids, txs), 1) if i not in missing}
                parts = [cache.get(sid) for sid in shortids]
                sent = received = 0
                if positions:
                    prefix = block_hash + cs(len(positions))
                    sent = peer.send('getblocktxn', prefix + indexes(positions))
                    answer = peer.receive('blocktxn')
                    received = len(answer) + 24
                    check(answer.startswith(prefix), 'blocktxn hash or count')
                    offset = len(prefix)
                    for pos in positions:
                        size = sizes[pos - 1]
                        parts[pos - 1] = answer[offset:offset + size]
                        offset += size
                    check(offset == len(answer), 'blocktxn trailing or missing bytes')
                check(header + cs(count) + coinbase + b''.join(parts) == full, 'reconstructed block differs from Core')
                actual = initial + sent + received
                check(actual == predicted, 'measured wire size differs from extremum')
                receipts.append(dict(missing=len(positions), positions=positions, getblocktxn_B=sent, blocktxn_B=received, online_B=actual, cached_transaction_B=sum(map(len, cache.values())), fits=actual <= BUDGET))
            check(receipts[0]['fits'] and len(receipts) == 2 and not receipts[1]['fits'], 'missing cutoff bracket')
            row['outcomes'][label] = dict(cutoff=receipts[0]['missing'], receipts=receipts)
    row['outcome'] = 'MINED_AND_RECONSTRUCTED'


def main():
    self_test()
    enabled = set(oqs.get_enabled_sig_mechanisms())
    required = {GEOMETRY, NAMED, FALCON, ML, MAYO}
    check(required <= enabled, 'missing explicitly named suites: ' + str(sorted(required - enabled)))
    profiles = {}
    for name in sorted(required):
        with oqs.Signature(name) as suite:
            profiles[name] = {k: int(suite.details[k]) for k in ('length_public_key', 'length_signature')}
    check(list(profiles[GEOMETRY].values()) == [23641, 157], 'q31 AES no longer matches Turn 2294 geometry')
    panels = [(FALCON, [FALCON] * 256), (ML, [ML] * 256)]
    for name in (GEOMETRY, NAMED):
        panels.append((name + '+' + MAYO, [name] * 149 + [MAYO] * 107))
    address, destination = miner_destination()
    rows = []
    with node() as (rpc, port):
        core = rpc('getnetworkinfo')['subversion']
        available = rpc('generatetoaddress', 105, address)
        for i, (label, plan) in enumerate(panels):
            txs, weights, lengths = make_payments(rpc, address, destination, available[i], plan)
            row = dict(panel=label, payments=dict(Counter(plan)), public_key_signature_raw_tx_B=lengths, payment_weight_sum_WU=sum(weights), valid_checks=len(txs), changed_digest_rejections=len(txs))
            measure(rpc, port, address, txs, weights, row)
            rows.append(row)
            print(label, row['outcome'], {k: v['cutoff'] for k, v in row.get('outcomes', {}).items()}, flush=True)
    check(all(row['outcome'] == 'MINED_AND_RECONSTRUCTED' for row in rows[:2]), 'control blocks must mine')
    dataset = dict(schema=1, core=core, liboqs=oqs.oqs_version(), source_sha256=sha(Path(__file__).read_bytes()).hex(), budget_B=BUDGET, profiles=profiles, panels=rows, scope='Loopback Bitcoin v1 transport carrying BIP152 v2. Counts the four named messages including 24-byte envelopes. Excludes handshake, TCP/IP and cache acquisition. Independent first-spend fixtures use opaque witness-v2 commitments with off-chain liboqs authorization. An overweight panel has no relay cutoff.')
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as f:
        tmp = f.name
        json.dump(dataset, f, sort_keys=True, indent=2)
        f.write('\n')
    os.replace(tmp, OUTPUT)
    print(json.dumps({'status': 'PASS', 'dataset': str(OUTPUT.relative_to(ROOT)), 'panels': [{k: row[k] for k in ('panel', 'outcome', 'payment_weight_sum_WU')} for row in rows]}))


if __name__ == '__main__':
    main()

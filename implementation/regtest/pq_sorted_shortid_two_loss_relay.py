#!/usr/bin/env python3
"""Measure sorted short-ID relay for independent, txid-ordered regtest payments.

Both relay messages are experimental in-memory v1-transport serializations.
Core validates and mines the underlying block. The benchmark separately checks
PQ authorizations carried in upgradeable witness programs. No peer is contacted.
"""
import base64
import hashlib
import http.client
import io
import json
import os
import random
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

N = 256
LIMIT = 50_000
MASK = (1 << 64) - 1
MAGIC = bytes.fromhex('fabfb5da')
NONCE = b'SitPQ001'
PROFILES = [('QRUOV-1q31L3-aes', 148), ('QRUOV-1q127L3-aes', 1), ('MAYO-2', 107)]
OUT = Path('benchmarks/pq_sorted_shortid_two_loss_relay.json')


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def h256(data):
    return sha(sha(data))


def le(value, size):
    return value.to_bytes(size, 'little')


def cs(value):
    if value < 253:
        return bytes([value])
    for prefix, size in [(253, 2), (254, 4), (255, 8)]:
        if value < 1 << (8 * size):
            return bytes([prefix]) + le(value, size)
    raise ValueError('CompactSize overflow')


def item(data):
    return cs(len(data)) + data


def take(stream, size):
    data = stream.read(size)
    check(len(data) == size, 'truncated field')
    return data


def read_cs(stream):
    prefix = take(stream, 1)[0]
    if prefix < 253:
        return prefix
    value = int.from_bytes(take(stream, {253: 2, 254: 4, 255: 8}[prefix]), 'little')
    check(cs(value)[0] == prefix, 'noncanonical CompactSize')
    return value


def read_item(stream):
    return take(stream, read_cs(stream))


def strip(raw):
    stream = io.BytesIO(raw)
    version = take(stream, 4)
    check(take(stream, 2) == b'\x00\x01', 'expected witness serialization')
    start = stream.tell()
    inputs = read_cs(stream)
    for _ in range(inputs):
        take(stream, 36)
        read_item(stream)
        take(stream, 4)
    for _ in range(read_cs(stream)):
        take(stream, 8)
        read_item(stream)
    end = stream.tell()
    for _ in range(inputs):
        for _ in range(read_cs(stream)):
            read_item(stream)
    locktime = take(stream, 4)
    check(not stream.read(1), 'trailing transaction bytes')
    return version + raw[start:end] + locktime


def tx_order(raw):
    return h256(strip(raw))[::-1]


def make_tx(prev, index, outputs, witness):
    version = le(2, 4)
    body = b'\x01' + prev + le(index, 4) + b'\x00' + bytes.fromhex('ffffffff') + cs(len(outputs))
    body += b''.join(le(value, 8) + item(script) for value, script in outputs)
    lock = bytes(4)
    if witness is None:
        return version + body + lock
    return version + b'\x00\x01' + body + cs(len(witness)) + b''.join(map(item, witness)) + lock


def rot(value, n):
    return ((value << n) | (value >> (64 - n))) & MASK


def sip_round(state):
    a, b, c, d = state
    a = (a + b) & MASK
    b = rot(b, 13) ^ a
    a = rot(a, 32)
    c = (c + d) & MASK
    d = rot(d, 16) ^ c
    a = (a + d) & MASK
    d = rot(d, 21) ^ a
    c = (c + b) & MASK
    b = rot(b, 17) ^ c
    return [a, b, rot(c, 32), d]


def siphash32(key, msg):
    check(len(key) == 16 and len(msg) == 32, 'SipHash input widths')
    k0, k1 = struct.unpack('<QQ', key)
    state = [k0 ^ 0x736f6d6570736575, k1 ^ 0x646f72616e646f6d, k0 ^ 0x6c7967656e657261, k1 ^ 0x7465646279746573]
    for word in (*struct.unpack('<4Q', msg), 32 << 56):
        state[3] ^= word
        state = sip_round(sip_round(state))
        state[0] ^= word
    state[2] ^= 255
    for _ in range(4):
        state = sip_round(state)
    return state[0] ^ state[1] ^ state[2] ^ state[3]


def pack_ids(ids, width, packed):
    check(len(ids) == N and ids == sorted(set(ids)), 'IDs must be unique and sorted')
    if not packed:
        return b''.join(le(x, width) for x in ids)
    low_bytes = width - 1
    mask = (1 << (8 * low_bytes)) - 1
    high = sum(1 << ((x >> (8 * low_bytes)) + i) for i, x in enumerate(ids))
    return b''.join(le(x & mask, low_bytes) for x in ids) + le(high, 64)


def unpack_ids(stream, width, packed):
    low_bytes = width - int(packed)
    ids = [int.from_bytes(take(stream, low_bytes), 'little') for _ in range(N)]
    if packed:
        high = int.from_bytes(take(stream, 64), 'little')
        positions = [bit for bit in range(511) if high >> bit & 1]
        check(high >> 511 == 0 and len(positions) == N, 'invalid high-bit map')
        ids = [x + ((pos - i) << (8 * low_bytes)) for i, (x, pos) in enumerate(zip(ids, positions))]
    check(ids == sorted(set(ids)), 'ambiguous short IDs')
    return ids


def gf_mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a = (a << 1) ^ (0x11d if a & 128 else 0)
        b >>= 1
    return result


MUL = [bytes(gf_mul(a, b) for b in range(256)) for a in range(256)]
INV = [0] + [row.index(1) for row in MUL[1:]]


def weighted(buf, coefficient):
    return int.from_bytes(buf.translate(MUL[coefficient]), 'little')


def record(raw):
    return le(len(raw), 2) + raw


def unrecord(value, size):
    buf = le(value, size)
    length = int.from_bytes(buf[:2], 'little')
    check(0 < length <= size - 2 and not any(buf[2 + length:]), 'record length or padding')
    return buf[2:2 + length]


def frame(command, payload):
    return MAGIC + command.encode().ljust(12, b'\x00') + le(len(payload), 4) + h256(payload)[:4] + payload


def payload(wire, command):
    check(wire[:16] == MAGIC + command.encode().ljust(12, b'\x00'), 'message type')
    body = wire[24:]
    check(wire[16:24] == le(len(body), 4) + h256(body)[:4], 'frame length or checksum')
    return io.BytesIO(body)


def parity(raws, block_hash):
    recs = list(map(record, raws))
    pivot = max(range(N), key=lambda i: len(recs[i]))
    first = second = 0
    for i, buf in enumerate(recs):
        first ^= int.from_bytes(buf, 'little')
        second ^= weighted(buf, i ^ pivot)
    a = len(recs[pivot])
    b = max(len(buf) for i, buf in enumerate(recs) if i != pivot)
    return frame('pqrepair', block_hash + bytes([pivot]) + item(le(first, a)) + item(le(second, b)))


def repair(known, block_hash, wire):
    body = payload(wire, 'pqrepair')
    check(take(body, 32) == block_hash, 'wrong repair block')
    pivot = take(body, 1)[0]
    p, q = read_item(body), read_item(body)
    check(2 <= len(q) <= len(p) and not body.read(1), 'repair dimensions')
    missing = [i for i, raw in enumerate(known) if raw is None]
    if len(missing) > 2:
        return None
    x, y = int.from_bytes(p, 'little'), int.from_bytes(q, 'little')
    for i, raw in enumerate(known):
        if raw is not None:
            buf = record(raw)
            x ^= int.from_bytes(buf, 'little')
            y ^= weighted(buf, i ^ pivot)
    if len(missing) == 2:
        i, j = missing
        # x=A+B; y=c_i*A+c_j*B in GF(256), with bytewise addition by XOR.
        numerator = y ^ weighted(le(x, len(p)), j ^ pivot)
        left = weighted(le(numerator, len(p)), INV[i ^ j])
        known[i] = unrecord(left, len(p))
        known[j] = unrecord(x ^ left, len(p))
    elif missing:
        known[missing[0]] = unrecord(x, len(p))
    else:
        check(x == 0 and y == 0, 'cache/parity disagreement')
    return known


def receive(compact, repair_wire, width, packed, cache):
    body = payload(compact, 'pqcompact')
    header, nonce = take(body, 80), take(body, 8)
    key = sha(header + nonce)[:16]
    mask = (1 << (8 * width)) - 1
    def short(raw):
        return siphash32(key, h256(raw)) & mask
    check(read_cs(body) == N, 'payment count')
    ids = unpack_ids(body, width, packed)
    check(take(body, 2) == b'\x01\x00', 'expected one prefilled coinbase at zero')
    coinbase = body.read()
    wanted = set(ids)
    found = {}
    for tx in cache:
        sid = short(tx)
        if sid in wanted:
            if sid in found and found[sid] != tx:
                return None
            found[sid] = tx
    raws = repair([found.get(sid) for sid in ids], h256(header), repair_wire)
    if raws is None or list(map(short, raws)) != ids:
        return None
    ordered = sorted(raws, key=tx_order)
    leaves = [h256(strip(coinbase))] + [h256(strip(tx)) for tx in ordered]
    while len(leaves) > 1:
        if len(leaves) & 1:
            leaves.append(leaves[-1])
        leaves = [h256(leaves[i] + leaves[i + 1]) for i in range(0, len(leaves), 2)]
    if leaves[0] != header[36:68]:
        return None
    return header + cs(1 + N) + coinbase + b''.join(ordered)


class Node:
    def __init__(self, datadir):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        self.cookie = Path(datadir) / 'regtest' / '.cookie'
        exe = shutil.which('bitcoind')
        check(exe, 'bitcoind missing from PATH')
        self.process = subprocess.Popen([exe, '-regtest', '-server=1', '-listen=0', '-networkactive=0', '-discover=0', '-dnsseed=0', '-datadir=' + datadir, '-rpcport=' + str(self.port)], stdout=subprocess.DEVNULL)

    def rpc(self, method, *params):
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=90)
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        try:
            conn.request('POST', '/', json.dumps({'id': 1, 'method': method, 'params': params}), {'Content-Type': 'application/json', 'Authorization': 'Basic ' + auth})
            reply = json.loads(conn.getresponse().read())
            if reply.get('error'):
                raise RuntimeError(reply['error'])
            return reply['result']
        finally:
            conn.close()

    def ready(self):
        for _ in range(200):
            check(self.process.poll() is None, 'private bitcoind exited')
            try:
                return self.rpc('getnetworkinfo')['subversion']
            except (OSError, RuntimeError):
                time.sleep(0.15)
        raise RuntimeError('private bitcoind startup timeout')

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
        try:
            self.process.wait(timeout=20)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()


def mine(node):
    # Spend the first mature coinbase through a P2WSH OP_TRUE fixture.
    script = b'\x00\x20' + sha(b'\x51')
    desc = node.rpc('getdescriptorinfo', 'raw(' + script.hex() + ')')['descriptor']
    addr = node.rpc('deriveaddresses', desc)[0]
    first = node.rpc('generatetoaddress', 101, addr)[0]
    coin = node.rpc('getblock', first, 2)['tx'][0]
    check(coin['vout'][0]['value'] == 50 and coin['vout'][0]['scriptPubKey']['hex'] == script.hex(), 'funding coinbase')
    value = (5_000_000_000 - 1000) // N
    keys, outputs, payments = [], [], []
    pay_to = bytes.fromhex('0014751e76e8199196d454941c45d1b3a323f1433bd6')
    for name, count in PROFILES:
        for _ in range(count):
            with oqs.Signature(name) as signer:
                pk = signer.generate_keypair()
                keys.append((name, pk, signer.export_secret_key()))
            outputs.append((value, b'\x52\x20' + sha(pk)))
    check(len({pk for _, pk, _ in keys}) == N, 'independent public keys')
    funding = make_tx(bytes.fromhex(coin['txid'])[::-1], 0, outputs, [b'\x51'])
    node.rpc('generateblock', addr, [funding.hex()])
    prev = h256(strip(funding))
    for i, (name, pk, sk) in enumerate(keys):
        dest = [(value - 1000, pay_to)]
        base = make_tx(prev, i, dest, None)
        msg = sha(b'Sitoshi/sorted-id/payment/v1' + base + le(value, 8) + outputs[i][1])
        with oqs.Signature(name, secret_key=sk) as signer:
            sig = signer.sign(msg)
            check(signer.verify(msg, sig, pk), 'payment authorization')
        raw = make_tx(prev, i, dest, [sig, pk])
        check(strip(raw) == base and outputs[i][1][2:] == sha(pk), 'first disclosure')
        payments.append(raw)
    payments.sort(key=tx_order)
    block_id = node.rpc('generateblock', addr, [raw.hex() for raw in payments])['hash']
    block = bytes.fromhex(node.rpc('getblock', block_id, 0))
    info = node.rpc('getblock', block_id, 1)
    check(info['weight'] <= 4_000_000 and info['tx'][1:] == [tx_order(tx).hex() for tx in payments], 'Core mined order/weight')
    offset = 80 + len(cs(N + 1))
    end = len(block) - sum(map(len, payments))
    coinbase = block[offset:end]
    check(block[80:offset] == cs(N + 1) and block[end:] == b''.join(payments), 'Core wire serialization')
    return block, coinbase, payments, info['weight'], block_id


def experiment(block, coinbase, txs):
    header = block[:80]
    key = sha(header + NONCE)[:16]
    hashes = [siphash32(key, h256(raw)) for raw in txs]
    rows = []
    for width in (4, 5, 6):
        mask = (1 << (width * 8)) - 1
        pairs = sorted((x & mask, raw) for x, raw in zip(hashes, txs))
        ids = [x for x, _ in pairs]
        if len(set(ids)) != N:
            rows.append({'id_B': width, 'result': 'short_id_collision_fallback'})
            continue
        raws = [raw for _, raw in pairs]
        repair_wire = parity(raws, h256(header))
        sizes = sorted(range(N), key=lambda i: len(raws[i]), reverse=True)
        rng = random.Random(2320)
        cases = [(), (sizes[0],), tuple(sizes[:2]), (sizes[0], sizes[-1]), tuple(sizes[-2:])]
        cases.extend(tuple(rng.sample(range(N), 2)) for _ in range(12))
        for packed in (False, True):
            table = pack_ids(ids, width, packed)
            compact = frame('pqcompact', header + NONCE + cs(N) + table + b'\x01\x00' + coinbase)
            request = frame('getpqblock', h256(header) + bytes([2 * width + int(packed)]))
            for missing in cases:
                cache = [tx for i, tx in enumerate(raws) if i not in missing]
                rng.shuffle(cache)
                check(receive(compact, repair_wire, width, packed, cache) == block, 'block reconstruction')
            check(receive(compact, repair_wire, width, packed, raws[3:]) is None, 'three losses require fallback')
            total = len(request) + len(compact) + len(repair_wire)
            rows.append({'id_B': width, 'table_encoding': 'elias_fano' if packed else 'plain', 'id_table_B': len(table), 'request_B': len(request), 'compact_B': len(compact), 'repair_B': len(repair_wire), 'total_B': total, 'margin_B': LIMIT - total, 'fits': total <= LIMIT, 'exact_reconstructions': len(cases), 'two_loss_cases': sum(len(m) == 2 for m in cases), 'three_loss_fallback': True})
    for width in (4, 5, 6):
        group = [r for r in rows if r['id_B'] == width and 'total_B' in r]
        if group:
            a, b = group
            check(a['repair_B'] == b['repair_B'] and a['total_B'] - b['total_B'] == a['id_table_B'] - b['id_table_B'], 'paired wire accounting')
    return rows


def main():
    check(siphash32(bytes(range(16)), bytes(range(32))) == 0x7127512f72f27cce, 'SipHash published vector 32')
    for width in (4, 5, 6):
        for start in (0, (1 << (8 * width)) - N):
            ids = list(range(start, start + N))
            stream = io.BytesIO(pack_ids(ids, width, True))
            check(unpack_ids(stream, width, True) == ids and not stream.read(1), 'Elias-Fano boundary')
    with tempfile.TemporaryDirectory(prefix='sitoshi-sorted-id-') as tmp:
        node = Node(tmp)
        try:
            core = node.ready()
            block, coinbase, txs, weight, block_id = mine(node)
        finally:
            node.close()
    panels = experiment(block, coinbase, txs)
    receipt = {'status': 'PASS', 'core': core, 'liboqs': oqs.oqs_version(), 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'block_hash': block_id, 'weight_WU': weight, 'serialized_block_B': len(block), 'profiles': dict(PROFILES), 'pq_authorizations_checked': len(txs), 'budget_B': LIMIT, 'panels': panels, 'scope': 'Independent first spends sorted by displayed txid before mining. One fixed relay nonce after mining. Both table layouts use the same custom wire protocol and parity. Core mines upgradeable witness programs; application code verifies PQ signatures. Measurements cover in-memory P2P frames and the exact mined block. No mempool decoys, network latency, q31 consensus price, or claim about arbitrary miner order.'}
    OUT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=OUT.parent, delete=False) as f:
        json.dump(receipt, f, indent=2, sort_keys=True)
        f.write('\n')
        tmp_name = f.name
    os.replace(tmp_name, OUT)
    print(json.dumps({'status': 'PASS', 'dataset': str(OUT), 'block_hash': block_id, 'block_weight_WU': weight, 'panels': panels}))


if __name__ == '__main__':
    main()

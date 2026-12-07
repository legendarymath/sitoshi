"""Measure stock BIP152 replies and two lossless Falcon reply alternatives on one mined tip."""
import base64
import hashlib
import http.client
import io
import json
import os
from pathlib import Path
import platform
import random
import shutil
import socket
import struct
import subprocess
import tempfile
import time

import oqs


SUITE = 'Falcon-padded-512'
N = 256
MAGIC = bytes.fromhex('fabfb5da')
TRUE_WSH = b'\x00\x20' + hashlib.sha256(b'\x51').digest()
MASK = (1 << 64) - 1
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/falcon_compact_block_missing_payment_wire.json'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + u32(n)
    return b'\xff' + u64(n)


def field(data):
    return cs(len(data)) + data


def take(stream, size):
    data = stream.read(size)
    check(len(data) == size, 'short field')
    return data


def count(stream):
    first = take(stream, 1)[0]
    if first < 253:
        return first
    tail = take(stream, {253: 2, 254: 4, 255: 8}[first])
    value = int.from_bytes(tail, 'little')
    check(cs(value) == bytes([first]) + tail, 'noncanonical CompactSize')
    return value


def item(stream):
    return take(stream, count(stream))


def output(amount, script):
    return u64(amount) + field(script)


def input_bytes(outpoint):
    return outpoint + b'\x00' + u32(0xffffffff)


def witnessed(base, stack):
    return base[:4] + b'\x00\x01' + base[4:-4] + cs(len(stack)) + b''.join(map(field, stack)) + base[-4:]


def key_program(pk):
    return b'\x52\x20' + sha(b'Sitoshi/FalconRelayKey/v1\x00' + pk)


def payment_digest(base, amount, prev_script):
    return sha(b'Sitoshi/FalconRelayPayment/v1\x00' + u64(amount) + field(prev_script) + base)


def read_payment(stream):
    version = take(stream, 4)
    check(take(stream, 2) == b'\x00\x01' and count(stream) == 1, 'payment input framing')
    prevout = take(stream, 36)
    check(item(stream) == b'', 'payment scriptSig')
    sequence = take(stream, 4)
    check(count(stream) == 1, 'payment output count')
    amount = take(stream, 8)
    script = item(stream)
    check(count(stream) == 2, 'payment witness count')
    pk, sig = item(stream), item(stream)
    locktime = take(stream, 4)
    base = version + b'\x01' + prevout + b'\x00' + sequence + b'\x01' + amount + field(script) + locktime
    return base, pk, sig


def pack_key(pk):
    check(len(pk) == 897 and pk[0] == 9, 'Falcon-512 key header')
    bits = int.from_bytes(pk[1:], 'big')
    radix = 0
    for shift in range(14 * 511, -1, -14):
        coefficient = (bits >> shift) & 16383
        check(coefficient < 12289, 'Falcon key coefficient')
        radix = radix * 12289 + coefficient
    return radix.to_bytes(870, 'big')


def unpack_key(data):
    check(len(data) == 870, 'packed key width')
    value = int.from_bytes(data, 'big')
    bits = 0
    for i in range(512):
        value, coefficient = divmod(value, 12289)
        bits |= coefficient << (14 * i)
    check(value == 0, 'packed key outside domain')
    return b'\x09' + bits.to_bytes(896, 'big')


def encode_record(raw, mode):
    stream = io.BytesIO(raw)
    base, pk, sig = read_payment(stream)
    check(not stream.read(1) and len(sig) == 666 and len(pk) == 897, 'source record')
    trimmed = sig.rstrip(b'\x00')
    check(trimmed and trimmed[0] == 0x39, 'padded signature header')
    key_field = pk if mode == 1 else pack_key(pk)
    return bytes([mode]) + witnessed(base, [key_field, trimmed])


def restore_reply(payload, block_id, expected_count, mode):
    stream = io.BytesIO(payload)
    check(take(stream, 32) == block_id and count(stream) == expected_count, 'reply prefix')
    records = []
    for _ in range(expected_count):
        check(take(stream, 1) == bytes([mode]), 'record mode')
        base, key_field, trimmed = read_payment(stream)
        check(0 < len(trimmed) <= 666 and trimmed[0] == 0x39 and trimmed[-1] != 0, 'trim encoding')
        pk = key_field if mode == 1 else unpack_key(key_field)
        check(len(pk) == 897 and pk[0] == 9, 'restored key format')
        records.append(witnessed(base, [pk, trimmed.ljust(666, b'\x00')]))
    check(not stream.read(1), 'trailing reply bytes')
    return records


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
    b = rot(b, 17) ^ c
    return a, b, rot(c, 32), d


def shortid(key, digest):
    k0, k1 = struct.unpack('<QQ', key)
    a, b, c, d = (0x736f6d6570736575 ^ k0, 0x646f72616e646f6d ^ k1,
                  0x6c7967656e657261 ^ k0, 0x7465646279746573 ^ k1)
    for word in (*struct.unpack('<4Q', digest), 32 << 56):
        a, b, c, d = sipround(sipround((a, b, c, d ^ word)))
        a ^= word
    c ^= 255
    for _ in range(4):
        a, b, c, d = sipround((a, b, c, d))
    return u64(a ^ b ^ c ^ d)[:6]


def frame(command, payload):
    return MAGIC + command.encode('ascii').ljust(12, b'\x00') + u32(len(payload)) + hash256(payload)[:4] + payload


def receive(stream, sock, wanted):
    while True:
        header = take(stream, 24)
        check(header[:4] == MAGIC, 'regtest message magic')
        command = header[4:16].rstrip(b'\x00').decode('ascii')
        size = int.from_bytes(header[16:20], 'little')
        check(size <= 4000000, 'message length')
        payload = take(stream, size)
        check(header[20:] == hash256(payload)[:4], 'message checksum')
        if command == wanted:
            return payload
        if command == 'ping':
            sock.sendall(frame('pong', payload))
        if command in ('notfound', 'reject', 'block'):
            raise ValueError(f'unexpected {command} while waiting for {wanted}')


def handshake(stream, sock, port):
    addr = u64(9) + bytes(10) + b'\xff\xff\x7f\x00\x00\x01' + struct.pack('>H', port)
    body = u32(70016) + u64(9) + u64(int(time.time())) + addr * 2 + os.urandom(8)
    sock.sendall(frame('version', body + field(b'/falcon-wire:1/') + u32(0) + b'\x00'))
    receive(stream, sock, 'version')
    sock.sendall(frame('verack', b''))
    receive(stream, sock, 'verack')
    sock.sendall(frame('sendcmpct', b'\x00' + u64(2)))


def rpc_client(path, port):
    def call(method, *params):
        token = base64.b64encode((path / 'regtest/.cookie').read_bytes().strip()).decode()
        conn = http.client.HTTPConnection('127.0.0.1', port, timeout=120)
        try:
            conn.request('POST', '/', json.dumps({'id': 1, 'method': method, 'params': params}),
                         {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read())
        finally:
            conn.close()
        if reply['error']:
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']
    return call


def make_block(rpc):
    address = rpc('decodescript', '51')['segwit']['address']
    mined = rpc('generatetoaddress', 101, address)
    coin = rpc('getblock', mined[0], 2)['tx'][0]
    source = next(o for o in coin['vout'] if o['scriptPubKey']['hex'] == TRUE_WSH.hex())
    from decimal import Decimal
    available = int(Decimal(str(source['value'])) * 100000000)
    unit = (available - 10000) // N
    coin_out = bytes.fromhex(coin['txid'])[::-1] + u32(source['n'])
    keys = []
    for _ in range(N):
        with oqs.Signature(SUITE) as signer:
            pk = signer.generate_keypair()
            keys.append((pk, signer.export_secret_key()))
    check(len({pk for pk, _ in keys}) == N, 'distinct funding keys')
    outputs = b''.join(output(unit, key_program(pk)) for pk, _ in keys)
    funding_base = u32(2) + b'\x01' + input_bytes(coin_out) + cs(N) + outputs + u32(0)
    funding = witnessed(funding_base, [b'\x51'])
    rpc('generateblock', address, [funding.hex()])
    funding_id = hash256(funding_base)
    raw = []
    with oqs.Signature(SUITE) as verifier:
        for index, (pk, secret) in enumerate(keys):
            outpoint = funding_id + u32(index)
            base = u32(2) + b'\x01' + input_bytes(outpoint) + b'\x01' + output(unit - 1000, TRUE_WSH) + u32(0)
            digest = payment_digest(base, unit, key_program(pk))
            with oqs.Signature(SUITE, secret_key=secret) as signer:
                sig = signer.sign(digest)
            check(verifier.verify(digest, sig, pk), 'valid Falcon payment')
            altered = payment_digest(base, unit - 1, key_program(pk))
            check(not verifier.verify(altered, sig, pk), 'changed prevout amount accepted')
            raw.append(witnessed(base, [pk, sig]))
    tip = rpc('generateblock', address, [tx.hex() for tx in raw])['hash']
    block = bytes.fromhex(rpc('getblock', tip, 0))
    return tip, block, raw


def request_indexes(indexes):
    last = -1
    diffs = []
    for index in indexes:
        diffs.append(cs(index - last - 1))
        last = index
    return cs(len(indexes)) + b''.join(diffs)


def measure(rpc, port):
    tip, block, raw = make_block(rpc)
    block_id = bytes.fromhex(tip)[::-1]
    check(hash256(block[:80]) == block_id, 'block header hash')
    order = list(range(N))
    random.Random(2371).shuffle(order)
    encoded = {m: [encode_record(tx, m) for tx in raw] for m in (1, 2)}
    rows = []
    with socket.create_connection(('127.0.0.1', port), timeout=90) as sock, sock.makefile('rb') as stream:
        handshake(stream, sock, port)
        sock.sendall(frame('getdata', b'\x01' + u32(4) + block_id))
        compact = receive(stream, sock, 'cmpctblock')
        fields = io.BytesIO(compact)
        header = take(fields, 80)
        nonce = take(fields, 8)
        check(header == block[:80] and count(fields) == N, 'compact block tip and count')
        ids = [take(fields, 6) for _ in range(N)]
        key = sha(header + nonce)[:16]
        check(ids == [shortid(key, hash256(tx)) for tx in raw], 'Core v2 wtxid short IDs or transaction order')
        check(len(set(ids)) == N, 'short-ID collision in fixture')
        check(count(fields) == 1 and count(fields) == 0, 'prefilled coinbase index')
        prefix = header + cs(N + 1) + fields.read()
        check(prefix + b''.join(raw) == block, 'mined block including prefilled coinbase')
        compact_bytes = len(frame('cmpctblock', compact))
        for missing in (0, 1, 4, 16, 64, 128, 255, 256):
            absent = set(order[:missing])
            cached = {sid: tx for i, (sid, tx) in enumerate(zip(ids, raw)) if i not in absent}
            positions = [i for i, sid in enumerate(ids) if sid not in cached]
            check(positions == sorted(absent), 'receiver missing-index selection')
            request_bytes = 0
            prefix_reply = block_id + cs(missing)
            stock_bytes = 0
            alternatives = {1: 0, 2: 0}
            if missing:
                request = frame('getblocktxn', block_id + request_indexes([p + 1 for p in positions]))
                request_bytes = len(request)
                sock.sendall(request)
                stock = receive(stream, sock, 'blocktxn')
                check(stock == prefix_reply + b''.join(raw[p] for p in positions), 'stock reply differs from mined bytes')
                stock_bytes = len(frame('blocktxn', stock))
                for mode in (1, 2):
                    payload = prefix_reply + b''.join(encoded[mode][p] for p in positions)
                    restored = restore_reply(payload, block_id, missing, mode)
                    filled = cached.copy()
                    for p, tx in zip(positions, restored):
                        check(shortid(key, hash256(tx)) == ids[p], 'restored wtxid short ID')
                        filled[ids[p]] = tx
                    check(prefix + b''.join(filled[sid] for sid in ids) == block, 'alternative reconstructed block')
                    alternatives[mode] = len(frame('falblocktxn', payload))
            else:
                check(prefix + b''.join(cached[sid] for sid in ids) == block, 'fully cached reconstruction')
            common = compact_bytes + request_bytes
            rows.append({'missing': missing, 'cached': N - missing, 'block_indexes': [p + 1 for p in positions],
                         'cmpctblock_frame_B': compact_bytes, 'getblocktxn_frame_B': request_bytes,
                         'stock_reply_frame_B': stock_bytes, 'trim_reply_frame_B': alternatives[1],
                         'radix_trim_reply_frame_B': alternatives[2], 'stock_total_B': common + stock_bytes,
                         'trim_total_B': common + alternatives[1], 'radix_trim_total_B': common + alternatives[2],
                         'trim_saving_B': stock_bytes - alternatives[1],
                         'radix_trim_saving_B': stock_bytes - alternatives[2]})
            check(alternatives[1] - alternatives[2] == 27 * missing, 'key saving including field framing')
    return {'status': 'PASS', 'core': rpc('getnetworkinfo')['subversion'], 'host_arch': platform.machine(),
            'liboqs': oqs.oqs_version(), 'suite': SUITE, 'block_hash': tip, 'block_sha256': sha(block).hex(),
            'block_B': len(block), 'block_weight_WU': rpc('getblock', tip, 1)['weight'],
            'full_block_frame_B': len(frame('block', block)), 'distinct_keys': N, 'signatures_verified': N,
            'changed_amount_rejections': N, 'missing_order_seed': 2371, 'rows': rows,
            'source_sha256': sha(Path(__file__).read_bytes()).hex(),
            'scope': 'Stock Bitcoin Core supplied the v2 compact block and every nonempty stock reply over loopback v1 transport. Totals begin at compact-block delivery and include both directions of repair. Setup, initial getdata, TCP/IP, and incidental peer traffic are excluded. Alternative reply frames were serialized and decoded locally. Each alternative carries one mode byte per missing payment and assumes negotiated support. The homogeneous block uses witness-v2 carriers with a fixture-specific Falcon digest checked separately from Core. The test measures bytes, not latency, consensus work, or the distribution of real peer cache hits.'}


def ports():
    with socket.socket() as first, socket.socket() as second:
        first.bind(('127.0.0.1', 0))
        second.bind(('127.0.0.1', 0))
        return first.getsockname()[1], second.getsockname()[1]


def main():
    binary = shutil.which('bitcoind')
    check(binary, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-falcon-wire-') as name:
        path = Path(name)
        rpc_port, peer_port = ports()
        args = [binary, '-regtest', f'-datadir={path}', '-server=1', '-daemon=0', '-connect=0',
                '-listen=1', '-listenonion=0', '-discover=0', '-dnsseed=0', '-v2transport=0',
                '-rpcbind=127.0.0.1', f'-rpcport={rpc_port}', f'-bind=127.0.0.1:{peer_port}',
                f'-port={peer_port}', '-printtoconsole=0']
        node = subprocess.Popen(args)
        rpc = rpc_client(path, rpc_port)
        try:
            deadline = time.monotonic() + 60
            while True:
                check(node.poll() is None, 'private bitcoind exited during startup')
                try:
                    rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError, http.client.HTTPException):
                    if time.monotonic() > deadline:
                        raise
                    time.sleep(0.1)
            result = measure(rpc, peer_port)
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(30)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False, encoding='utf-8') as out:
        json.dump(result, out, indent=2)
        out.write('\n')
        pending = Path(out.name)
    pending.replace(DATASET)
    print(json.dumps({'status': result['status'], 'dataset': str(DATASET.relative_to(ROOT)),
                      'block_hash': result['block_hash'], 'full_block_frame_B': result['full_block_frame_B'],
                      'rows': [{k: r[k] for k in ('missing', 'stock_total_B', 'trim_saving_B', 'radix_trim_saving_B')}
                               for r in result['rows']]}))


if __name__ == '__main__':
    main()

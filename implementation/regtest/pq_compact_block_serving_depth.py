"""Measure stock Core compact-block serving on an isolated v1-transport regtest link.

Core validates the Taproot script path and mines the annexes. The harness validates
PQ signatures over a domain-separated payment commitment. This is a transport
experiment for the Falcon and ML-DSA payloads studied in SIT-BIP-0002.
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
import sys
import tempfile
import time

import oqs

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'benchmarks/pq_compact_block_serving_depth.json'
MAGIC = bytes.fromhex('fabfb5da')
ALGS = ('Falcon-padded-512', 'ML-DSA-44')
SIZES = ((897, 666), (1312, 2420))
DEPTHS = range(13)
PANELS = {'one_falcon': [1], 'one_mldsa': [2], 'all_payments': list(range(1, 17))}
VALUE = 5_000_000_000
U32 = struct.Struct('<I')
U64 = struct.Struct('<Q')


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def tagged(tag, data):
    h = sha(tag.encode())
    return sha(h + h + data)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + U32.pack(n)


def field(data):
    return compact(len(data)) + data


def funding_path():
    # Public point arithmetic for a one-leaf Taproot tree containing OP_TRUE.
    p = 2**256 - 2**32 - 977
    order = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
    gx = 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
    gy = 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8
    internal = gx.to_bytes(32, 'big')
    leaf = tagged('TapLeaf', b'\xc0\x01\x51')
    tweak = int.from_bytes(tagged('TapTweak', internal + leaf), 'big')
    check(tweak < order and tweak != order - 1, 'invalid fixture tweak')

    def add(a, b):
        if a is None:
            return b
        if b is None:
            return a
        x, y = a
        u, v = b
        if x == u and (y + v) % p == 0:
            return None
        if a == b:
            slope = 3 * x * x * pow(2 * y, -1, p) % p
        else:
            slope = (v - y) * pow((u - x) % p, -1, p) % p
        z = (slope * slope - x - u) % p
        return z, (slope * (x - z) - y) % p

    q = None
    for digit in bin(tweak + 1)[2:]:
        q = add(q, q)
        if digit == '1':
            q = add(q, (gx, gy))
    return b'\x51\x20' + q[0].to_bytes(32, 'big'), bytes([0xc0 | (q[1] & 1)]) + internal


def payment_base(coinbase_txid, spk):
    outpoint = bytes.fromhex(coinbase_txid)[::-1] + U32.pack(0)
    txin = outpoint + b'\x00' + U32.pack(0xffffffff)
    txout = U64.pack(VALUE - 1000) + field(spk)
    return U32.pack(2) + b'\x01' + txin + b'\x01' + txout + U32.pack(0)


def digest(base, spk, alg, pk):
    return tagged('Sitoshi/compact-depth/payment-v1', base + U64.pack(VALUE) + field(spk) + bytes([alg]) + field(pk))


def raw_payment(row, spk, control, verify=False):
    alg = row['algorithm_index']
    pk = bytes.fromhex(row['pk'])
    sig = bytes.fromhex(row['sig'])
    check((len(pk), len(sig)) == SIZES[alg], 'unexpected stock key or signature size')
    base = payment_base(row['funding_txid'], spk)
    if verify:
        msg = digest(base, spk, alg, pk)
        with oqs.Signature(ALGS[alg]) as verifier:
            check(verifier.verify(msg, sig, pk), 'payment signature rejected')
            changed = bytes([msg[0] ^ 1]) + msg[1:]
            check(not verifier.verify(changed, sig, pk), 'changed payment accepted')
    annex = b'\x50' + bytes([alg]) + field(pk) + field(sig)
    witness = b'\x03' + field(b'\x51') + field(control) + field(annex)
    return base[:4] + b'\x00\x01' + base[4:-4] + witness + base[-4:]


def frame(command, payload):
    return MAGIC + command.encode().ljust(12, b'\x00') + U32.pack(len(payload)) + hash256(payload)[:4] + payload


def unpack(raw):
    check(len(raw) >= 24 and raw[:4] == MAGIC, 'invalid regtest envelope')
    body = raw[24:]
    check(len(body) == U32.unpack(raw[16:20])[0] and hash256(body)[:4] == raw[20:24], 'length or checksum mismatch')
    return raw[4:16].rstrip(b'\x00').decode('ascii'), body


def read_exact(sock, n):
    data = bytearray()
    while len(data) < n:
        part = sock.recv(n - len(data))
        if not part:
            raise EOFError('Core closed the P2P connection')
        data.extend(part)
    return bytes(data)


def receive(sock):
    header = read_exact(sock, 24)
    n = U32.unpack(header[16:20])[0]
    check(n <= 4_000_000, 'unexpected message length')
    raw = header + read_exact(sock, n)
    cmd, data = unpack(raw)
    if cmd == 'ping':
        sock.sendall(frame('pong', data))
    return cmd, data, raw


def handshake(sock, port, height):
    address = U64.pack(9) + bytes(10) + b'\xff\xff\x7f\x00\x00\x01' + struct.pack('>H', port)
    version = struct.pack('<iQq', 70016, 9, int(time.time())) + address * 2 + secrets.token_bytes(8) + field(b'/sitoshi-depth:1/') + struct.pack('<i?', height, False)
    sock.sendall(frame('version', version))
    seen_version = False
    while True:
        cmd, data, _ = receive(sock)
        if cmd == 'version':
            check(not seen_version and len(data) >= 80, 'invalid version handshake')
            seen_version = True
            sock.sendall(frame('wtxidrelay', b'') + frame('verack', b''))
        if cmd == 'verack':
            check(seen_version, 'verack before version')
            break
    sock.sendall(frame('sendcmpct', struct.pack('<BQ', 0, 2)))


def query(block_hash, panel):
    if panel in ('compact', 'full_control'):
        inv_type = 4 if panel == 'compact' else 0x40000002
        return frame('getdata', b'\x01' + U32.pack(inv_type) + block_hash)
    indices = PANELS[panel]
    previous = -1
    deltas = bytearray()
    for index in indices:
        deltas.extend(compact(index - previous - 1))
        previous = index
    return frame('getblocktxn', block_hash + compact(len(indices)) + deltas)


def siphash24(key, message):
    mask = (1 << 64) - 1
    k0, k1 = struct.unpack('<QQ', key)
    v = [k0 ^ 0x736f6d6570736575, k1 ^ 0x646f72616e646f6d, k0 ^ 0x6c7967656e657261, k1 ^ 0x7465646279746573]

    def rotate(x, n):
        return ((x << n) | (x >> (64 - n))) & mask

    def rounds(n):
        for _ in range(n):
            for a, b, r in ((0, 1, 13), (2, 3, 16), (0, 3, 21), (2, 1, 17)):
                v[a] = (v[a] + v[b]) & mask
                v[b] = rotate(v[b], r) ^ v[a]
                if r in (13, 17):
                    v[a] = rotate(v[a], 32)

    stop = len(message) - len(message) % 8
    words = [int.from_bytes(message[i:i+8], 'little') for i in range(0, stop, 8)]
    words.append((len(message) << 56) | int.from_bytes(message[stop:], 'little'))
    for word in words:
        v[3] ^= word
        rounds(2)
        v[0] ^= word
    v[2] ^= 255
    rounds(4)
    return v[0] ^ v[1] ^ v[2] ^ v[3]


def replay(receipt):
    check(receipt['schema'] == 'sitoshi/pq-compact-serving-depth/1', 'receipt schema')
    check(siphash24(bytes(range(16)), b'') == 0x726fdb47dd0e0e31, 'SipHash reference vector')
    spk, control = funding_path()
    rows = receipt['payments']
    check([r['algorithm_index'] for r in rows] == [0, 1] * 8, 'fixture composition')
    check(len({r['funding_txid'] for r in rows}) == 16 and len({r['pk'] for r in rows}) == 16, 'distinct payments and keys')
    txs = [bytes.fromhex(receipt['coinbase'])] + [raw_payment(r, spk, control, True) for r in rows]
    header = bytes.fromhex(receipt['header'])
    bh = hash256(header)
    check(len(header) == 80 and bh[::-1].hex() == receipt['block_hash'], 'block header identity')
    full = header + compact(len(txs)) + b''.join(txs)
    frames = {k: base64.b64decode(s, validate=True) for k, s in receipt['frames'].items()}
    check(all(sha(data).hex() == key for key, data in frames.items()), 'wire frame digest')
    check([p['depth'] for p in receipt['observations']] == list(DEPTHS), 'depth coverage')
    summary = []
    for obs in receipt['observations']:
        depth = obs['depth']
        check(obs['tip_height'] - receipt['block_height'] == depth, 'depth mismatch')
        check(set(obs['pairs']) == {'compact', *PANELS, 'full_control'}, 'missing panel')
        measurement = {}
        for panel, (q, a) in obs['pairs'].items():
            req, reply = frames[q], frames[a]
            check(req == query(bh, panel), 'wrong wire request')
            cmd, data = unpack(reply)
            if cmd == 'block':
                check(data == full, 'full block differs from mined witness serialization')
            elif cmd == 'cmpctblock' and panel == 'compact':
                check(data[:80] == header and len(data) >= 89, 'compact header')
                key = sha(data[:88])[:16]
                ids = b''.join(U64.pack(siphash24(key, hash256(tx)))[:6] for tx in txs[1:])
                check(data[88:] == compact(16) + ids + b'\x01\x00' + txs[0], 'wtxid short IDs or prefilled coinbase')
            elif cmd == 'blocktxn' and panel in PANELS:
                indices = PANELS[panel]
                check(data == bh + compact(len(indices)) + b''.join(txs[i] for i in indices), 'wrong indexed witness transactions')
            else:
                raise ValueError(f'unexpected {cmd} for {panel} at depth {depth}')
            measurement[panel] = {'reply': cmd, 'request_B': len(req), 'reply_B': len(reply), 'two_way_B': len(req) + len(reply)}
        # A getblocktxn sent after an earlier announcement is an independent probe.
        # Count a new fetch from scratch only along a path the node actually served.
        c = measurement['compact']
        path = {p: c['two_way_B'] + (measurement[p]['two_way_B'] if c['reply'] == 'cmpctblock' else 0) for p in PANELS}
        summary.append({'depth': depth, 'messages': measurement, 'fresh_fetch_two_way_B': path})
    first = summary[0]['messages']
    check(first['compact']['reply'] == 'cmpctblock' and all(first[p]['reply'] == 'blocktxn' for p in PANELS), 'tip positive controls')
    return summary


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def collect(directory):
    p2p = free_port()
    rpcport = free_port()
    while rpcport == p2p:
        rpcport = free_port()
    exe = shutil.which('bitcoind')
    check(exe, 'bitcoind missing from PATH')
    flags = ['-regtest', '-server', '-listen=1', '-listenonion=0', '-discover=0', '-connect=0', '-dnsseed=0', '-v2transport=0', '-printtoconsole=0', f'-datadir={directory}', f'-bind=127.0.0.1:{p2p}', f'-port={p2p}', f'-rpcport={rpcport}']
    proc = subprocess.Popen([exe, *flags])
    cookie = Path(directory) / 'regtest/.cookie'

    def rpc(method, *args):
        auth = base64.b64encode(cookie.read_bytes().strip()).decode()
        conn = http.client.HTTPConnection('127.0.0.1', rpcport, timeout=60)
        try:
            body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': args})
            conn.request('POST', '/', body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            result = json.loads(conn.getresponse().read())
        finally:
            conn.close()
        if result['error']:
            raise RuntimeError(f'{method}: {result["error"]}')
        return result['result']

    try:
        for _ in range(300):
            check(proc.poll() is None, 'test node exited during startup')
            try:
                net = rpc('getnetworkinfo')
                break
            except (OSError, RuntimeError, ValueError):
                time.sleep(0.1)
        else:
            raise TimeoutError('regtest RPC startup')
        spk, control = funding_path()
        desc = rpc('getdescriptorinfo', 'raw(' + spk.hex() + ')')['descriptor']
        funding = rpc('generatetodescriptor', 116, desc)
        payments, raw = [], []
        for index, h in enumerate(funding[:16]):
            coin = rpc('getblock', h, 2)['tx'][0]
            check(coin['vout'][0]['scriptPubKey']['hex'] == spk.hex() and coin['vout'][0]['value'] == 50, 'funding output')
            alg = index % 2
            base = payment_base(coin['txid'], spk)
            with oqs.Signature(ALGS[alg]) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(digest(base, spk, alg, pk))
            row = {'funding_txid': coin['txid'], 'algorithm_index': alg, 'pk': pk.hex(), 'sig': sig.hex()}
            payments.append(row)
            raw.append(raw_payment(row, spk, control, True))
        blockid = rpc('generateblock', desc, [tx.hex() for tx in raw])['hash']
        block = rpc('getblock', blockid, 1)
        txids = [hash256(payment_base(r['funding_txid'], spk))[::-1].hex() for r in payments]
        check(block['tx'][1:] == txids, 'mined transaction order')
        cb = rpc('getrawtransaction', block['tx'][0], False, blockid)
        header = rpc('getblockheader', blockid, False)
        full = bytes.fromhex(header) + compact(17) + bytes.fromhex(cb) + b''.join(raw)
        check(full.hex() == rpc('getblock', blockid, 0), 'raw Core block differs from fixtures')
        receipt = {'schema': 'sitoshi/pq-compact-serving-depth/1', 'core': net['subversion'], 'transport': 'Bitcoin v1 over regtest loopback; sendcmpct v2', 'scope': 'Solicited application frames including 24-byte headers; excludes TCP, handshake and prior transaction relay. PQ signatures are verified by the harness.', 'block_hash': blockid, 'block_height': block['height'], 'header': header, 'coinbase': cb, 'payments': payments, 'frames': {}, 'observations': []}

        def retain(raw_frame):
            key = sha(raw_frame).hex()
            receipt['frames'][key] = base64.b64encode(raw_frame).decode()
            return key

        for depth in DEPTHS:
            if depth:
                rpc('generatetodescriptor', 1, desc)
            tip = rpc('getblockcount')
            check(tip - block['height'] == depth and rpc('getblockhash', tip - depth) == blockid, 'active chain depth')
            obs = {'depth': depth, 'tip_height': tip, 'pairs': {}}
            with socket.create_connection(('127.0.0.1', p2p), timeout=15) as sock:
                handshake(sock, p2p, tip)
                for panel in ('compact', *PANELS, 'full_control'):
                    request = query(bytes.fromhex(blockid)[::-1], panel)
                    sock.sendall(request)
                    while True:
                        cmd, _, response = receive(sock)
                        if cmd in ('cmpctblock', 'blocktxn', 'block', 'notfound'):
                            obs['pairs'][panel] = [retain(request), retain(response)]
                            break
            receipt['observations'].append(obs)
        return receipt
    finally:
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(20)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def main():
    if sys.argv[1:] == ['--replay']:
        receipt = json.loads(OUT.read_text())
        summary = replay(receipt)
        check(summary == receipt['summary'], 'archived byte counts or classifications changed')
    else:
        check(not sys.argv[1:], 'usage: pq_compact_block_serving_depth.py [--replay]')
        with tempfile.TemporaryDirectory(prefix='sitoshi-serving-depth-') as directory:
            receipt = collect(directory)
        summary = replay(receipt)
        receipt['summary'] = summary
        with tempfile.NamedTemporaryFile(mode='w', dir=OUT.parent, delete=False) as f:
            temp = Path(f.name)
            try:
                json.dump(receipt, f, separators=(',', ':'))
                f.write('\n')
            except BaseException:
                temp.unlink(missing_ok=True)
                raise
        try:
            decoded = json.loads(temp.read_text())
            check(replay(decoded) == decoded['summary'], 'serialized receipt replay')
            os.replace(temp, OUT)
        finally:
            temp.unlink(missing_ok=True)
    compact_depths = [r['depth'] for r in summary if r['messages']['compact']['reply'] == 'cmpctblock']
    selected_depths = [r['depth'] for r in summary if r['messages']['one_mldsa']['reply'] == 'blocktxn']
    print(json.dumps({'status': 'passed', 'core': receipt['core'], 'receipt': str(OUT.relative_to(ROOT)), 'observed_cmpctblock_depths': compact_depths, 'observed_selective_mldsa_reply_depths': selected_depths, 'tip': summary[0], 'deepest': summary[-1]}, sort_keys=True))


if __name__ == '__main__':
    main()

"""Compare stock compact-block refetch with two proactive erasure records.

Run from the repository root. Uses an isolated Core regtest and real liboqs
signatures. Stock Core validates the block and serves BIP152. The optional
sidecar is serialized and decoded by this program. There is no new consensus
rule. Payment authorization is checked independently of the future-witness
carrier accepted by stock Core.
"""
import base64
import hashlib
import http.client
import itertools
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager

import oqs


SUITES = ('QRUOV-1q31L3-aes', 'MAYO-2')
COUNTS = (149, 107)
BUDGET = 50_000
MAGIC = bytes.fromhex('fabfb5da')
DESTINATION = Path('benchmarks/pq_compact_block_two_record_repair.json')
U16 = struct.Struct('<H')
U32 = struct.Struct('<I')
U64 = struct.Struct('<Q')
MASK = (1 << 64) - 1


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def dh(data):
    return sha(sha(data))


def count(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + U16.pack(n)
    return b'\xfe' + U32.pack(n)


def vector(data):
    return count(len(data)) + data


def txout(value, script):
    return U64.pack(value) + vector(script)


def available_ports():
    with socket.socket() as a, socket.socket() as b:
        a.bind(('127.0.0.1', 0))
        b.bind(('127.0.0.1', 0))
        return a.getsockname()[1], b.getsockname()[1]


@contextmanager
def core():
    binary = shutil.which('bitcoind')
    require(binary, 'bitcoind absent from PATH')
    rpc_port, peer_port = available_ports()
    with tempfile.TemporaryDirectory(prefix='sitoshi-parity-') as directory:
        cookie = Path(directory, 'regtest', '.cookie')
        args = [binary, '-regtest', '-server=1', '-listen=1', '-connect=0', '-dnsseed=0',
                '-discover=0', '-listenonion=0', '-v2transport=0', '-printtoconsole=0',
                f'-bind=127.0.0.1:{peer_port}', f'-rpcport={rpc_port}', f'-datadir={directory}']
        proc = subprocess.Popen(args)

        def rpc(method, *params):
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            conn = http.client.HTTPConnection('127.0.0.1', rpc_port, timeout=90)
            try:
                payload = json.dumps({'id': 1, 'method': method, 'params': params})
                conn.request('POST', '/', payload, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
                result = json.loads(conn.getresponse().read())
                if result['error']:
                    raise RuntimeError(str(result['error']))
                return result['result']
            finally:
                conn.close()

        try:
            for _ in range(200):
                require(proc.poll() is None, 'private bitcoind exited during startup')
                try:
                    rpc('getblockcount')
                    break
                except (OSError, RuntimeError, http.client.HTTPException):
                    time.sleep(0.1)
            else:
                raise TimeoutError('private bitcoind startup')
            yield rpc, peer_port
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                except (OSError, RuntimeError, http.client.HTTPException):
                    proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def block_fixture(rpc):
    desc = rpc('getdescriptorinfo', 'raw(51)')['descriptor']
    first = rpc('generatetodescriptor', 101, desc)[0]
    coin = rpc('getblock', first, 2)['tx'][0]
    index = next(o['n'] for o in coin['vout'] if o['scriptPubKey']['hex'] == '51')
    prev = bytes.fromhex(coin['txid'])[::-1] + U32.pack(index)
    version, end, seq = U32.pack(2), U32.pack(0), b'\xff' * 4
    value = 100_000
    names = [name for name, size in zip(SUITES, COUNTS) for _ in range(size)]
    keys = []
    scripts = []
    for name in names:
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            keys.append((pk, signer.export_secret_key()))
            scripts.append(b'\x52\x20' + sha(pk))
    require(len(set(scripts)) == len(names), 'duplicate funding key')
    outputs = [txout(value, script) for script in scripts]
    change = round(float(coin['vout'][index]['value']) * 100_000_000) - value * len(names) - 1000
    require(change > 0, 'funding value')
    outputs.append(txout(change, b'\x51'))
    funding = version + b'\x01' + prev + b'\x00' + seq + count(len(outputs)) + b''.join(outputs) + end
    rpc('generateblock', desc, [funding.hex()])
    fundid = dh(funding)
    recipient = txout(value - 1000, b'\x00\x20' + sha(b'\x51'))
    tag = sha(b'TapSighash')
    payments = []
    for i, (name, script, (pk, sk)) in enumerate(zip(names, scripts, keys)):
        outpoint = fundid + U32.pack(i)
        msg = (b'\x00\x00' + version + end + sha(outpoint) + sha(U64.pack(value)) +
               sha(vector(script)) + sha(seq) + sha(recipient) + b'\x00' + U32.pack(0))
        digest = sha(tag + tag + msg)
        with oqs.Signature(name, secret_key=sk) as signer:
            sig = signer.sign(digest)
        with oqs.Signature(name) as verifier:
            require(verifier.verify(digest, sig, pk), f'payment signature {i}')
        body = b'\x01' + outpoint + b'\x00' + seq + b'\x01' + recipient
        payments.append(version + b'\x00\x01' + body + b'\x02' + vector(sig) + vector(pk) + end)
    blockid = rpc('generateblock', desc, [p.hex() for p in payments])['hash']
    info = rpc('getblock', blockid, 1)
    header = bytes.fromhex(rpc('getblockheader', blockid, False))
    coinbase = bytes.fromhex(rpc('getrawtransaction', info['tx'][0], False, blockid))
    raw = bytes.fromhex(rpc('getblock', blockid, 0))
    prefix = header + count(len(payments) + 1) + coinbase
    require(raw == prefix + b''.join(payments), 'Core mined a different payment order or witness')
    require(info['weight'] <= 4_000_000 and dh(header)[::-1].hex() == blockid, 'block anchor')
    return header, coinbase, payments, info['weight'], sha(raw).hex()


def frame(command, payload):
    return MAGIC + command.encode().ljust(12, b'\x00') + U32.pack(len(payload)) + dh(payload)[:4] + payload


def exact(sock, size):
    buf = bytearray()
    while len(buf) < size:
        part = sock.recv(size - len(buf))
        if not part:
            raise EOFError('regtest peer disconnected')
        buf.extend(part)
    return bytes(buf)


def receive(sock, wanted):
    while True:
        head = exact(sock, 24)
        require(head[:4] == MAGIC, 'P2P network magic')
        size = U32.unpack_from(head, 16)[0]
        require(size <= 8_000_000, 'unexpected message size')
        body = exact(sock, size)
        require(head[20:] == dh(body)[:4], 'P2P checksum')
        cmd = head[4:16].rstrip(b'\x00').decode()
        if cmd == wanted:
            return body
        if cmd == 'ping':
            sock.sendall(frame('pong', body))
        if cmd in ('notfound', 'reject', 'block'):
            raise ValueError(f'expected {wanted}, peer returned {cmd}')


def start_peer(sock):
    addr = U64.pack(0) + b'\x00' * 10 + b'\xff\xff\x7f\x00\x00\x01\x00\x00'
    version = (struct.pack('<iQq', 70016, 9, int(time.time())) + addr * 2 + os.urandom(8) +
               vector(b'/SitoshiParity/') + U32.pack(0) + b'\x00')
    sock.sendall(frame('version', version))
    receive(sock, 'version')
    sock.sendall(frame('verack', b''))
    receive(sock, 'verack')
    sock.sendall(frame('sendcmpct', b'\x00' + U64.pack(2)))


def rol(n, bits):
    return ((n << bits) | (n >> (64 - bits))) & MASK


def sipround(v):
    a, b, c, d = v
    a = (a + b) & MASK
    b = rol(b, 13) ^ a
    a = rol(a, 32)
    c = (c + d) & MASK
    d = rol(d, 16) ^ c
    a = (a + d) & MASK
    d = rol(d, 21) ^ a
    c = (c + b) & MASK
    b = rol(b, 17) ^ c
    return a, b, rol(c, 32), d


def short_id(key, wtxid):
    k0, k1 = struct.unpack('<QQ', key)
    a, b, c, d = (0x736f6d6570736575 ^ k0, 0x646f72616e646f6d ^ k1,
                  0x6c7967656e657261 ^ k0, 0x7465646279746573 ^ k1)
    for word in (*struct.unpack('<QQQQ', wtxid), 32 << 56):
        a, b, c, d = sipround(sipround((a, b, c, d ^ word)))
        a ^= word
    v = (a, b, c ^ 255, d)
    for _ in range(4):
        v = sipround(v)
    a, b, c, d = v
    return U64.pack(a ^ b ^ c ^ d)[:6]


def read_compact(sock, header, cb, payments):
    req = frame('getdata', b'\x01' + U32.pack(4) + dh(header))
    sock.sendall(req)
    compact = receive(sock, 'cmpctblock')
    require(compact[:80] == header, 'wrong compact block')
    key = sha(compact[:88])[:16]
    ids = [short_id(key, dh(raw)) for raw in payments]
    require(len(set(ids)) == len(ids), 'ambiguous fixture short IDs')
    expected = count(len(ids)) + b''.join(ids) + b'\x01\x00' + cb
    require(compact[88:] == expected, 'Core short IDs, prefilled coinbase or witness version')
    return len(req), len(frame('cmpctblock', compact)), ids


def multiply(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x & 256:
            x ^= 0x11d
        y >>= 1
    return z


TABLE = [bytes(multiply(a, b) for b in range(256)) for a in range(256)]
INV = [0] + [TABLE[a].index(1) for a in range(1, 256)]


def symbol(raw):
    return U16.pack(len(raw)) + raw


def sums(positioned):
    p = q = 0
    for i, raw in positioned:
        data = symbol(raw)
        p ^= int.from_bytes(data, 'little')
        q ^= int.from_bytes(data.translate(TABLE[i]), 'little')
    return p, q


def encode(anchor, rows):
    require(len(rows) == 256, 'this sidecar version covers exactly 256 payments')
    width = max(map(len, rows)) + 2
    p, q = sums(enumerate(rows))
    payload = anchor + b'\x01' + U16.pack(width) + p.to_bytes(width, 'little') + q.to_bytes(width, 'little')
    return frame('pqparity2', payload)


def decode(packet, anchor, ids, cached):
    body = packet[24:]
    require(packet == frame('pqparity2', body) and body[:33] == anchor + b'\x01', 'sidecar frame or block')
    width = U16.unpack_from(body, 33)[0]
    require(width >= 2 and len(body) == 35 + 2 * width, 'sidecar width')
    slots = [cached.get(sid) for sid in ids]
    missing = [i for i, raw in enumerate(slots) if raw is None]
    require(len(missing) <= 2, 'sidecar erasure limit')
    known_p, known_q = sums((i, raw) for i, raw in enumerate(slots) if raw is not None)
    p = int.from_bytes(body[35:35 + width], 'little') ^ known_p
    q = int.from_bytes(body[35 + width:], 'little') ^ known_q
    if not missing:
        require(p == q == 0, 'full-cache parity mismatch')
        return slots
    if len(missing) == 1:
        data = p.to_bytes(width, 'little')
        require(data.translate(TABLE[missing[0]]) == q.to_bytes(width, 'little'), 'single erasure mismatch')
        recovered = [data]
    else:
        a, b = missing
        scaled = p.to_bytes(width, 'little').translate(TABLE[b])
        residual = (q ^ int.from_bytes(scaled, 'little')).to_bytes(width, 'little')
        first = residual.translate(TABLE[INV[a ^ b]])
        second = (p ^ int.from_bytes(first, 'little')).to_bytes(width, 'little')
        recovered = [first, second]
    for i, data in zip(missing, recovered):
        n = U16.unpack_from(data)[0]
        require(0 < n <= width - 2 and not any(data[2 + n:]), 'length or padding')
        slots[i] = data[2:2 + n]
    return slots


def stock_refetch(sock, anchor, missing, rows):
    if not missing:
        return 0, 0
    previous = -1
    deltas = bytearray()
    for i in missing:
        index = i + 1  # Core indexes the prefilled coinbase at zero.
        deltas.extend(count(index - previous - 1))
        previous = index
    req = frame('getblocktxn', anchor + count(len(missing)) + deltas)
    sock.sendall(req)
    reply = receive(sock, 'blocktxn')
    require(reply == anchor + count(len(missing)) + b''.join(rows[i] for i in missing), 'blocktxn witnesses')
    return len(req), len(frame('blocktxn', reply))


def run():
    pairs = 0
    for a, b in itertools.combinations(range(256), 2):
        require(TABLE[a ^ b][INV[a ^ b]] == 1, 'noninvertible position pair')
        pairs += 1
    require(pairs == 32640, 'pair coverage')
    with core() as (rpc, port):
        header, cb, rows, weight, block_sha = block_fixture(rpc)
        anchor = dh(header)
        prefix = header + count(len(rows) + 1) + cb
        t0 = time.thread_time_ns()
        sidecar = encode(anchor, rows)
        encode_ns = time.thread_time_ns() - t0
        cases = [(), (0,), (148,), (149,), (255,), (0, 1), (147, 148), (0, 149),
                 (0, 255), (148, 149), (149, 150), (253, 255)]
        samples = []
        with socket.create_connection(('127.0.0.1', port), timeout=20) as sock:
            start_peer(sock)
            getdata, compact, ids = read_compact(sock, header, cb, rows)
            one_flight = getdata + compact + len(sidecar)
            for missing in cases:
                cache = {sid: raw for i, (sid, raw) in enumerate(zip(ids, rows)) if i not in missing}
                t0 = time.thread_time_ns()
                result = decode(sidecar, anchor, ids, cache)
                decode_ns = time.thread_time_ns() - t0
                require(sha(prefix + b''.join(result)).hex() == block_sha, 'reconstructed block digest')
                request, reply = stock_refetch(sock, anchor, missing, rows)
                stock = getdata + compact + request + reply
                samples.append({'missing_payment_indexes': missing, 'available_cached_tx_B': sum(map(len, cache.values())),
                                'getblocktxn_B': request, 'blocktxn_B': reply, 'stock_total_B': stock,
                                'sidecar_minus_stock_B': one_flight - stock, 'stock_fits': stock <= BUDGET,
                                'decode_thread_ns': decode_ns, 'stock_repair_round_trips': int(bool(missing))})
        return {'status': 'PASS', 'core': rpc('getnetworkinfo')['subversion'], 'liboqs': oqs.oqs_version(),
                'suites': dict(zip(SUITES, COUNTS)), 'block_hash': anchor[::-1].hex(), 'raw_block_sha256': block_sha,
                'mined_weight_WU': weight, 'verified_payment_signatures': len(rows), 'invertible_position_pairs': pairs,
                'whole_block_reconstructions': len(samples), 'getdata_B': getdata, 'cmpctblock_B': compact,
                'sidecar_frame_B': len(sidecar), 'one_flight_total_B': one_flight, 'budget_B': BUDGET,
                'one_flight_fits': one_flight <= BUDGET, 'one_flight_headroom_B': BUDGET - one_flight,
                'encode_thread_ns': encode_ns, 'samples': samples,
                'scope': 'One mined fixture. Stock messages measured on loopback. Proposed sidecar serialized in process; one flight assumes sender transmits it with cmpctblock. Excludes handshake and transport headers. CPU samples are host observations. No wall-clock network latency or candidate consensus admission measured.'}


def main():
    result = run()
    DESTINATION.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DESTINATION.parent, delete=False, encoding='utf-8') as out:
        temp = Path(out.name)
        try:
            json.dump(result, out, indent=2, sort_keys=True)
            out.write('\n')
        except BaseException:
            out.close()
            temp.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temp.read_text())['one_flight_total_B'] == result['one_flight_total_B'], 'dataset readback')
        os.replace(temp, DESTINATION)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({k: result[k] for k in ('status', 'mined_weight_WU', 'whole_block_reconstructions',
          'invertible_position_pairs', 'sidecar_frame_B', 'one_flight_total_B', 'one_flight_headroom_B', 'one_flight_fits')}))
    print(json.dumps({'dataset': str(DESTINATION), 'stock_total_B_by_missing_indexes':
                      [[s['missing_payment_indexes'], s['stock_total_B']] for s in result['samples']]}))


if __name__ == '__main__':
    main()

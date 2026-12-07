"""Measure Falcon relay encodings on a freshly mined Bitcoin Core regtest block.

Core validates the Taproot script paths and witness commitment. The harness
checks a separate PQ payment authorization carried in each annex. The relay
exchanges are serialized offline for a peer missing every non-coinbase tx.
"""
import argparse
import base64
import hashlib
import io
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from contextlib import ExitStack, contextmanager
from pathlib import Path

import oqs


RECEIPT = Path('benchmarks/pq_compact_block_joint_falcon_reply.json')
SCHEMA = 'sit-joint-falcon-relay/1'
ALGS = ('Falcon-padded-512', 'ML-DSA-44')
SIZES = ((897, 666), (1312, 2420))
MODES = {'stock': '', 'packed_key': 'k', 'trimmed_signature': 't', 'joint': 'j'}
MAGIC = bytes.fromhex('fabfb5da')
ANNEX = b'\x50SJR\x01'
AMOUNT = 1_000_000
Q = 12289
P = 2**256 - 2**32 - 977
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
NUMS = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def tagged(name, data):
    tag = sha(name.encode())
    return sha(tag + tag + data)


def le(n, width):
    return n.to_bytes(width, 'little')


def cs(n):
    if n < 253:
        return bytes([n])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([tag]) + le(n, width)
    raise ValueError('CompactSize overflow')


def field(data):
    return cs(len(data)) + data


def take(reader, n):
    check(0 <= n <= 4_000_000, 'field exceeds fixture limit')
    data = reader.read(n)
    check(len(data) == n, 'truncated field')
    return data


def count(reader):
    tag = take(reader, 1)[0]
    if tag < 253:
        return tag
    raw = take(reader, {253: 2, 254: 4, 255: 8}[tag])
    value = int.from_bytes(raw, 'little')
    check(cs(value) == bytes([tag]) + raw, 'nonminimal CompactSize')
    return value


def variable(reader):
    return take(reader, count(reader))


def end(reader):
    check(reader.read(1) == b'', 'trailing bytes')


class Tx:
    def __init__(self, version, txin, outputs, stack, locktime):
        self.version = version
        self.txin = txin
        self.outputs = outputs
        self.stack = stack
        self.locktime = locktime

    def wire(self, stack=None, stripped=False):
        outputs = cs(len(self.outputs)) + b''.join(value + field(script) for value, script in self.outputs)
        body = b'\x01' + self.txin + outputs
        if stripped:
            return self.version + body + self.locktime
        items = self.stack if stack is None else stack
        witness = cs(len(items)) + b''.join(field(item) for item in items)
        return self.version + b'\x00\x01' + body + witness + self.locktime

    @classmethod
    def read(cls, reader):
        version = take(reader, 4)
        check(take(reader, 3) == b'\x00\x01\x01', 'expected a one-input witness transaction')
        txin = take(reader, 36) + field(variable(reader)) + take(reader, 4)
        n = count(reader)
        check(1 <= n <= 64, 'output count outside fixture')
        outputs = [(take(reader, 8), variable(reader)) for _ in range(n)]
        n = count(reader)
        check(1 <= n <= 8, 'witness stack outside fixture')
        stack = [variable(reader) for _ in range(n)]
        return cls(version, txin, outputs, stack, take(reader, 4))


def add(left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u and (y + v) % P == 0:
        return None
    slope = ((3*x*x) * pow(2*y, -1, P) if left == right else (v-y) * pow(u-x, -1, P)) % P
    z = (slope*slope - x - u) % P
    return z, (slope*(x-z) - y) % P


def taproot(pk):
    script = b'\x20' + sha(pk) + b'\x75\x51'
    leaf = tagged('TapLeaf', b'\xc0' + field(script))
    scalar = int.from_bytes(tagged('TapTweak', NUMS + leaf), 'big')
    check(scalar < 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141, 'invalid tweak')
    x = int.from_bytes(NUMS, 'big')
    y = pow((x**3 + 7) % P, (P+1)//4, P)
    point = (x, y if y % 2 == 0 else P-y)
    base = G
    while scalar:
        if scalar & 1:
            point = add(point, base)
        base = add(base, base)
        scalar >>= 1
    x, y = point
    return b'\x51\x20' + x.to_bytes(32, 'big'), script, bytes([0xc0 | (y & 1)]) + NUMS


def digest(tx, prev_script):
    return tagged('Sitoshi/JointRelayFixture/v1', tx.wire(stripped=True) + le(AMOUNT, 8) + field(prev_script))


def pack_key(pk):
    check(len(pk) == 897 and pk[0] == 9, 'unexpected Falcon key format')
    bits = int.from_bytes(pk[1:], 'big')
    rank = 0
    for shift in range(511 * 14, -1, -14):
        digit = (bits >> shift) & 16383
        check(digit < Q, 'Falcon coefficient out of range')
        rank = rank * Q + digit
    return rank.to_bytes(870, 'big')


def unpack_key(data):
    check(len(data) == 870, 'packed key width')
    rank = int.from_bytes(data, 'big')
    bits = 0
    for i in range(512):
        rank, digit = divmod(rank, Q)
        bits |= digit << (14*i)
    check(rank == 0, 'unused key rank')
    return b'\x09' + bits.to_bytes(896, 'big')


def annex(alg, pk, sig):
    return ANNEX + bytes([alg]) + field(pk) + field(sig)


def parts(data):
    reader = io.BytesIO(data)
    check(take(reader, len(ANNEX)) == ANNEX, 'wrong fixture annex')
    alg = take(reader, 1)[0]
    check(alg in (0, 1), 'unknown algorithm')
    pk, sig = variable(reader), variable(reader)
    end(reader)
    return alg, pk, sig


def transform(tx, mode, decode=False):
    alg, pk, sig = parts(tx.stack[-1])
    compact_key = alg == 0 and mode in ('packed_key', 'joint')
    trimmed = alg == 0 and mode in ('trimmed_signature', 'joint')
    if decode:
        if compact_key:
            pk = unpack_key(pk)
        if trimmed:
            check(0 < len(sig) <= 666 and sig[-1] != 0, 'noncanonical trimmed signature')
            sig = sig.ljust(666, b'\x00')
    check((len(pk), len(sig)) == SIZES[alg], 'stock key or signature width')
    if not decode:
        if compact_key:
            pk = pack_key(pk)
        if trimmed:
            sig = sig.rstrip(b'\x00')
            check(bool(sig), 'empty trimmed signature')
    return tx.wire(stack=tx.stack[:-1] + [annex(alg, pk, sig)])


MASK = 2**64 - 1


def rot(x, k):
    return ((x << k) | (x >> (64-k))) & MASK


def siphash32(key, msg):
    check(len(msg) == 32 and len(key) == 16, 'short ID input width')
    k0, k1 = struct.unpack('<QQ', key)
    a, b = k0 ^ 0x736f6d6570736575, k1 ^ 0x646f72616e646f6d
    c, d = k0 ^ 0x6c7967656e657261, k1 ^ 0x7465646279746573

    def rounds(n):
        nonlocal a, b, c, d
        for _ in range(n):
            a = (a+b) & MASK
            b = rot(b,13) ^ a
            a = rot(a,32)
            c = (c+d) & MASK
            d = rot(d,16) ^ c
            a = (a+d) & MASK
            d = rot(d,21) ^ a
            c = (c+b) & MASK
            b = rot(b,17) ^ c
            c = rot(c,32)

    for word in (*struct.unpack('<QQQQ', msg), 32 << 56):
        d ^= word
        rounds(2)
        a ^= word
    c ^= 255
    rounds(4)
    return a ^ b ^ c ^ d


def frame(command, payload):
    name = command.encode('ascii')
    check(0 < len(name) <= 12, 'command field overflow')
    return MAGIC + name.ljust(12, b'\x00') + le(len(payload), 4) + hash256(payload)[:4] + payload


def merkle(nodes):
    while len(nodes) > 1:
        if len(nodes) % 2:
            nodes = nodes + [nodes[-1]]
        nodes = [hash256(nodes[i] + nodes[i+1]) for i in range(0, len(nodes), 2)]
    return nodes[0]


def read_block(raw):
    reader = io.BytesIO(raw)
    header = take(reader, 80)
    check(count(reader) == 17, 'expected coinbase and sixteen payments')
    txs = [Tx.read(reader) for _ in range(17)]
    end(reader)
    check(header + cs(17) + b''.join(tx.wire() for tx in txs) == raw, 'Core serialization mismatch')
    txids = [hash256(tx.wire(stripped=True)) for tx in txs]
    check(merkle(txids) == header[36:68], 'txid Merkle root mismatch')
    cb = txs[0]
    check(len(cb.stack) == 1 and len(cb.stack[0]) == 32, 'coinbase witness reserved value')
    prefix = bytes.fromhex('6a24aa21a9ed')
    commits = [s[6:38] for _, s in cb.outputs if len(s) >= 38 and s.startswith(prefix)]
    wroot = merkle([bytes(32)] + [hash256(tx.wire()) for tx in txs[1:]])
    check(commits and commits[-1] == hash256(wroot + cb.stack[0]), 'witness commitment mismatch')
    return header, txs


def replay(fixture):
    check(fixture['schema'] == SCHEMA, 'schema mismatch')
    check(siphash32(bytes(range(16)), bytes(range(32))) == 0x7127512f72f27cce, 'SipHash reference vector')
    raw = bytes.fromhex(fixture['block_hex'])
    header, txs = read_block(raw)
    bh = hash256(header)
    check(bh[::-1].hex() == fixture['core_block_hash'], 'Core header hash mismatch')
    cb, payments = txs[0].wire(), txs[1:]
    algs, keys, trim_lengths = [], set(), []
    for tx in payments:
        alg, pk, sig = parts(tx.stack[-1])
        prev, script, control = taproot(pk)
        check(tx.stack[:-1] == [script, control], 'enrollment commitment mismatch')
        message = digest(tx, prev)
        with oqs.Signature(ALGS[alg]) as verifier:
            check(verifier.verify(message, sig, pk), 'PQ signature verification failed')
            edited = bytes([message[0] ^ 1]) + message[1:]
            check(not verifier.verify(edited, sig, pk), 'changed payment digest accepted')
        keys.add(pk)
        algs.append(alg)
        if alg == 0:
            trim_lengths.append(len(sig.rstrip(b'\x00')))
    check(sorted(algs) == [0]*8 + [1]*8 and len(keys) == 16, 'wrong distinct-key panel')
    nonce = bytes(8)
    short_key = sha(header + nonce)[:16]
    ids = [le(siphash32(short_key, hash256(tx.wire())), 8)[:6] for tx in payments]
    check(len(set(ids)) == len(payments), 'ambiguous short IDs on fixture')
    announcement = header + nonce + cs(16) + b''.join(ids) + cs(1) + cs(0) + cb
    missing = bh + cs(16) + cs(1) + cs(0)*15
    full_inv = cs(1) + le(0x40000002, 4) + bh
    compact_inv = cs(1) + le(4, 4) + bh
    rows = {}
    for mode, flag in MODES.items():
        encoded = b''.join(transform(tx, mode) for tx in payments)
        direct = header + cs(17) + cb + encoded
        reply = bh + cs(16) + encoded
        for payload, is_direct in ((direct, True), (reply, False)):
            reader = io.BytesIO(payload)
            if is_direct:
                check(take(reader, 80) == header and count(reader) == 17, 'direct header')
                recovered_cb = Tx.read(reader).wire()
            else:
                check(take(reader, 32) == bh and count(reader) == 16, 'reply header')
                recovered_cb = cb
            recovered = [transform(Tx.read(reader), mode, decode=True) for _ in range(16)]
            end(reader)
            check(header + cs(17) + recovered_cb + b''.join(recovered) == raw, 'block recovery failed')
        d = [frame(flag+'getdata', full_inv), frame(flag+'block', direct)]
        c = [frame('getdata', compact_inv), frame('cmpctblock', announcement),
             frame(flag+'getblocktxn', missing), frame(flag+'blocktxn', reply)]
        db, cb_bytes = sum(map(len, d)), sum(map(len, c))
        rows[mode] = {'direct_frames_B': list(map(len, d)), 'compact_frames_B': list(map(len, c)),
                      'direct_B': db, 'compact_B': cb_bytes, 'compact_minus_matched_direct_B': cb_bytes-db}
    baseline = rows['stock']
    for row in rows.values():
        row['compact_minus_stock_direct_B'] = row['compact_B'] - baseline['direct_B']
        check(row['compact_minus_matched_direct_B'] == 236, 'all-missing framing difference')
    key_saving = baseline['compact_B'] - rows['packed_key']['compact_B']
    check(key_saving == 8*(897-870), 'key-only saving disagrees with serialized records')
    check(rows['packed_key']['compact_minus_stock_direct_B'] == 20, 'key-only control')
    return {'payments': len(payments), 'distinct_keys': len(keys), 'changed_digests_rejected': len(payments),
            'mined_block_B': len(raw), 'falcon_trimmed_lengths_B': trim_lengths, 'exchanges': rows}


@contextmanager
def node():
    binary = shutil.which('bitcoind')
    check(binary is not None, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='sit-joint-relay-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        proc = subprocess.Popen([binary, '-regtest', '-server=1', '-daemon=0', '-listen=0', '-connect=0',
                                 '-fallbackfee=0.00002000', '-datadir='+directory, '-rpcport='+str(port)],
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        cookie = Path(directory, 'regtest', '.cookie')
        def rpc(method, params=None, wallet=False):
            path = '/wallet/joint' if wallet else '/'
            body = json.dumps({'id': 'joint', 'method': method, 'params': [] if params is None else params}).encode()
            token = base64.b64encode(cookie.read_bytes().strip()).decode()
            req = urllib.request.Request(f'http://127.0.0.1:{port}'+path, data=body,
                                         headers={'Authorization': 'Basic '+token, 'Content-Type': 'application/json'})
            try:
                with urllib.request.urlopen(req, timeout=90) as response:
                    result = json.load(response)
            except urllib.error.HTTPError as exc:
                raise RuntimeError(f'{method} HTTP {exc.code}: {exc.read(1500)!r}') from exc
            check(not result.get('error'), f'{method}: {result.get("error")}')
            return result['result']
        try:
            deadline = time.monotonic() + 30
            while True:
                check(proc.poll() is None, 'bitcoind exited during startup')
                try:
                    info = rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            check(info['chain'] == 'regtest', 'unexpected network')
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                    proc.wait(timeout=15)
                except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired):
                    proc.kill()
                    proc.wait()


def mine():
    with node() as rpc, ExitStack() as contexts:
        rpc('createwallet', ['joint'])
        miner = rpc('getnewaddress', wallet=True)
        payout = bytes.fromhex(rpc('getaddressinfo', [miner], True)['scriptPubKey'])
        rpc('generatetoaddress', [101, miner])
        panel, destinations = [], {}
        for alg in [0, 1]*8:
            signer = contexts.enter_context(oqs.Signature(ALGS[alg]))
            pk = signer.generate_keypair()
            prev, script, control = taproot(pk)
            address = rpc('decodescript', [prev.hex()])['address']
            destinations[address] = '0.01000000'
            panel.append((alg, signer, pk, prev, script, control))
        check(len(destinations) == 16, 'funding address collision')
        funding = rpc('sendmany', {'dummy': '', 'amounts': destinations, 'fee_rate': 2}, True)
        funding_block = rpc('generatetoaddress', [1, miner])[0]
        funded = rpc('getrawtransaction', [funding, True, funding_block])
        outputs = {out['scriptPubKey']['hex']: out for out in funded['vout']}
        signed = []
        for alg, signer, pk, prev, script, control in panel:
            out = outputs[prev.hex()]
            check(out['value'] == 0.01, 'unexpected funding amount')
            prevout = bytes.fromhex(funding)[::-1] + le(out['n'], 4)
            tx = Tx(le(2, 4), prevout + b'\x00' + le(0xfffffffd, 4), [(le(AMOUNT-10000, 8), payout)], [], bytes(4))
            sig = signer.sign(digest(tx, prev))
            tx.stack = [script, control, annex(alg, pk, sig)]
            signed.append(tx.wire().hex())
        block_hash = rpc('generateblock', [miner, signed])['hash']
        check(rpc('getbestblockhash') == block_hash, 'fixture block did not become active')
        return {'schema': SCHEMA, 'core': rpc('getnetworkinfo')['subversion'],
                'liboqs': oqs.oqs_version(), 'core_block_hash': block_hash, 'block_hex': rpc('getblock', [block_hash, 0]),
                'scope': 'Core-mined regtest block; experimental annex authorization checked by liboqs. Offline v1 transport frames with BIP152 v2 short IDs, coinbase prefilled, all payments missing. Session setup excluded. Mode-specific experimental command names occupy the standard 12-byte field. The packed-key control uses a single base-12289 integer rank; only its width is shared with the archived radix-tree codec.'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if args.replay:
        fixture = json.loads(RECEIPT.read_text())
        measured = replay(fixture)
        check(measured == fixture['measurements'], 'archived measurements differ from replay')
    else:
        fixture = mine()
        measured = replay(fixture)
        fixture['measurements'] = measured
        RECEIPT.parent.mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile('w', dir=RECEIPT.parent, delete=False) as tmp:
            path = Path(tmp.name)
        try:
            path.write_text(json.dumps(fixture, indent=2)+'\n')
            saved = json.loads(path.read_text())
            check(replay(saved) == saved['measurements'], 'serialized receipt replay failed')
            os.replace(path, RECEIPT)
        finally:
            path.unlink(missing_ok=True)
    print(json.dumps({'status': 'replay_passed' if args.replay else 'passed', 'receipt': str(RECEIPT),
                      'core_block_hash': fixture['core_block_hash'], **measured}, sort_keys=True))


if __name__ == '__main__':
    main()

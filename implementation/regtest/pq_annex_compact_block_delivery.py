"""Measure BIP152 v2 delivery using two Bitcoin Core regtest blocks.

Core verifies the Taproot key-path signatures, including their annex commitments.
liboqs verifies the separately domain-separated PQ payment authorizations. The
annex is an experimental carrier. No PQ consensus deployment is assumed.
The relay encoder and receiver run in process with Bitcoin v1 message framing.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import struct
import subprocess
import tempfile

import oqs


N_PAYMENTS = 16
ALGS = ('Falcon-padded-512', 'ML-DSA-44')
FIELD = 2**256 - 2**32 - 977
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GEN = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
       0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
MASK = 2**64 - 1
MAGIC = bytes.fromhex('fabfb5da')
VERSION = struct.pack('<I', 2)
LOCK = bytes(4)
SEQ = bytes.fromhex('fdffffff')
DEFAULT_RECEIPT = Path('benchmarks/pq_annex_compact_block_delivery.json')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(b):
    return hashlib.sha256(b).digest()


def dsha(b):
    return sha(sha(b))


def tag(name, b):
    t = sha(name.encode('ascii'))
    return sha(t + t + b)


def cs(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def var(b):
    return cs(len(b)) + b


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, n):
        require(0 <= n <= len(self.data) - self.pos, 'short record')
        b = self.data[self.pos:self.pos + n]
        self.pos += n
        return b

    def count(self):
        marker = self.take(1)[0]
        if marker < 253:
            return marker
        n = int.from_bytes(self.take({253: 2, 254: 4, 255: 8}[marker]), 'little')
        require(cs(n)[0] == marker, 'nonminimal CompactSize')
        return n

    def blob(self):
        return self.take(self.count())

    def end(self):
        require(self.pos == len(self.data), 'trailing bytes')

    def transaction(self):
        start = self.pos
        self.take(4)
        witness = self.data[self.pos:self.pos + 2] == b'\x00\x01'
        if witness:
            self.take(2)
        inputs = self.count()
        require(inputs > 0, 'empty input vector')
        for _ in range(inputs):
            self.take(36)
            self.blob()
            self.take(4)
        for _ in range(self.count()):
            self.take(8)
            self.blob()
        if witness:
            for _ in range(inputs):
                for _ in range(self.count()):
                    self.blob()
        self.take(4)
        return self.data[start:self.pos]


def block_parts(raw):
    r = Reader(raw)
    header = r.take(80)
    txs = [r.transaction() for _ in range(r.count())]
    r.end()
    require(len(txs) == N_PAYMENTS + 1, 'unexpected block population')
    return header, txs


# Variable-time reference arithmetic on disposable regtest keys only.
def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % FIELD == 0:
        return None
    if x == u:
        slope = 3 * x * x * pow(2 * y, -1, FIELD) % FIELD
    else:
        slope = (v - y) * pow(u - x, -1, FIELD) % FIELD
    out = (slope * slope - x - u) % FIELD
    return out, (slope * (x - out) - y) % FIELD


def point(k):
    result, base = None, GEN
    while k:
        if k & 1:
            result = add(result, base)
        base = add(base, base)
        k >>= 1
    return result


def be32(x):
    return x.to_bytes(32, 'big')


def schnorr(secret, pub, msg):
    aux = tag('BIP0340/aux', secrets.token_bytes(32))
    masked = bytes(a ^ b for a, b in zip(be32(secret), aux))
    k = int.from_bytes(tag('BIP0340/nonce', masked + pub + msg), 'big') % ORDER
    require(k > 0, 'zero nonce')
    x, y = point(k)
    if y & 1:
        k = ORDER - k
    challenge = int.from_bytes(tag('BIP0340/challenge', be32(x) + pub + msg), 'big')
    return be32(x) + be32((k + challenge * secret) % ORDER)


def payment_fields(outpoint, amount, script):
    output = struct.pack('<Q', amount - 10000) + var(script)
    body = b'\x01' + outpoint + b'\x00' + SEQ + b'\x01' + output
    common = (b'\x00\x00' + VERSION + LOCK + sha(outpoint) + sha(struct.pack('<Q', amount))
              + sha(var(script)) + sha(SEQ) + sha(output))
    return body, common


def spend_digest(common, annex=None):
    spend = bytes([int(annex is not None)]) + bytes(4)
    if annex is not None:
        spend += sha(var(annex))
    return tag('TapSighash', common + spend)


def pq_message(base_digest, alg, pk):
    return tag('Sitoshi/compact-block/annex-payment/v1', bytes([alg]) + sha(pk) + base_digest)


def signed_tx(secret, pub, body, common, annex=None):
    items = [schnorr(secret, pub, spend_digest(common, annex))]
    if annex is not None:
        items.append(annex)
    witness = cs(len(items)) + b''.join(var(item) for item in items)
    return VERSION + b'\x00\x01' + body + witness + LOCK


def check_crypto(fundings, script, plain, pq):
    require(len(fundings) == len(plain) == len(pq) == N_PAYMENTS, 'payment count')
    txids = []
    for i, (fund, classical, hybrid) in enumerate(zip(fundings, plain, pq)):
        body, common = payment_fields(bytes.fromhex(fund['outpoint']), fund['value_sat'], script)
        prefix = VERSION + b'\x00\x01' + body
        for tx, expected in ((classical, 1), (hybrid, 2)):
            require(tx.startswith(prefix), 'stripped payment differs')
            r = Reader(tx[len(prefix):])
            require(r.count() == expected and len(r.blob()) == 64, 'Taproot signature framing')
            if expected == 2:
                a = Reader(r.blob())
                require(a.take(3) == b'\x50SQ' and a.take(1) == bytes([i % 2]), 'annex type')
                pk, sig = a.blob(), a.blob()
                a.end()
                msg = pq_message(spend_digest(common), i % 2, pk)
                with oqs.Signature(ALGS[i % 2]) as verifier:
                    require(verifier.verify(msg, sig, pk), 'PQ verification failed')
                    changed = bytes([msg[0] ^ 1]) + msg[1:]
                    require(not verifier.verify(changed, sig, pk), 'changed payment verified')
            require(r.take(4) == LOCK, 'locktime')
            r.end()
        require(dsha(classical) != dsha(hybrid), 'wtxid did not change')
        txids.append(dsha(VERSION + body + LOCK)[::-1].hex())
    require(len(set(txids)) == N_PAYMENTS, 'duplicate payment txid')
    return txids


def rol(x, k):
    return ((x << k) | (x >> (64 - k))) & MASK


def sipround(s):
    a, b, c, d = s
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


def siphash(key, msg):
    k0, k1 = struct.unpack('<QQ', key)
    a, b = 0x736f6d6570736575 ^ k0, 0x646f72616e646f6d ^ k1
    c, d = 0x6c7967656e657261 ^ k0, 0x7465646279746573 ^ k1
    cut = len(msg) // 8 * 8
    words = [w[0] for w in struct.iter_unpack('<Q', msg[:cut])]
    words.append(((len(msg) & 255) << 56) | int.from_bytes(msg[cut:], 'little'))
    for w in words:
        a, b, c, d = sipround(sipround((a, b, c, d ^ w)))
        a ^= w
    c ^= 255
    for _ in range(4):
        a, b, c, d = sipround((a, b, c, d))
    return a ^ b ^ c ^ d


def shortid(key, tx):
    return struct.pack('<Q', siphash(key, dsha(tx)))[:6]


def frame(command, payload):
    return (MAGIC + command.encode().ljust(12, b'\x00') + struct.pack('<I', len(payload))
            + dsha(payload)[:4] + payload)


def open_frame(command, wire):
    r = Reader(wire)
    require(r.take(4) == MAGIC and r.take(12) == command.encode().ljust(12, b'\x00'), 'message header')
    size = struct.unpack('<I', r.take(4))[0]
    checksum, payload = r.take(4), r.take(size)
    r.end()
    require(dsha(payload)[:4] == checksum, 'message checksum')
    return Reader(payload)


def exchange(raw, pool, expected_missing):
    header, txs = block_parts(raw)
    nonce = struct.pack('<Q', 2560)
    key = sha(header + nonce)[:16]
    ids = [shortid(key, tx) for tx in txs[1:]]
    require(len(set(ids)) == len(ids), 'short-ID collision in fixture')
    compact = frame('cmpctblock', header + nonce + cs(len(ids)) + b''.join(ids) + b'\x01\x00' + txs[0])
    r = open_frame('cmpctblock', compact)
    received_header, received_nonce = r.take(80), r.take(8)
    lookup_key = sha(received_header + received_nonce)[:16]
    wanted = [r.take(6) for _ in range(r.count())]
    require(r.count() == 1 and r.count() == 0, 'coinbase prefill')
    rebuilt = [r.transaction()]
    r.end()
    lookup = {}
    for tx in pool:
        sid = shortid(lookup_key, tx)
        require(sid not in lookup, 'ambiguous receiver pool')
        lookup[sid] = tx
    rebuilt.extend(lookup.get(sid) for sid in wanted)
    missing = [i for i, tx in enumerate(rebuilt) if tx is None]
    require(missing == expected_missing, 'receiver requested unexpected positions')
    request, reply = b'', b''
    if missing:
        previous = -1
        indexes = bytearray()
        for idx in missing:
            indexes.extend(cs(idx - previous - 1))
            previous = idx
        block_hash = dsha(received_header)
        request = frame('getblocktxn', block_hash + cs(len(missing)) + indexes)
        q = open_frame('getblocktxn', request)
        require(q.take(32) == dsha(header), 'requested block')
        selected, previous = [], -1
        for _ in range(q.count()):
            previous += q.count() + 1
            require(previous < len(txs), 'requested index')
            selected.append(txs[previous])
        q.end()
        reply = frame('blocktxn', dsha(header) + cs(len(selected)) + b''.join(selected))
        a = open_frame('blocktxn', reply)
        require(a.take(32) == block_hash and a.count() == len(missing), 'reply identity/count')
        for idx in missing:
            tx = a.transaction()
            require(shortid(lookup_key, tx) == wanted[idx - 1], 'reply short ID')
            rebuilt[idx] = tx
        a.end()
    require(received_header + cs(len(rebuilt)) + b''.join(rebuilt) == raw, 'block reconstruction differs from Core')
    return {'missing_block_positions': missing, 'cmpctblock_B': len(compact),
            'getblocktxn_B': len(request), 'blocktxn_B': len(reply),
            'two_way_B': len(compact) + len(request) + len(reply), 'full_block_message_B': len(frame('block', raw))}


def audit(record):
    key = bytes(range(16))
    require(siphash(key, b'') == 0x726fdb47dd0e0e31, 'SipHash empty reference vector')
    require(siphash(key, bytes(range(15))) == 0xa129ca6149be45e5, 'SipHash tail reference vector')
    raw = [bytes.fromhex(x) for x in record['core_raw_blocks']]
    parts = [block_parts(b) for b in raw]
    require(parts[0][0][4:36] == parts[1][0][4:36], 'different parent blocks')
    pools = [txs[1:] for _, txs in parts]
    txids = check_crypto(record['fundings'], bytes.fromhex(record['script']), *pools)
    for i, (header, txs) in enumerate(parts):
        require(dsha(header)[::-1].hex() == record['core_block_hashes'][i], 'Core block hash')
        require(txids == record['core_payment_txids'][i], 'Core txid disagreement')
        require([dsha(t)[::-1].hex() for t in txs[1:]] == record['core_payment_wtxids'][i], 'Core wtxid disagreement')
    panels = {}
    for name, absent in [('all_exact', []), ('one_falcon', [1]), ('one_mldsa', [2]),
                         ('all_falcon', list(range(1, 17, 2))), ('all_mldsa', list(range(2, 17, 2))),
                         ('none_cached', list(range(1, 17)))]:
        rows = []
        for b, pool in zip(raw, pools):
            rows.append(exchange(b, [tx for i, tx in enumerate(pool, 1) if i not in absent], absent))
        panels[name] = {'ordinary': rows[0], 'pq_annex': rows[1], 'incremental_PQ_B': rows[1]['two_way_B'] - rows[0]['two_way_B']}
    alternate = exchange(raw[1], pools[0], list(range(1, 17)))
    require(alternate == panels['none_cached']['pq_annex'], 'same-txid alternate accounting')
    require(panels['all_exact']['incremental_PQ_B'] == 0, 'unexpected matched-block size difference')
    for cell in panels.values():
        positions = cell['pq_annex']['missing_block_positions']
        delta = sum(len(pools[1][idx - 1]) - len(pools[0][idx - 1]) for idx in positions)
        require(cell['incremental_PQ_B'] == delta, 'paired wire delta disagrees with delivered transactions')
    return {'paired_panels': panels, 'all_same_txid_other_wtxid': alternate}


class Node:
    def __init__(self, directory):
        self.cli = shutil.which('bitcoin-cli')
        daemon = shutil.which('bitcoind')
        require(self.cli and daemon, 'bitcoin-cli and bitcoind must be on PATH')
        with socket.socket() as port:
            port.bind(('127.0.0.1', 0))
            rpcport = port.getsockname()[1]
        self.flags = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(rpcport)]
        self.process = subprocess.Popen([daemon, *self.flags, '-listen=0', '-connect=0', '-server=1', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

    def rpc(self, method, *args):
        lines = [x if isinstance(x, str) else json.dumps(x, separators=(',', ':')) for x in args]
        result = subprocess.run([self.cli, *self.flags, '-rpcwait', '-rpcwaittimeout=30', '-stdin', method],
                                input=''.join(x + '\n' for x in lines), text=True, capture_output=True, timeout=90)
        require(result.returncode == 0, method + ' failed ' + result.stderr.strip()[:1200])
        out = result.stdout.strip()
        try:
            return json.loads(out)
        except ValueError:
            return out

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def mine_pair(node):
    secret = secrets.randbelow(ORDER - 1) + 1
    x, y = point(secret)
    if y & 1:
        secret = ORDER - secret
    pub = be32(x)
    script = b'\x51\x20' + pub
    desc = node.rpc('getdescriptorinfo', 'raw(' + script.hex() + ')')['descriptor']
    hashes = node.rpc('generatetodescriptor', 100 + N_PAYMENTS, desc)
    fundings, ordinary, hybrid = [], [], []
    for i, h in enumerate(hashes[:N_PAYMENTS]):
        coinbase = node.rpc('getblock', h, 2)['tx'][0]
        outputs = [o for o in coinbase['vout'] if o['scriptPubKey']['hex'] == script.hex()]
        require(len(outputs) == 1 and outputs[0]['value'] == 50, 'unexpected regtest subsidy output')
        outpoint = bytes.fromhex(coinbase['txid'])[::-1] + struct.pack('<I', outputs[0]['n'])
        amount = 5000000000
        fundings.append({'outpoint': outpoint.hex(), 'value_sat': amount})
        body, common = payment_fields(outpoint, amount, script)
        ordinary.append(signed_tx(secret, pub, body, common))
        alg = i % 2
        with oqs.Signature(ALGS[alg]) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(pq_message(spend_digest(common), alg, pk))
        annex = b'\x50SQ' + bytes([alg]) + var(pk) + var(sig)
        hybrid.append(signed_tx(secret, pub, body, common, annex))
    record = {'schema': 'sit-pq-annex-compact-block/1', 'core': node.rpc('getnetworkinfo')['subversion'],
              'scope': 'Core-mined alternative regtest blocks. In-process BIP152 v2 serialization with v1 transport headers. Counts start at cmpctblock and end at reconstruction. Prior transaction relay, handshake, transport encryption, TCP overhead and latency are excluded.',
              'script': script.hex(), 'fundings': fundings, 'core_raw_blocks': [],
              'core_block_hashes': [], 'core_payment_txids': [], 'core_payment_wtxids': []}
    for index, batch in enumerate((ordinary, hybrid)):
        blockhash = node.rpc('generateblock', desc, [tx.hex() for tx in batch])['hash']
        require(node.rpc('getbestblockhash') == blockhash, 'block did not become active')
        txs = node.rpc('getblock', blockhash, 2)['tx'][1:]
        record['core_block_hashes'].append(blockhash)
        record['core_raw_blocks'].append(node.rpc('getblock', blockhash, 0))
        record['core_payment_txids'].append([tx['txid'] for tx in txs])
        record['core_payment_wtxids'].append([tx['hash'] for tx in txs])
        if index == 0:
            node.rpc('invalidateblock', blockhash)
            require(node.rpc('getbestblockhash') == hashes[-1], 'regtest branch reset')
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['measure', 'replay'])
    parser.add_argument('--receipt', type=Path, default=DEFAULT_RECEIPT)
    args = parser.parse_args()
    if args.mode == 'measure':
        with tempfile.TemporaryDirectory(prefix='sitoshi-compact-pq-') as directory:
            node = Node(directory)
            try:
                record = mine_pair(node)
            finally:
                node.close()
        record['results'] = audit(record)
        args.receipt.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=args.receipt.parent, delete=False) as tmp:
            pending = Path(tmp.name)
            try:
                json.dump(record, tmp, indent=2)
                tmp.write('\n')
                tmp.flush()
                os.fsync(tmp.fileno())
            except BaseException:
                pending.unlink(missing_ok=True)
                raise
        try:
            saved = json.loads(pending.read_text())
            require(audit(saved) == saved['results'], 'serialized receipt replay')
            os.replace(pending, args.receipt)
        finally:
            pending.unlink(missing_ok=True)
    else:
        record = json.loads(args.receipt.read_text())
        require(record['schema'] == 'sit-pq-annex-compact-block/1', 'receipt schema')
        require(audit(record) == record['results'], 'receipt replay mismatch')
    print(json.dumps({'status': args.mode + '_passed', 'receipt': str(args.receipt), 'results': record['results']}))


if __name__ == '__main__':
    main()

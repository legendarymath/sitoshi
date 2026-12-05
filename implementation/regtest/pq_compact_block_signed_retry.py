"""Measure BIP-152 v2 recovery payloads for mined ML-DSA witness carriers.

Core validates the P2WSH envelopes. The harness validates the research key lookup
and ML-DSA signatures. Carrier sizes describe this envelope, not R6.20 wire sizes.
The peer model serializes getblocktxn and blocktxn payloads; it excludes message
headers, the initial compact block, and network latency.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/pq_compact_block_signed_retry.json'
VERIFY = 'python3 implementation/regtest/pq_compact_block_signed_retry.py'
SCHEME = 'ML-DSA-44'
CASES = 4
MASK = (1 << 64) - 1


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, fmt, limit in [(253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)]:
        if n < limit:
            return bytes([marker]) + struct.pack(fmt, n)
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def rotate(x, n):
    return ((x << n) | (x >> (64 - n))) & MASK


def sipround(a, b, c, d):
    a = (a + b) & MASK
    b = rotate(b, 13) ^ a
    a = rotate(a, 32)
    c = (c + d) & MASK
    d = rotate(d, 16) ^ c
    a = (a + d) & MASK
    d = rotate(d, 21) ^ a
    c = (c + b) & MASK
    b = rotate(b, 17) ^ c
    return a, b, rotate(c, 32), d


def siphash(key, data):
    k0, k1 = struct.unpack('<QQ', key)
    a, b = 0x736f6d6570736575 ^ k0, 0x646f72616e646f6d ^ k1
    c, d = 0x6c7967656e657261 ^ k0, 0x7465646279746573 ^ k1
    end = len(data) - len(data) % 8
    words = [w for (w,) in struct.iter_unpack('<Q', data[:end])]
    words.append(((len(data) & 255) << 56) | int.from_bytes(data[end:], 'little'))
    for word in words:
        d ^= word
        for _ in range(2):
            a, b, c, d = sipround(a, b, c, d)
        a ^= word
    c ^= 255
    for _ in range(4):
        a, b, c, d = sipround(a, b, c, d)
    return a ^ b ^ c ^ d


class Node:
    def __init__(self, directory, port):
        self.options = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        self.process = None

    def start(self):
        daemon = shutil.which('bitcoind') or 'bitcoind'
        self.process = subprocess.Popen([daemon, *self.options, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-fallbackfee=0.0002', '-printtoconsole=0'])
        self.call('getblockcount')

    def call(self, method, *args, wallet=False):
        cmd = ['bitcoin-cli', *self.options, '-rpcwait', '-rpcwaittimeout=30']
        if wallet:
            cmd.append('-rpcwallet=relaybench')
        cmd.append(method)
        cmd.extend(x if isinstance(x, str) else json.dumps(x, separators=(',', ':')) for x in args)
        result = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
        if result.returncode:
            raise RuntimeError(f'{method}: {result.stderr.strip()}')
        output = result.stdout.strip()
        return json.loads(output) if output.startswith(('{', '[')) else output

    def close(self):
        if self.process is not None and self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def chunks(value):
    return [value[i:i + 520] for i in range(0, len(value), 520)]


def envelope(key_field, signature):
    items = chunks(key_field) + chunks(signature)
    script = b'\x75' * len(items) + b'\x51'
    return items, script


def fund(node, script):
    spk = (b'\x00\x20' + sha(script)).hex()
    address = node.call('decodescript', spk)['address']
    txid = node.call('sendtoaddress', address, '0.01000000', wallet=True)
    receipt = node.call('gettransaction', txid, wallet=True)
    outputs = node.call('decoderawtransaction', receipt['hex'])['vout']
    matches = [o for o in outputs if o['scriptPubKey']['hex'] == spk]
    check(len(matches) == 1 and str(matches[0]['value']) == '0.01', 'funding output mismatch')
    return bytes.fromhex(txid)[::-1] + struct.pack('<I', matches[0]['n'])


def payment(node, signer, pk, shared, destination):
    # In the shared layout the second input refers to input zero. Both inputs
    # have independent signatures. Fixed-width fields determine the P2WSH script.
    keys_on_wire = [pk, b'\x00' if shared else pk]
    scripts = [envelope(k, bytes(2420))[1] for k in keys_on_wire]
    points = [fund(node, script) for script in scripts]
    ins = compact(len(points)) + b''.join(p + b'\x00' + struct.pack('<I', 0xfffffffd) for p in points)
    outputs = b'\x01' + struct.pack('<Q', 1990000) + field(destination)
    version, locktime = struct.pack('<I', 2), bytes(4)
    stripped = version + ins + outputs + locktime
    variants = []
    for _ in range(2):
        witnesses = []
        for index, key_field in enumerate(keys_on_wire):
            digest = sha(b'Sitoshi/compact-relay-fixture/v1\x00' + stripped + struct.pack('<I', index))
            sig = signer.sign(digest)
            check(len(sig) == 2420, 'unexpected ML-DSA signature width')
            items, script = envelope(key_field, sig)
            check(script == scripts[index], 'witness script changed')
            split = len(chunks(key_field))
            transported = b''.join(items[:split])
            if shared and index == 1:
                check(transported == b'\x00', 'wrong key reference')
                lookup = keys_on_wire[transported[0]]
            else:
                lookup = transported
            check(lookup == pk and signer.verify(digest, b''.join(items[split:]), lookup), 'signature or key lookup failed')
            witnesses.append(compact(len(items) + 1) + b''.join(field(item) for item in [*items, script]))
        variants.append(version + b'\x00\x01' + ins + outputs + b''.join(witnesses) + locktime)
    txid = hash256(stripped)[::-1].hex()
    for raw in variants:
        decoded = node.call('decoderawtransaction', raw.hex())
        check(decoded['txid'] == txid and decoded['hash'] == hash256(raw)[::-1].hex(), 'Core disagrees on transaction identity')
    return txid, variants[0], variants[1]


def recovery(header, payments, mode):
    block_hash = hash256(header)
    nonce = 7421
    key = sha(header + struct.pack('<Q', nonce))[:16]
    def short(raw):
        return siphash(key, hash256(raw)) & ((1 << 48) - 1)
    # Check collision freedom on the actual fixture, including retry variants.
    raw_set = {raw for _, first, retry in payments for raw in (first, retry)}
    check(len({short(raw) for raw in raw_set}) == len(raw_set), 'fixture short-ID collision')
    cache = {} if mode == 'empty' else {short(row[1 if mode == 'saved' else 2]): row[1 if mode == 'saved' else 2] for row in payments}
    missing = [i for i, (_, raw, _) in enumerate(payments, start=1) if short(raw) not in cache]
    request = reply = b''
    if missing:
        previous = -1
        deltas = []
        for pos in missing:
            deltas.append(compact(pos - previous - 1))
            previous = pos
        request = block_hash + compact(len(missing)) + b''.join(deltas)
        reply = block_hash + compact(len(missing)) + b''.join(payments[i - 1][1] for i in missing)
    # Independently consume the messages for this small, one-byte-count fixture.
    recovered = dict(cache)
    if missing:
        check(request[:32] == reply[:32] == block_hash and request[32] == reply[32] == len(missing), 'recovery header mismatch')
        pos, offset = -1, 33
        for delta in request[33:]:
            pos += 1 + delta
            mined = payments[pos - 1][1]
            payload = reply[offset:offset + len(mined)]
            check(payload == mined, 'wrong transaction returned')
            recovered[short(payload)] = payload
            offset += len(mined)
        check(offset == len(reply), 'trailing recovery bytes')
    check(all(recovered[short(raw)] == raw for _, raw, _ in payments), 'reconstruction differs from mined block')
    return {'short_id_hits': len(payments) - len(missing), 'missing_indexes': missing, 'getblocktxn_payload_bytes': len(request), 'blocktxn_payload_bytes': len(reply), 'total_recovery_payload_bytes': len(request) + len(reply)}


def run(node):
    node.call('createwallet', 'relaybench')
    miner = node.call('getnewaddress', wallet=True)
    destination = bytes.fromhex(node.call('getaddressinfo', miner, wallet=True)['scriptPubKey'])
    node.call('generatetoaddress', 101, miner)
    layouts = {}
    with oqs.Signature(SCHEME) as signer:
        pk = signer.generate_keypair()
        check(len(pk) == 1312, 'unexpected public key width')
        for layout, shared in [('key_in_each_input', False), ('key_once_reference_input_zero', True)]:
            payments = [payment(node, signer, pk, shared, destination) for _ in range(CASES)]
            node.call('generatetoaddress', 1, miner)
            mined = node.call('generateblock', miner, [raw.hex() for _, raw, _ in payments])['hash']
            header = bytes.fromhex(node.call('getblockheader', mined, False))
            block = node.call('getblock', mined, 2)
            check(len(header) == 80 and hash256(header)[::-1].hex() == mined, 'wrong block header')
            check([t['txid'] for t in block['tx'][1:]] == [p[0] for p in payments], 'wrong block order')
            check([t['hash'] for t in block['tx'][1:]] == [hash256(p[1])[::-1].hex() for p in payments], 'mined witness differs')
            rows = {mode: recovery(header, payments, mode) for mode in ('saved', 'signed_again', 'empty')}
            same = sum(raw == retry for _, raw, retry in payments)
            check(rows['saved']['total_recovery_payload_bytes'] == 0 and rows['empty']['short_id_hits'] == 0, 'cache control failed')
            check(rows['signed_again']['short_id_hits'] == same, 'retry matches disagree with witness comparison')
            layouts[layout] = {'block': mined, 'core_transaction_weights_wu': [t['weight'] for t in block['tx'][1:]], 'txids': [p[0] for p in payments], 'mined_wtxids': [hash256(p[1])[::-1].hex() for p in payments], 'retry_wtxids': [hash256(p[2])[::-1].hex() for p in payments], 'byte_identical_retries': same, 'peer_cache': rows}
    cold = [v['peer_cache']['empty']['blocktxn_payload_bytes'] for v in layouts.values()]
    check(cold[0] > cold[1], 'shared key did not reduce full recovery payload')
    return {'result': 'PASS', 'verify_cmd': VERIFY, 'core': node.call('getnetworkinfo')['subversion'], 'liboqs_version': oqs.oqs_version() if hasattr(oqs, 'oqs_version') else None, 'algorithm': SCHEME, 'payments_per_layout': CASES, 'inputs_per_payment': 2, 'short_id_nonce': 7421, 'layouts': layouts, 'empty_cache_reply_bytes_saved_by_key_sharing': cold[0] - cold[1], 'scope': 'Explicitly mined regtest P2WSH carriers with off-chain ML-DSA checks. The once-per-transaction layout measures the key-sharing choice in SIT-BIP-0002 section 6 using this carrier framing. Recovery counts are serialized BIP-152 v2 payloads from a peer model. No live P2P timing or R6.20 validation is measured.'}


def main():
    vector_key = bytes(range(16))
    check(siphash(vector_key, b'') == 0x726fdb47dd0e0e31 and siphash(vector_key, bytes(range(15))) == 0xa129ca6149be45e5, 'SipHash-2-4 vector failure')
    with tempfile.TemporaryDirectory(prefix='sitoshi-pq-relay-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(directory, port)
        try:
            node.start()
            result = run(node)
        finally:
            node.close()
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write('\n')
        tmp = out.name
    os.replace(tmp, DATASET)
    print(json.dumps({'result': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'core': result['core'], 'peer_cache': {k: v['peer_cache'] for k, v in result['layouts'].items()}, 'empty_cache_reply_bytes_saved_by_key_sharing': result['empty_cache_reply_bytes_saved_by_key_sharing']}, sort_keys=True))


if __name__ == '__main__':
    main()

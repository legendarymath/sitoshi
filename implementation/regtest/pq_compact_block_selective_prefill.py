"""Measure BIP152 v2 selective prefilling on a Core-mined PQ annex fixture.

Run from the repository root. Mining uses a disposable local-only regtest node.
The network measurements serialize Bitcoin v1 transport frames in memory, starting
at getdata. A follow-up is one getblocktxn/blocktxn exchange. No RTT is assumed.
PQ signatures bind fixture payments off-chain. Bitcoin Core validates Taproot.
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

ALG = ('Falcon-padded-512', 'ML-DSA-44')
KEY_BYTES = (897, 1312)
SIG_BYTES = (666, 2420)
DEST = Path('benchmarks/pq_compact_block_selective_prefill.json')
MAGIC = bytes.fromhex('fabfb5da')
P = 2**256 - 2**32 - 977
G = (int('79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798', 16), int('483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8', 16))
INTERNAL = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')
MASK = (1 << 64) - 1


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def tagged(name, data):
    tag = sha(name.encode('ascii'))
    return sha(tag + tag + data)


def le(n, size):
    return n.to_bytes(size, 'little')


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if 0 <= n < 1 << (8 * width):
            return bytes([marker]) + le(n, width)
    raise ValueError('CompactSize out of range')


def blob(data):
    return compact(len(data)) + data


class Reader(io.BytesIO):
    def take(self, n):
        data = self.read(n)
        check(len(data) == n, 'truncated serialization')
        return data

    def count(self):
        first = self.take(1)[0]
        if first < 253:
            return first
        width = {253: 2, 254: 4, 255: 8}[first]
        raw = self.take(width)
        n = int.from_bytes(raw, 'little')
        check(compact(n) == bytes([first]) + raw, 'noncanonical CompactSize')
        return n

    def item(self):
        return self.take(self.count())

    def finish(self):
        check(self.read(1) == b'', 'trailing wire bytes')


def transaction(r):
    start = r.tell()
    version = r.take(4)
    ins = r.count()
    witness = ins == 0
    if witness:
        check(r.take(1) == b'\x01', 'unexpected transaction flags')
        ins = r.count()
    inputs = [(r.take(36), r.item(), r.take(4)) for _ in range(ins)]
    outs = [(r.take(8), r.item()) for _ in range(r.count())]
    stacks = [[r.item() for _ in range(r.count())] for _ in inputs] if witness else []
    lock = r.take(4)
    stripped = (version + compact(ins) + b''.join(p + blob(s) + q for p, s, q in inputs)
                + compact(len(outs)) + b''.join(v + blob(s) for v, s in outs) + lock)
    end = r.tell()
    r.seek(start)
    raw = r.take(end - start)
    return dict(raw=raw, base=stripped, txid=hash256(stripped), wid=hash256(raw),
                inputs=inputs, outs=outs, stacks=stacks)


def merkle(hashes):
    level = list(hashes)
    check(level, 'empty Merkle tree')
    while len(level) > 1:
        if len(level) % 2:
            level.append(level[-1])
        level = [hash256(a + b) for a, b in zip(level[::2], level[1::2])]
    return level[0]


def point_add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if a == b else (v-y) * pow(u-x, -1, P)) % P
    z = (slope*slope-x-u) % P
    return z, (slope*(x-z)-y) % P


def taproot(pk):
    # Only public data enters this calculation. The stock leaf drops the key
    # commitment and returns true. The PQ authorization is a fixture check.
    script = b'\x20' + sha(pk) + b'\x75\x51'
    leaf = tagged('TapLeaf', b'\xc0' + blob(script))
    tweak = int.from_bytes(tagged('TapTweak', INTERNAL + leaf), 'big')
    check(tweak < 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141, 'invalid tweak')
    x = int.from_bytes(INTERNAL, 'big')
    y = pow((x**3 + 7) % P, (P+1)//4, P)
    check(y*y % P == (x**3+7) % P, 'internal point')
    point = (x, P-y if y & 1 else y)
    addend = G
    while tweak:
        if tweak & 1:
            point = point_add(point, addend)
        addend = point_add(addend, addend)
        tweak >>= 1
    check(point is not None, 'infinite output key')
    key = point[0].to_bytes(32, 'big')
    return b'\x51\x20' + key, script, bytes([0xc0 | (point[1] & 1)]) + INTERNAL


def payment_digest(base, prev_value, prev_script):
    return tagged('Sitoshi/PrefillFixture', base + prev_value + blob(prev_script))


@contextmanager
def core():
    binary = shutil.which('bitcoind')
    check(binary, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-prefill-') as directory:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0',
                '-discover=0', '-printtoconsole=0', '-fallbackfee=0.0002',
                '-datadir=' + directory, '-rpcbind=127.0.0.1', '-rpcport=' + str(port)]
        process = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cookie = Path(directory, 'regtest', '.cookie')

        def rpc(method, params=(), wallet=False):
            auth = base64.b64encode(cookie.read_bytes()).decode('ascii')
            url = f'http://127.0.0.1:{port}' + ('/wallet/prefill' if wallet else '/')
            body = json.dumps(dict(jsonrpc='1.0', id='prefill', method=method, params=params)).encode()
            req = urllib.request.Request(url, body, {'Authorization': 'Basic '+auth, 'Content-Type': 'application/json'})
            try:
                with urllib.request.urlopen(req, timeout=90) as answer:
                    result = json.load(answer)
            except urllib.error.HTTPError as exc:
                raise RuntimeError(f'{method}: {exc.read(1200)!r}') from exc
            check(result['error'] is None, f'{method}: {result["error"]}')
            return result['result']

        try:
            deadline = time.monotonic() + 45
            while True:
                check(process.poll() is None, 'bitcoind exited during startup')
                try:
                    rpc('getblockcount')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.15)
            yield rpc
        finally:
            if process.poll() is None:
                try:
                    rpc('stop')
                    process.wait(timeout=15)
                except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired):
                    process.terminate()
                    try:
                        process.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait()


def mine():
    with core() as rpc, ExitStack() as signers:
        rpc('createwallet', ['prefill'])
        address = rpc('getnewaddress', [], True)
        rpc('generatetoaddress', [101, address])
        records, destinations = [], {}
        for pos in range(16):
            alg = pos % 2
            signer = signers.enter_context(oqs.Signature(ALG[alg]))
            pk = signer.generate_keypair()
            spk, script, control = taproot(pk)
            descriptor = rpc('getdescriptorinfo', ['rawtr(' + spk[2:].hex() + ')'])['descriptor']
            dest = rpc('deriveaddresses', [descriptor])[0]
            check(dest not in destinations, 'duplicate funding destination')
            destinations[dest] = 0.01
            records.append((alg, signer, pk, spk, script, control))
        funding_id = rpc('sendmany', dict(dummy='', amounts=destinations, fee_rate=2), True)
        rpc('generatetoaddress', [1, address])
        funding_hex = rpc('gettransaction', [funding_id], True)['hex']
        funding = transaction(Reader(bytes.fromhex(funding_hex)))
        check(funding['txid'][::-1].hex() == funding_id, 'funding transaction ID')
        payments = []
        for alg, signer, pk, spk, script, control in records:
            idx, = [i for i, (_, output) in enumerate(funding['outs']) if output == spk]
            amount, _ = funding['outs'][idx]
            check(int.from_bytes(amount, 'little') == 1000000, 'funding amount')
            vin = b'\x01' + funding['txid'] + le(idx, 4) + b'\x00' + le(0xffffffff, 4)
            vout = b'\x01' + le(990000, 8) + blob(spk)
            version, lock = le(2, 4), le(0, 4)
            base = version + vin + vout + lock
            sig = signer.sign(payment_digest(base, amount, spk))
            annex = bytes([0x50, alg]) + pk + sig
            witness = b'\x03' + blob(script) + blob(control) + blob(annex)
            payments.append((version + b'\x00\x01' + vin + vout + witness + lock).hex())
        block_id = rpc('generateblock', [address, payments])['hash']
        block = rpc('getblock', [block_id, 0])
        check(rpc('getbestblockhash') == block_id, 'generated block is not active')
        return dict(core_block_hash=block_id, block_hex=block, funding_hex=funding_hex,
                    core_version=rpc('getnetworkinfo')['subversion'],
                    liboqs=str(oqs.oqs_version()) if hasattr(oqs, 'oqs_version') else 'unreported')


def verify_fixture(fixture):
    raw = bytes.fromhex(fixture['block_hex'])
    r = Reader(raw)
    header = r.take(80)
    txs = [transaction(r) for _ in range(r.count())]
    r.finish()
    check(len(txs) == 17 and hash256(header)[::-1].hex() == fixture['core_block_hash'], 'block identity')
    check(merkle(t['txid'] for t in txs) == header[36:68], 'header Merkle root')
    coin = txs[0]
    check(coin['inputs'][0][0] == bytes(32) + le(0xffffffff, 4), 'coinbase outpoint')
    reserved, = coin['stacks'][0]
    check(len(reserved) == 32, 'coinbase reserved value')
    commits = [s[6:38] for _, s in coin['outs'] if len(s) >= 38 and s.startswith(bytes.fromhex('6a24aa21a9ed'))]
    root = merkle([bytes(32)] + [t['wid'] for t in txs[1:]])
    check(commits and commits[-1] == hash256(root + reserved), 'coinbase witness commitment')
    fr = Reader(bytes.fromhex(fixture['funding_hex']))
    funding = transaction(fr)
    fr.finish()
    keys, spent, positions = set(), set(), [[], []]
    with ExitStack() as stack:
        verifiers = [stack.enter_context(oqs.Signature(name)) for name in ALG]
        for pos, tx in enumerate(txs[1:], 1):
            inp, = tx['inputs']
            prev = inp[0]
            check(prev[:32] == funding['txid'] and prev not in spent, 'payment funding outpoint')
            spent.add(prev)
            value, spk = funding['outs'][int.from_bytes(prev[32:], 'little')]
            witness, = tx['stacks']
            script, control, annex = witness
            check(annex[:1] == b'\x50' and len(annex) >= 2 and annex[1] < len(ALG), 'annex tag')
            alg = annex[1]
            pk, sig = annex[2:2+KEY_BYTES[alg]], annex[2+KEY_BYTES[alg]:]
            check(len(sig) == SIG_BYTES[alg] and pk not in keys, 'signature framing or key reuse')
            keys.add(pk)
            check((spk, script, control) == taproot(pk), 'funding key commitment')
            check(tx['outs'] == [(le(990000, 8), spk)] and value == le(1000000, 8), 'fixture payment')
            digest = payment_digest(tx['base'], value, spk)
            check(verifiers[alg].verify(digest, sig, pk), 'PQ payment signature')
            changed = bytes([digest[0] ^ 1]) + digest[1:]
            check(not verifiers[alg].verify(changed, sig, pk), 'changed payment accepted')
            positions[alg].append(pos)
    check([len(p) for p in positions] == [8, 8], 'algorithm panel')
    return raw, header, txs, positions


def rot(x, n):
    return ((x << n) | (x >> (64-n))) & MASK


def sipround(v):
    a, b, c, d = v
    a = (a+b) & MASK
    b = rot(b, 13) ^ a
    a = rot(a, 32)
    c = (c+d) & MASK
    d = rot(d, 16) ^ c
    a = (a+d) & MASK
    d = rot(d, 21) ^ a
    c = (c+b) & MASK
    b = rot(b, 17) ^ c
    return a, b, rot(c, 32), d


def siphash(key, data):
    k0, k1 = struct.unpack('<QQ', key)
    a, b = 0x736f6d6570736575 ^ k0, 0x646f72616e646f6d ^ k1
    c, d = 0x6c7967656e657261 ^ k0, 0x7465646279746573 ^ k1
    tail = len(data) % 8
    padded = data + bytes(7-tail) + bytes([len(data) & 255])
    for word, in struct.iter_unpack('<Q', padded):
        a, b, c, d = sipround(sipround((a, b, c, d ^ word)))
        a ^= word
    c ^= 255
    for _ in range(4):
        a, b, c, d = sipround((a, b, c, d))
    return a ^ b ^ c ^ d


def frame(cmd, payload):
    return MAGIC + cmd.encode().ljust(12, b'\x00') + le(len(payload), 4) + hash256(payload)[:4] + payload


def receive(wire, cmd):
    r = Reader(wire)
    check(r.take(4) == MAGIC and r.take(12) == cmd.encode().ljust(12, b'\x00'), 'frame header')
    size = int.from_bytes(r.take(4), 'little')
    checksum, payload = r.take(4), r.take(size)
    r.finish()
    check(checksum == hash256(payload)[:4], 'frame checksum')
    return Reader(payload)


def deltas(indices):
    previous = -1
    for index in indices:
        yield compact(index-previous-1)
        previous = index


def inventory(kind, blockhash):
    payload = b'\x01' + le(kind, 4) + blockhash
    wire = frame('getdata', payload)
    r = receive(wire, 'getdata')
    check(r.count() == 1 and r.take(4) == le(kind, 4) and r.take(32) == blockhash, 'getdata inventory')
    r.finish()
    return wire


def exchange(header, txs, raw, missing, predicted):
    blockhash = hash256(header)
    nonce = le(0, 8)
    key = sha(header + nonce)[:16]
    short = [le(siphash(key, t['wid']), 8)[:6] for t in txs]
    check(len(set(short)) == len(txs), 'short-ID collision in fixture')
    pre = sorted({0} | predicted)
    compact_payload = (header + nonce + compact(len(txs)-len(pre))
                       + b''.join(s for i, s in enumerate(short) if i not in pre) + compact(len(pre))
                       + b''.join(d + txs[i]['raw'] for i, d in zip(pre, deltas(pre))))
    request = inventory(4, blockhash)
    announce = frame('cmpctblock', compact_payload)
    lengths = {'getdata': len(request), 'cmpctblock': len(announce)}
    r = receive(announce, 'cmpctblock')
    recv_header, recv_nonce = r.take(80), r.take(8)
    recv_key = sha(recv_header + recv_nonce)[:16]
    ids = [r.take(6) for _ in range(r.count())]
    prefills = r.count()
    slots = [None] * (len(ids)+prefills)
    pos = -1
    for _ in range(prefills):
        pos += 1 + r.count()
        check(pos < len(slots), 'prefilled index')
        slots[pos] = transaction(r)['raw']
    r.finish()
    cache = {le(siphash(recv_key, t['wid']), 8)[:6]: t['raw']
             for i, t in enumerate(txs) if i and i not in missing}
    vacancies = [i for i, item in enumerate(slots) if item is None]
    expected_ids = dict(zip(vacancies, ids))
    needed = []
    for i in vacancies:
        slots[i] = cache.get(expected_ids[i])
        if slots[i] is None:
            needed.append(i)
    check(needed == sorted(missing-predicted), 'receiver missing set')
    if needed:
        get = frame('getblocktxn', blockhash + compact(len(needed)) + b''.join(deltas(needed)))
        q = receive(get, 'getblocktxn')
        check(q.take(32) == blockhash, 'requested block hash')
        requested, i = [], -1
        for _ in range(q.count()):
            i += 1 + q.count()
            check(i < len(txs), 'getblocktxn index')
            requested.append(i)
        q.finish()
        reply = frame('blocktxn', blockhash + compact(len(requested)) + b''.join(txs[i]['raw'] for i in requested))
        q = receive(reply, 'blocktxn')
        check(q.take(32) == blockhash and q.count() == len(needed), 'blocktxn header')
        for i in needed:
            t = transaction(q)
            check(le(siphash(recv_key, t['wid']), 8)[:6] == expected_ids[i], 'reply short ID')
            slots[i] = t['raw']
        q.finish()
        lengths.update(getblocktxn=len(get), blocktxn=len(reply))
    check(recv_header + compact(len(slots)) + b''.join(slots) == raw, 'reconstructed block differs')
    return dict(missing=sorted(missing), prefilled_payments=sorted(predicted), requested=needed,
                followup_exchanges=int(bool(needed)), frames_B=lengths, total_B=sum(lengths.values()))


def measure(fixture):
    testkey = bytes(range(16))
    for length, expected in ((0, 0x726fdb47dd0e0e31), (15, 0xa129ca6149be45e5), (32, 0x7127512f72f27cce)):
        check(siphash(testkey, bytes(range(length))) == expected, 'SipHash-2-4 test vector')
    raw, header, txs, positions = verify_fixture(fixture)
    direct_request = inventory(0x40000002, hash256(header))
    direct_reply = frame('block', raw)
    check(receive(direct_reply, 'block').read() == raw, 'direct control')
    direct = len(direct_request) + len(direct_reply)
    rows = []
    for pair, (falcon, mldsa) in enumerate(zip(*positions)):
        choices = (set(), {falcon}, {mldsa}, {falcon, mldsa})
        for missing in choices:
            base = exchange(header, txs, raw, missing, set())
            for predicted in choices:
                row = exchange(header, txs, raw, missing, predicted) if predicted else base.copy()
                row.update(pair=pair, delta_vs_coinbase_only_B=row['total_B']-base['total_B'],
                           delta_vs_direct_B=row['total_B']-direct,
                           followups_saved=base['followup_exchanges']-row['followup_exchanges'])
                check(row['followups_saved'] == int(bool(missing) and missing <= predicted), 'prefill request accounting')
                rows.append(row)
    cold = exchange(header, txs, raw, set(range(1, 17)), set())
    check(len(rows) == 128 and cold['requested'] == list(range(1, 17)), 'panel coverage')
    return dict(scope='Regtest block, BIP152 v2 wtxids, v1 transport. Starts at getdata. Local cache is otherwise exact. No socket latency or deployed sender prediction rate measured.',
                direct_frames_B={'getdata': len(direct_request), 'block': len(direct_reply)}, direct_B=direct,
                block_B=len(raw), positions_by_algorithm=dict(zip(ALG, positions)), pq_valid=16,
                changed_digests_rejected=16, all_missing=cold, rows=rows)


def summary(receipt, status):
    result = receipt['measurement']
    single = [r for r in result['rows'] if len(r['missing']) == 1 and r['missing'] == r['prefilled_payments']]
    extra = [r for r in result['rows'] if not r['missing'] and len(r['prefilled_payments']) == 1]
    def ranges(rows):
        answer = {}
        for alg, positions in result['positions_by_algorithm'].items():
            values = [r['delta_vs_coinbase_only_B'] for r in rows if r['prefilled_payments'][0] in positions]
            answer[alg] = [min(values), max(values)]
        return answer
    return dict(status=status, block_hash=receipt['fixture']['core_block_hash'], rows=len(result['rows']),
                direct_B=result['direct_B'], cold_compact_B=result['all_missing']['total_B'],
                correct_single_prefill_delta_B=ranges(single), unnecessary_single_prefill_delta_B=ranges(extra),
                correct_single_predictions_eliminating_followup=sum(r['followups_saved'] for r in single))


def replay(path):
    receipt = json.loads(path.read_text(encoding='utf-8'))
    check(receipt['schema'] == 1 and measure(receipt['fixture']) == receipt['measurement'], 'receipt replay mismatch')
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', type=Path)
    args = parser.parse_args()
    if args.replay:
        print(json.dumps(summary(replay(args.replay), 'replay_passed'), sort_keys=True))
        return
    fixture = mine()
    receipt = dict(schema=1, fixture=fixture, measurement=measure(fixture))
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=DEST.parent) as stage:
        pending = Path(stage, 'receipt.json')
        pending.write_text(json.dumps(receipt, sort_keys=True, indent=2)+'\n', encoding='utf-8')
        replay(pending)
        os.replace(pending, DEST)
    print(json.dumps(summary(receipt, 'passed'), sort_keys=True))


if __name__ == '__main__':
    main()

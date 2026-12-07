"""Measure wallet-side BIP141 witness inclusion proofs on an isolated Core regtest.

The PQ signatures are carried in BIP341 annexes as in T2572. Core validates the
Schnorr spends. liboqs independently verifies the PQ signatures over the payment
sighashes before annex insertion. The two proof encodings are experimental wallet
formats. Their consumer already has a validated header and trusts block validity.
"""
import argparse
import hashlib
import io
import json
import os
import secrets
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
RECEIPT = ROOT / 'benchmarks' / 'pq_wallet_witness_inclusion_proofs.json'
ALGS = ('Falcon-padded-512', 'ML-DSA-44')
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
ZERO = bytes(32)
MARK = bytes.fromhex('6a24aa21a9ed')

def check(ok, why):
    if not ok:
        raise ValueError(why)

def sha(x):
    return hashlib.sha256(x).digest()

def dh(x):
    return sha(sha(x))

def tag(name, msg):
    h = sha(name.encode())
    return sha(h + h + msg)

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

def field(x):
    return cs(len(x)) + x

def take(f, n):
    x = f.read(n)
    check(len(x) == n, 'truncated record')
    return x

def count(f):
    b = take(f, 1)[0]
    if b < 253:
        return b
    raw = take(f, {253: 2, 254: 4, 255: 8}[b])
    n = int.from_bytes(raw, 'little')
    check(cs(n) == bytes([b]) + raw, 'noncanonical length')
    return n

def blob(f):
    return take(f, count(f))

def read_tx(f):
    start = f.tell()
    version = take(f, 4)
    ni = count(f)
    witness = ni == 0
    if witness:
        check(take(f, 1) == b'\x01', 'witness flags')
        ni = count(f)
    check(0 < ni <= 10000, 'input count')
    inputs = []
    for _ in range(ni):
        inputs.append(take(f, 36) + field(blob(f)) + take(f, 4))
    no = count(f)
    check(0 < no <= 10000, 'output count')
    outputs = [(take(f, 8), blob(f)) for _ in range(no)]
    ws = [[blob(f) for _ in range(count(f))] for _ in inputs] if witness else []
    lock = take(f, 4)
    base = version + cs(ni) + b''.join(inputs) + cs(no)
    base += b''.join(value + field(script) for value, script in outputs) + lock
    end = f.tell()
    f.seek(start)
    raw = take(f, end - start)
    return {'raw': raw, 'txid': dh(base), 'wid': dh(raw), 'inputs': inputs,
            'outputs': outputs, 'witness': ws}

def single_tx(raw):
    f = io.BytesIO(raw)
    tx = read_tx(f)
    check(not f.read(1), 'trailing transaction bytes')
    return tx

def levels(leaves):
    tree = [leaves]
    while len(tree[-1]) > 1:
        row = tree[-1]
        tree.append([dh(row[i] + row[min(i + 1, len(row) - 1)])
                     for i in range(0, len(row), 2)])
    return tree

def hints(tree, positions, witness):
    active = set(positions)
    out = []
    for depth, row in enumerate(tree[:-1]):
        for i in sorted(active):
            other = i ^ 1
            if other < len(row) and other not in active:
                if not (witness and depth == 0 and other == 0):
                    out.append(row[other])
        active = {i // 2 for i in active}
    return b''.join(out)

def recover_root(f, n, leaves, witness):
    active = dict(leaves)
    depth = 0
    while n > 1:
        parents = {}
        for parent in sorted({i // 2 for i in active}):
            left = parent * 2
            right = left + 1
            if left in active:
                a = active[left]
            elif witness and depth == 0 and left == 0:
                a = ZERO
            else:
                a = take(f, 32)
            if right >= n:
                b = a
            elif right in active:
                b = active[right]
            else:
                b = take(f, 32)
            parents[parent] = dh(a + b)
        n = (n + 1) // 2
        active = parents
        depth += 1
    return active[0]

def commitment(cb):
    check(len(cb['inputs']) == 1 and cb['inputs'][0][:36] == ZERO + b'\xff'*4, 'coinbase input')
    check(len(cb['witness']) == 1 and len(cb['witness'][0]) == 1, 'coinbase witness')
    reserve = cb['witness'][0][0]
    check(len(reserve) == 32, 'reserved value')
    matches = [s[6:38] for _, s in cb['outputs'] if len(s) >= 38 and s.startswith(MARK)]
    check(bool(matches), 'missing witness commitment')
    return reserve, matches[-1]

def pack(mode, txs, classic, wt, selected):
    # The verifier already has the header. Both records pay for the same envelope.
    common = bytes([mode]) + cs(len(txs)) + field(txs[0]['raw']) + hints(classic, [0], False)
    targets = cs(len(selected)) + b''.join(cs(i) + field(txs[i]['raw']) for i in selected)
    tail = (b''.join(hints(wt, [i], True) for i in selected) if mode == 0
            else hints(wt, selected, True))
    return common + targets + tail, len(common), len(targets), len(tail)

def unpack(packet, header):
    f = io.BytesIO(packet)
    mode = take(f, 1)[0]
    check(mode in (0, 1) and len(header) == 80, 'mode or header')
    n = count(f)
    check(1 < n <= 100000, 'transaction count')
    cb = single_tx(blob(f))
    check(recover_root(f, n, {0: cb['txid']}, False) == header[36:68], 'coinbase inclusion')
    reserve, expected = commitment(cb)
    k = count(f)
    check(0 < k < n, 'selection size')
    targets = {}
    last = 0
    for _ in range(k):
        i = count(f)
        check(last < i < n, 'positions must be distinct and ordered')
        targets[i] = single_tx(blob(f))
        last = i
    leaves = {i: t['wid'] for i, t in targets.items()}
    groups = [{i: h} for i, h in leaves.items()] if mode == 0 else [leaves]
    for group in groups:
        root = recover_root(f, n, group, True)
        check(dh(root + reserve) == expected, 'witness inclusion')
    check(not f.read(1), 'trailing proof bytes')
    return {i: tx['raw'] for i, tx in targets.items()}

def point_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    num, den = (3*x*x, 2*y) if a == b else (v-y, u-x)
    slope = num * pow(den, -1, P) % P
    out = (slope*slope - x - u) % P
    return out, (slope*(x-out) - y) % P

def mul(k):
    acc, base = None, G
    while k:
        if k & 1:
            acc = point_add(acc, base)
        base = point_add(base, base)
        k >>= 1
    return acc

def b32(n):
    return n.to_bytes(32, 'big')

def even_key():
    d = secrets.randbelow(N-1) + 1
    x, y = mul(d)
    return (N-d if y & 1 else d), b32(x)

def schnorr(d, pub, digest):
    # Ephemeral regtest fixture keys only.
    k, r = even_key()
    e = int.from_bytes(tag('BIP0340/challenge', r + pub + digest), 'big') % N
    return r + b32((k + e*d) % N)

def sighash(prev, amount, script, output, annex=None):
    msg = b'\x00' + u32(2) + u32(0) + sha(prev) + sha(u64(amount))
    msg += sha(field(script)) + sha(b'\xff'*4) + sha(output)
    msg += bytes([int(annex is not None)]) + u32(0)
    if annex is not None:
        msg += sha(field(annex))
    return tag('TapSighash', b'\x00' + msg)

def payment(prev, amount, script, d, pub, alg_index):
    output = u64(amount - 10000) + field(script)
    msg = sighash(prev, amount, script, output)
    with oqs.Signature(ALGS[alg_index]) as signer:
        pk = signer.generate_keypair()
        sig = signer.sign(msg)
    annex = b'\x50' + bytes([alg_index]) + field(pk) + field(sig)
    outer = schnorr(d, pub, sighash(prev, amount, script, output, annex))
    return (u32(2) + b'\x00\x01\x01' + prev + b'\x00' + b'\xff'*4 + b'\x01' + output
            + b'\x02' + field(outer) + field(annex) + u32(0))

def find_tool(name):
    path = shutil.which(name)
    check(path is not None, name + ' missing from PATH')
    return path

def mine_fixture():
    node, cli = find_tool('bitcoind'), find_tool('bitcoin-cli')
    with tempfile.TemporaryDirectory(prefix='pq-wallet-proof-') as temp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['-regtest', '-datadir=' + temp, '-rpcport=' + str(port)]
        proc = subprocess.Popen([node, *args, '-listen=0', '-connect=0', '-dnsseed=0',
                                 '-disablewallet=1', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        def rpc(method, *params):
            command = [cli, *args, '-rpcwait', '-rpcwaittimeout=30', method, *params]
            raw = subprocess.check_output(command, text=True, timeout=90).strip()
            try:
                return json.loads(raw, parse_float=Decimal)
            except json.JSONDecodeError:
                return raw
        try:
            check(rpc('getblockchaininfo')['chain'] == 'regtest', 'private chain')
            core = rpc('getnetworkinfo')['subversion']
            d, pub = even_key()
            script = b'\x51\x20' + pub
            address = rpc('decodescript', script.hex())['address']
            blocks = rpc('generatetoaddress', '116', address)
            payments, funding = [], []
            for j, bh in enumerate(blocks[:16]):
                cb = rpc('getblock', bh, '2')['tx'][0]
                out, = [v for v in cb['vout'] if v['scriptPubKey']['hex'] == script.hex()]
                amount = int(Decimal(str(out['value'])) * 100000000)
                prev = bytes.fromhex(cb['txid'])[::-1] + u32(out['n'])
                payments.append(payment(prev, amount, script, d, pub, j % 2).hex())
                funding.append({'prevout': prev.hex(), 'amount_sat': amount, 'script': script.hex()})
            bh = rpc('generateblock', address, json.dumps(payments))['hash']
            raw = rpc('getblock', bh, '0')
            check(rpc('getbestblockhash') == bh, 'Core did not connect payment block')
            return {'core': core, 'block_hash': bh, 'block_hex': raw, 'funding': funding}
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()

def reject(call, name):
    try:
        call()
    except ValueError:
        return
    raise ValueError(name + ' accepted')

def analyze(fixture):
    raw = bytes.fromhex(fixture['block_hex'])
    f = io.BytesIO(raw)
    header = take(f, 80)
    check(dh(header)[::-1].hex() == fixture['block_hash'], 'Core header hash')
    check(count(f) == 17, 'fixture transaction count')
    txs = [read_tx(f) for _ in range(17)]
    check(not f.read(1), 'trailing block bytes')
    classic = levels([t['txid'] for t in txs])
    wt = levels([ZERO] + [t['wid'] for t in txs[1:]])
    check(classic[-1][0] == header[36:68], 'transaction root')
    reserve, expected = commitment(txs[0])
    check(dh(wt[-1][0] + reserve) == expected, 'full-block witness root')
    check(len(fixture['funding']) == 16, 'funding count')
    signed = []
    for j, (tx, fund) in enumerate(zip(txs[1:], fixture['funding'])):
        prev = bytes.fromhex(fund['prevout'])
        script = bytes.fromhex(fund['script'])
        check(tx['inputs'] == [prev + b'\x00' + b'\xff'*4], 'funding outpoint')
        value, destination = tx['outputs'][0]
        check(tx['outputs'] == [(u64(fund['amount_sat'] - 10000), script)], 'payment output')
        outer, annex = tx['witness'][0]
        check(len(outer) == 64 and annex[:2] == bytes([80, j % 2]), 'annex framing')
        af = io.BytesIO(annex[2:])
        pk, sig = blob(af), blob(af)
        check(not af.read(1), 'annex trailing bytes')
        msg = sighash(prev, fund['amount_sat'], script, value + field(destination))
        changed = sighash(prev, fund['amount_sat'], script, u64(fund['amount_sat'] - 10001) + field(destination))
        with oqs.Signature(ALGS[j % 2]) as verifier:
            check(verifier.verify(msg, sig, pk), 'PQ payment signature')
            check(not verifier.verify(changed, sig, pk), 'changed payment accepted')
        signed.append({'position': j+1, 'algorithm': ALGS[j % 2], 'transaction_B': len(tx['raw']),
                       'public_key_B': len(pk), 'signature_B': len(sig), 'wtxid': tx['wid'][::-1].hex()})
    rows = []
    seen = set()
    for k in (1, 2, 4, 8, 16):
        for layout, positions in [('adjacent', list(range(1, k+1))),
                                  ('dispersed', [16] if k == 1 else [1 + 15*i//(k-1) for i in range(k)])]:
            if tuple(positions) in seen:
                continue
            seen.add(tuple(positions))
            row = {'layout': layout, 'positions': positions}
            for mode, name in enumerate(('independent', 'shared')):
                packet, envelope, targets, siblings = pack(mode, txs, classic, wt, positions)
                restored = unpack(packet, header)
                check(restored == {i: txs[i]['raw'] for i in positions}, 'recovered payment bytes')
                reject(lambda: unpack(packet[:-1], header), 'truncated packet')
                wrong_header = header[:36] + bytes([header[36] ^ 1]) + header[37:]
                reject(lambda: unpack(packet, wrong_header), 'different header root')
                edited = bytearray(packet)
                offset = packet.index(txs[positions[0]]['raw']) + len(txs[positions[0]]['raw']) - 5
                edited[offset] ^= 1
                reject(lambda: unpack(bytes(edited), header), 'edited payment witness')
                row[name] = {'packet_B': len(packet), 'common_envelope_B': envelope,
                             'indexed_transactions_B': targets, 'witness_path_B': siblings,
                             'packet_sha256': sha(packet).hex()}
            a, b = row['independent'], row['shared']
            check((a['common_envelope_B'], a['indexed_transactions_B']) ==
                  (b['common_envelope_B'], b['indexed_transactions_B']), 'unmatched control')
            row['saved_B'] = a['packet_B'] - b['packet_B']
            check(row['saved_B'] == a['witness_path_B'] - b['witness_path_B'] >= 0, 'proof accounting')
            if k == 1:
                check(row['saved_B'] == 0, 'singleton control')
            if k == 16:
                check(b['witness_path_B'] == 0 and row['saved_B'] > 0, 'complete witness tree')
            rows.append(row)
    return {'core_block_B': len(raw), 'header_supplied_out_of_band_B': 80,
            'full_block_excluding_known_header_B': len(raw)-80, 'payments': signed, 'panels': rows}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if args.replay:
        record = json.loads(RECEIPT.read_text())
        check(record['schema'] == 'sit-wallet-witness-proof/1', 'receipt schema')
        check(analyze(record['fixture']) == record['measurements'], 'offline receipt replay')
        print(json.dumps({'status': 'replay_passed', 'block_hash': record['fixture']['block_hash']}))
        return
    fixture = mine_fixture()
    measurements = analyze(fixture)
    record = {'schema': 'sit-wallet-witness-proof/1', 'fixture': fixture, 'measurements': measurements,
              'scope': 'Experimental wallet proof payloads. Trusted validated header supplied separately. Bitcoin P2P framing, peer discovery, CPU pricing and signature aggregation are outside these byte counts.'}
    RECEIPT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=RECEIPT.parent, delete=False) as fp:
        tmp = Path(fp.name)
        try:
            json.dump(record, fp, indent=2)
            fp.write('\n')
            fp.flush()
            os.fsync(fp.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        saved = json.loads(tmp.read_text())
        check(analyze(saved['fixture']) == saved['measurements'], 'serialized receipt replay')
        os.replace(tmp, RECEIPT)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'passed', 'core': fixture['core'], 'core_block_B': measurements['core_block_B'],
                      'panels': [{'positions': r['positions'], 'independent_B': r['independent']['packet_B'],
                                  'shared_B': r['shared']['packet_B'], 'saved_B': r['saved_B']}
                                 for r in measurements['panels']], 'receipt': str(RECEIPT.relative_to(ROOT))}))

if __name__ == '__main__':
    main()

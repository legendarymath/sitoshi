"""Measure lossless transaction-local relay of Taproot control paths on signed fixtures."""
import argparse
import base64
import hashlib
import io
import itertools
import json
import os
import platform
import statistics
import struct
import tempfile
import time
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
RECEIPT = ROOT / 'benchmarks/pq_taproot_control_path_relay.json'
ALGS = ('Falcon-padded-512', 'ML-DSA-44')
DEPTH = 6
VERSION = 0xd0  # Opaque experimental leaf. The harness checks the PQ authorization.
INTERNAL = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')
FIELD = 2**256 - 2**32 - 977
ORDER = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
GEN = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798, 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)
CASES = [('single', 1), ('cluster', 16), ('spread', 16), ('four', 16), ('distinct', 16), ('four', 64), ('distinct', 64)]
MODES = ('ordinary', 'seen_siblings', 'derived_branches')


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).digest()


def tag(name, data):
    prefix = sha(name.encode())
    return sha(prefix + prefix + data)


def u32(n):
    return struct.pack('<I', n)


def cs(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def vec(data):
    return cs(len(data)) + data


class Reader(io.BytesIO):
    def take(self, n):
        data = self.read(n)
        check(len(data) == n, 'truncated packet')
        return data

    def number(self):
        first = self.take(1)[0]
        if first < 253:
            return first
        suffix = self.take({253: 2, 254: 4, 255: 8}[first])
        value = int.from_bytes(suffix, 'little')
        check(cs(value) == bytes([first]) + suffix, 'nonminimal CompactSize')
        return value

    def vector(self, maximum):
        n = self.number()
        check(n <= maximum, 'field exceeds fixture profile')
        return self.take(n)


def leaf(script):
    return tag('TapLeaf', bytes([VERSION]) + vec(script))


def branch(a, b):
    return tag('TapBranch', min(a, b) + max(a, b))


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    xx, yy = b
    if x == xx and (y + yy) % FIELD == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, FIELD) if a == b else (yy-y) * pow(xx-x, -1, FIELD)) % FIELD
    out = (slope*slope - x - xx) % FIELD
    return out, (slope*(x-out) - y) % FIELD


def output_key(root):
    x = int.from_bytes(INTERNAL, 'big')
    y = pow((x**3 + 7) % FIELD, (FIELD+1)//4, FIELD)
    check(y*y % FIELD == (x**3+7) % FIELD, 'invalid internal key')
    point = (x, y if y % 2 == 0 else FIELD-y)
    scalar = int.from_bytes(tag('TapTweak', INTERNAL + root), 'big')
    check(scalar < ORDER, 'invalid tweak')
    power = GEN
    while scalar:
        if scalar & 1:
            point = add(point, power)
        power = add(power, power)
        scalar >>= 1
    check(point is not None, 'infinite output key')
    return point[0].to_bytes(32, 'big'), point[1] & 1


def script_for(index, label, pk):
    return b'\x01' + bytes([index % 2 + 1]) + b'\x20' + label + b'\x20' + sha(pk)


def placement(shape, i):
    if shape == 'distinct':
        return i, 0
    if shape == 'four':
        return i % 4, (13 * (i // 4)) % 64
    return 0, (i*13 if shape == 'spread' else i) % 64


def make_case(shape, n, signers, keys):
    case = f'{shape}-{n}'.encode()
    locations = [placement(shape, i) for i in range(n)]
    scripts = [script_for(i, sha(case + u32(i)), keys[i]) for i in range(n)]
    trees = {}
    for group, _ in locations:
        if group not in trees:
            trees[group] = [leaf(b'\x20' + sha(case + u32(group) + u32(k))) for k in range(64)]
    for script, (group, pos) in zip(scripts, locations):
        trees[group][pos] = leaf(script)
    paths = {}
    for group, bottom in trees.items():
        levels = [bottom]
        for _ in range(DEPTH):
            row = levels[-1]
            levels.append([branch(a, b) for a, b in zip(row[::2], row[1::2])])
        key, parity = output_key(levels[-1][0])
        paths[group] = (levels, b'\x51\x20' + key, bytes([VERSION | parity]) + INTERNAL)
    outpoints = [sha(case + b'fund' + u32(i)) + u32(0) for i in range(n)]
    amounts = [struct.pack('<Q', 100_000+i) for i in range(n)]
    prev_scripts = [paths[g][1] for g, _ in locations]
    sequence = u32(0xfffffffd)
    output = struct.pack('<Q', 100_000*n + n*(n-1)//2 - 1000) + vec(b'\x51\x20' + INTERNAL)
    prefix = u32(2) + b'\x00\x01' + cs(n) + b''.join(op + b'\x00' + sequence for op in outpoints) + b'\x01' + output
    lock = u32(0)
    common = (b'\x00\x00' + u32(2) + lock + sha(b''.join(outpoints)) + sha(b''.join(amounts))
              + sha(b''.join(map(vec, prev_scripts))) + sha(sequence*n) + sha(output) + b'\x02')
    witnesses = []
    for i, (group, pos) in enumerate(locations):
        levels, _, header = paths[group]
        control = header + b''.join(levels[h][(pos >> h)^1] for h in range(DEPTH))
        digest = tag('TapSighash', common + u32(i) + leaf(scripts[i]) + b'\x00' + u32(0xffffffff))
        witnesses.append((signers[i].sign(digest), keys[i], scripts[i], control))
    tx = ordinary(prefix, witnesses, lock)
    prevouts = [(a + vec(s)).hex() for a, s in zip(amounts, prev_scripts)]
    return tx, prevouts


def tx_header(r):
    start = r.tell()
    version = r.take(4)
    check(r.take(2) == b'\x00\x01', 'witness marker or flag')
    n = r.number()
    check(1 <= n <= 64, 'input count outside benchmark profile')
    ops, seq = [], []
    for _ in range(n):
        ops.append(r.take(36))
        r.vector(10000)
        seq.append(r.take(4))
    count = r.number()
    check(count == 1, 'output count outside benchmark profile')
    output = r.take(8) + vec(r.vector(10000))
    prefix = bytes(r.getbuffer()[start:r.tell()])
    return prefix, n, (version, ops, seq, output)


def ordinary(prefix, witnesses, lock):
    return prefix + b''.join(b'\x04' + b''.join(map(vec, w)) for w in witnesses) + lock


def parse_ordinary(packet):
    r = Reader(packet)
    prefix, n, base = tx_header(r)
    witnesses = []
    for _ in range(n):
        check(r.number() == 4, 'expected four witness items')
        sig, pk, script, cb = (r.vector(limit) for limit in (8000, 2048, 10000, 33+32*128))
        check(len(cb) >= 33 and (len(cb)-33) % 32 == 0 and cb[0] & 254 == VERSION, 'bad control block')
        witnesses.append((sig, pk, script, cb))
    lock = r.take(4)
    check(not r.read(1), 'trailing transaction data')
    return prefix, witnesses, lock, base


class Table:
    def __init__(self):
        self.ids = {}
        self.values = []

    def insert(self, value):
        if value not in self.ids:
            self.values.append(value)
            self.ids[value] = len(self.values)  # Zero is the literal marker.


def encode(tx, mode):
    if mode == 0:
        return b'\x00' + tx
    prefix, witnesses, lock, _ = parse_ordinary(tx)
    out = bytearray(bytes([mode]) + prefix)
    table = Table()
    for sig, pk, script, cb in witnesses:
        out.extend(vec(sig) + vec(pk) + vec(script) + cs((len(cb)-33)//32) + cb[:33])
        if mode == 2:
            table.insert(leaf(script))
    for _, _, script, cb in witnesses:
        cur = leaf(script) if mode == 2 else None
        for offset in range(33, len(cb), 32):
            sibling = cb[offset:offset+32]
            index = table.ids.get(sibling, 0)
            out.extend(cs(index))
            if not index:
                out.extend(sibling)
                table.insert(sibling)
            if mode == 2:
                cur = branch(cur, sibling)
                table.insert(cur)
    return bytes(out) + lock


def decode(packet):
    r = Reader(packet)
    mode = r.take(1)[0]
    if mode == 0:
        tx = r.read()
        parse_ordinary(tx)
        return tx
    check(mode in (1, 2), 'unknown mode')
    prefix, n, _ = tx_header(r)
    table = Table()
    headers = []
    for _ in range(n):
        items = tuple(r.vector(limit) for limit in (8000, 2048, 10000))
        depth = r.number()
        check(depth <= 128, 'path depth')
        header = r.take(33)
        check(header[0] & 254 == VERSION, 'leaf version')
        cur = leaf(items[2]) if mode == 2 else None
        if mode == 2:
            table.insert(cur)
        headers.append((items, depth, header, cur))
    witnesses = []
    for items, depth, header, cur in headers:
        cb = bytearray(header)
        for _ in range(depth):
            index = r.number()
            check(index <= len(table.values), 'unknown hash reference')
            if index:
                sibling = table.values[index-1]
            else:
                sibling = r.take(32)
                check(sibling not in table.ids, 'redundant literal')
                table.insert(sibling)
            cb.extend(sibling)
            if mode == 2:
                cur = branch(cur, sibling)
                table.insert(cur)
        witnesses.append(items + (bytes(cb),))
    lock = r.take(4)
    check(not r.read(1), 'trailing relay data')
    return ordinary(prefix, witnesses, lock)


def authenticate(tx, prevout_hex, shape, n, verifiers):
    _, witnesses, lock, (version, ops, sequences, output) = parse_ordinary(tx)
    check(n == len(witnesses) == len(prevout_hex), 'fixture dimension')
    amounts, spks = [], []
    for record in prevout_hex:
        r = Reader(bytes.fromhex(record))
        amounts.append(r.take(8))
        spks.append(r.vector(34))
        check(not r.read(1), 'prevout trailing data')
    roots = {}
    distinct = set()
    for i, (sig, pk, script, cb) in enumerate(witnesses):
        check(len(cb) == 33+32*DEPTH and cb[1:33] == INTERNAL, 'control profile')
        label = sha(f'{shape}-{n}'.encode() + u32(i))
        check(script == script_for(i, label, pk), 'script commitment')
        h = leaf(script)
        for offset in range(33, len(cb), 32):
            h = branch(h, cb[offset:offset+32])
        if h not in roots:
            roots[h] = output_key(h)
        key, parity = roots[h]
        check(spks[i] == b'\x51\x20' + key and cb[0] == VERSION | parity, 'funding output commitment')
        distinct.add(pk)
        fields = [b'\x00', b'\x00', version, lock, sha(b''.join(ops)), sha(b''.join(amounts)),
                  sha(b''.join(map(vec, spks))), sha(b''.join(sequences)), sha(output), b'\x02',
                  u32(i), leaf(script), b'\x00', b'\xff'*4]
        verify = verifiers[i % 2].verify
        check(verify(tag('TapSighash', b''.join(fields)), sig, pk), 'signed payment')
        fields[8] = sha(bytes([output[0] ^ 1]) + output[1:])
        check(not verify(tag('TapSighash', b''.join(fields)), sig, pk), 'changed amount accepted')
    check(len(roots) == len({placement(shape, i)[0] for i in range(n)}), 'tree count')
    check(len(distinct) == n, 'distinct enrolled keys')


def rejected(call, reason):
    try:
        call()
    except ValueError:
        return
    raise ValueError(reason)


def check_packets(tx, packets):
    for mode, packet in enumerate(packets):
        check(decode(packet) == tx, 'byte-exact round trip')
        rejected(lambda: decode(packet[:-1]), 'accepted truncation')
        rejected(lambda: decode(packet + b'x'), 'accepted trailing byte')
        if mode:
            r = Reader(packet)
            r.take(1)
            _, n, _ = tx_header(r)
            for _ in range(n):
                for limit in (8000, 2048, 10000):
                    r.vector(limit)
                r.number()
                r.take(33)
            offset = r.tell()
            rejected(lambda: decode(packet[:offset] + cs(65535) + packet[offset:]), 'accepted forward reference')
    rejected(lambda: decode(b'\x03'+tx), 'accepted unknown mode')


def sample(packets, tx):
    rounds = []
    for order in list(itertools.permutations(range(3))) * 2:
        elapsed = [0]*3
        for m in order:
            start = time.thread_time_ns()
            result = decode(packets[m])
            elapsed[m] = time.thread_time_ns() - start
            check(result == tx, 'timed decoding mismatch')
        rounds.append(elapsed)
    return rounds


def summarize(tx, packets, rounds):
    check(len(rounds) == 12 and all(len(r) == 3 and all(type(x) is int and x > 0 for x in r) for r in rounds), 'timing samples')
    best = min(range(3), key=lambda m: len(packets[m]))
    return {'ordinary_transaction_B': len(tx), 'framed_packet_B': dict(zip(MODES, map(len, packets))),
            'smallest_mode': MODES[best], 'net_saved_B_vs_unframed_tx': len(tx)-len(packets[best]),
            'derived_saved_B_vs_seen_siblings': len(packets[1])-len(packets[2]),
            'median_decode_cpu_ns': {name: statistics.median(r[i] for r in rounds) for i, name in enumerate(MODES)},
            'median_paired_derived_minus_seen_cpu_ns': statistics.median(r[2]-r[1] for r in rounds),
            'wtxid': sha(sha(tx))[::-1].hex()}


def run(action):
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    source = sha(Path(__file__).read_bytes()).hex()
    archive = {'schema': 'sitoshi-control-path-relay/1', 'source_sha256': source, 'cpu': cpu,
               'machine': platform.machine(), 'python': platform.python_version(), 'modes': MODES,
               'timing_order': list(itertools.permutations(range(3)))*2, 'rows': [],
               'scope': 'Synthetic one-output signed transactions with experimental leaves and distinct keys per input. Timings cover Python relay parse/reconstruction. PQ and Taproot authentication are checked outside timing. No chain inclusion, P2P negotiation or physical peer timing is measured.'}
    if action == 'replay':
        archive = json.loads(RECEIPT.read_text())
        check(archive['source_sha256'] == source and len(archive['rows']) == len(CASES), 'archive identity')
    signers = []
    verifiers = []
    try:
        for alg in ALGS:
            verifiers.append(oqs.Signature(alg))
        keys = []
        if action == 'measure':
            for i in range(64):
                signers.append(oqs.Signature(ALGS[i % 2]))
                keys.append(signers[-1].generate_keypair())
        for ix, (shape, n) in enumerate(CASES):
            if action == 'measure':
                tx, prev = make_case(shape, n, signers, keys)
            else:
                row = archive['rows'][ix]
                check((row['shape'], row['inputs']) == (shape, n), 'case identity')
                tx = base64.b64decode(row['transaction_b64'], validate=True)
                prev = row['prevouts_hex']
            authenticate(tx, prev, shape, n, verifiers)
            packets = [encode(tx, m) for m in range(3)]
            check_packets(tx, packets)
            rounds = sample(packets, tx) if action == 'measure' else row['decode_cpu_ns']
            summary = summarize(tx, packets, rounds)
            if action == 'measure':
                archive['rows'].append({'shape': shape, 'inputs': n, 'transaction_b64': base64.b64encode(tx).decode(),
                                        'prevouts_hex': prev, 'decode_cpu_ns': rounds, 'summary': summary})
            else:
                check(summary == row['summary'], 'archived summary mismatch')
        if action == 'measure':
            RECEIPT.parent.mkdir(exist_ok=True)
            with tempfile.NamedTemporaryFile(mode='w', dir=RECEIPT.parent, delete=False) as f:
                tmp = f.name
                json.dump(archive, f, separators=(',', ':'))
            os.replace(tmp, RECEIPT)
        print(json.dumps({'status': action+'_passed', 'receipt': str(RECEIPT.relative_to(ROOT)),
                          'cases': [{k: row[k] for k in ('shape', 'inputs', 'summary')} for row in archive['rows']]}))
    finally:
        for handle in signers + verifiers:
            handle.free()


if __name__ == '__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('action', choices=('measure', 'replay'))
    run(cli.parse_args().action)

"""Compare three lossless relay formats for pure SLH-DSA-SHA2-128s.

All formats include the same participant keys and 32-byte synthetic messages.
All eventually deliver the original 7856-byte signatures to stock verification.
The signed fixtures contain no wallet funds. Optional --save-dir retains public
raw packets for exact replay with --replay-dir on another machine.
"""
import argparse
import hashlib
import json
import os
import platform
import struct
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from statistics import median

import oqs

N = 16
HEIGHT = 9
WOTS = 560
AUTH = HEIGHT * N
SIG = 7856
PREFIX = SIG - WOTS - AUTH
LIMIT = 1024
SIZES = (16, 64, 256, 1024)
MAGIC = b'SLR1'
MODES = ('raw', 'unique', 'parents')
U16 = struct.Struct('>H')
H = lambda data: hashlib.sha256(data).digest()


def require(ok, why):
    if not ok:
        raise ValueError(why)


def algorithm():
    names = oqs.get_enabled_sig_mechanisms()
    for name in names:
        normalized = ''.join(c for c in name.lower() if c.isalnum())
        if normalized in ('slhdsapuresha2128s', 'slhdsasha2128s'):
            return name
    raise RuntimeError('Pure FIPS 205 SHA2-128s missing from liboqs')


def make_chunk(job):
    name, family, first, stop, shared_sk, shared_pk = job
    rows = []
    with oqs.Signature(name, secret_key=shared_sk) if shared_sk is not None else oqs.Signature(name) as signer:
        for i in range(first, stop):
            pk = shared_pk if shared_sk is not None else signer.generate_keypair()
            msg = H(b'Sitoshi/SLR1/payment' + family.encode('ascii') + i.to_bytes(4, 'big'))
            sig = signer.sign(msg)
            require(len(pk) == 32 and len(sig) == SIG, 'stock parameter mismatch')
            rows.append((pk, msg, sig))
    return rows


def top_leaf(pk, msg, prefix):
    # FIPS 205 pure mode, empty context. H_msg expands 30 bytes, all
    # contained in MGF1's first SHA-256 block. The FORS digest takes 21.
    r = prefix[:N]
    inner = H(r + pk + b'\x00\x00' + msg)
    block = H(r + pk[:N] + inner + bytes(4))
    tree = int.from_bytes(block[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def siblings(key_id, leaf):
    return [(key_id, h, (leaf >> h) ^ 1) for h in range(HEIGHT)]


def children(coord):
    key_id, h, i = coord
    return (key_id, h - 1, 2 * i), (key_id, h - 1, 2 * i + 1)


def parent(pk, coord, left, right):
    _, height, i = coord
    # Compressed TREE address: layer 6, tree 0, type 2, keypair 0,
    # parent height, parent index. SHA2-128s pads PK.seed to one block.
    address = bytes([6]) + bytes(8) + bytes([2]) + bytes(4) + struct.pack('>II', height, i)
    return H(pk[:N] + bytes(64 - N) + address + left + right)[:N]


def intern(table, coord, value):
    previous = table.setdefault(coord, value)
    require(previous == value, 'different literal at shared coordinate; use raw mode')


def ordered(coords):
    # Resolve every child before considering its parent, across all keys.
    return sorted(coords, key=lambda c: (c[1], c[0], c[2]))


def pack(rows, mode):
    require(0 < len(rows) <= LIMIT and mode in MODES, 'packet parameters')
    keys = list(dict.fromkeys(pk for pk, _, _ in rows))
    ids = {pk:i for i, pk in enumerate(keys)}
    data = bytearray(MAGIC + bytes([MODES.index(mode)]) + struct.pack('>HH', len(rows), len(keys)) + b''.join(keys))
    wots = {}
    nodes = {}
    for pk, msg, sig in rows:
        require(len(pk) == 32 and len(msg) == 32 and len(sig) == SIG, 'row length')
        k = ids[pk]
        data.extend(U16.pack(k) + msg)
        if mode == 'raw':
            data.extend(sig)
            continue
        prefix = sig[:PREFIX]
        data.extend(prefix)
        leaf = top_leaf(pk, msg, prefix)
        intern(wots, (k, leaf), sig[PREFIX:PREFIX + WOTS])
        for j, coord in enumerate(siblings(k, leaf)):
            start = PREFIX + WOTS + j * N
            intern(nodes, coord, sig[start:start + N])
    for coord in sorted(wots):
        data.extend(wots[coord])
    omitted = 0
    for coord in ordered(nodes):
        left, right = children(coord)
        if mode == 'parents' and left in nodes and right in nodes:
            computed = parent(keys[coord[0]], coord, nodes[left], nodes[right])
            require(computed == nodes[coord], 'parent disagrees with stock signature opening')
            omitted += 1
        else:
            data.extend(nodes[coord])
    return bytes(data), omitted


class Reader:
    def __init__(self, data):
        self.data = memoryview(data)
        self.pos = 0

    def take(self, size):
        end = self.pos + size
        require(end <= len(self.data), 'truncated packet')
        out = self.data[self.pos:end].tobytes()
        self.pos = end
        return out

    def integer(self):
        return U16.unpack(self.take(2))[0]


def unpack(packet):
    rd = Reader(packet)
    require(rd.take(4) == MAGIC, 'format magic')
    mode = rd.take(1)[0]
    require(mode < len(MODES), 'mode')
    count, nk = rd.integer(), rd.integer()
    require(1 <= nk <= count <= LIMIT, 'batch size')
    keys = [rd.take(32) for _ in range(nk)]
    require(len(set(keys)) == nk, 'duplicate key')
    rows = []
    entries = []
    need_wots = set()
    need_nodes = set()
    for _ in range(count):
        k = rd.integer()
        require(k < nk, 'unknown key')
        msg = rd.take(32)
        if mode == 0:
            rows.append((keys[k], msg, rd.take(SIG)))
            continue
        prefix = rd.take(PREFIX)
        leaf = top_leaf(keys[k], msg, prefix)
        entries.append((k, msg, prefix, leaf))
        need_wots.add((k, leaf))
        need_nodes.update(siblings(k, leaf))
    wots = {c:rd.take(WOTS) for c in sorted(need_wots)}
    nodes = {}
    for coord in ordered(need_nodes):
        left, right = children(coord)
        if mode == 2 and left in nodes and right in nodes:
            nodes[coord] = parent(keys[coord[0]], coord, nodes[left], nodes[right])
        else:
            nodes[coord] = rd.take(N)
    require(rd.pos == len(packet), 'trailing data')
    for k, msg, prefix, leaf in entries:
        auth = b''.join(nodes[c] for c in siblings(k, leaf))
        rows.append((keys[k], msg, prefix + wots[k, leaf] + auth))
    return rows


def check_framing(packet):
    bad = [packet[:-1], packet + b'\x00', packet[:4] + b'\xff' + packet[5:], packet[:5] + bytes(2) + packet[7:]]
    for item in bad:
        try:
            unpack(item)
        except ValueError:
            continue
        raise AssertionError('invalid framing accepted')


def measure(rows, verifier, family):
    packets = {}
    kept = {}
    for mode in MODES:
        packets[mode], kept[mode] = pack(rows, mode)
        require(unpack(packets[mode]) == rows, 'decoded rows differ from stock originals')
        check_framing(packets[mode])
    saved = len(packets['unique']) - len(packets['parents'])
    require(saved == N * kept['parents'], 'incremental byte accounting')
    if family == 'distinct':
        require(saved == 0, 'cross-key node reuse')
    if family == 'shared' and len(rows) == LIMIT:
        require(saved > 0, 'no stock opening reconstructed on the large shared panel')
    pk, msg, sig = rows[0]
    edited = bytes([sig[0] ^ 1]) + sig[1:]
    require(not verifier.verify(msg, edited, pk), 'changed signature accepted')
    require(not verifier.verify(H(msg), sig, pk), 'changed message accepted')
    decode = {m:[] for m in MODES}
    total = {m:[] for m in MODES}
    # Rotate the three modes so each occupies every execution position once.
    for shift in range(3):
        for mode in MODES[shift:] + MODES[:shift]:
            begin = time.thread_time_ns()
            restored = unpack(packets[mode])
            decoded = time.thread_time_ns()
            for pub, message, signature in restored:
                require(verifier.verify(message, signature, pub), 'stock signature verification failed')
            end = time.thread_time_ns()
            decode[mode].append(decoded - begin)
            total[mode].append(end - begin)
    delta = [a - b for a, b in zip(decode['parents'], decode['unique'])]
    receipt = {'family':family, 'signatures':len(rows), 'keys':len({r[0] for r in rows}), 'packet_bytes':{m:len(p) for m,p in packets.items()}, 'packet_sha256':{m:H(p).hex() for m,p in packets.items()}, 'parent_nodes_reconstructed':kept['parents'], 'incremental_bytes_saved':saved, 'raw_decode_thread_ns':decode, 'raw_decode_plus_stock_verify_thread_ns':total, 'median_paired_parent_minus_unique_decode_ns':median(delta)}
    print(json.dumps(receipt), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--save-dir', type=Path)
    parser.add_argument('--replay-dir', type=Path)
    args = parser.parse_args()
    require(not (args.save_dir and args.replay_dir), 'choose save or replay')
    name = algorithm()
    cpus = sorted(os.sched_getaffinity(0))
    print(json.dumps({'algorithm':name, 'liboqs':getattr(oqs, 'oqs_version', lambda:'unknown')(), 'machine':platform.machine(), 'timing_cpu':cpus[0], 'messages':'synthetic 32-byte payment digests', 'timing_scope':'Python decode and stock verify; fresh software dictionaries per pass'}), flush=True)
    if args.save_dir:
        args.save_dir.mkdir(parents=True, exist_ok=True)
    for family in ('shared', 'distinct'):
        filename = family + '.slr1'
        if args.replay_dir:
            raw = (args.replay_dir / filename).read_bytes()
            require(raw[:5] == MAGIC + b'\x00', 'replay requires raw stock signatures')
            rows = unpack(raw)
        else:
            sk = pk = None
            if family == 'shared':
                with oqs.Signature(name) as owner:
                    pk = owner.generate_keypair()
                    sk = owner.export_secret_key()
            jobs = [(name, family, i, i + 32, sk, pk) for i in range(0, LIMIT, 32)]
            with ProcessPoolExecutor(max_workers=min(32, len(cpus))) as pool:
                rows = [row for chunk in pool.map(make_chunk, jobs) for row in chunk]
            if args.save_dir:
                (args.save_dir / filename).write_bytes(pack(rows, 'raw')[0])
        require(len(rows) == LIMIT and len({r[1] for r in rows}) == LIMIT, 'fixture coverage')
        require(len({r[0] for r in rows}) == (1 if family == 'shared' else LIMIT), 'wrong key population')
        os.sched_setaffinity(0, {cpus[0]})
        try:
            with oqs.Signature(name) as verifier:
                for size in SIZES:
                    measure(rows[:size], verifier, family)
        finally:
            os.sched_setaffinity(0, cpus)
    print(json.dumps({'status':'passed', 'scope':'lossless off-chain relay; stock signatures verified individually; no block-work or device-memory estimate'}))


if __name__ == '__main__':
    main()

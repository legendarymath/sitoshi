"""Lossless SLH-DSA-SHA2-128s payment-bundle experiment. Run with python3.

The caller supplies an ordered list of (public key, exact message) pairs. The
wire carries the signature section only. Mode 0 carries stock signatures.
Mode 1 retains every WOTS signature and sends each addressed top-tree auth
node once. Mode 2 also shares WOTS signatures and derives available parents.
Each bundle is self-contained given its caller-supplied payment list. These
are transport encodings. Every payment still goes through stock verification.
"""
import hashlib
import json
import multiprocessing as mp
import os
import platform
import statistics
import time
from collections import defaultdict

import oqs

N = 16
HEIGHT = 9
WOTS = 35 * N
SIG = 7856
BASE = SIG - WOTS - HEIGHT * N
LIMIT = 1024


def sha(data):
    return hashlib.sha256(data).digest()


def method_name():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = ''.join(c for c in name.upper() if c.isalnum())
        if normalized in {'SLHDSAPURESHA2128S', 'SLHDSASHA2128S'}:
            return name
    raise RuntimeError('Pure FIPS 205 SHA2-128s is required. Enabled names: ' + str([s for s in oqs.get_enabled_sig_mechanisms() if '128' in s and 'SLH' in s.upper()]))


def top_leaf(pk, msg, randomizer):
    # FIPS 205 pure message, empty context. H_msg uses the first MGF1 block
    # for all 30 digest bytes in this parameter set. The tree field follows
    # the 21-byte FORS field. Its highest nine significant bits select a leaf.
    inner = sha(randomizer + pk + b'\x00\x00' + msg)
    digest = sha(randomizer + pk[:N] + inner + bytes(4))
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def parent(pk, height, index, left, right):
    # Compressed TREE address: layer 6, tree 0, type 2, zero keypair word.
    address = b'\x06' + bytes(8) + b'\x02' + bytes(4) + height.to_bytes(4, 'big') + index.to_bytes(4, 'big')
    return sha(pk[:N] + bytes(48) + address + left + right)[:N]


def check_meta(meta):
    if not 1 <= len(meta) <= LIMIT or any(len(pk) != 2 * N for pk, _ in meta):
        raise ValueError('invalid payment list or public key length')


def layout(meta, bases):
    groups = defaultdict(list)
    for row, ((pk, msg), base) in enumerate(zip(meta, bases)):
        groups[pk].append((row, top_leaf(pk, msg, base[:N])))
    return groups


def store_equal(table, key, value):
    if table.setdefault(key, value) != value:
        raise ValueError('different bytes at an address selected for sharing')


def reconstruct_tree(pk, leaves, mode, take_node):
    # Children can also imply an intermediate node that no path explicitly
    # requests. Keep it for the next level so its ancestors remain available.
    previous = {}
    paths = []
    emitted = 0
    for height in range(HEIGHT):
        wanted = {(leaf >> height) ^ 1 for leaf in leaves}
        implied = {i // 2 for i in previous if (i ^ 1) in previous} if mode == 2 else set()
        current = {}
        for index in sorted(wanted | implied):
            if index in implied:
                current[index] = parent(pk, height, index, previous[2 * index], previous[2 * index + 1])
            else:
                current[index] = take_node(height, index)
                emitted += 1
        paths.append(current)
        previous = current
    if 0 in previous and 1 in previous and parent(pk, HEIGHT, 0, previous[0], previous[1]) != pk[N:]:
        raise ValueError('top tree disagrees with public root')
    return paths, emitted


def raw_wire(signatures):
    return b'\x00' + b''.join(signatures)


def encode(meta, signatures, mode):
    check_meta(meta)
    if mode not in (1, 2) or len(meta) != len(signatures) or any(len(s) != SIG for s in signatures):
        raise ValueError('invalid encoder input')
    bases = [s[:BASE] for s in signatures]
    groups = layout(meta, bases)
    out = bytearray([mode])
    out.extend(b''.join(bases))
    wots_count = node_count = 0
    for pk, rows in groups.items():
        wots, nodes = {}, {}
        for row, leaf in rows:
            sig = signatures[row]
            store_equal(wots, row if mode == 1 else leaf, sig[BASE:BASE + WOTS])
            for height in range(HEIGHT):
                offset = BASE + WOTS + height * N
                store_equal(nodes, (height, (leaf >> height) ^ 1), sig[offset:offset + N])
        for key in sorted(wots):
            out.extend(wots[key])
        wots_count += len(wots)

        def emit(height, index):
            value = nodes[height, index]
            out.extend(value)
            return value

        paths, count = reconstruct_tree(pk, {leaf for _, leaf in rows}, mode, emit)
        node_count += count
        if any(paths[h][i] != value for (h, i), value in nodes.items()):
            raise ValueError('derived node differs from original bytes')
    if len(out) != 1 + len(meta) * BASE + wots_count * WOTS + node_count * N:
        raise AssertionError('wire accounting mismatch')
    return bytes(out), {'wots_records': wots_count, 'auth_nodes_sent': node_count}


def choose_wire(meta, signatures):
    raw = raw_wire(signatures)
    try:
        candidate, _ = encode(meta, signatures, 2)
    except ValueError:
        return raw
    return candidate if len(candidate) < len(raw) else raw


class Reader:
    def __init__(self, wire):
        self.wire = wire
        self.pos = 0

    def take(self, size):
        end = self.pos + size
        if end > len(self.wire):
            raise ValueError('truncated signature section')
        value = self.wire[self.pos:end]
        self.pos = end
        return value


def decode(meta, wire):
    check_meta(meta)
    if len(wire) > 1 + SIG * len(meta):
        raise ValueError('oversized signature section')
    reader = Reader(wire)
    mode = reader.take(1)[0]
    if mode == 0:
        result = [reader.take(SIG) for _ in meta]
    elif mode in (1, 2):
        bases = [reader.take(BASE) for _ in meta]
        result = [None] * len(meta)
        for pk, rows in layout(meta, bases).items():
            leaves = {leaf for _, leaf in rows}
            keys = {row for row, _ in rows} if mode == 1 else leaves
            wots = {key: reader.take(WOTS) for key in sorted(keys)}
            paths, _ = reconstruct_tree(pk, leaves, mode, lambda height, index: reader.take(N))
            for row, leaf in rows:
                auth = b''.join(paths[h][(leaf >> h) ^ 1] for h in range(HEIGHT))
                result[row] = bases[row] + wots[row if mode == 1 else leaf] + auth
    else:
        raise ValueError('unknown encoding')
    if reader.pos != len(wire):
        raise ValueError('trailing bytes')
    return result


def sign_job(job):
    method, owner, secret, first, stop = job
    rows = []
    with oqs.Signature(method, secret_key=secret) as signer:
        for serial in range(first, stop):
            msg = sha(b'Sitoshi SLH top-tree payment v1' + owner.to_bytes(2, 'big') + serial.to_bytes(4, 'big'))
            rows.append((owner, serial, msg, signer.sign(msg)))
    return rows


def fixtures(method, workers):
    # Use one additional authorization under each mixed-panel key for the
    # independent-key control. All secret keys here are fresh benchmark keys.
    public, jobs = {}, []
    for owner in range(65):
        count = LIMIT if owner == 0 else (9 if owner <= 32 else 1)
        with oqs.Signature(method) as signer:
            public[owner] = signer.generate_keypair()
            secret = signer.export_secret_key()
        for first in range(0, count, 8):
            jobs.append((method, owner, secret, first, min(count, first + 8)))
    records = {}
    with mp.get_context('fork').Pool(workers) as pool:
        for batch in pool.imap_unordered(sign_job, jobs):
            for owner, serial, msg, sig in batch:
                records[owner, serial] = ((public[owner], msg), sig)
    if len(set(public.values())) != len(public):
        raise AssertionError('duplicate fixture public key')
    return records


def panel(tag, rows, verifier):
    meta, signatures = map(list, zip(*rows))
    wires = [raw_wire(signatures)]
    counts = []
    for mode in (1, 2):
        wire, counter = encode(meta, signatures, mode)
        wires.append(wire)
        counts.append(counter)
    for wire in wires:
        if decode(meta, wire) != signatures:
            raise AssertionError('stock signature bytes changed')
        for bad in (wire[:-1], wire + b'\x00'):
            try:
                decode(meta, bad)
            except ValueError:
                continue
            raise AssertionError('incorrect length accepted')
    saved = len(wires[1]) - len(wires[2])
    wots_saved = WOTS * (counts[0]['wots_records'] - counts[1]['wots_records'])
    parent_saved = N * (counts[0]['auth_nodes_sent'] - counts[1]['auth_nodes_sent'])
    if saved != wots_saved + parent_saved:
        raise AssertionError('component savings disagree with serialized sizes')
    if tag == 'independent' and len(set(map(len, wires))) != 1:
        raise AssertionError('unexpected cross-key saving')
    if tag == 'shared' and len(rows) == LIMIT and min(wots_saved, parent_saved) <= 0:
        raise AssertionError('large shared-key fixture failed to exercise both reductions')
    readings = [[] for _ in wires]
    decode_readings = [[] for _ in wires]
    # Rotate order so every encoding is measured once in every position.
    for shift in range(3):
        for step in range(3):
            mode = (shift + step) % 3
            start = time.thread_time_ns()
            restored = decode(meta, wires[mode])
            decoded = time.thread_time_ns()
            for (pk, msg), sig in zip(meta, restored):
                if not verifier.verify(msg, sig, pk):
                    raise AssertionError('stock verification failed')
            finish = time.thread_time_ns()
            decode_readings[mode].append((decoded - start) / 1e6)
            readings[mode].append((finish - start) / 1e6)
    selected = choose_wire(meta, signatures)
    if decode(meta, selected) != signatures:
        raise AssertionError('selected encoding changed bytes')
    return {'layout': tag, 'payments': len(rows), 'keys': len({pk for pk, _ in meta}), 'section_bytes_modes_0_1_2': list(map(len, wires)), 'selected_mode': selected[0], 'selected_bytes': len(selected), 'raw_signature_bytes_without_selector': SIG * len(meta), 'counts_modes_1_2': counts, 'additional_wots_bytes_saved': wots_saved, 'additional_parent_bytes_saved': parent_saved, 'decode_median_cpu_ms_modes_0_1_2': list(map(statistics.median, decode_readings)), 'decode_and_verify_cpu_ms_modes_0_1_2': readings}


def main():
    method = method_name()
    cores = sorted(os.sched_getaffinity(0))
    records = fixtures(method, min(16, len(cores)))
    os.sched_setaffinity(0, {cores[0]})
    with oqs.Signature(method) as verifier:
        reports = [panel('shared', [records[0, i] for i in range(n)], verifier) for n in (16, 64, 256, LIMIT)]
        reports.append(panel('interleaved', [records[k, i] for i in range(8) for k in range(1, 33)], verifier))
        reports.append(panel('independent', [records[k, 8 if k <= 32 else 0] for k in range(1, 65)], verifier))
    # A byte-preserving transport must retain even inconsistent input. Only
    # the conflicting WOTS record differs, so address comparison is exercised.
    meta, sig = records[0, 0]
    changed = sig[:BASE] + bytes([sig[BASE] ^ 1]) + sig[BASE + 1:]
    fallback = choose_wire([meta, meta], [sig, changed])
    if fallback[0] != 0 or decode([meta, meta], fallback) != [sig, changed]:
        raise AssertionError('raw fallback lost original bytes')
    print(json.dumps({'status': 'PASS', 'method': method, 'liboqs': getattr(oqs, 'oqs_version', lambda: 'unknown')(), 'arch': platform.machine(), 'cpu': cores[0], 'reports': reports, 'scope': 'Ordered keys and exact messages supplied externally. One selector byte included in every section. Warm single-thread host CPU. No consensus weight, block capacity or aggregate-proof claim.'}), flush=True)


if __name__ == '__main__':
    main()

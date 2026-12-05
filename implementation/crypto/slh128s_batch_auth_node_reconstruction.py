"""Lossless batch transport for ordinary SHA2-128s signatures. Research codec.

Public inputs are an ordered list of (enrolled public key, exact message).
Wire order: magic, little-endian uint16 count, all R||FORS prefixes, unique
WOTS strings, then authentication nodes. Records use lexicographic address
order. A derived parent always uses children in left/right order. No secrets
are written by --save. Use --load to replay the identical public corpus.
"""
import argparse
import hashlib
import json
import os
import statistics
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import oqs

N = 16
LAYERS = 7
HEIGHT = 9
WOTS = 35 * N
PREFIX = N * (1 + 14 * 13)
SIG = PREFIX + LAYERS * (WOTS + HEIGHT * N)
LIMIT = 1024
SIZES = (16, 64, 256, 1024)
FULL = b'SLA0'
DERIVED = b'SLA1'


def profile(name):
    token = ''.join(c for c in name.lower() if c.isalnum())
    if token in ('slhdsapuresha2128s', 'slhdsasha2128s'):
        return b'\x00\x00'
    if token == 'sphincssha2128ssimple':
        return b''
    raise ValueError('unsupported SHA2-128s profile: ' + name)


def choose_algorithm():
    supported = []
    for name in oqs.get_enabled_sig_mechanisms():
        try:
            domain = profile(name)
        except ValueError:
            continue
        supported.append((len(domain), name))
    if not supported:
        raise RuntimeError('liboqs lacks a supported SHA2-128s signature implementation')
    return max(supported)[1]


def addresses(pk, msg, randomizer, domain):
    # H_msg output is 21 FORS bytes, 7 tree bytes and 2 leaf bytes.
    # MGF1-SHA256 needs only counter zero for this parameter set.
    if len(pk) != 32 or len(randomizer) != N:
        raise ValueError('invalid public key or randomizer')
    digest = hashlib.sha256(randomizer + pk + domain + msg).digest()
    indices = hashlib.sha256(randomizer + pk[:N] + digest + bytes(4)).digest()
    tree = int.from_bytes(indices[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(indices[28:30], 'big') & 511
    route = []
    for layer in range(LAYERS):
        wots = (pk, layer, tree, leaf)
        path = [(pk, layer, tree, h, (leaf >> h) ^ 1) for h in range(HEIGHT)]
        route.append((wots, path))
        leaf, tree = tree & 511, tree >> HEIGHT
    return route


def children(node):
    pk, layer, tree, h, i = node
    return (pk, layer, tree, h - 1, 2 * i), (pk, layer, tree, h - 1, 2 * i + 1)


def hash_parent(node, left, right):
    pk, layer, tree, h, i = node
    # Compressed SHA2 address: layer, tree, TREE type, zero keypair, height, index.
    addr = bytes([layer]) + tree.to_bytes(8, 'big') + b'\x02' + bytes(4)
    addr += h.to_bytes(4, 'big') + i.to_bytes(4, 'big')
    return hashlib.sha256(pk[:N] + bytes(64 - N) + addr + left + right).digest()[:N]


def derivable(node, available):
    if node[3] == 0:
        return False
    left, right = children(node)
    return left in available and right in available


def insert(records, key, value):
    if records.setdefault(key, value) != value:
        raise ValueError('inconsistent signature material at a shared address')


def encode(rows, domain, mode):
    if mode not in (FULL, DERIVED) or not 1 <= len(rows) <= LIMIT:
        raise ValueError('invalid mode or batch size')
    prefixes = []
    wots, nodes = {}, {}
    for pk, msg, sig in rows:
        if len(sig) != SIG:
            raise ValueError('unexpected signature length')
        prefixes.append(sig[:PREFIX])
        pos = PREFIX
        for key, path in addresses(pk, msg, sig[:N], domain):
            insert(wots, key, sig[pos:pos + WOTS])
            pos += WOTS
            for node in path:
                insert(nodes, node, sig[pos:pos + N])
                pos += N
        assert pos == len(sig)
    pieces = [mode, len(rows).to_bytes(2, 'little'), *prefixes]
    pieces.extend(wots[key] for key in sorted(wots))
    for node in sorted(nodes):
        if mode == DERIVED and derivable(node, nodes):
            left, right = children(node)
            if hash_parent(node, nodes[left], nodes[right]) != nodes[node]:
                raise ValueError('computed parent differs from original signature')
        else:
            pieces.append(nodes[node])
    return b''.join(pieces)


def decode(public, wire, domain):
    count = len(public)
    mode = wire[:4]
    if not 1 <= count <= LIMIT or mode not in (FULL, DERIVED):
        raise ValueError('batch header')
    if wire[4:6] != count.to_bytes(2, 'little') or len(wire) < 6 + PREFIX * count:
        raise ValueError('count or prefix length')
    pos = 6
    prefixes, routes = [], []
    key_set, node_set = set(), set()
    for pk, msg in public:
        prefix = wire[pos:pos + PREFIX]
        pos += PREFIX
        prefixes.append(prefix)
        route = addresses(pk, msg, prefix[:N], domain)
        routes.append(route)
        for key, path in route:
            key_set.add(key)
            node_set.update(path)
    ordered_nodes = sorted(node_set)
    skipped = {node for node in ordered_nodes if mode == DERIVED and derivable(node, node_set)}
    expected = pos + len(key_set) * WOTS + (len(node_set) - len(skipped)) * N
    if len(wire) != expected:
        raise ValueError('noncanonical payload length')
    wots, nodes = {}, {}
    for key in sorted(key_set):
        wots[key] = wire[pos:pos + WOTS]
        pos += WOTS
    for node in ordered_nodes:
        if node in skipped:
            left, right = children(node)
            nodes[node] = hash_parent(node, nodes[left], nodes[right])
        else:
            nodes[node] = wire[pos:pos + N]
            pos += N
    expanded = []
    for prefix, route in zip(prefixes, routes, strict=True):
        parts = [prefix]
        for key, path in route:
            parts.append(wots[key])
            parts.extend(nodes[node] for node in path)
        expanded.append(b''.join(parts))
    assert pos == len(wire)
    return expanded, len(skipped)


def message(group, index):
    return hashlib.sha256(b'Sitoshi/SLH-batch/v1/' + group + index.to_bytes(4, 'big')).digest()


def sign_chunk(args):
    alg, sk, start, end = args
    with oqs.Signature(alg, secret_key=sk) as signer:
        return [signer.sign(message(b'shared', i)) for i in range(start, end)]


def generate(alg):
    with oqs.Signature(alg) as signer:
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
    workers = min(16, len(os.sched_getaffinity(0)))
    chunk = 16
    jobs = [(alg, sk, i, min(i + chunk, LIMIT)) for i in range(0, LIMIT, chunk)]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        signatures = [sig for group in pool.map(sign_chunk, jobs) for sig in group]
    common = [(pk, message(b'shared', i), sig) for i, sig in enumerate(signatures)]
    distinct = []
    for i in range(16):
        with oqs.Signature(alg) as signer:
            other_pk = signer.generate_keypair()
            msg = message(b'independent', i)
            distinct.append((other_pk, msg, signer.sign(msg)))
    return common, distinct


def verify_all(verifier, public, signatures):
    for (pk, msg), sig in zip(public, signatures, strict=True):
        if not verifier.verify(msg, sig, pk):
            raise ValueError('ordinary liboqs verification failed')


def benchmark(rows, verifier, domain, distinct):
    public = [(pk, msg) for pk, msg, _ in rows]
    originals = [sig for _, _, sig in rows]
    raw = b''.join(originals)
    literal = encode(rows, domain, FULL)
    packed = encode(rows, domain, DERIVED)
    assert decode(public, literal, domain)[0] == originals
    expanded, parents = decode(public, packed, domain)
    assert expanded == originals and len(literal) - len(packed) == N * parents
    if distinct:
        assert len({pk for pk, _ in public}) == len(rows)
        assert parents == 0 and len(packed) == len(raw) + 6
    for malformed in (packed[:-1], packed + b'\x00'):
        try:
            decode(public, malformed, domain)
        except ValueError:
            pass
        else:
            raise AssertionError('invalid payload length accepted')
    changed = bytearray(packed)
    changed[6 + N] ^= 1
    altered, _ = decode(public, bytes(changed), domain)
    pk, msg = public[0]
    assert not verifier.verify(msg, altered[0], pk)
    timings = {'ordinary': [], 'batch': []}
    for iteration in range(6):
        for name in (('ordinary', 'batch') if iteration % 2 == 0 else ('batch', 'ordinary')):
            start = time.thread_time_ns()
            if name == 'batch':
                verify_all(verifier, public, decode(public, packed, domain)[0])
            else:
                verify_all(verifier, public, originals)
            timings[name].append(time.thread_time_ns() - start)
    return {'payments': len(rows), 'ordinary_bytes': len(raw), 'address_dedup_bytes': len(literal),
            'derived_node_bytes': len(packed), 'saved_vs_ordinary_bytes': len(raw) - len(packed),
            'merkle_nodes_recomputed': parents, 'below_50000_payload_bytes': len(packed) < 50000,
            'wire_sha256': hashlib.sha256(packed).hexdigest(), 'thread_cpu_ns': timings,
            'ordinary_median_ms': statistics.median(timings['ordinary']) / 1e6,
            'decode_plus_verify_median_ms': statistics.median(timings['batch']) / 1e6,
            'paired_cpu_ratio_median': statistics.median(b / a for a, b in zip(timings['ordinary'], timings['batch'], strict=True))}


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--save', type=Path, help='write a fresh public fixture for replay')
    group.add_argument('--load', type=Path, help='replay a saved public fixture')
    args = parser.parse_args()
    if args.load:
        doc = json.loads(args.load.read_text())
        alg = doc['algorithm']
        common, distinct = [[tuple(bytes.fromhex(s) for s in row) for row in rows] for rows in doc['groups']]
    else:
        alg = choose_algorithm()
        common, distinct = generate(alg)
    domain = profile(alg)
    assert SIG == 7856 and len(common) == LIMIT and len(distinct) == 16
    assert len({pk for pk, _, _ in common}) == 1
    assert len({msg for _, msg, _ in common + distinct}) == LIMIT + 16
    affinity = os.sched_getaffinity(0)
    cpu = min(affinity)
    os.sched_setaffinity(0, {cpu})
    try:
        with oqs.Signature(alg) as verifier:
            shared = [benchmark(common[:n], verifier, domain, False) for n in SIZES]
            control = benchmark(distinct, verifier, domain, True)
    finally:
        os.sched_setaffinity(0, affinity)
    if args.save:
        groups = [[[s.hex() for s in row] for row in rows] for rows in (common, distinct)]
        with args.save.open('x') as output:
            json.dump({'algorithm': alg, 'groups': groups}, output, separators=(',', ':'))
    print(json.dumps({'status': 'PASS', 'algorithm': alg, 'message_prefix_hex': domain.hex(),
                      'library_version': oqs.oqs_version() if hasattr(oqs, 'oqs_version') else None,
                      'cpu': cpu, 'shared_key': shared, 'independent_key_control': control,
                      'scope': 'Python codec and stock native verification on synthetic payment digests. Exact algorithm name identifies FIPS pure or legacy SPHINCS+ simple. Counts include the six-byte batch header. Keys and messages are supplied to both paths. Measurements exclude transaction framing, signing, relay and consensus work pricing.'}, sort_keys=True))


if __name__ == '__main__':
    main()

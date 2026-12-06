import concurrent.futures
import hashlib
import io
import json
import os
import platform
import statistics
import struct
import time

import oqs


# Fixed FIPS 205 SLH-DSA-SHA2-128s layout. All byte counts below are checked
# against actual signatures. The transport receives the funded public keys and
# payment messages in input order from its caller.
ALG = 'SLH_DSA_PURE_SHA2_128S'
N = 16
LAYERS = 7
HEIGHT = 9
WOTS = 35 * N
PREFIX = N + 14 * (12 + 1) * N
FIXED = PREFIX + LAYERS * WOTS
SIG_BYTES = FIXED + LAYERS * HEIGHT * N
HEADER = struct.Struct('>4sBH')
MAGIC = b'SAP1'
FORWARD, WHOLE = 0, 1
LIMIT = 1024


def check(condition, message):
    if not condition:
        raise ValueError(message)


def exact(stream, size):
    data = stream.read(size)
    check(len(data) == size, 'truncated wire')
    return data


def split_signature(sig):
    check(len(sig) == SIG_BYTES, 'signature size')
    fixed = bytearray(sig[:PREFIX])
    auth = []
    off = PREFIX
    for _ in range(LAYERS):
        fixed.extend(sig[off:off + WOTS])
        off += WOTS
        for _ in range(HEIGHT):
            auth.append(sig[off:off + N])
            off += N
    check(off == len(sig), 'signature layout')
    return bytes(fixed), auth


def path_keys(pk, msg, randomness):
    check(len(pk) == 2 * N and len(randomness) == N, 'public input length')
    # Pure signing with empty context prefixes the application message with 00 00.
    inner = hashlib.sha256(randomness + pk + b'\x00\x00' + msg).digest()
    seed = randomness + pk[:N] + inner
    # H_msg needs 30 bytes, all from counter zero of MGF1-SHA256.
    digest = hashlib.sha256(seed + bytes(4)).digest()
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:30], 'big') & 511
    keys = []
    for layer in range(LAYERS):
        for height in range(HEIGHT):
            keys.append((pk, layer, tree, height, (leaf >> height) ^ 1))
        leaf, tree = tree & 511, tree >> HEIGHT
    return keys


def parent_value(pk, layer, tree, height, index, left, right):
    # FIPS 205 compressed TREE address. The key-pair word is zero for TREE.
    addr = struct.pack('>BQBIII', layer, tree, 2, 0, height, index)
    return hashlib.sha256(pk[:N] + bytes(64 - N) + addr + left + right).digest()[:N]


class NodeCache:
    def __init__(self):
        self.values = {}
        self.top_root_checks = 0

    def insert(self, key, value):
        values = self.values
        while key not in values:
            values[key] = value
            pk, layer, tree, height, index = key
            if height == HEIGHT:
                if layer == LAYERS - 1:
                    check(tree == 0 and value == pk[N:], 'reconstructed public root')
                    self.top_root_checks += 1
                return
            sibling = values.get((pk, layer, tree, height, index ^ 1))
            if sibling is None:
                return
            left, right = (sibling, value) if index & 1 else (value, sibling)
            key = (pk, layer, tree, height + 1, index >> 1)
            value = parent_value(*key, left, right)
        check(values[key] == value, 'inconsistent Merkle node')


def schedule(paths, mode):
    # Dict insertion order specifies the tie-break. Heights ascend only in
    # whole-transaction mode. Both modes eagerly derive every available parent.
    distinct = dict.fromkeys(key for path in paths for key in path)
    if mode == FORWARD:
        return distinct
    check(mode == WHOLE, 'unknown schedule')
    return sorted(distinct, key=lambda key: key[3])


def encode(public_inputs, signatures, mode):
    count = len(public_inputs)
    check(0 < count <= LIMIT and count == len(signatures), 'input count')
    out = bytearray(HEADER.pack(MAGIC, mode, count))
    paths, supplied = [], {}
    for (pk, msg), sig in zip(public_inputs, signatures):
        fixed, auth = split_signature(sig)
        path = path_keys(pk, msg, fixed[:N])
        out.extend(fixed)
        paths.append(path)
        for key, value in zip(path, auth):
            check(supplied.setdefault(key, value) == value, 'conflicting source nodes')
    cache = NodeCache()
    for key in schedule(paths, mode):
        if key not in cache.values:
            out.extend(supplied[key])
            cache.insert(key, supplied[key])
        else:
            check(cache.values[key] == supplied[key], 'derived/source mismatch')
    return bytes(out)


def decode(public_inputs, wire):
    stream = io.BytesIO(wire)
    magic, mode, count = HEADER.unpack(exact(stream, HEADER.size))
    check(magic == MAGIC and mode in (FORWARD, WHOLE), 'wire header')
    check(0 < count <= LIMIT and count == len(public_inputs), 'public input count')
    fixed_parts = [exact(stream, FIXED) for _ in range(count)]
    paths = [path_keys(pk, msg, fixed[:N]) for (pk, msg), fixed in zip(public_inputs, fixed_parts)]
    cache = NodeCache()
    for key in schedule(paths, mode):
        if key not in cache.values:
            cache.insert(key, exact(stream, N))
    check(stream.read(1) == b'', 'trailing wire bytes')
    recovered = []
    for fixed, path in zip(fixed_parts, paths):
        sig = bytearray(fixed[:PREFIX])
        for layer in range(LAYERS):
            off = PREFIX + layer * WOTS
            sig.extend(fixed[off:off + WOTS])
            start = layer * HEIGHT
            for key in path[start:start + HEIGHT]:
                sig.extend(cache.values[key])
        recovered.append(bytes(sig))
    return recovered, cache.top_root_checks


def gen_key():
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        return bytes(pk), bytes(signer.export_secret_key())


def sign_one(job):
    sk, msg = job
    with oqs.Signature(ALG, secret_key=sk) as signer:
        return bytes(signer.sign(msg))


def fixtures(count, shared, workers):
    keys = [gen_key()] * count if shared else [gen_key() for _ in range(count)]
    domain = b'Sitoshi/SLH-auth-paths/shared/' if shared else b'Sitoshi/SLH-auth-paths/distinct/'
    messages = [hashlib.sha256(domain + i.to_bytes(4, 'big')).digest() for i in range(count)]
    check(len({pk for pk, _ in keys}) == (1 if shared else count), 'fixture key distribution')
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        signatures = list(pool.map(sign_one, [(sk, msg) for (_, sk), msg in zip(keys, messages)]))
    return [(pk, msg) for (pk, _), msg in zip(keys, messages)], signatures


def verify_all(verifier, public_inputs, signatures):
    check(len(public_inputs) == len(signatures), 'verification count')
    for (pk, msg), sig in zip(public_inputs, signatures):
        check(verifier.verify(msg, sig, pk), 'liboqs signature verification')


def reject_bad_frame(public_inputs, wire):
    for bad in (wire[:-1], wire + b'\x00'):
        try:
            decode(public_inputs, bad)
        except ValueError:
            continue
        raise ValueError('malformed frame accepted')


def measure(public_inputs, signatures, shared, verifier):
    count = len(signatures)
    wires = [encode(public_inputs, signatures, mode) for mode in (FORWARD, WHOLE)]
    reversed_inputs = public_inputs[::-1]
    reversed_whole = encode(reversed_inputs, signatures[::-1], WHOLE)
    check(len(reversed_whole) == len(wires[WHOLE]), 'global byte count depends on input order')
    check(decode(reversed_inputs, reversed_whole)[0] == signatures[::-1], 'reverse order replay')
    check(len(wires[WHOLE]) <= len(wires[FORWARD]), 'whole schedule increased literal count')
    if not shared:
        check(all(len(w) == HEADER.size + count * SIG_BYTES for w in wires), 'independent-key control')
    roots = []
    for wire in wires:
        rebuilt, root_checks = decode(public_inputs, wire)
        check(rebuilt == signatures, 'ordinary signature byte mismatch')
        verify_all(verifier, public_inputs, rebuilt)
        reject_bad_frame(public_inputs, wire)
        roots.append(root_checks)
    if shared and count == LIMIT:
        check(min(roots) >= 1, 'missing independent public-root check')
    dec_ns = [[], []]
    total_ns = [[], []]
    raw_ns = []
    for order in ((2, 0, 1), (0, 1, 2), (1, 2, 0)):
        for mode in order:
            start = time.perf_counter_ns()
            if mode == 2:
                verify_all(verifier, public_inputs, signatures)
                raw_ns.append(time.perf_counter_ns() - start)
            else:
                rebuilt, _ = decode(public_inputs, wires[mode])
                decoded_at = time.perf_counter_ns()
                verify_all(verifier, public_inputs, rebuilt)
                total_ns[mode].append(time.perf_counter_ns() - start)
                dec_ns[mode].append(decoded_at - start)
    def ms(samples):
        return round(statistics.median(samples) / 1e6, 3)
    names = ('forward', 'whole')
    report = {'inputs': count, 'shared_key': shared, 'ordinary_signature_B': sum(map(len, signatures)), 'raw_verify_ms': ms(raw_ns), 'lookahead_saving_B': len(wires[FORWARD]) - len(wires[WHOLE]), 'signature_fixture_sha256': hashlib.sha256(b''.join(signatures)).hexdigest()}
    for mode, name in enumerate(names):
        report[name] = {'wire_B': len(wires[mode]), 'literal_auth_B': len(wires[mode]) - HEADER.size - count * FIXED, 'decode_ms': ms(dec_ns[mode]), 'decode_plus_verify_ms': ms(total_ns[mode]), 'reconstructed_public_roots': roots[mode]}
    print(json.dumps(report, sort_keys=True), flush=True)


def main():
    check(ALG in oqs.get_enabled_sig_mechanisms(), 'required pure SHA2 mechanism unavailable')
    allowed = sorted(os.sched_getaffinity(0))
    workers = min(8, len(allowed))
    shared_inputs, shared_sigs = fixtures(LIMIT, True, workers)
    distinct_inputs, distinct_sigs = fixtures(16, False, workers)
    os.sched_setaffinity(0, {allowed[0]})
    print(json.dumps({'algorithm': ALG, 'liboqs': str(oqs.oqs_version()), 'machine': platform.machine(), 'verification_cpu': allowed[0], 'fixture_workers': workers, 'header_B': HEADER.size, 'scope': 'Fresh synthetic payment digests. Python codec and native liboqs verifier on one core. Public keys, digests and Bitcoin framing are external. Both codec modes carry all WOTS+ bytes literally. Direct comparison is between these two modes.'}), flush=True)
    with oqs.Signature(ALG) as verifier:
        for count in (16, 64, 256, LIMIT):
            measure(shared_inputs[:count], shared_sigs[:count], True, verifier)
        measure(distinct_inputs, distinct_sigs, False, verifier)
    print('PASS: exact reconstruction, native verification, reversed ordering, public-root and framing controls')


if __name__ == '__main__':
    main()

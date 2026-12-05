"""Measure lossless, batch-local path reuse for pure SLH-DSA-SHA2-128s.

The ordered (public key, payment digest) pairs are external inputs to every
profile. Each frame carries a version, profile and count. A compact frame
keeps R, FORS and the lower hypertree layers verbatim. In its upper layers,
the first occurrence of an address carries the ordinary signature bytes.
Later occurrences use those exact bytes from the same public key's cache.
Every reconstructed signature goes through the stock liboqs verifier.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
from statistics import median
from struct import Struct
import tempfile
from time import thread_time_ns

import oqs


SIZES = (16, 64, 256, 1024)
PROFILES = ('ordinary', 'top_one', 'top_two')
HEADER = Struct('>4sBH')
MAGIC = b'SLP1'
N = 16
HEIGHT = 9
LAYERS = 7
WOTS = 35 * N
LAYER = WOTS + HEIGHT * N
SIG = 7856


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def algorithm():
    names = {''.join(c for c in name.lower() if c.isalnum()): name
             for name in oqs.get_enabled_sig_mechanisms()}
    for candidate in ('slhdsapuresha2128s', 'slhdsasha2128s', 'slhdsasha2128spure'):
        if candidate in names:
            return names[candidate]
    raise RuntimeError('Pure FIPS 205 SHA2-128s mechanism unavailable')


def payment(index):
    return sha256(b'Sitoshi/SLH128s/synthetic-payment/v1' + index.to_bytes(4, 'big')).digest()


def make_chunk(job):
    name, shared_secret, start, stop = job
    rows = []
    with oqs.Signature(name, secret_key=shared_secret) as shared:
        for index in range(start, stop):
            msg = payment(index)
            with oqs.Signature(name) as independent:
                pk = bytes(independent.generate_keypair())
                independent_sig = bytes(independent.sign(msg))
            rows.append((index, msg, bytes(shared.sign(msg)), pk, independent_sig))
    return rows


def tree_index(pk, msg, randomizer):
    # Pure FIPS 205, empty context. SHA2-128s consumes 21 FORS bytes,
    # then seven bytes for the 54-bit tree index. One MGF1 block suffices.
    inner = sha256(randomizer + pk + b'\x00\x00' + msg).digest()
    block = sha256(randomizer + pk[:N] + inner + bytes(4)).digest()
    return int.from_bytes(block[21:28], 'big') & ((1 << 54) - 1)


def upper_parts(tree, depth):
    for layer in range(LAYERS - depth, LAYERS):
        subtree = tree >> (HEIGHT * layer)
        leaf = (tree >> (HEIGHT * (layer - 1))) & 511
        yield (layer, subtree, -1, leaf), WOTS
        for level in range(HEIGHT):
            sibling = (leaf >> level) ^ 1
            yield (layer, subtree, level, sibling), N


class Cache:
    def __init__(self, statements):
        self.remaining = Counter(pk for pk, _ in statements)
        self.groups = {}
        self.live_bytes = 0
        self.peak_bytes = 0
        self.wots_hits = 0
        self.node_hits = 0

    def start(self, pk):
        if self.remaining[pk] == 1 and pk not in self.groups:
            return None
        return self.groups.setdefault(pk, {})

    def record(self, group, addr, value):
        group[addr] = value
        self.live_bytes += len(value)
        self.peak_bytes = max(self.peak_bytes, self.live_bytes)

    def hit(self, size):
        if size == WOTS:
            self.wots_hits += 1
        else:
            self.node_hits += 1

    def finish(self, pk):
        self.remaining[pk] -= 1
        if self.remaining[pk] == 0:
            del self.remaining[pk]
            group = self.groups.pop(pk, {})
            self.live_bytes -= sum(map(len, group.values()))

    def stats(self):
        require(self.live_bytes == 0 and not self.groups and not self.remaining, 'cache lifetime')
        return {'wots_hits': self.wots_hits, 'authentication_node_hits': self.node_hits,
                'peak_cached_signature_payload_bytes': self.peak_bytes}


def frame_header(depth, count):
    require(0 <= depth <= 2 and 1 <= count <= max(SIZES), 'frame dimensions')
    return HEADER.pack(MAGIC, depth, count)


def encode(depth, statements, signatures):
    out = bytearray(frame_header(depth, len(statements)))
    require(len(statements) == len(signatures), 'signature count')
    cache = Cache(statements) if depth else None
    for (pk, msg), sig in zip(statements, signatures):
        require(len(pk) == 32 and len(msg) == 32 and len(sig) == SIG, 'input lengths')
        group = cache.start(pk) if cache else None
        if group is None:
            out.extend(sig)
        else:
            cursor = SIG - depth * LAYER
            out.extend(sig[:cursor])
            for addr, size in upper_parts(tree_index(pk, msg, sig[:N]), depth):
                part = sig[cursor:cursor + size]
                cursor += size
                if addr in group:
                    require(group[addr] == part, 'different standard bytes at a shared address')
                    cache.hit(size)
                else:
                    cache.record(group, addr, part)
                    out.extend(part)
            require(cursor == SIG, 'signature geometry')
        if cache:
            cache.finish(pk)
    return bytes(out), cache.stats() if cache else None


class Reader:
    def __init__(self, wire):
        self.wire = wire
        self.cursor = 0

    def take(self, size):
        end = self.cursor + size
        require(end <= len(self.wire), 'truncated frame')
        value = self.wire[self.cursor:end]
        self.cursor = end
        return value


def verify_frame(name, wire, statements, expected=None):
    reader = Reader(wire)
    magic, depth, count = HEADER.unpack(reader.take(HEADER.size))
    require(magic == MAGIC and depth <= 2 and 1 <= count <= max(SIZES), 'unknown frame')
    require(count == len(statements), 'statement count')
    cache = Cache(statements) if depth else None
    with oqs.Signature(name) as verifier:
        for i, (pk, msg) in enumerate(statements):
            require(len(pk) == 32 and len(msg) == 32, 'statement length')
            group = cache.start(pk) if cache else None
            if group is None:
                sig = reader.take(SIG)
            else:
                prefix = reader.take(SIG - depth * LAYER)
                pieces = [prefix]
                for addr, size in upper_parts(tree_index(pk, msg, prefix[:N]), depth):
                    if addr in group:
                        part = group[addr]
                        cache.hit(size)
                    else:
                        part = reader.take(size)
                        cache.record(group, addr, part)
                    pieces.append(part)
                sig = b''.join(pieces)
            require(len(sig) == SIG, 'reconstructed length')
            if expected is not None:
                require(sig == expected[i], 'reconstructed signature mismatch')
            require(verifier.verify(msg, sig, pk), 'signature verification')
            if cache:
                cache.finish(pk)
    require(reader.cursor == len(wire), 'trailing bytes')
    return cache.stats() if cache else None


def check_top_addresses(statements, signatures):
    # Test the derived top leaf independently of the encoder/decoder round trip.
    # Group actual WOTS byte strings first, then check the partition against
    # the FIPS 205 address partition in both directions on this corpus.
    by_string = {}
    by_leaf = {}
    for (pk, msg), sig in zip(statements, signatures):
        wots = sig[-LAYER:-HEIGHT * N]
        leaf = tree_index(pk, msg, sig[:N]) >> 45
        require(by_string.setdefault(wots, leaf) == leaf, 'same WOTS at different top leaves')
        require(by_leaf.setdefault(leaf, wots) == wots, 'top leaf groups different WOTS strings')
    require(1 <= len(by_leaf) <= 512 and len(by_leaf) < len(signatures), 'top reuse coverage')
    return len(by_leaf)


def rejection_checks(name, statements, signatures):
    pair = statements[:2]
    wire, _ = encode(2, pair, signatures[:2])
    changed = bytearray(wire)
    changed[HEADER.size + N] ^= 1  # FORS material, leaving the randomizer intact.
    cases = [('truncated', wire[:-1], pair, 'truncated frame'),
             ('trailing', wire + b'\x00', pair, 'trailing bytes'),
             ('changed_signature', bytes(changed), pair, 'signature verification'),
             ('wrong_count', wire, pair[:1], 'statement count'),
             ('changed_payment', wire, [(pair[0][0], payment(5000)), pair[1]], 'signature verification')]
    for label, data, public, reason in cases:
        try:
            verify_frame(name, data, public)
        except ValueError as error:
            require(str(error) == reason, (label, str(error)))
        else:
            raise AssertionError(label)
    return [case[0] for case in cases]


def measure(name, workload, statements, signatures):
    frames = []
    summary = []
    for depth, profile in enumerate(PROFILES):
        wire, stats = encode(depth, statements, signatures)
        require(verify_frame(name, wire, statements, signatures) == stats, 'cache replay disagreement')
        frames.append(wire)
        saved = len(frames[0]) - len(wire)
        if stats is not None:
            require(saved == WOTS * stats['wots_hits'] + N * stats['authentication_node_hits'], 'byte accounting')
            if workload == 'independent_keys':
                require(saved == 0 and stats['peak_cached_signature_payload_bytes'] == 0, 'independent key isolation')
        summary.append({'profile': profile, 'framed_bytes': len(wire), 'saved_bytes': saved,
                        'frame_sha256': sha256(wire).hexdigest(), 'cache': stats,
                        'verify_thread_ns': []})
    require(len(frames[2]) <= len(frames[1]) <= len(frames[0]), 'nested layer coverage')
    if workload == 'shared_key' and len(statements) == max(SIZES):
        require(summary[1]['cache']['wots_hits'] >= len(statements) - 512, 'missing repeated top leaves')
    for trial in range(5):
        for position in range(3):
            depth = (position + trial) % 3
            start = thread_time_ns()
            verify_frame(name, frames[depth], statements)
            elapsed = thread_time_ns() - start
            summary[depth]['verify_thread_ns'].append(elapsed)
    ordinary = summary[0]['verify_thread_ns']
    for row in summary:
        samples = row['verify_thread_ns']
        row['median_verify_thread_ns'] = median(samples)
        row['median_paired_extra_thread_ns'] = median(b - a for a, b in zip(ordinary, samples))
    return {'workload': workload, 'inputs': len(statements), 'profiles': summary}


def version(func):
    getter = getattr(oqs, func, None)
    return str(getter()) if callable(getter) else None


def run():
    name = algorithm()
    allowed = sorted(os.sched_getaffinity(0))
    workers = min(32, len(allowed))
    with oqs.Signature(name) as signer:
        shared_pk = bytes(signer.generate_keypair())
        shared_secret = bytes(signer.export_secret_key())
    count = max(SIZES)
    jobs = [(name, shared_secret, i, min(i + 16, count)) for i in range(0, count, 16)]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        rows = [row for part in pool.map(make_chunk, jobs) for row in part]
    require([r[0] for r in rows] == list(range(count)), 'fixture order')
    require(len({r[1] for r in rows}) == count, 'payment uniqueness')
    require(len({shared_pk} | {r[3] for r in rows}) == count + 1, 'key uniqueness')
    shared = [(shared_pk, r[1]) for r in rows]
    independent = [(r[3], r[1]) for r in rows]
    shared_sigs = [r[2] for r in rows]
    independent_sigs = [r[4] for r in rows]
    top_count = check_top_addresses(shared, shared_sigs)
    controls = rejection_checks(name, shared, shared_sigs)
    digest = sha256()
    for _, msg, sig, pk, other_sig in rows:
        digest.update(shared_pk + msg + sig + pk + other_sig)
    os.sched_setaffinity(0, {allowed[0]})
    require(os.sched_getaffinity(0) == {allowed[0]}, 'one-core verification affinity')
    measurements = []
    for size in SIZES:
        for label, statements, signatures in [('shared_key', shared, shared_sigs),
                                               ('independent_keys', independent, independent_sigs)]:
            measurements.append(measure(name, label, statements[:size], signatures[:size]))
    return {'schema': 1, 'status': 'PASS', 'proposal': 'slh-dsa-128s', 'algorithm': name,
            'source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
            'corpus_sha256': digest.hexdigest(), 'shared_key_distinct_top_leaves': top_count,
            'machine': platform.machine(), 'python': platform.python_version(),
            'liboqs': version('oqs_version'), 'liboqs_python': version('oqs_python_version'),
            'cpu_model': next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), None),
            'verify_cpu': allowed[0], 'fixture_workers': workers, 'negative_controls': controls,
            'scope': 'Batch-local signature framing with externally supplied ordered keys and 32-byte synthetic payment digests. Every input receives stock verification. Raw and compact sizes include the same seven-byte header. Cache bytes count retained signature payload only. Samples include frame parsing, cache setup, reconstruction and verification. Keys and signatures are freshly generated on each run. Bitcoin transaction framing, policy, adversarial block CPU and proof aggregation are outside this measurement.',
            'results': measurements}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = run()
    # Publish only a complete, self-tested dataset. Keep any prior passing
    # dataset intact if signing, validation, timing or serialization fails.
    out = args.output
    with tempfile.NamedTemporaryFile(mode='w', dir=out.parent, prefix=out.name + '.', delete=False) as fp:
        temporary = Path(fp.name)
        try:
            json.dump(result, fp, indent=2, allow_nan=False)
            fp.write('\n')
            fp.flush()
            os.fsync(fp.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        os.replace(temporary, out)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'status': result['status'], 'dataset': str(out),
                      'dataset_sha256': sha256(out.read_bytes()).hexdigest(),
                      'largest_batches': result['results'][-2:]}, sort_keys=True))


if __name__ == '__main__':
    main()

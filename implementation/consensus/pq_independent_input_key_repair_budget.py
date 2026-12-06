"""Measure independent signatures and interactive public-key repair.

Run from the repository root with the Sitoshi Python environment. The receiver
already has the ordered payment digests and 32-byte funding-key commitments.
Every input has a different key. A warm cache entry represents a previously
validated disclosure. The sender has no advance knowledge of receiver hits.
This is an application-payload experiment, with synthetic payment digests.
"""
import hashlib
import importlib.metadata
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import struct
import sys
import tempfile
import time

import oqs


DATA = Path('benchmarks/pq_independent_input_key_repair_budget.json')
SCHEMES = ('MAYO-2', 'Falcon-padded-512', 'ML-DSA-44')
SIZES = (16, 64, 256, 1024)
BUDGET = 50_000
HEADER = struct.Struct('<4sBH32s')
MAGIC = b'SKR1'
INLINE, OFFER, REQUEST, REPLY = range(4)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def vector(sig, key):
    return b'\x02' + compact(len(sig)) + sig + compact(len(key)) + key


def split_fixed(body, width, count):
    require(width > 0 and len(body) == width * count, 'wrong fixed-width payload length')
    return [body[i:i + width] for i in range(0, len(body), width)]


class Panel:
    def __init__(self, scheme, records):
        self.scheme = scheme
        self.msg, self.pk, self.sig = map(tuple, zip(*records))
        self.n = len(records)
        self.k = len(self.pk[0])
        self.s = len(self.sig[0])
        require(all(len(key) == self.k for key in self.pk), 'variable key size')
        require(all(len(sig) == self.s for sig in self.sig), 'variable signature size')
        self.commit = tuple(map(digest, self.pk))
        require(len(set(self.commit)) == self.n, 'duplicate funding key')
        require(len(set(self.msg)) == self.n and all(len(m) == 32 for m in self.msg), 'payment digest')
        transcript = b''.join(m + c for m, c in zip(self.msg, self.commit))
        self.context = digest(MAGIC + scheme.encode('ascii') + b'\x00' + transcript)
        self.inline = self.frame(INLINE, b''.join(s + k for s, k in zip(self.sig, self.pk)))
        self.offer = self.frame(OFFER, b''.join(self.sig))
        self.vectors = b''.join(map(vector, self.sig, self.pk))
        # Deterministic placement disperses misses across the bitmap. Each
        # position costs one bit regardless of placement, including at the cutoff.
        self.order = sorted(range(self.n), key=lambda i: digest(self.context + struct.pack('<H', i)))

    def frame(self, kind, body):
        return HEADER.pack(MAGIC, kind, self.n, self.context) + body

    def body(self, kind, frame):
        require(len(frame) >= HEADER.size, 'truncated header')
        require(HEADER.unpack_from(frame) == (MAGIC, kind, self.n, self.context), 'frame binding')
        return frame[HEADER.size:]

    def receiver_cache(self, missing):
        return {self.commit[i]: self.pk[i] for i in self.order[missing:]}

    def request(self, cache):
        bitmap = bytearray((self.n + 7) // 8)
        missing = []
        for i, c in enumerate(self.commit):
            if c not in cache:
                bitmap[i // 8] |= 1 << (i % 8)
                missing.append(i)
        return (self.frame(REQUEST, bitmap) if missing else b''), missing

    def reply(self, request):
        if not request:
            return b''
        bits = self.body(REQUEST, request)
        require(len(bits) == (self.n + 7) // 8, 'bitmap size')
        require(not self.n % 8 or bits[-1] < 1 << (self.n % 8), 'bitmap padding')
        keys = [k for i, k in enumerate(self.pk) if bits[i // 8] & (1 << (i % 8))]
        require(bool(keys), 'empty repair request')
        return self.frame(REPLY, b''.join(keys))

    def exchange(self, missing):
        cache = self.receiver_cache(missing)
        request, indices = self.request(cache)
        reply = self.reply(request)
        require(len(indices) == missing, 'cache fixture')
        return cache, indices, request, reply

    def sizes(self, missing):
        _, _, request, reply = self.exchange(missing)
        return [len(self.offer), len(request), len(reply)]

    def decode_repair(self, offer, cache, indices, reply):
        signatures = split_fixed(self.body(OFFER, offer), self.s, self.n)
        keys = [cache.get(c) for c in self.commit]
        if indices:
            received = split_fixed(self.body(REPLY, reply), self.k, len(indices))
            for i, key in zip(indices, received):
                require(digest(key) == self.commit[i], 'repaired key commitment')
                keys[i] = key
        else:
            require(reply == b'', 'unexpected repair reply')
        return signatures, keys

    def decode_inline(self, frame):
        rows = split_fixed(self.body(INLINE, frame), self.s + self.k, self.n)
        signatures = [row[:self.s] for row in rows]
        keys = [row[self.s:] for row in rows]
        require(tuple(map(digest, keys)) == self.commit, 'inline key commitment')
        return signatures, keys

    def authenticate(self, verifier, decoded):
        signatures, keys = decoded
        for m, s, k in zip(self.msg, signatures, keys, strict=True):
            require(verifier.verify(m, s, k), 'native signature verification')
        return b''.join(map(vector, signatures, keys))

    def cutoff(self):
        # The first miss adds two frames, a bitmap and a key. Every further
        # miss adds one fixed-width key. Search actual serialized exchanges.
        if sum(self.sizes(0)) > BUDGET:
            return None
        low, high = 0, self.n
        while low < high:
            mid = (low + high + 1) // 2
            if sum(self.sizes(mid)) <= BUDGET:
                low = mid
            else:
                high = mid - 1
        return low


def rejects(operation):
    try:
        operation()
    except ValueError:
        return
    raise AssertionError('negative control accepted')


def controls(panel, verifier):
    cache, indices, request, reply = panel.exchange(2)
    decode = lambda response: panel.decode_repair(panel.offer, cache, indices, response)
    rejects(lambda: decode(reply[:-1]))
    rejects(lambda: decode(reply + b'\x00'))
    flipped = reply[:HEADER.size] + bytes([reply[HEADER.size] ^ 1]) + reply[HEADER.size + 1:]
    rejects(lambda: decode(flipped))
    swapped = reply[:HEADER.size] + reply[HEADER.size + panel.k:] + reply[HEADER.size:HEADER.size + panel.k]
    rejects(lambda: decode(swapped))
    other_context = bytearray(request)
    other_context[HEADER.size - 1] ^= 1
    rejects(lambda: panel.reply(other_context))
    require(not verifier.verify(panel.msg[1], panel.sig[0], panel.pk[0]), 'wrong payment accepted')
    require(not verifier.verify(panel.msg[0], panel.sig[0], panel.pk[1]), 'wrong signer accepted')


def cpu_panel(panel, verifier):
    # Timed receiver work starts with a pre-existing validated cache. Repair
    # includes receiver request generation and reply decoding. Sender CPU and
    # network latency are excluded. Inline performs each fresh key hash.
    caches = {name: panel.receiver_cache(m) for name, m in [('warm', 0), ('cold', panel.n)]}
    replies = {name: panel.reply(panel.request(cache)[0]) for name, cache in caches.items()}
    samples = {name: [] for name in ('inline', 'warm', 'cold')}
    for order in itertools.permutations(samples):
        for name in order:
            start = time.thread_time_ns()
            if name == 'inline':
                decoded = panel.decode_inline(panel.inline)
            else:
                cache = caches[name]
                _, indices = panel.request(cache)
                decoded = panel.decode_repair(panel.offer, cache, indices, replies[name])
            recovered = panel.authenticate(verifier, decoded)
            elapsed = time.thread_time_ns() - start
            require(recovered == panel.vectors, 'timed reconstruction')
            samples[name].append(elapsed)
    return {'batch_thread_ns': samples, 'median_us_per_input': {
        name: statistics.median(times) / (1000 * panel.n) for name, times in samples.items()}}


def run_panel(panel, verifier):
    limit = panel.cutoff()
    trials = {0, panel.n // 2, panel.n}
    if limit is not None:
        trials.add(limit)
        trials.add(min(panel.n, limit + 1))
    require(panel.authenticate(verifier, panel.decode_inline(panel.inline)) == panel.vectors, 'inline baseline')
    rows = []
    for miss in sorted(trials):
        cache, indices, request, reply = panel.exchange(miss)
        decoded = panel.decode_repair(panel.offer, cache, indices, reply)
        require(panel.authenticate(verifier, decoded) == panel.vectors, 'reconstructed witness vectors')
        parts = [len(panel.offer), len(request), len(reply)]
        require((sum(parts) <= BUDGET) == (limit is not None and miss <= limit), 'byte cutoff')
        rows.append({'missing': miss, 'offer_request_reply_B': parts, 'total_B': sum(parts)})
    controls(panel, verifier)
    row = {'inputs': panel.n, 'key_B': panel.k, 'signature_B': panel.s,
           'vector_sha256': digest(panel.vectors).hex(), 'two_item_vectors_B': len(panel.vectors),
           'fixed_width_inline_B': len(panel.inline), 'all_cache_keys_payload_B': panel.k * panel.n,
           'max_missing_within_budget': limit, 'minimum_cache_hits': None if limit is None else panel.n - limit,
           'exchanges': rows}
    if panel.n == 256:
        row['receiver_cpu'] = cpu_panel(panel, verifier)
    return row


def measure():
    allowed = os.sched_getaffinity(0)
    cpu = min(allowed)
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'single-core affinity')
    require(set(SCHEMES) <= set(oqs.get_enabled_sig_mechanisms()), 'required liboqs schemes unavailable')
    model = next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine())
    report = {'schema': 1, 'budget_B': BUDGET, 'frame_header_B': HEADER.size, 'cpu': cpu,
              'cpu_model': model, 'python': platform.python_version(), 'liboqs': oqs.oqs_version(),
              'liboqs_python': importlib.metadata.version('liboqs-python'),
              'source_sha256': digest(Path(__file__).read_bytes()).hex(), 'schemes': {},
              'scope': 'Authorization application payload only. Ordered digests and funding-key commitments are supplied to all modes. Warm keys were disclosed previously. A miss adds a repair round trip. Costs exclude cache population, transport headers, transaction framing and script execution. MAYO-2 is an experimental comparator. Public sample vectors replay exactly; full runs resample fresh keys.'}
    for name in SCHEMES:
        records = []
        with oqs.Signature(name) as verifier:
            for i in range(max(SIZES)):
                m = digest(b'Sitoshi independent input benchmark v1' + struct.pack('<I', i))
                with oqs.Signature(name) as signer:
                    key = signer.generate_keypair()
                    sig = signer.sign(m)
                records.append((m, key, sig))
            panels = [run_panel(Panel(name, records[:n]), verifier) for n in SIZES]
        report['schemes'][name] = {'panels': panels, 'public_sample_msg_pk_sig_hex': [
            [field.hex() for field in record] for record in records[:2]]}
    return report


def validate(report):
    require(report['source_sha256'] == digest(Path(__file__).read_bytes()).hex(), 'source hash')
    require(report['budget_B'] == BUDGET and report['frame_header_B'] == HEADER.size, 'receipt constants')
    require(set(report['schemes']) == set(SCHEMES), 'receipt schemes')
    for name, data in report['schemes'].items():
        records = [tuple(bytes.fromhex(field) for field in record) for record in data['public_sample_msg_pk_sig_hex']]
        p = Panel(name, records)
        with oqs.Signature(name) as verifier:
            require(p.authenticate(verifier, p.decode_inline(p.inline)) == p.vectors, 'public sample replay')
            cache, indices, _, reply = p.exchange(1)
            require(p.authenticate(verifier, p.decode_repair(p.offer, cache, indices, reply)) == p.vectors, 'public repair replay')
            controls(p, verifier)
        require(tuple(r['inputs'] for r in data['panels']) == SIZES, 'panel grid')
        for row in data['panels']:
            n, k, s = row['inputs'], row['key_B'], row['signature_B']
            require((k, s) == (p.k, p.s), 'sample widths')
            def widths(m):
                return [HEADER.size + n * s, HEADER.size + (n + 7) // 8 if m else 0,
                        HEADER.size + m * k if m else 0]
            feasible = [m for m in range(n + 1) if sum(widths(m)) <= BUDGET]
            limit = max(feasible, default=None)
            require(row['max_missing_within_budget'] == limit, 'exhaustive independent cutoff')
            require(row['minimum_cache_hits'] == (None if limit is None else n - limit), 'minimum hits')
            require(row['fixed_width_inline_B'] == HEADER.size + n * (s + k), 'inline bytes')
            require(row['two_item_vectors_B'] == n * len(vector(p.sig[0], p.pk[0])), 'vector bytes')
            needed = {0, n // 2, n} if limit is None else {0, n // 2, n, limit, min(n, limit + 1)}
            require({x['missing'] for x in row['exchanges']} == needed, 'measured boundary coverage')
            for x in row['exchanges']:
                require(x['offer_request_reply_B'] == widths(x['missing']) and x['total_B'] == sum(widths(x['missing'])), 'exchange bytes')
            if n == 256:
                timings = row['receiver_cpu']['batch_thread_ns']
                require(set(timings) == {'warm', 'cold', 'inline'}, 'timing modes')
                for mode, times in timings.items():
                    require(len(times) == 6 and min(times) > 0, 'timing samples')
                    require(row['receiver_cpu']['median_us_per_input'][mode] == statistics.median(times) / (1000 * n), 'timing summary')


def main():
    if sys.argv[1:] == ['--check']:
        report = json.loads(DATA.read_text())
        validate(report)
    else:
        require(not sys.argv[1:], 'expected no arguments or --check')
        report = measure()
        validate(report)
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as tmp:
            pending = Path(tmp.name)
        try:
            pending.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
            validate(json.loads(pending.read_text()))
            os.replace(pending, DATA)
        finally:
            pending.unlink(missing_ok=True)
    summary = {name: next(r for r in data['panels'] if r['inputs'] == 256) for name, data in report['schemes'].items()}
    print(json.dumps({'status': 'PASS', 'mode': 'receipt_check' if sys.argv[1:] else 'fresh_measurement',
                      'dataset': str(DATA), 'sha256': digest(DATA.read_bytes()).hex(), 'at_256': {
                          name: {k: row[k] for k in ('signature_B', 'key_B', 'max_missing_within_budget', 'minimum_cache_hits', 'fixed_width_inline_B')} for name, row in summary.items()}}))


if __name__ == '__main__':
    main()

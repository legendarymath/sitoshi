"""Measure authorization relay for independent SQIsign payments. Run with python3.

--save-public FILE preserves a fresh public fixture. --read-public FILE replays it.
The external transaction supplies the input order, payment digests, signature scheme
and a public-key commitment per input. Model frames carry a type, local scheme ID,
uint16 input count and 32-byte batch identifier. Transport envelopes are excluded.
An inline frame carries (pk, sig) pairs. A cached frame carries signatures in order.
A cache miss adds a request bitmap and a reply carrying the selected keys in order.
All-hit delivery omits both repair frames. All scheme IDs are experiment-local.
"""
import argparse
import hashlib
import json
import multiprocessing as mp
import os
import platform
import random
import statistics
import struct
import time
from pathlib import Path

os.environ['OMP_NUM_THREADS'] = '1'
import oqs

N = 256
BUDGET = 50_000
SCHEMES = ('SQIsign-p324-3', 'Falcon-padded-512')


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def payment(i):
    return sha(b'Sitoshi/independent-payment/fixture-v1\x00' + struct.pack('<I', i))


def generate(job):
    name, i = job
    with oqs.Signature(name) as signer:
        key = signer.generate_keypair()
        signature = signer.sign(payment(i))
    return [key.hex(), signature.hex()]


class Panel:
    def __init__(self, name, rows):
        self.name = name
        check(len(rows) == N, 'fixture count')
        self.keys, self.sigs = zip(*[(bytes.fromhex(k), bytes.fromhex(s)) for k, s in rows])
        self.messages = tuple(payment(i) for i in range(N))
        self.commits = tuple(sha(k) for k in self.keys)
        check(len(set(self.commits)) == N, 'repeated funding key')
        self.k = len(self.keys[0])
        self.s = len(self.sigs[0])
        check(all(len(k) == self.k for k in self.keys), 'public-key width')
        check(all(len(s) == self.s for s in self.sigs), 'signature width')
        self.sid = SCHEMES.index(name) + 1
        self.batch = sha(b'Sitoshi/cache-test/v1' + bytes([self.sid]) + b''.join(c + m for c, m in zip(self.commits, self.messages)))
        self.inline = self.header(b'I') + b''.join(k + s for k, s in zip(self.keys, self.sigs))
        self.offer = self.header(b'S') + b''.join(self.sigs)
        self.order = list(range(N))
        random.Random(2243).shuffle(self.order)

    def header(self, kind):
        return kind + struct.pack('<BH', self.sid, N) + self.batch

    def cache(self, hits):
        return {self.commits[i]: self.keys[i] for i in self.order[:hits]}

    def request(self, cache):
        mask = bytearray((N + 7) // 8)
        for i, commitment in enumerate(self.commits):
            if commitment not in cache:
                mask[i // 8] |= 1 << (i % 8)
        return self.header(b'Q') + mask if any(mask) else b''

    def reply(self, request):
        if not request:
            return b''
        mask = self.body(request, b'Q', (N + 7) // 8)
        return self.header(b'K') + b''.join(k for i, k in enumerate(self.keys) if mask[i // 8] & (1 << (i % 8)))

    def body(self, frame, kind, length):
        head = self.header(kind)
        check(len(frame) == len(head) + length and frame.startswith(head), 'frame identity or length')
        return memoryview(frame)[len(head):]

    def receive(self, verifier, primary, cache, reply):
        if primary[:1] == b'I':
            data = self.body(primary, b'I', N * (self.k + self.s))
            check(not reply, 'unexpected inline repair')
            rows = ((bytes(data[j:j+self.k]), bytes(data[j+self.k:j+self.k+self.s])) for j in range(0, len(data), self.k + self.s))
        else:
            data = self.body(primary, b'S', N * self.s)
            request = self.request(cache)
            missing = N - sum(c in cache for c in self.commits)
            if request:
                repaired = self.body(reply, b'K', missing * self.k)
            else:
                check(not reply, 'unexpected repair')
                repaired = memoryview(b'')
            supplied = iter(bytes(repaired[j:j+self.k]) for j in range(0, len(repaired), self.k))
            rows = ((cache[c] if c in cache else next(supplied), bytes(data[i*self.s:(i+1)*self.s])) for i, c in enumerate(self.commits))
        for i, (key, sig) in enumerate(rows):
            check(sha(key) == self.commits[i], 'funding key commitment')
            check(verifier.verify(self.messages[i], sig, key), 'payment authorization')

    def measure_bytes(self):
        sizes = []
        records = []
        for hits in range(N + 1):
            request = self.request(self.cache(hits))
            reply = self.reply(request)
            sizes.append(len(self.offer) + len(request) + len(reply))
            records.append((len(self.offer), len(request), len(reply)))
        check(all(a > b for a, b in zip(sizes, sizes[1:])), 'cache monotonicity')
        cutoff = next((h for h, size in enumerate(sizes) if size <= BUDGET), None)
        edges = {0, N}
        if cutoff is not None:
            edges.update((cutoff, max(0, cutoff - 1)))
        return {'key_B': self.k, 'signature_B': self.s, 'cold_inline_B': len(self.inline), 'cold_inline_fits': len(self.inline) <= BUDGET, 'min_hits_for_cached_transfer': cutoff, 'prior_raw_key_B_at_cutoff': None if cutoff is None else cutoff * self.k, 'all_hit_B': sizes[-1], 'edge_transfers': {str(h): {'offer_B': records[h][0], 'request_B': records[h][1], 'reply_B': records[h][2], 'total_B': sizes[h]} for h in sorted(edges)}, 'cached_transfer_B_by_hits': sizes}


def must_reject(fn):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError('accepted a negative control')


def benchmark(panels, reports):
    sq_cutoff = reports[SCHEMES[0]]['min_hits_for_cached_transfer']
    # If the budget is missed even when warm, time that best-byte case.
    hits = N if sq_cutoff is None else sq_cutoff
    elapsed = {name: {'inline': [], 'cached': []} for name in SCHEMES}
    verifiers = {}
    packets = {}
    try:
        for p in panels:
            v = oqs.Signature(p.name)
            verifiers[p.name] = v
            cache = p.cache(hits)
            packets[p.name] = {'inline': (p.inline, {}, b''), 'cached': (p.offer, cache, p.reply(p.request(cache)))}
            for args in packets[p.name].values():
                p.receive(v, *args)
            for edge in reports[p.name]['edge_transfers']:
                edge_cache = p.cache(int(edge))
                p.receive(v, p.offer, edge_cache, p.reply(p.request(edge_cache)))
            check(not v.verify(payment(N), p.sigs[0], p.keys[0]), 'accepted a different payment')
            full_reply = p.reply(p.request({}))
            must_reject(lambda: p.receive(v, p.offer, {}, full_reply[:-1]))
            swapped = p.header(b'K') + p.keys[1] + p.keys[0] + b''.join(p.keys[2:])
            must_reject(lambda: p.receive(v, p.offer, {}, swapped))
            wrong_cache = dict(zip(p.commits, p.keys))
            wrong_cache[p.commits[0]] = p.keys[1]
            must_reject(lambda: p.receive(v, p.offer, wrong_cache, b''))
        # Each route gets three SQIsign-first and three Falcon-first pairs.
        for r in range(6):
            for mode in (('inline', 'cached') if r % 2 == 0 else ('cached', 'inline')):
                for p in (panels if r % 2 == 0 else panels[::-1]):
                    args = packets[p.name][mode]
                    start = time.thread_time_ns()
                    p.receive(verifiers[p.name], *args)
                    elapsed[p.name][mode].append(time.thread_time_ns() - start)
    finally:
        for v in verifiers.values():
            v.free()
    ratios = {mode: statistics.median(a / b for a, b in zip(elapsed[SCHEMES[0]][mode], elapsed[SCHEMES[1]][mode])) for mode in ('inline', 'cached')}
    per_check = {name: {mode: statistics.median(ns) / (1000 * N) for mode, ns in modes.items()} for name, modes in elapsed.items()}
    return {'matched_cache_hits': hits, 'receiver_thread_ns_per_batch': elapsed, 'median_us_per_input': per_check, 'median_paired_sqisign_over_falcon': ratios}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    files = parser.add_mutually_exclusive_group()
    files.add_argument('--save-public', type=Path)
    files.add_argument('--read-public', type=Path)
    args = parser.parse_args()
    check(set(SCHEMES) <= set(oqs.get_enabled_sig_mechanisms()), 'required liboqs schemes unavailable')
    affinity = sorted(os.sched_getaffinity(0))
    if args.read_public:
        fixtures = json.loads(args.read_public.read_text())
    else:
        jobs = [(name, i) for name in SCHEMES for i in range(N)]
        with mp.get_context('spawn').Pool(min(8, len(affinity))) as pool:
            rows = pool.map(generate, jobs, chunksize=2)
        fixtures = {name: rows[j*N:(j+1)*N] for j, name in enumerate(SCHEMES)}
    encoded = json.dumps(fixtures, separators=(',', ':'), sort_keys=True).encode()
    os.sched_setaffinity(0, {affinity[0]})
    panels = [Panel(name, fixtures[name]) for name in SCHEMES]
    reports = {p.name: p.measure_bytes() for p in panels}
    timing = benchmark(panels, reports)
    if args.save_public:
        with args.save_public.open('xb') as out:
            out.write(encoded)
    print(json.dumps({'status': 'PASS', 'fixture_sha256': sha(encoded).hex(), 'liboqs': oqs.oqs_version(), 'machine': platform.machine(), 'logical_cpu': affinity[0], 'inputs': N, 'budget_B': BUDGET, 'schemes': reports, 'timing': timing, 'scope': 'Application authorization frames for synthetic payment digests. Receiver timing includes parsing, request construction on cached delivery, funding commitment checks and liboqs verification. It excludes sender work, network latency, cache population and transaction validation. Prior raw key bytes exclude distribution framing. Cache availability in deployed wallets is unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()

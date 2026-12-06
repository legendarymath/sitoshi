"""Measure public-key reuse across separate single-input payment fixtures.

The negotiated suite and ordered payment digests are common receiver inputs.
F sends each key and signature. D sends a response-local key table. H sends
SHA-256 key identifiers and repairs misses with one Q/R exchange. Counts cover
serialized application payloads. Network headers, latency, transaction bodies,
cache maintenance and previous mempool traffic are outside this measurement.
No cache entry authorizes a spend. Every signature goes to the stock verifier.
"""
import hashlib
import io
import itertools
import json
import os
import platform
import random
import statistics
import tempfile
import time
from pathlib import Path

import oqs


SUITES = ('MAYO-1', 'MAYO-2', 'ML-DSA-44', 'Falcon-padded-512')
FORMATS = ('F', 'D', 'H')
USES = (1, 4, 7, 8)
KEYS = 16
ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/pq_operand_relay_key_cache_repair.json'


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).digest()


def compact(n):
    # The fixture profile bounds every field below 65,536 bytes.
    require(0 <= n <= 65535, 'field exceeds profile')
    return bytes([n]) if n < 253 else b'\xfd' + n.to_bytes(2, 'little')


def blob(data):
    return compact(len(data)) + data


class Reader(io.BytesIO):
    def take(self, n):
        value = self.read(n)
        require(len(value) == n, 'short field')
        return value

    def number(self):
        tag = self.take(1)[0]
        if tag < 253:
            return tag
        require(tag == 253, 'field exceeds profile')
        n = int.from_bytes(self.take(2), 'little')
        require(n >= 253, 'noncanonical length')
        return n

    def blob(self):
        return self.take(self.number())

    def end(self):
        require(self.read(1) == b'', 'trailing data')


def payment_digest(key_index, use):
    return digest(b'Sitoshi/single-input-relay-fixture/v1\x00' + bytes([key_index, use]))


def fixtures(suite, verifier):
    keys, signed, warm = [], {}, {}
    for i in range(KEYS):
        with oqs.Signature(suite) as signer:
            pk = signer.generate_keypair()
            # A separate previously accepted payment supplies this cache entry.
            prior = payment_digest(i, 255)
            require(verifier.verify(prior, signer.sign(prior), pk), 'cache seed payment')
            warm[digest(pk)] = pk
            keys.append(pk)
            for j in range(max(USES)):
                msg = payment_digest(i, j)
                signed[i, j] = (msg, pk, signer.sign(msg))
    require(len(warm) == KEYS, 'duplicate fixture key')
    msg, pk, sig = signed[0, 0]
    require(not verifier.verify(payment_digest(0, 254), sig, pk), 'wrong digest accepted')
    return keys, signed, warm


def frames(operands):
    table = list(dict.fromkeys(pk for pk, sig in operands))
    slots = {pk: i for i, pk in enumerate(table)}
    count = compact(len(operands))
    inline = count + b''.join(blob(pk) + blob(sig) for pk, sig in operands)
    refs = count + b''.join(compact(slots[pk]) + blob(sig) for pk, sig in operands)
    header = compact(len(table))
    return table, {'F': b'F' + inline,
                   'D': b'D' + header + b''.join(map(blob, table)) + refs,
                   'H': b'H' + header + b''.join(map(digest, table)) + refs}


def receive(frame, cache, payment_count):
    reader = Reader(frame)
    mode = reader.take(1)
    if mode == b'F':
        require(reader.number() == payment_count, 'payment count')
        entries = [(reader.blob(), reader.blob()) for _ in range(payment_count)]
        reader.end()
        return entries, None, b''
    require(mode in (b'D', b'H'), 'unknown relay format')
    n = reader.number()
    require(0 < n <= payment_count, 'key count')
    if mode == b'D':
        table = [reader.blob() for _ in range(n)]
        ids = []
    else:
        ids = [reader.take(32) for _ in range(n)]
        require(len(set(ids)) == n, 'duplicate key identifier')
        table = [cache.get(key_id) for key_id in ids]
    require(reader.number() == payment_count, 'payment count')
    entries = []
    for _ in range(payment_count):
        slot = reader.number()
        require(slot < n, 'key reference')
        entries.append((slot, reader.blob()))
    reader.end()
    missing = [i for i, pk in enumerate(table) if pk is None]
    request = b'Q' + compact(len(missing)) + b''.join(map(compact, missing)) if missing else b''
    return entries, (table, ids, missing), request


def reply_to(request, sender_table):
    if not request:
        return b''
    reader = Reader(request)
    require(reader.take(1) == b'Q', 'repair request tag')
    total = reader.number()
    require(0 < total <= len(sender_table), 'repair count')
    slots = [reader.number() for _ in range(total)]
    reader.end()
    require(sorted(set(slots)) == slots and slots[-1] < len(sender_table), 'repair slots')
    return b'R' + compact(total) + b''.join(blob(sender_table[i]) for i in slots)


def finish(entries, state, reply):
    if state is None:
        require(not reply, 'unexpected inline repair')
        return entries
    table, ids, missing = state
    if missing:
        reader = Reader(reply)
        require(reader.take(1) == b'R' and reader.number() == len(missing), 'repair header')
        for slot in missing:
            pk = reader.blob()
            require(digest(pk) == ids[slot], 'repair key commitment')
            table[slot] = pk
        reader.end()
    else:
        require(not reply, 'unexpected repair')
    return [(table[slot], sig) for slot, sig in entries]


def exchange(frame, cache, sender_table, msgs, verifier, expected):
    start = time.thread_time_ns()
    entries, state, request = receive(frame, cache, len(msgs))
    first_ns = time.thread_time_ns() - start
    reply = reply_to(request, sender_table)
    start = time.thread_time_ns()
    restored = finish(entries, state, reply)
    for msg, (pk, sig) in zip(msgs, restored, strict=True):
        require(verifier.verify(msg, sig, pk), 'payment verification')
    receiver_ns = first_ns + time.thread_time_ns() - start
    require(restored == expected, 'operand round trip')
    return {'initial_B': len(frame), 'request_B': len(request), 'reply_B': len(reply),
            'total_B': len(frame) + len(request) + len(reply), 'extra_exchanges': int(bool(request))}, receiver_ns


def repair_control(frame, sender_table, count):
    entries, state, req = receive(frame, {}, count)
    reply = bytearray(reply_to(req, sender_table))
    reply[-1] ^= 1
    try:
        finish(entries, state, reply)
    except ValueError as error:
        require(str(error) == 'repair key commitment', 'unexpected control failure')
        return
    raise ValueError('changed repair key accepted')


def measure_suite(suite):
    rows = []
    with oqs.Signature(suite) as verifier:
        keys, signed, warm = fixtures(suite, verifier)
        for uses in USES:
            order = [(i, j) for i in range(KEYS) for j in range(uses)]
            random.Random(2095 + uses).shuffle(order)
            records = [signed[index] for index in order]
            msgs = [msg for msg, pk, sig in records]
            expected = [(pk, sig) for msg, pk, sig in records]
            table, wire = frames(expected)
            repair_control(wire['H'], table, len(msgs))
            controls = {mode: exchange(wire[mode], {}, table, msgs, verifier, expected)[0]
                        for mode in ('F', 'D')}
            for hits in range(KEYS + 1):
                ids = [digest(pk) for pk in keys[:hits]]
                cache = {key_id: warm[key_id] for key_id in ids}
                hashed, _ = exchange(wire['H'], cache, table, msgs, verifier, expected)
                require(hashed['extra_exchanges'] == int(hits < KEYS), 'unexpected repair pattern')
                row = {'uses_per_key': uses, 'payments': len(msgs), 'cached_keys': hits,
                       'cached_public_key_B': sum(map(len, cache.values())), 'formats': dict(controls, H=hashed)}
                if uses in (1, 8) and hits in (0, 8, 16):
                    times = {mode: [] for mode in FORMATS}
                    for permutation in itertools.permutations(FORMATS):
                        for mode in permutation:
                            sizes, ns = exchange(wire[mode], cache, table, msgs, verifier, expected)
                            require(sizes == row['formats'][mode], 'unstable wire counts')
                            times[mode].append(ns)
                    row['receiver_thread_ns'] = times
                    row['receiver_median_ms'] = {m: statistics.median(v) / 1e6 for m, v in times.items()}
                rows.append(row)
    return rows


def crossovers(panels):
    out = []
    for left, right in zip(panels['MAYO-1'], panels['MAYO-2'], strict=True):
        uses, hits = left['uses_per_key'], left['cached_keys']
        require((uses, hits) == (right['uses_per_key'], right['cached_keys']), 'unpaired panels')
        if hits == 0:
            out.append({'uses_per_key': uses, 'first_strict_MAYO2_win_cached_keys': None,
                        'tie_cached_keys': [], 'MAYO2_minus_MAYO1_total_B_by_cached_keys': []})
        delta = right['formats']['H']['total_B'] - left['formats']['H']['total_B']
        rec = out[-1]
        rec['MAYO2_minus_MAYO1_total_B_by_cached_keys'].append(delta)
        if delta == 0:
            rec['tie_cached_keys'].append(hits)
        if delta < 0 and rec['first_strict_MAYO2_win_cached_keys'] is None:
            rec['first_strict_MAYO2_win_cached_keys'] = hits
    return out


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    panels = {suite: measure_suite(suite) for suite in SUITES}
    crossings = crossovers(panels)
    dataset = {'schema': 1, 'scope': __doc__.strip(), 'logical_cpu': cpu,
               'platform': platform.platform(), 'python': platform.python_version(),
               'liboqs': str(oqs.oqs_version()), 'source_sha256': digest(Path(__file__).read_bytes()).hex(),
               'timing_scope': 'Pinned receiver thread, Python parsing and liboqs verification. Excludes sender, cache setup, network wait and harness equality check.',
               'cache_scope': 'Each coverage cell starts from the specified previously verified keys. Repaired keys expire at the end of the measured response.',
               'formats': {'F': 'fully disclosed', 'D': 'response-local key table', 'H': 'SHA-256 table with batched repair'},
               'panels': panels, 'MAYO_crossovers_in_H': crossings}
    payload = (json.dumps(dataset, indent=2, allow_nan=False) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATA.parent, prefix=DATA.stem + '.', delete=False) as handle:
        tmp = Path(handle.name)
    try:
        tmp.write_bytes(payload)
        require(json.loads(tmp.read_bytes()) == dataset, 'dataset readback')
        os.replace(tmp, DATA)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)),
                      'sha256': digest(payload).hex(), 'MAYO_crossovers_in_H': crossings}))


if __name__ == '__main__':
    main()

"""Measure public-key disclosure and signature multiplicity independently.

This is a PQ-field comparison for wallet-controlled sweeps. The payment fixture
binds the outpoints, amounts, owner key commitments, and destination. Its digest
is a benchmark domain, not a Bitcoin consensus sighash. All alternatives get
identical grouping rights. Per-deposit classical signatures, Bitcoin framing,
key references, and verification charges are outside the reported field bytes.
"""
import hashlib
import json
import os
from contextlib import ExitStack
from dataclasses import dataclass
from statistics import median
from time import thread_time_ns

import oqs


METHODS = ('MAYO-1', 'MAYO-2', 'Falcon-padded-512', 'ML-DSA-44')
LAYOUTS = {'one_owner': (64,), 'eight_equal': (8,) * 8,
           'uneven': (32, 16, 8, 4, 2, 1, 1)}
DEST = hashlib.sha256(b'Sitoshi survey destination').digest()
ALT_DEST = hashlib.sha256(b'Sitoshi survey alternate destination').digest()


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def u32(n):
    return n.to_bytes(4, 'little')


def field(value):
    size = len(value)
    if size < 253:
        return bytes([size]) + value
    check(size <= 65535, 'field exceeds this fixture grammar')
    return b'\xfd' + size.to_bytes(2, 'little') + value


def take_field(wire, offset):
    check(offset < len(wire), 'missing field')
    size = wire[offset]
    offset += 1
    if size == 253:
        check(offset + 2 <= len(wire), 'truncated length')
        size = int.from_bytes(wire[offset:offset + 2], 'little')
        offset += 2
        check(size >= 253, 'nonminimal length')
    else:
        check(size < 253, 'unsupported length tag')
    end = offset + size
    check(end <= len(wire), 'truncated field')
    return wire[offset:end], end


def payment(method, widths, keys, destination):
    body = bytearray(b'Sitoshi/survey/sweep-payment/v1' + field(method.encode()) + u32(sum(widths)))
    index = 0
    for width, pk in zip(widths, keys):
        commitment = sha(pk)
        for _ in range(width):
            body.extend(sha(b'funding fixture' + u32(index)) + u32(0))
            body.extend((100000 + index).to_bytes(8, 'little') + commitment)
            index += 1
    output_amount = sum(100000 + i for i in range(index)) - 1000
    return sha(body + output_amount.to_bytes(8, 'little') + destination)


def scopes(widths, cap):
    # cap is the maximum number of separate authorizations per owner. Each
    # owner partitions its inputs into contiguous, nonempty, balanced ranges.
    plans = []
    offset = 0
    for width in widths:
        count = min(width, cap)
        bounds = [offset + i * width // count for i in range(count + 1)]
        plans.append(tuple(zip(bounds, bounds[1:])))
        offset += width
    covered = [i for plan in plans for lo, hi in plan for i in range(lo, hi)]
    check(covered == list(range(offset)), 'partition failed to cover every input exactly once')
    return plans


def digest(root, lo, hi):
    return sha(b'Sitoshi/survey/sweep-authorization/v1' + root + u32(lo) + u32(hi))


@dataclass
class Case:
    cap: int
    keys: int
    signatures: int
    key_bytes: int
    sig_bytes: int
    jobs: list

    @property
    def total(self):
        return self.key_bytes + self.sig_bytes


def make_case(method, widths, cap, signers, keys, verifier, other_key):
    plans = scopes(widths, cap)
    root = payment(method, widths, keys, DEST)
    changed = payment(method, widths, keys, ALT_DEST)
    wire = bytearray()
    pk_bytes = 0
    for owner, plan in enumerate(plans):
        encoded = field(keys[owner])
        pk_bytes += len(encoded)
        wire.extend(encoded)
        for lo, hi in plan:
            wire.extend(field(signers[owner].sign(digest(root, lo, hi))))
    wire = bytes(wire)
    jobs = []
    offset = 0
    for owner, plan in enumerate(plans):
        pk, offset = take_field(wire, offset)
        check(sha(pk) == sha(keys[owner]), 'disclosure does not match funding commitment')
        for lo, hi in plan:
            sig, offset = take_field(wire, offset)
            msg = digest(root, lo, hi)
            check(verifier.verify(msg, sig, pk), 'honest authorization failed')
            jobs.append((msg, sig, pk))
        # Test one genuine authorization from every owner against three
        # independent substitutions. Keep controls outside the timing loop.
        msg, sig, pk = jobs[-1]
        check(not verifier.verify(digest(changed, lo, hi), sig, pk), 'changed output accepted')
        alternate_range = (lo + 1, hi) if hi - lo > 1 else ((lo + 1) % 64, (lo + 1) % 64 + 1)
        check(not verifier.verify(digest(root, *alternate_range), sig, pk), 'changed scope accepted')
        check(not verifier.verify(msg, sig, other_key), 'different owner accepted')
    check(offset == len(wire), 'unconsumed wire bytes')
    return Case(cap, len(plans), len(jobs), pk_bytes, len(wire) - pk_bytes, jobs)


def time_panel(verifier, case):
    start = thread_time_ns()
    for msg, sig, pk in case.jobs:
        check(verifier.verify(msg, sig, pk), 'timed signature failed')
    return thread_time_ns() - start


def run_method(method):
    rows = {}
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(method)) for _ in range(9)]
        public = [s.generate_keypair() for s in signers]
        check(len(set(public)) == len(public), 'duplicate test key')
        verifier = stack.enter_context(oqs.Signature(method))
        for layout, widths in LAYOUTS.items():
            check(sum(widths) == 64 and len(widths) < len(signers), 'bad fixture layout')
            caps = sorted({n for n in (1, 2, 3, 4, 5, 6, 7, 8, 16, 32, 64) if n <= max(widths)} | {max(widths)})
            cases = [make_case(method, widths, cap, signers, public[:len(widths)], verifier, public[-1]) for cap in caps]
            samples = {c.cap: [] for c in cases}
            for c in cases:
                time_panel(verifier, c)
            for round_index in range(8):
                order = cases if round_index % 2 == 0 else reversed(cases)
                for c in order:
                    samples[c.cap].append(time_panel(verifier, c))
            first = cases[0]
            check(first.signatures == len(widths) and cases[-1].signatures == 64, 'wrong endpoint counts')
            check(all(c.key_bytes == first.key_bytes for c in cases), 'disclosure changed with cap')
            for c in cases:
                delta = [b - a for a, b in zip(samples[first.cap], samples[c.cap])]
                row = {'method': method, 'layout': layout, 'scope_cap_per_owner': c.cap,
                       'keys': c.keys, 'signatures': c.signatures, 'key_fields_B': c.key_bytes,
                       'signature_fields_B': c.sig_bytes, 'total_fields_B': c.total,
                       'verify_panel_thread_ns': samples[c.cap],
                       'median_paired_extra_ns_vs_one_scope_per_owner': median(delta)}
                rows[layout, c.cap] = row
                print(json.dumps(row), flush=True)
    return rows


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    check(os.sched_getaffinity(0) == {cpu}, 'CPU affinity failed')
    results = {method: run_method(method) for method in METHODS}
    # An independently reported endpoint from Turn 1564 anchors the grammar.
    for method, expected in zip(METHODS, (31347, 18291, 43716, 156387)):
        check(results[method]['one_owner', 64]['total_fields_B'] == expected,
              'Turn 1564 endpoint drift for ' + method)
    for layout, cap in sorted(results[METHODS[0]]):
        values = {m: results[m][layout, cap]['total_fields_B'] for m in METHODS}
        count = results[METHODS[0]][layout, cap]['signatures']
        check(all(results[m][layout, cap]['signatures'] == count for m in METHODS), 'unequal authorization rights')
        print(json.dumps({'layout': layout, 'scope_cap_per_owner': cap, 'signatures': count,
                          'field_bytes_by_method': values, 'smallest': [m for m in METHODS if values[m] == min(values.values())]}))
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'liboqs': oqs.oqs_version(),
                      'scope': 'serialized PQ fields; verification CPU includes the Python binding; payment digest and wire parsing excluded from timing'}))


if __name__ == '__main__':
    main()

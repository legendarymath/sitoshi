"""SIT-BIP-0002 research draft: first-disclosure cost of two-family authorization.

The joint profile requires MAYO-1 followed by SQIsign-p324-3. Each key is
independently generated. The enrollment authenticates a 32-byte commitment C.
The verifier also receives a 32-byte payment digest D from its caller. D must
already bind the payment under the enclosing spend's sighash rules. This test
uses synthetic D values and allocates no Bitcoin opcode, leaf or witness version.

Let V(x) be Bitcoin CompactSize(len(x)) followed by x, and H_t the SHA-256
 tagged hash with tag t. S is the ASCII algorithm names joined by ASCII '+'.
K is the concatenation of fixed-width public keys in suite order. Define
C = H_'Sitoshi/JointAuth/Key/v1'(V(S) || K). Every signer signs the same
M = H_'Sitoshi/JointAuth/Payment/v1'(V(S) || C || D). The signer must know
its enrolled suite and commitment. Its payment approval applies to D.

The experimental record is 0x02 || V(A) || V(K), where A concatenates the
fixed-width detached signatures in suite order. Require exact widths, canonical
CompactSize, no suffix, matching C, and successful verification by EVERY member.
The funded context selects the suite. The record contains no algorithm selector.
Single-algorithm controls use exactly the same envelope and transcript.

Record bytes include the stack count and both length prefixes. They exclude the
spending script, control path and rest of the transaction. Report valid-record
latency through the Python/liboqs boundary including parsing and both hashes.
"""
from collections import defaultdict
from contextlib import ExitStack
from hashlib import sha256
from hmac import compare_digest
import json
import os
import platform
import random
from statistics import median
from time import perf_counter_ns

import oqs


MAYO = 'MAYO-1'
SQI = 'SQIsign-p324-3'
FALCON = 'Falcon-padded-512'
MLDSA = 'ML-DSA-44'
ALGORITHMS = (MAYO, SQI, FALCON, MLDSA)
JOINT = (MAYO, SQI)
PROFILES = (JOINT,) + tuple((name,) for name in ALGORITHMS)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return b'\xfd' + n.to_bytes(2, 'little')
    if n <= 0xffffffff:
        return b'\xfe' + n.to_bytes(4, 'little')
    return b'\xff' + n.to_bytes(8, 'little')


def field(data):
    return compact(len(data)) + data


def tagged_prefix(tag):
    h = sha256(tag.encode('ascii')).digest()
    return h + h


KEY_PREFIX = tagged_prefix('Sitoshi/JointAuth/Key/v1')
PAY_PREFIX = tagged_prefix('Sitoshi/JointAuth/Payment/v1')


def split_fixed(data, widths):
    offset = 0
    for width in widths:
        yield data[offset:offset + width]
        offset += width


class Profile:
    def __init__(self, names, engines):
        self.names = names
        self.name = '+'.join(names)
        self.suite = field(self.name.encode('ascii'))
        self.engines = [engines[name] for name in names]
        self.keys = [engine.details['length_public_key'] for engine in self.engines]
        self.sigs = [engine.details['length_signature'] for engine in self.engines]
        self.head = b'\x02' + compact(sum(self.sigs))
        self.sig_end = len(self.head) + sum(self.sigs)
        self.key_header = compact(sum(self.keys))
        self.key_start = self.sig_end + len(self.key_header)
        self.size = self.key_start + sum(self.keys)

    def commit(self, keys):
        return sha256(KEY_PREFIX + self.suite + keys).digest()

    def message(self, enrolled, digest):
        return sha256(PAY_PREFIX + self.suite + enrolled + digest).digest()

    def make(self, public, digest):
        keys = [public[name] for name in self.names]
        require([len(k) for k in keys] == self.keys, 'public key width changed')
        disclosed = b''.join(keys)
        enrolled = self.commit(disclosed)
        msg = self.message(enrolled, digest)
        signatures = [engine.sign(msg) for engine in self.engines]
        require([len(s) for s in signatures] == self.sigs, 'fixed signature width unavailable')
        raw = b'\x02' + field(b''.join(signatures)) + field(disclosed)
        return enrolled, raw

    def verify(self, enrolled, digest, raw):
        if len(digest) != 32 or len(enrolled) != 32 or len(raw) != self.size:
            return False
        if not raw.startswith(self.head) or raw[self.sig_end:self.key_start] != self.key_header:
            return False
        disclosed = raw[self.key_start:]
        if not compare_digest(self.commit(disclosed), enrolled):
            return False
        msg = self.message(enrolled, digest)
        sigs = split_fixed(raw[len(self.head):self.sig_end], self.sigs)
        keys = split_fixed(disclosed, self.keys)
        return all(engine.verify(msg, sig, key) for engine, sig, key in zip(self.engines, sigs, keys))


def changed(data):
    return bytes([data[0] ^ 1]) + data[1:]


def check_joint(profile, enrollment, rows):
    # Replace exactly one component by a genuine signature from the same
    # enrollment over a different payment. The other component stays valid.
    counts = defaultdict(int)
    for i, (digest, raw) in enumerate(rows):
        other_digest, other = rows[(i + 1) % len(rows)]
        require(profile.verify(enrollment, other_digest, other), 'control donor invalid')
        start = len(profile.head)
        for name, width in zip(profile.names, profile.sigs):
            end = start + width
            mixed = raw[:start] + other[start:end] + raw[end:]
            require(not profile.verify(enrollment, digest, mixed), 'one member authorized the pair')
            counts[name] += 1
            start = end
        nonminimal = b'\x02\xfe' + sum(profile.sigs).to_bytes(4, 'little')
        nonminimal += raw[len(profile.head):]
        checks = {
            'changed_payment': (enrollment, changed(digest), raw),
            'wrong_enrollment': (changed(enrollment), digest, raw),
            'changed_public_key': (enrollment, digest, raw[:-1] + changed(raw[-1:])),
            'wrong_count': (enrollment, digest, b'\x03' + raw[1:]),
            'nonminimal_signature_length': (enrollment, digest, nonminimal),
            'truncated': (enrollment, digest, raw[:-1]),
            'trailing_byte': (enrollment, digest, raw + b'\x00'),
        }
        for label, args in checks.items():
            require(not profile.verify(*args), 'accepted ' + label)
            counts[label] += 1
    return counts


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity failed')
    order = random.Random(2626)
    timings = defaultdict(list)
    paired_ratios = defaultdict(list)
    widths = {}
    rejected = defaultdict(int)
    for generation in range(3):
        with ExitStack() as stack:
            engines = {name: stack.enter_context(oqs.Signature(name)) for name in ALGORITHMS}
            public = {name: engine.generate_keypair() for name, engine in engines.items()}
            profiles = [Profile(names, engines) for names in PROFILES]
            payments = [sha256(b'Sitoshi/joint-auth/fixture/' + bytes([generation, i])).digest() for i in range(8)]
            panels = {}
            for profile in profiles:
                rows = []
                expected = profile.commit(b''.join(public[name] for name in profile.names))
                for digest in payments:
                    enrolled, raw = profile.make(public, digest)
                    require(enrolled == expected and profile.verify(expected, digest, raw), 'valid payment rejected')
                    rows.append((digest, raw))
                panels[profile.name] = expected, rows
                current = {'detached_signature_B': sum(profile.sigs), 'disclosed_keys_B': sum(profile.keys), 'framing_B': profile.size - sum(profile.sigs) - sum(profile.keys), 'complete_record_B': len(rows[0][1])}
                require(widths.setdefault(profile.name, current) == current, 'width changed between keys')
                if profile.names == JOINT:
                    for label, count in check_joint(profile, expected, rows).items():
                        rejected[label] += count
            for _ in range(5):
                indices = list(range(len(payments)))
                order.shuffle(indices)
                for i in indices:
                    order.shuffle(profiles)
                    elapsed = {}
                    for profile in profiles:
                        expected, rows = panels[profile.name]
                        digest, raw = rows[i]
                        start = perf_counter_ns()
                        valid = profile.verify(expected, digest, raw)
                        ns = perf_counter_ns() - start
                        require(valid and ns > 0, 'timed verification failed')
                        elapsed[profile.name] = ns
                        timings[profile.name].append(ns)
                    for baseline in (FALCON, MLDSA):
                        paired_ratios[baseline].append(elapsed['+'.join(JOINT)] / elapsed[baseline])
    joint = widths['+'.join(JOINT)]
    comparisons = {}
    for baseline in (FALCON, MLDSA):
        other = widths[baseline]
        comparisons[baseline] = {'joint_minus_baseline_signature_B': joint['detached_signature_B'] - other['detached_signature_B'], 'joint_minus_baseline_record_B': joint['complete_record_B'] - other['complete_record_B'], 'median_paired_joint_to_baseline_verify_ratio': median(paired_ratios[baseline])}
    require(all(len(samples) == 120 for samples in timings.values()), 'incomplete timing panel')
    require(len(rejected) == 9 and all(count == 24 for count in rejected.values()), 'incomplete control panel')
    print(json.dumps({'schema': 'sitoshi-joint-pq-first-disclosure/1', 'status': 'passed', 'machine': platform.machine(), 'pinned_cpu': cpu, 'liboqs': getattr(oqs, 'oqs_version', lambda: 'unknown')(), 'profiles': widths, 'valid_verify_median_ms': {k: median(v) / 1e6 for k, v in timings.items()}, 'timings_per_profile': 120, 'comparisons': comparisons, 'detached_joint_under_666_B': joint['detached_signature_B'] < 666, 'joint_record_smaller_than_falcon_record': joint['complete_record_B'] < widths[FALCON]['complete_record_B'], 'rejected_controls': dict(rejected), 'scope': 'Synthetic payment digests and first key disclosure. Warm Python/liboqs verification on one pinned host CPU. No deployable leaf, charged weight, hardware-signer result or security-bit estimate.'}, sort_keys=True))


if __name__ == '__main__':
    main()

"""Exact worst-case repair budget for independent, pre-funded signature suites.

Peers already know the ordered messages, suites and public-key commitments.
Each signature consumes its suite's maximum width in the capacity model.
For k missing positions the receiver may need the k largest public keys.
Their total size is at least k times the mean key size. Hence every mix costs
at least the mean of the corresponding homogeneous N-signature, k-key costs.
The cheapest homogeneous suite attains this bound in the fixed-width model.
Variable-length encodings, partial keys, and cross-signature compression are
outside this theorem. A short native signature uses an explicit length on wire.
"""
import hashlib
import itertools
import json
import os
import platform
import statistics
import struct
import time
from dataclasses import dataclass

import oqs

N = 256
LIMIT = 50_000


@dataclass(frozen=True)
class Suite:
    name: str
    pk: int
    sig: int
    level: int


def require(condition, message):
    if not condition:
        raise ValueError(message)


def overhead(k):
    # Four-byte signatures header. Nonempty repair adds two four-byte headers,
    # (index, commitment) requests and (index, key length) reply prefixes.
    return 4 if k == 0 else 12 + 40 * k


def capacity(suite, n, k):
    return overhead(k) + n * suite.sig + k * suite.pk


def inventory():
    suites = []
    for name in sorted(oqs.get_enabled_sig_mechanisms()):
        with oqs.Signature(name) as implementation:
            details = implementation.details
            suite = Suite(name, int(details['length_public_key']), int(details['length_signature']), int(details['claimed_nist_level']))
        require(0 < suite.pk < 2**32 and 0 < suite.sig < 2**32, name)
        suites.append(suite)
    require(bool(suites), 'empty OQS_SIG inventory')
    return suites


def brute_force_control():
    suites = [Suite('a', 17, 2, 1), Suite('b', 3, 5, 1), Suite('c', 7, 3, 1)]
    for n in range(1, 6):
        for k in range(n + 1):
            optimum = min(capacity(s, n, k) for s in suites)
            observed = []
            for mix in itertools.product(suites, repeat=n):
                worst_keys = max(sum(mix[i].pk for i in subset) for subset in itertools.combinations(range(n), k))
                observed.append(overhead(k) + sum(s.sig for s in mix) + worst_keys)
            require(min(observed) == optimum, 'mixed-suite counting control failed')


def commit(name, key):
    return hashlib.sha256(b'Sitoshi/repair/key/v1\0' + name.encode('ascii') + b'\0' + key).digest()


def header(tag, count):
    return tag + struct.pack('>H', count)


def count_for(packet, tag):
    require(len(packet) >= 4 and packet[:2] == tag, 'packet header')
    return struct.unpack_from('>H', packet, 2)[0]


def make_signature_packet(suite, sigs):
    if all(len(sig) == suite.sig for sig in sigs):
        return header(b'F1', len(sigs)) + b''.join(sigs)
    return header(b'V1', len(sigs)) + b''.join(struct.pack('>I', len(sig)) + sig for sig in sigs)


def decode_sigs(suite, frame):
    fixed = frame[:2] == b'F1'
    require(count_for(frame, b'F1' if fixed else b'V1') == N, 'signature count')
    cursor = 4
    sigs = []
    for _ in range(N):
        width = suite.sig
        if not fixed:
            width = struct.unpack_from('>I', frame, cursor)[0]
            cursor += 4
        require(0 < width <= suite.sig and cursor + width <= len(frame), 'signature width')
        sigs.append(frame[cursor:cursor + width])
        cursor += width
    require(cursor == len(frame), 'signature trailing bytes')
    return sigs


def key_request(missing, commitments):
    if not missing:
        return b''
    return header(b'K1', len(missing)) + b''.join(struct.pack('>H', i) + commitments[i] for i in missing)


def answer_request(request, commitments, sender_keys):
    if not request:
        return b''
    count = count_for(request, b'K1')
    require(0 < count <= N and len(request) == 4 + 34 * count, 'request size')
    reply = bytearray(header(b'R1', count))
    previous = -1
    for cursor in range(4, len(request), 34):
        i = struct.unpack_from('>H', request, cursor)[0]
        require(previous < i < N and request[cursor + 2:cursor + 34] == commitments[i], 'requested identity')
        key = sender_keys[i]
        reply.extend(struct.pack('>HI', i, len(key)))
        reply.extend(key)
        previous = i
    return bytes(reply)


def repair(suite, cache, commitments, reply):
    missing = [i for i, key in enumerate(cache) if key is None]
    if not missing:
        require(reply == b'', 'unexpected reply')
        return cache
    require(count_for(reply, b'R1') == len(missing), 'reply count')
    recovered = list(cache)
    cursor = 4
    for expected in missing:
        i, size = struct.unpack_from('>HI', reply, cursor)
        cursor += 6
        require(i == expected and size == suite.pk and cursor + size <= len(reply), 'reply entry')
        key = reply[cursor:cursor + size]
        require(commit(suite.name, key) == commitments[i], 'funding commitment mismatch')
        recovered[i] = key
        cursor += size
    require(cursor == len(reply), 'reply trailing bytes')
    return recovered


def native_replay(suite):
    keys, commitments, messages, signatures = [], [], [], []
    with oqs.Signature(suite.name) as signer:
        for i in range(N):
            key = bytes(signer.generate_keypair())
            require(len(key) == suite.pk, 'public-key length')
            identity = commit(suite.name, key)
            msg = hashlib.sha256(b'Sitoshi/repair/payment/v1\0' + struct.pack('>H', i) + identity).digest()
            keys.append(key)
            commitments.append(identity)
            messages.append(msg)
            signatures.append(bytes(signer.sign(msg)))
    require(len(set(commitments)) == N, 'independent-key fixture repeated a key')
    frame = make_signature_packet(suite, signatures)
    decoded = decode_sigs(suite, frame)
    require(decoded == signatures, 'signature round trip')
    panels = []
    with oqs.Signature(suite.name) as verifier:
        for missing in ([], [0], [N - 1], list(range(N))):
            cache = keys.copy()
            for i in missing:
                cache[i] = None
            request = key_request(missing, commitments)
            reply = answer_request(request, commitments, keys)
            received = repair(suite, cache, commitments, reply)
            require(received == keys, 'key round trip')
            rounds = []
            for _ in range(3):
                start = time.thread_time_ns()
                ok = all(verifier.verify(msg, sig, key) for msg, sig, key in zip(messages, decoded, received, strict=True))
                rounds.append(time.thread_time_ns() - start)
                require(ok, 'native signature verification')
            k = len(missing)
            actual = len(frame) + len(request) + len(reply)
            modeled = capacity(suite, N, k)
            require(actual - modeled == len(frame) - (4 + N * suite.sig), 'wire accounting')
            panels.append({'misses': k, 'single_position': missing[0] if k == 1 else None, 'signature_frame_B': len(frame), 'request_B': len(request), 'reply_B': len(reply), 'total_B': actual, 'prior_cached_key_payload_B': sum(len(key) for key in cache if key is not None), 'fixed_slot_model_B': modeled, 'within_50000': actual <= LIMIT, 'verified_per_round': N, 'batch_verify_thread_ns': rounds, 'median_verify_ns_per_input': statistics.median(rounds) / N, 'transfer_sha256': hashlib.sha256(frame + request + reply).hexdigest()})
    return {'suite': suite.name, 'frame_mode': frame[:2].decode('ascii'), 'observed_sig_range_B': [min(map(len, signatures)), max(map(len, signatures))], 'panels': panels}


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    brute_force_control()
    suites = inventory()
    envelope = []
    for k in range(N + 1):
        best = min(capacity(s, N, k) for s in suites)
        ties = [s.name for s in suites if capacity(s, N, k) == best]
        envelope.append({'misses': k, 'min_fixed_slot_B': best, 'ties': ties})
    # Independent one-miss check. Fix the largest allowed key, then minimize the
    # signature width among all suites below that threshold.
    by_key_threshold = min(overhead(1) + cap + N * min(s.sig for s in suites if s.pk <= cap) for cap in {s.pk for s in suites})
    require(by_key_threshold == envelope[1]['min_fixed_slot_B'], 'one-miss threshold check')
    chosen = min(suites, key=lambda s: (capacity(s, N, 1), s.pk, s.name))
    result = native_replay(chosen)
    print(json.dumps({'status': 'PASS', 'oqs_version': getattr(oqs, 'oqs_version', lambda: 'unknown')(), 'machine': platform.machine(), 'pinned_cpu': core, 'inventory': [vars(s) for s in suites], 'capacity_envelope': envelope, 'native': result, 'one_miss_fixed_slot_margin_B': LIMIT - by_key_threshold, 'scope': 'Independent keys and known funding order. Prior key payload is separate. Catalogued maximum signature widths define the model. Variable-length or compressed signatures can have different costs. Times cover Python-to-liboqs verification only. No network, consensus, device or security-level admission test.'}, sort_keys=True))


if __name__ == '__main__':
    main()

"""Compare optional key-repair frames for one outstanding batch on an ordered link."""
import hashlib
import itertools
import json
import os
import random
import statistics
import time
from collections import defaultdict

import oqs


SCHEMES = ('MAYO-1', 'MAYO-2', 'Falcon-padded-512', 'ML-DSA-44')
N = 16
INLINE = 3
MODES = ('request', 'one_parity', 'two_parity', 'inline')
REPEATS = 4


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def field_product(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        a <<= 1
        if a & 256:
            a ^= 0x11b
        b >>= 1
    return product


MUL = tuple(bytes(field_product(a, b) for b in range(256)) for a in range(256))
INV = {a: MUL[a].index(1) for a in range(1, 256)}


def xor(left, right):
    require(len(left) == len(right), 'unequal row widths')
    return (int.from_bytes(left, 'little') ^ int.from_bytes(right, 'little')).to_bytes(len(left), 'little')


def parity(keys, count, width):
    rows = [bytes(width) for _ in range(count)]
    for slot, key in keys.items():
        if count:
            rows[0] = xor(rows[0], key)
        if count == 2:
            rows[1] = xor(rows[1], key.translate(MUL[slot + 1]))
    return rows


def payment_digest(scheme_id, slot, previous):
    return digest(b'Sitoshi/key-repair/fixture/v1' + bytes([scheme_id, slot, previous]))


def fixtures(scheme, scheme_id, verifier):
    keys, signatures, messages, warm_cache = [], [], [], {}
    for slot in range(N):
        message = payment_digest(scheme_id, slot, 0)
        prior = payment_digest(scheme_id, slot, 1)
        with oqs.Signature(scheme) as signer:
            key = bytes(signer.generate_keypair())
            prior_sig = signer.sign(prior)
            require(verifier.verify(prior, prior_sig, key), 'prior payment failed verification')
            signature = bytes(signer.sign(message))
        keys.append(key)
        signatures.append(signature)
        messages.append(message)
        warm_cache[digest(key)] = key
    require(len(warm_cache) == N, 'duplicate fixture key')
    require(len(set(map(len, keys))) == len(set(map(len, signatures))) == 1, 'variable-width fixture')
    return keys, signatures, messages, warm_cache


def frame(scheme_id, mode, keys, signatures):
    header = b'KP' + bytes([1, scheme_id, mode, N])
    material = keys if mode == INLINE else parity(dict(enumerate(keys)), mode, len(keys[0]))
    return header + b''.join(map(digest, keys)) + b''.join(signatures) + b''.join(material)


def serve(request, sender_keys):
    require(len(request) >= 3 and request[0] == 81 and request[1] == len(request) - 2, 'bad request')
    slots = list(request[2:])
    require(slots == sorted(set(slots)) and slots[-1] < N, 'bad requested slots')
    return bytes([82, len(slots)]) + b''.join(sender_keys[i] for i in slots)


def accept_reply(reply, requested, width, known):
    require(reply[:2] == bytes([82, len(requested)]) and len(reply) == 2 + len(requested) * width, 'bad reply')
    for offset, slot in enumerate(requested):
        start = 2 + offset * width
        known[slot] = reply[start:start + width]


def recover(known, missing, rows, width):
    if not missing:
        return
    require(0 < len(missing) <= len(rows) <= 2, 'insufficient parity')
    known_rows = parity(known, len(missing), width)
    total = xor(rows[0], known_rows[0])
    first = missing[0]
    if len(missing) == 1:
        known[first] = total
        return
    second = missing[1]
    a, b = first + 1, second + 1
    weighted = xor(rows[1], known_rows[1])
    first_key = xor(weighted, total.translate(MUL[b])).translate(MUL[INV[a ^ b]])
    known[first] = first_key
    known[second] = xor(total, first_key)


def receive(wire, scheme_id, width, sig_width, expected, messages, cache, verifier, service):
    require(wire[:4] == b'KP' + bytes([1, scheme_id]) and len(wire) >= 6 and wire[5] == N, 'bad header')
    mode = wire[4]
    require(mode <= INLINE, 'bad mode')
    sig_start = 6 + 32 * N
    row_start = sig_start + sig_width * N
    row_count = N if mode == INLINE else mode
    require(len(wire) == row_start + row_count * width, 'bad frame length')
    commits = tuple(wire[i:i + 32] for i in range(6, sig_start, 32))
    require(commits == expected, 'commitments differ from input context')
    rows = [wire[i:i + width] for i in range(row_start, len(wire), width)]
    request = reply = b''
    if mode == INLINE:
        known = dict(enumerate(rows))
    else:
        known = {i: cache[c] for i, c in enumerate(commits) if c in cache}
        absent = [i for i in range(N) if i not in known]
        requested = absent[mode:]
        if requested:
            request = bytes([81, len(requested), *requested])
            reply = service(request)
            accept_reply(reply, requested, width, known)
        recover(known, absent[:mode], rows, width)
    for slot, commitment in enumerate(commits):
        require(digest(known[slot]) == commitment, 'recovered key commitment mismatch')
    for slot, message in enumerate(messages):
        start = sig_start + slot * sig_width
        signature = wire[start:start + sig_width]
        require(verifier.verify(message, signature, known[slot]), 'current payment failed verification')
    return len(wire), len(request), len(reply), int(bool(request))


def omission_sets():
    slots = range(N)
    result = [()]
    for count in (1, 2):
        result.extend(itertools.combinations(slots, count))
    for count in (3, 8, 15):
        result.extend(tuple(sorted((start + j) % N for j in range(count))) for start in slots)
    result.append(tuple(slots))
    return result


def panel(scheme, scheme_id):
    with oqs.Signature(scheme) as verifier:
        keys, signatures, messages, warm = fixtures(scheme, scheme_id, verifier)
        expected = tuple(map(digest, keys))
        width, sig_width = len(keys[0]), len(signatures[0])
        frames = [frame(scheme_id, mode, keys, signatures) for mode in range(4)]
        def service(request):
            return serve(request, keys)
        def run(wire, cache):
            return receive(wire, scheme_id, width, sig_width, expected, messages, cache, verifier, service)
        corrupt = bytearray(frames[2])
        corrupt[-1] ^= 1
        try:
            run(bytes(corrupt), {c: warm[c] for c in expected[2:]})
        except ValueError as exc:
            require(str(exc) == 'recovered key commitment mismatch', 'unexpected rejection reason')
        else:
            raise AssertionError('corrupt recovery accepted')
        cases = omission_sets()
        rng = random.Random(2103 + scheme_id)
        times = defaultdict(list)
        traffic = {}
        for repeat in range(REPEATS):
            rng.shuffle(cases)
            for case_index, absent in enumerate(cases):
                cache = {c: warm[c] for i, c in enumerate(expected) if i not in absent}
                missing = len(absent)
                for j in range(4):
                    mode = (case_index + repeat + j) % 4
                    start = time.thread_time_ns()
                    result = run(frames[mode], cache)
                    times[missing, mode].append(time.thread_time_ns() - start)
                    initial, request, reply, rtt = result
                    needed = 0 if mode == INLINE else max(0, missing - mode)
                    require((request, reply, rtt) == ((2 + needed, 2 + width * needed, 1) if needed else (0, 0, 0)), 'repair accounting')
                    require(result == traffic.setdefault((missing, mode), result), 'traffic depends on omission positions')
        cells = {}
        for missing in sorted({len(case) for case in cases}):
            cells[missing] = {}
            baseline_total = sum(traffic[missing, 0][:3])
            for mode, label in enumerate(MODES):
                initial, request, reply, rtt = traffic[missing, mode]
                total = initial + request + reply
                samples = times[missing, mode]
                cells[missing][label] = dict(initial_B=initial, request_B=request, reply_B=reply, total_B=total, delta_vs_request_B=total-baseline_total, repair_round_trips=rtt, samples=len(samples), median_local_cpu_ms=round(statistics.median(samples)/1e6, 6))
        return dict(public_key_B=width, signature_B=sig_width, distinct_omission_sets=len(cases), corrupt_required_parity_rejected=True, by_missing_keys=cells)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    results = {}
    for scheme_id, scheme in enumerate(SCHEMES):
        results[scheme] = panel(scheme, scheme_id)
    print(json.dumps(dict(status='PASS', cpu=cpu, schemes=results, scope='One ordered batch, one fixed-width scheme, 16 distinct inputs. Each frame carries its commitment list and signatures. Expected commitments and fixture payment digests are provided independently. CPU includes Python framing at the receiver, any local repair service, recovery, SHA-256 commitment checks and stock liboqs verification. Initial sender encoding, Bitcoin transaction envelopes, link delay and device signing time are excluded. Omission counts are controlled conditions, not estimates of cache hit rates.'), separators=(',', ':')))


if __name__ == '__main__':
    main()

"""Measure Bitcoin witness bytes for a reusable PQ key and for independent keys.

The research fixture has two witness items per input: a public key or a
one-byte reference to the full key at input zero, followed by a signature.
All other transaction fields are held equal. Witness-byte differences are
therefore BIP-141 weight differences. Digests are benchmark messages. This
fixture does not implement a Bitcoin sighash or authorize a consensus spend.
"""
import hashlib
import json
import os
import platform
import statistics
import time

import oqs


SCHEMES = ('MAYO-1', 'MAYO-2', 'ML-DSA-44', 'Falcon-padded-512')
REUSE_LIMIT = 64
DISTINCT_KEYS = 16
KEY_ZERO = bytes([0])


def check(condition, message):
    if not condition:
        raise ValueError(message)


def compact_size(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def item(value):
    return compact_size(len(value)) + value


def encode(key_item, signature):
    return bytes([2]) + item(key_item) + item(signature)


def read_item(raw, pos):
    check(pos < len(raw), 'missing item length')
    marker = raw[pos]
    pos += 1
    size = marker
    if marker >= 253:
        width = {253: 2, 254: 4, 255: 8}[marker]
        check(pos + width <= len(raw), 'short CompactSize')
        size = int.from_bytes(raw[pos:pos + width], 'little')
        check(size >= {253: 253, 254: 65536, 255: 4294967296}[marker], 'nonminimal CompactSize')
        pos += width
    end = pos + size
    check(end <= len(raw), 'short item')
    return raw[pos:end], end


def decode(raw, first_key=None):
    check(raw[:1] == bytes([2]), 'wrong item count')
    selector, pos = read_item(raw, 1)
    signature, end = read_item(raw, pos)
    check(end == len(raw), 'trailing witness bytes')
    if selector == KEY_ZERO:
        check(first_key is not None, 'forward key reference')
        return first_key, signature
    return selector, signature


def message(corpus, index):
    return hashlib.sha256(b'Sitoshi/MAYO/witness-cost/v1\x00' + corpus + index.to_bytes(4, 'little')).digest()


def measured_corpus(name):
    prefix_bytes = []
    timing_cases = []
    with oqs.Signature(name) as signer:
        pk = signer.generate_keypair()
        public_size = signer.details['length_public_key']
        signature_capacity = signer.details['length_signature']
        check(len(pk) == public_size, 'public key length mismatch')
        total = 0
        first_key = None
        signature_sizes = set()
        for i in range(REUSE_LIMIT):
            msg = message(b'shared', i)
            sig = signer.sign(msg)
            selector = pk if i == 0 else KEY_ZERO
            wire = encode(selector, sig)
            recovered_key, recovered_sig = decode(wire, first_key)
            check((recovered_key, recovered_sig) == (pk, sig), 'shared-key framing mismatch')
            check(signer.verify(msg, recovered_sig, recovered_key), 'shared-key verification failed')
            if i == 0:
                first_key = recovered_key
                check(not signer.verify(message(b'distinct', 0), sig, pk), 'message control accepted')
            signature_sizes.add(len(sig))
            timing_cases.append((msg, recovered_sig, recovered_key))
            total += len(wire)
            prefix_bytes.append(total)

    distinct_bytes = 0
    keys = set()
    for i in range(DISTINCT_KEYS):
        with oqs.Signature(name) as signer:
            key = signer.generate_keypair()
            check(key not in keys and len(key) == public_size, 'distinct-key fixture mismatch')
            keys.add(key)
            msg = message(b'distinct', i)
            sig = signer.sign(msg)
            wire = encode(key, sig)
            recovered_key, recovered_sig = decode(wire)
            check((recovered_key, recovered_sig) == (key, sig), 'full-key framing mismatch')
            check(signer.verify(msg, recovered_sig, recovered_key), 'full-key verification failed')
            distinct_bytes += len(wire)
            signature_sizes.add(len(sig))

    # Use the affine shortcut only when all actual signatures have one size.
    model = None
    if len(signature_sizes) == 1:
        sig_size = next(iter(signature_sizes))
        full = 1 + len(item(pk)) + len(compact_size(sig_size)) + sig_size
        repeat = full - len(item(pk)) + len(item(KEY_ZERO))
        check(distinct_bytes == DISTINCT_KEYS * full, 'distinct-key byte identity failed')
        check(prefix_bytes == [full + i * repeat for i in range(REUSE_LIMIT)], 'reuse byte identity failed')
        model = {'first_input_bytes': full, 'each_additional_input_bytes': repeat}
    return ({'public_key_bytes': public_size, 'library_signature_capacity_bytes': signature_capacity,
             'observed_signature_bytes': sorted(signature_sizes), 'distinct_16_witness_bytes': distinct_bytes,
             'observed_fixed_size_model': model}, prefix_bytes, timing_cases)


def wins(candidate, baseline):
    # Report all contiguous ranges, so a variable-length signature can produce gaps.
    ranges = []
    for n, (left, right) in enumerate(zip(candidate, baseline), 1):
        if left < right:
            if ranges and ranges[-1][1] == n - 1:
                ranges[-1][1] = n
            else:
                ranges.append([n, n])
    return ranges


def verify_timings(cases):
    timings = {name: [] for name in SCHEMES}
    from contextlib import ExitStack
    with ExitStack() as stack:
        verifiers = {name: stack.enter_context(oqs.Signature(name)) for name in SCHEMES}
        for name in SCHEMES:
            check(verifiers[name].verify(*cases[name][0]), 'verification warmup failed')
        for i in range(REUSE_LIMIT):
            rotation = i % len(SCHEMES)
            for name in SCHEMES[rotation:] + SCHEMES[:rotation]:
                verify = verifiers[name].verify
                args = cases[name][i]
                start = time.thread_time_ns()
                ok = verify(*args)
                elapsed = time.thread_time_ns() - start
                check(ok, 'timed verification failed')
                timings[name].append(elapsed)
    return {name: statistics.median(values) for name, values in timings.items()}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    check(os.sched_getaffinity(0) == {cpu}, 'CPU pinning failed')
    missing = set(SCHEMES) - set(oqs.get_enabled_sig_mechanisms())
    check(not missing, f'missing liboqs algorithms: {sorted(missing)}')
    for length in (0, 1, 252, 253, 65535, 65536):
        value = bytes(length)
        encoded = item(value)
        check(read_item(encoded, 0) == (value, len(encoded)), 'CompactSize boundary failed')
    rows, prefixes, cases = {}, {}, {}
    for name in SCHEMES:
        rows[name], prefixes[name], cases[name] = measured_corpus(name)
    comparisons = {}
    for candidate in ('MAYO-1', 'MAYO-2'):
        for baseline in SCHEMES:
            if baseline != candidate:
                comparisons[f'{candidate} versus {baseline}'] = wins(prefixes[candidate], prefixes[baseline])
    delta = rows['MAYO-2']['distinct_16_witness_bytes'] - rows['ML-DSA-44']['distinct_16_witness_bytes']
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'machine': platform.machine(),
                      'liboqs': oqs.oqs_version(), 'schemes': rows,
                      'shared_key_count_tested': [1, REUSE_LIMIT],
                      'strictly_lighter_shared_key_count_ranges_inclusive': comparisons,
                      'median_python_liboqs_verify_thread_ns': verify_timings(cases),
                      'timed_verifications_per_scheme': REUSE_LIMIT,
                      'distinct_16_mayo2_minus_mldsa44_wu': delta,
                      'turn_943_all_distinct_order_reproduced_in_two_item_fixture': delta < 0}, sort_keys=True))


if __name__ == '__main__':
    main()

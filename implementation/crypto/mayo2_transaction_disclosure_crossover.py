"""Measure the signature/public-key byte tradeoff for stateless PQ candidates.

Only the two algorithm-dependent witness fields enter the byte comparison.
In the shared-key case a transaction discloses each distinct key once. Results
apply to layouts in which the remaining fields have equal size for both schemes.
The digest fixtures distinguish inputs and transactions. They are not a proposed
Bitcoin sighash. Timings include the Python binding and use warm public keys.
"""

import hashlib
import json
import os
import platform
import random
import statistics
import sys
import time
from fractions import Fraction
from importlib import metadata

# Some liboqs builds print diagnostics from C on stdout. Keep stdout machine readable.
REPORT = os.fdopen(os.dup(1), 'w', buffering=1)
os.dup2(2, 1)
import oqs


KEYS = 4
USES = 16
ALIASES = {
    'MAYO-2': ('MAYO-2',),
    'MAYO-1': ('MAYO-1',),
    'ML-DSA-44': ('ML-DSA-44',),
    'Falcon-padded-512': ('Falcon-padded-512',),
    'SLH-DSA-SHA2-128s': ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SLH_DSA_PURE_SHA2_128s'),
}


def compact_size(value):
    if value < 0:
        raise ValueError('negative length')
    if value < 253:
        return bytes([value])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if value < 1 << (8 * width):
            return bytes([tag]) + value.to_bytes(width, 'little')
    raise ValueError('length exceeds CompactSize')


def frame(blob):
    return compact_size(len(blob)) + blob


def unpack_fields(wire):
    fields = []
    offset = 0
    while offset < len(wire):
        tag = wire[offset]
        offset += 1
        size = tag
        if tag >= 253:
            width = {253: 2, 254: 4, 255: 8}[tag]
            end = offset + width
            if end > len(wire):
                raise ValueError('incomplete length')
            size = int.from_bytes(wire[offset:end], 'little')
            if size < {253: 253, 254: 65536, 255: 4294967296}[tag]:
                raise ValueError('nonminimal length')
            offset = end
        end = offset + size
        if end > len(wire):
            raise ValueError('incomplete field')
        fields.append(wire[offset:end])
        offset = end
    return fields


def digest(layout, key_index, input_index):
    prefix = b'Sitoshi/survey/disclosure-crossover/v1\x00'
    return hashlib.sha256(prefix + bytes([layout, key_index, input_index])).digest()


def select_algorithm(aliases, enabled):
    by_name = {name.casefold(): name for name in enabled}
    for alias in aliases:
        if alias.casefold() in by_name:
            return by_name[alias.casefold()]
    raise RuntimeError('missing required liboqs mechanism: ' + ', '.join(aliases))


def build_keys(algorithm):
    rows = []
    for key_index in range(KEYS):
        with oqs.Signature(algorithm) as signer:
            pk = bytes(signer.generate_keypair())
            signatures = []
            for i in range(USES):
                signatures.append(bytes(signer.sign(digest(0, key_index, i))))
            separate = bytes(signer.sign(digest(1, key_index, 0)))
        rows.append((pk, signatures, separate))
    assert len({row[0] for row in rows}) == KEYS
    return rows


def check_fields(fields):
    wire = b''.join(frame(field) for field in fields)
    assert unpack_fields(wire) == fields
    return len(wire)


def measure_layouts(rows):
    pk_sizes = {len(frame(pk)) for pk, _, _ in rows}
    sig_sizes = {len(frame(sig)) for _, sigs, other in rows for sig in [*sigs, other]}
    if len(pk_sizes) != 1 or len(sig_sizes) != 1:
        raise ValueError('fixed-size crossover requires fixed framed lengths')
    key_bytes = pk_sizes.pop()
    sig_bytes = sig_sizes.pop()
    cases = []
    for distinct in (1, 2, KEYS):
        for uses in (1, 2, 4, 8, USES):
            fields = []
            for pk, sigs, _ in rows[:distinct]:
                fields.extend([pk, *sigs[:uses]])
            measured = check_fields(fields)
            inputs = distinct * uses
            assert measured == distinct * key_bytes + inputs * sig_bytes
            cases.append({'distinct_keys': distinct, 'inputs': inputs, 'crypto_field_B': measured})
    # The same funded key starts a new disclosure in the second transaction.
    pk, signatures, separate = rows[0]
    joint = check_fields([pk, signatures[0], signatures[1]])
    split = check_fields([pk, signatures[0]]) + check_fields([pk, separate])
    assert split - joint == key_bytes
    return {'raw_pk_B': len(pk), 'raw_sig_B': len(separate), 'framed_pk_B': key_bytes,
            'framed_sig_B': sig_bytes, 'same_key_two_inputs_one_tx_B': joint,
            'same_key_one_input_each_two_txs_B': split, 'serialized_cases': cases}


def crossover(candidate, baseline):
    extra_key = candidate['framed_pk_B'] - baseline['framed_pk_B']
    saved_sig = baseline['framed_sig_B'] - candidate['framed_sig_B']
    # For N inputs and D disclosed keys the candidate wins iff N*saved_sig > D*extra_key.
    result = {'extra_B_per_disclosed_key': extra_key, 'saved_B_per_signature': saved_sig}
    if saved_sig <= 0:
        result['condition'] = 'use exact signed inequality N*saved_B_per_signature > D*extra_B_per_disclosed_key'
        return result
    first = max(1, extra_key // saved_sig + 1)
    assert first * saved_sig > extra_key
    assert first == 1 or (first - 1) * saved_sig <= extra_key
    result.update({'strict_threshold_N_over_D': str(Fraction(extra_key, saved_sig)),
                   'first_winning_input_count_for_one_key': first,
                   'saves_bytes_with_all_distinct_keys': saved_sig > extra_key})
    for c, b in zip(candidate['serialized_cases'], baseline['serialized_cases']):
        n, d = c['inputs'], c['distinct_keys']
        assert (n, d) == (b['inputs'], b['distinct_keys'])
        assert b['crypto_field_B'] - c['crypto_field_B'] == n * saved_sig - d * extra_key
    return result


def main():
    assert [compact_size(i).hex() for i in (252, 253, 65535, 65536)] == ['fc', 'fdfd00', 'fdffff', 'fe00000100']
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    assert os.sched_getaffinity(0) == {core}
    enabled = oqs.get_enabled_sig_mechanisms()
    algorithms = {name: select_algorithm(aliases, enabled) for name, aliases in ALIASES.items()}
    panels = {name: build_keys(alg) for name, alg in algorithms.items()}
    layouts = {name: measure_layouts(rows) for name, rows in panels.items()}
    schedule = [(name, k, i) for name in panels for k in range(KEYS) for i in range(USES)]
    random.Random(1418).shuffle(schedule)
    samples = {name: [] for name in panels}
    from contextlib import ExitStack
    with ExitStack() as stack:
        verifiers = {name: stack.enter_context(oqs.Signature(alg)) for name, alg in algorithms.items()}
        for name, rows in panels.items():
            verify = verifiers[name].verify
            for k, (pk, sigs, separate) in enumerate(rows):
                assert verify(digest(1, k, 0), separate, pk)
                assert not verify(digest(0, k, 0), separate, pk)
                assert not verify(digest(0, k, 0), sigs[0], rows[(k + 1) % KEYS][0])
        for name, k, i in schedule:
            pk, sigs, _ = panels[name][k]
            msg, sig, verify = digest(0, k, i), sigs[i], verifiers[name].verify
            start = time.thread_time_ns()
            valid = verify(msg, sig, pk)
            elapsed = time.thread_time_ns() - start
            assert valid and elapsed > 0
            samples[name].append(elapsed)
    comparisons = {name: crossover(layouts['MAYO-2'], row) for name, row in layouts.items() if name != 'MAYO-2'}
    for name, times in samples.items():
        layouts[name].update({'warm_verify_median_us': statistics.median(times) / 1000,
                              'warm_verify_samples_ns_in_run_order': times})
    try:
        binding = metadata.version('liboqs-python')
    except metadata.PackageNotFoundError:
        binding = 'unknown'
    version = getattr(oqs, 'oqs_version', None)
    native = str(version()) if callable(version) else 'unknown'
    print(json.dumps({'status': 'PASS', 'core': core, 'machine': platform.machine(),
                      'liboqs': native, 'binding': binding, 'mechanisms': algorithms,
                      'layouts': layouts, 'MAYO-2_vs': comparisons,
                      'scope': 'Measured framed public-key and signature bytes only. Shared disclosure is transaction-local. Key reuse links deposits. No relay, consensus charge, hardware-wallet or security-level equivalence inferred.'},
                     separators=(',', ':')), file=REPORT)


if __name__ == '__main__':
    main()

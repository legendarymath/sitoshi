"""Measure positive ML-DSA verification caches across a rule-profile change.

The timed messages are 32-byte digests. The rule change is a cache namespace
change with an identical provider, so every replay has a known valid outcome.
Only the signature check is cached. No transaction validation is implemented.
"""
import hashlib
import inspect
import json
import os
import platform
import statistics
import struct
import tempfile
import time
from dataclasses import dataclass, replace
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'pq_framed_cache_profile_replay.json'
VERIFY_CMD = 'python3 implementation/consensus/pq_framed_cache_profile_replay.py'
ALG = 'ML-DSA-44'
DOMAIN = b'Sitoshi/positive-signature-cache/v1\x00'
PROFILE_A = b'research-profile-A'
PROFILE_B = b'research-profile-B'
MODES = ('direct', 'framed', 'framed_prefix')
PHASES = (('cold', PROFILE_A), ('same_rules', PROFILE_A), ('changed_rules', PROFILE_B))
COUNT = 64
TRIALS = 9


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


@dataclass(frozen=True)
class Check:
    key: bytes
    message: bytes
    signature: bytes
    context: bytes = b''


def field(value):
    return struct.pack('>I', len(value)) + value


def prefix_hash(profile, row):
    state = hashlib.sha256(DOMAIN)
    for value in (profile, ALG.encode('ascii'), b'pure', row.context, row.key):
        state.update(field(value))
    return state


def cache_token(mode, prefixes, profile, row):
    if mode == 'framed_prefix':
        # Algorithm and signing mode are constants for this cache instance.
        identity = (profile, row.context, row.key)
        saved = prefixes.get(identity)
        if saved is None:
            saved = prefix_hash(profile, row)
            prefixes[identity] = saved
        state = saved.copy()
    else:
        state = prefix_hash(profile, row)
    state.update(field(row.message))
    state.update(field(row.signature))
    return state.digest()


def provider_verify(provider):
    # Resolve the binding's parameter names once, outside the timed region.
    method = provider.verify_with_ctx_str
    names = tuple(inspect.signature(method).parameters)
    context_name, = [n for n in names if 'ctx' in n or 'context' in n]
    require(set(names) == {'message', 'signature', 'public_key', context_name},
            f'unrecognized liboqs-python verification parameters {names}')

    def verify(row):
        return method(message=row.message, signature=row.signature,
                      public_key=row.key, **{context_name: row.context})
    return verify


def one_pass(rows, verify, mode, positives, profile):
    # Positive entries survive the replay. Prefix states are rebuilt each pass,
    # including on cache hits, and their construction is inside the timer.
    prefixes = {}
    calls = hits = accepted = 0
    start = time.thread_time_ns()
    for row in rows:
        token = None
        if mode != 'direct':
            token = cache_token(mode, prefixes, profile, row)
            if token in positives:
                hits += 1
                accepted += 1
                continue
        calls += 1
        if verify(row):
            accepted += 1
            if token is not None:
                positives.add(token)
    elapsed = time.thread_time_ns() - start
    return {'thread_cpu_ns': elapsed, 'native_calls': calls, 'hits': hits,
            'accepted': accepted, 'positive_entries': len(positives),
            'prefix_states': len(prefixes)}


def check_boundaries(verify):
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        message = hashlib.sha256(b'context control').digest()
        ctx = b'wallet-A'
        row = Check(pk, message, signer.sign_with_ctx_str(message, ctx), ctx)
        other_ctx = b'wallet-B'
        other = replace(row, context=other_ctx,
                        signature=signer.sign_with_ctx_str(message, other_ctx))
    wrong_ctx = replace(row, context=other_ctx)
    wrong_message = replace(row, message=hashlib.sha256(b'other digest').digest())
    require(verify(row) and verify(other), 'native context positive controls failed')
    require(not verify(wrong_ctx) and not verify(wrong_message), 'native negative controls failed')
    fields = (PROFILE_A, ALG.encode('ascii'), b'pure', row.context, row.key,
              row.message, row.signature)
    wire = DOMAIN + b''.join(len(x).to_bytes(4, 'big') + x for x in fields)
    expected = hashlib.sha256(wire).digest()
    results = {}
    for mode in MODES[1:]:
        require(cache_token(mode, {}, PROFILE_A, row) == expected, 'wire digest mismatch')
        positives = set()
        sequence = (row, row, wrong_ctx, wrong_ctx, wrong_message, other, other)
        counts = one_pass(sequence, verify, mode, positives, PROFILE_A)
        require((counts['native_calls'], counts['hits'], counts['accepted'], len(positives))
                == (5, 2, 4, 2), f'{mode} context or positive-only cache failed: {counts}')
        changed = one_pass((row, other), verify, mode, positives, PROFILE_B)
        require(changed['native_calls'] == changed['accepted'] == 2 and changed['hits'] == 0,
                'verified entries crossed the rule boundary')
        results[mode] = {'native_calls': counts['native_calls'], 'hits': counts['hits'],
                         'accepted': counts['accepted'], 'new_profile_calls': changed['native_calls']}
    return results


def fixture(key_count, verify):
    rows = []
    for slot in range(key_count):
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            for index in range(slot, COUNT, key_count):
                msg = hashlib.sha256(b'cache-replay' + struct.pack('>I', index)).digest()
                row = Check(pk, msg, signer.sign(msg))
                require(verify(row), 'ordinary signature did not verify with empty context')
                rows.append((index, row))
    rows = [row for _, row in sorted(rows, key=lambda entry: entry[0])]
    require(len({r.key for r in rows}) == key_count and len({r.message for r in rows}) == COUNT,
            'unexpected fixture cardinality')
    return rows


def replay(rows, verify, mode, key_count):
    positives = set()
    phases = {}
    for name, profile in PHASES:
        sample = one_pass(rows, verify, mode, positives, profile)
        hits = COUNT if mode != 'direct' and name == 'same_rules' else 0
        size = (2 * COUNT if name == 'changed_rules' else COUNT) if mode != 'direct' else 0
        expected = (COUNT, COUNT - hits, hits, size, key_count if mode == 'framed_prefix' else 0)
        actual = tuple(sample[k] for k in ('accepted', 'native_calls', 'hits', 'positive_entries', 'prefix_states'))
        require(actual == expected, f'{mode}/{name}: expected {expected}, got {actual}')
        phases[name] = sample
    return phases


def measure(key_count, verify):
    rows = fixture(key_count, verify)
    for mode in MODES:
        replay(rows, verify, mode, key_count)
    trials = []
    for trial in range(TRIALS):
        offset = trial % len(MODES)
        order = MODES[offset:] + MODES[:offset]
        samples = {mode: replay(rows, verify, mode, key_count) for mode in order}
        trials.append({'execution_order': order, 'samples': samples})
    medians = {mode: {phase: statistics.median(t['samples'][mode][phase]['thread_cpu_ns']
                                                for t in trials) for phase, _ in PHASES}
               for mode in MODES}
    return {'keys': key_count, 'messages': len(rows), 'key_bytes': len(rows[0].key),
            'signature_bytes': len(rows[0].signature), 'median_pass_thread_cpu_ns': medians,
            'trials': trials}


def save(data):
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as out:
        tmp = Path(out.name)
    try:
        tmp.write_text(json.dumps(data, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with oqs.Signature(ALG) as provider:
        verify = provider_verify(provider)
        boundaries = check_boundaries(verify)
        layouts = [measure(n, verify) for n in (1, 8)]
    result = {'result': 'PASS', 'algorithm': ALG, 'cpu_affinity': sorted(os.sched_getaffinity(0)),
              'machine': platform.machine(), 'python': platform.python_version(),
              'liboqs': oqs.oqs_version(), 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'clock': 'thread_time_ns', 'unit': 'CPU ns per complete 64-message pass',
              'scope': 'Python cache plus native liboqs signature verification on precomputed digests. Timed signatures use empty context. The synthetic rule switch changes only the cache namespace. Cache capacity covers both profiles.',
              'controls': boundaries, 'layouts': layouts, 'verify_cmd': VERIFY_CMD}
    save(result)
    print(json.dumps({'result': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'controls': boundaries,
                      'median_pass_thread_cpu_ns_by_key_count': {x['keys']: x['median_pass_thread_cpu_ns'] for x in layouts}}))


if __name__ == '__main__':
    main()

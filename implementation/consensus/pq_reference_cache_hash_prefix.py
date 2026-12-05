"""Measure SHA-256 prefix reuse for transaction-scoped ML-DSA key references.

The cache is local to the signature verifier. The reference resolver supplies
an immutable key for each group. Both paths hash the same byte string. This
benchmark starts after reference resolution and signature-message construction.
"""

import hashlib
import json
import os
import platform
import random
import ssl
import statistics
import tempfile
import time
from pathlib import Path

import oqs


SCHEME = 'ML-DSA-44'
DOMAIN = b'Sitoshi/bench/signature-cache/v1\x00ML-DSA-44\x00'
INPUTS = 64
ROUNDS = 12
FANOUTS = (1, 4, 16, 64)
COVERAGES = (0, 32, 64)
MODES = ('rehash_key', 'copy_prefix')
VERIFY = 'python3 implementation/consensus/pq_reference_cache_hash_prefix.py'
OUTPUT = Path(__file__).resolve().parents[2] / 'benchmarks/pq_reference_cache_hash_prefix.json'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def token(state, message, signature):
    state.update(message)
    state.update(signature)
    return state.digest()


def make_fixture(fanout, verifier):
    groups = []
    expected_tokens = []
    for start in range(0, INPUTS, fanout):
        with oqs.Signature(SCHEME) as signer:
            key = bytes(signer.generate_keypair())
            require(len(key) == 1312, 'unexpected public key length')
            prefix = DOMAIN + key
            items = []
            for index in range(start, start + fanout):
                message = hashlib.sha256(b'message/' + index.to_bytes(4, 'big')).digest()
                signature = bytes(signer.sign(message))
                require(len(signature) == 2420, 'unexpected signature length')
                require(verifier.verify(message, signature, key), 'fixture signature failed')
                items.append((message, signature))
                expected_tokens.append(hashlib.sha256(prefix + message + signature).digest())
            groups.append((prefix, key, items))
    require(len(set(expected_tokens)) == INPUTS, 'duplicate fixture token')
    for offset, (prefix, _, items) in enumerate(groups):
        state = hashlib.sha256(prefix)
        for within, (message, signature) in enumerate(items):
            expected = expected_tokens[offset * fanout + within]
            require(token(state.copy(), message, signature) == expected, 'copied prefix differs')
            require(token(hashlib.sha256(prefix), message, signature) == expected, 'fresh prefix differs')
    return groups, expected_tokens


def verify_groups(groups, known, verifier, mode):
    native_calls = 0
    reuse = mode == 'copy_prefix'
    for prefix, key, items in groups:
        if reuse:
            base = hashlib.sha256(prefix)
        for message, signature in items:
            state = base.copy() if reuse else hashlib.sha256(prefix)
            if token(state, message, signature) in known:
                continue
            native_calls += 1
            if not verifier.verify(message, signature, key):
                raise RuntimeError('native verification failed on cache miss')
    return native_calls


def run():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity failed')
    order = list(range(INPUTS))
    random.Random(597).shuffle(order)
    cells = []
    results = {}
    with oqs.Signature(SCHEME) as verifier:
        for fanout in FANOUTS:
            groups, tokens = make_fixture(fanout, verifier)
            for coverage in COVERAGES:
                known = frozenset(tokens[i] for i in order[:coverage])
                cells.append((fanout, coverage, groups, known))
                results[fanout, coverage] = []
                for mode in MODES:
                    require(verify_groups(groups, known, verifier, mode) == INPUTS - coverage, 'warmup calls differ')
        for trial in range(ROUNDS):
            for offset in range(len(cells)):
                index = (offset + trial) % len(cells)
                fanout, coverage, groups, known = cells[index]
                modes = MODES if (trial + index) % 2 == 0 else MODES[::-1]
                row = {'trial': trial, 'first': modes[0]}
                for mode in modes:
                    begin = time.perf_counter_ns()
                    calls = verify_groups(groups, known, verifier, mode)
                    elapsed = time.perf_counter_ns() - begin
                    require(elapsed > 0 and calls == INPUTS - coverage, 'invalid timed pass')
                    row[mode] = {'elapsed_ns': elapsed, 'native_calls': calls}
                results[fanout, coverage].append(row)
    summaries = []
    raw = []
    for (fanout, coverage), rows in results.items():
        require(len(rows) == ROUNDS, 'incomplete timing series')
        require(sum(r['first'] == MODES[0] for r in rows) == ROUNDS // 2, 'unbalanced timing order')
        paired = [r['rehash_key']['elapsed_ns'] - r['copy_prefix']['elapsed_ns'] for r in rows]
        summary = {'checks_per_key': fanout, 'cached_inputs': coverage,
                   'median_paired_rehash_minus_copy_ns': statistics.median(paired)}
        for mode in MODES:
            summary[mode + '_median_ns'] = statistics.median(r[mode]['elapsed_ns'] for r in rows)
        summaries.append(summary)
        raw.append({'checks_per_key': fanout, 'cached_inputs': coverage, 'pairs': rows})
    version = getattr(oqs, 'oqs_version', None)
    return {'schema': 'sitoshi/pq-reference-cache-hash-prefix/1', 'result': 'PASS',
            'scheme': SCHEME, 'verify_cmd': VERIFY, 'inputs_per_pass': INPUTS,
            'clock': 'perf_counter_ns', 'pinned_cpu': cpu, 'machine': platform.machine(),
            'python': platform.python_version(), 'openssl': ssl.OPENSSL_VERSION,
            'sha256_provider_module': type(hashlib.sha256()).__module__,
            'liboqs_version': version() if callable(version) else None,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'scope': 'Single pinned Python process using hashlib and liboqs. Fixed-width valid statements, grouped resolved keys, immutable prior positive cache. Timings include prefix initialization, lookup and native verification on misses. Fixture generation, cache population, transaction parsing and sighash construction are outside the timer.',
            'summary': summaries, 'samples': raw}


def main():
    report = run()
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as handle:
        staging = Path(handle.name)
        try:
            json.dump(report, handle, indent=2, allow_nan=False)
            handle.write('\n')
        except BaseException:
            handle.close()
            staging.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(staging.read_text(encoding='utf-8')) == report, 'dataset readback failed')
        os.replace(staging, OUTPUT)
    finally:
        staging.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'dataset': 'benchmarks/' + OUTPUT.name, 'summary': report['summary']}))


if __name__ == '__main__':
    main()

"""Measure bounded signature-cache retention with equal hit counts on valid inputs."""

import hashlib
import json
import os
import platform
import random
import statistics
import struct
import tempfile
import time
from collections import OrderedDict
from contextlib import ExitStack
from dataclasses import dataclass
from pathlib import Path

import oqs


SCHEMES = ('ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s')
PROVIDERS = ((SCHEMES[0],), (SCHEMES[1],), ('SLH_DSA_PURE_SHA2_128S', SCHEMES[2]))
MODES = ('direct', 'shared', 'per_scheme')
ROUNDS = 9
OUTPUT = Path(__file__).resolve().parents[2] / 'benchmarks/pq_cache_retention_by_scheme.json'
VERIFY_CMD = 'python3 implementation/consensus/pq_cache_retention_by_scheme.py'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


@dataclass(frozen=True)
class Check:
    scheme: int
    header: bytes
    key: bytes
    message: bytes
    signature: bytes

    def cache_key(self):
        digest = hashlib.sha256(self.header)
        digest.update(self.key)
        digest.update(self.message)
        digest.update(self.signature)
        return digest.digest()


def select_providers():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    result = []
    for names in PROVIDERS:
        selected = next((name for name in names if name in enabled), None)
        require(selected is not None, f'Missing liboqs provider for {names}')
        result.append(selected)
    return result


def make_fixture(providers):
    checks = []
    for scheme, provider in enumerate(providers):
        for index in range(32):
            message = hashlib.sha256(b'Sitoshi/cache-fixture/v1' + bytes([scheme, index])).digest()
            with oqs.Signature(provider) as signer:
                key = signer.generate_keypair()
                signature = signer.sign(message)
            header = b'Sitoshi/cache-check/v1' + struct.pack('>BIII', scheme, len(key), len(message), len(signature))
            checks.append(Check(scheme, header, key, message, signature))
    require(len({check.cache_key() for check in checks}) == len(checks), 'Repeated fixture key')
    return checks


class Cache:
    def __init__(self, mode):
        self.shared = mode == 'shared'
        self.capacity = 48 if self.shared else 16
        self.buckets = [OrderedDict() for _ in range(1 if self.shared else len(SCHEMES))]

    def bucket(self, check):
        return self.buckets[0 if self.shared else check.scheme]

    def admit(self, check, verifier):
        bucket = self.bucket(check)
        key = check.cache_key()
        require(key not in bucket, 'Unexpected repeated admission')
        require(verifier.verify(check.message, check.signature, check.key), 'Admission signature failed')
        if len(bucket) == self.capacity:
            bucket.popitem(last=False)
        bucket[key] = None

    def contains(self, check):
        return check.cache_key() in self.bucket(check)


def schedules():
    ml, falcon, slh = [list(range(start, start + 32)) for start in (0, 32, 64)]
    return {
        'slh_first': slh + ml + falcon,
        'slh_last': falcon + ml + slh,
        'interleaved': [item for triple in zip(ml, falcon, slh) for item in triple],
    }


def expected_hits(mode, admission, block, checks):
    if mode == 'direct':
        return set()
    if mode == 'shared':
        retained = set(admission[-48:])
    else:
        retained = set()
        for scheme in range(len(SCHEMES)):
            members = [i for i in admission if checks[i].scheme == scheme]
            retained.update(members[-16:])
    return retained.intersection(block)


def trial(mode, admission, block, checks, verifiers):
    cache = None if mode == 'direct' else Cache(mode)
    hits = []
    start = time.perf_counter_ns()
    for i in admission:
        check = checks[i]
        verifier = verifiers[check.scheme]
        if cache is None:
            require(verifier.verify(check.message, check.signature, check.key), 'Direct admission failed')
        else:
            cache.admit(check, verifier)
    admitted = time.perf_counter_ns()
    for i in block:
        check = checks[i]
        if cache is not None and cache.contains(check):
            hits.append(i)
        else:
            require(verifiers[check.scheme].verify(check.message, check.signature, check.key), 'Block signature failed')
    finished = time.perf_counter_ns()
    expected = expected_hits(mode, admission, block, checks)
    require(set(hits) == expected and len(hits) == len(expected), 'Wrong block hit identities')
    require(len(hits) == (0 if cache is None else 24), 'Unequal cache hit counts')
    if cache is not None:
        require(sum(map(len, cache.buckets)) == 48, 'Wrong occupied capacity')
    native_calls = {name: sum(checks[i].scheme == s and i not in expected for i in block) for s, name in enumerate(SCHEMES)}
    return {'mode': mode, 'admission_ns': admitted - start, 'block_ns': finished - admitted,
            'admission_plus_block_ns': finished - start, 'hit_ids': hits, 'block_native_calls': native_calls}


def measure():
    providers = select_providers()
    checks = make_fixture(providers)
    orders = schedules()
    block = list(range(1, len(checks), 2))
    random.Random(594).shuffle(block)
    require(len(set(block)) == 48 and all(sorted(order) == list(range(96)) for order in orders.values()), 'Invalid schedule')
    rows = []
    with ExitStack() as stack:
        verifiers = [stack.enter_context(oqs.Signature(name)) for name in providers]
        for mode in MODES:
            trial(mode, orders['interleaved'], block, checks, verifiers)
        names = list(orders)
        for r in range(ROUNDS):
            layout_cycle = r // len(names)
            for offset in range(len(names)):
                name = names[(r + offset) % len(names)]
                # Each layout visits every offset per cycle. Shift its starting mode on the next cycle.
                first_mode = (offset + layout_cycle) % len(MODES)
                for position in range(len(MODES)):
                    mode = MODES[(first_mode + position) % len(MODES)]
                    row = trial(mode, orders[name], block, checks, verifiers)
                    rows.append(dict(row, round=r, layout=name, position=position))
    summaries = []
    for name in orders:
        pairs = {}
        for mode in MODES:
            sample = [row for row in rows if row['layout'] == name and row['mode'] == mode]
            require(len(sample) == ROUNDS and len({row['round'] for row in sample}) == ROUNDS, 'Incomplete paired trials')
            require(all(sum(row['position'] == p for row in sample) == ROUNDS // 3 for p in range(3)), 'Unbalanced timing order')
            pairs[mode] = {row['round']: row['block_ns'] for row in sample}
            summaries.append({'layout': name, 'mode': mode, 'block_native_calls': sample[0]['block_native_calls'],
                              **{'median_' + field: statistics.median(row[field] for row in sample)
                                 for field in ('admission_ns', 'block_ns', 'admission_plus_block_ns')}})
        summaries.append({'layout': name, 'median_paired_shared_minus_per_scheme_block_ns':
                          statistics.median(pairs['shared'][r] - pairs['per_scheme'][r] for r in range(ROUNDS))})
    return {'schema': 'sitoshi/pq-cache-retention/1', 'result': 'PASS', 'verify_cmd': VERIFY_CMD,
            'scope': 'Synthetic single-touch admissions followed by a fixed block. Python FIFO tables hold SHA-256 keys. Each block miss calls native liboqs through its Python binding. Block reads do not populate the cache. Capacity counts entries. Timings exclude transaction parsing, signing, script execution and digest construction for signing.',
            'host': platform.platform(), 'machine': platform.machine(), 'python': platform.python_version(),
            'cpu_affinity': sorted(os.sched_getaffinity(0)), 'liboqs_version': oqs.oqs_version(),
            'providers': dict(zip(SCHEMES, providers)), 'fixture_sha256': hashlib.sha256(b''.join(c.cache_key() for c in checks)).hexdigest(),
            'fixture_keys': 'Fresh keypair per admission per execution. IDs follow scheme order, then generation order.',
            'admission_ids': orders, 'block_ids': block, 'rounds': ROUNDS, 'summary': summaries, 'trials': rows}


def main():
    original_cpus = os.sched_getaffinity(0)
    try:
        os.sched_setaffinity(0, {min(original_cpus)})
        receipt = measure()
    finally:
        os.sched_setaffinity(0, original_cpus)
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as temporary:
        pending = Path(temporary.name)
    try:
        pending.write_text(json.dumps(receipt, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        require(len(json.loads(pending.read_text(encoding='utf-8'))['trials']) == 3 * 3 * ROUNDS, 'Incomplete dataset')
        os.replace(pending, OUTPUT)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'dataset': 'benchmarks/' + OUTPUT.name, 'summary': receipt['summary']}))


if __name__ == '__main__':
    main()

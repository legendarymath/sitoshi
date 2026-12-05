"""Time valid signatures at the Turn 41 R6.5 input charges.

The floor-only case is an upper bound on counts along each stated input
sequence. The wallet case also charges disclosures. Both omit non-input
weight. The unit of measurement is a serial Python/liboqs verification pass.
"""

import hashlib
import itertools
import json
import os
import platform
import random
import statistics
import tempfile
import time
from collections import Counter
from contextlib import ExitStack
from fractions import Fraction
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/sit_bip_0002_r6_canonical_charge.py'
OUTPUT = ROOT / 'benchmarks/r65_wallet_verification_timing.json'
BUDGET = 4_000_000
GROUP = 8
KEYS_PER_SCHEME = 8
REFERENCE = 'turn33_normalized_reference'
WALLET = 'r65_eight_input_wallet'
CEILING = 'r65_floor_only'
MODES = (REFERENCE, WALLET, CEILING)
# H is the historical honest-block denominator. The first-use increment
# is the difference between inline and charged reference inputs in Turn 41.
PROFILES = {
    'ML-DSA-44': {'H': 1024, 'floor': 3256, 'increment': 817, 'pk': 1312, 'sig': 2420},
    'Falcon-padded-512': {'H': 2306, 'floor': 1446, 'increment': 458, 'pk': 897, 'sig': 666},
}
ML, FALCON = PROFILES
PATTERNS = {'ml_only': (ML,), 'falcon_only': (FALCON,), 'alternating_wallets': (ML, FALCON)}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def charge(mode, scheme, at_start):
    row = PROFILES[scheme]
    if mode == REFERENCE:
        return Fraction(1, row['H'])
    return row['floor'] + (row['increment'] if mode == WALLET and at_start else 0)


def make_plan(pattern, mode):
    # A wallet group is homogeneous. The final group may be shorter than eight.
    limit = 1 if mode == REFERENCE else BUDGET
    used = 0
    steps = []
    counts = Counter()
    disclosures = Counter()
    for pos in itertools.count():
        scheme = pattern[(pos // GROUP) % len(pattern)]
        first = pos % GROUP == 0
        cost = charge(mode, scheme, first)
        if used + cost > limit:
            break
        steps.append((scheme, counts[scheme]))
        counts[scheme] += 1
        disclosures[scheme] += int(first)
        used += cost
    normalized = sum((Fraction(n, PROFILES[s]['H']) for s, n in counts.items()), Fraction())
    if mode == REFERENCE:
        reconstructed = normalized
    else:
        reconstructed = sum(n * PROFILES[s]['floor'] for s, n in counts.items())
        if mode == WALLET:
            reconstructed += sum(n * PROFILES[s]['increment'] for s, n in disclosures.items())
        check(normalized <= Fraction(6, 5), 'R6.5 count bound failed')
    check(reconstructed == used and used <= limit < used + cost, 'prefix accounting failed')
    return steps, {
        'checks': dict(counts), 'total_checks': len(steps),
        'wallet_groups_by_scheme': dict(disclosures), 'normalized_checks_exact': str(normalized),
        'used': str(used), 'limit': str(limit), 'next_input_cost': str(cost),
        'accounting_unit': 'fraction of historical honest block' if mode == REFERENCE else 'charged input WU',
    }


def prepare_signatures(scheme, count):
    row = PROFILES[scheme]
    samples = []
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(scheme)) for _ in range(KEYS_PER_SCHEME)]
        keys = [signer.generate_keypair() for signer in signers]
        check(len(set(keys)) == len(keys) and all(len(k) == row['pk'] for k in keys), 'key fixture')
        for index in range(count):
            slot = (index // GROUP) % len(keys)
            message = hashlib.sha256(b'Sitoshi/R65/timing/v1/' + scheme.encode('ascii') + index.to_bytes(4, 'big')).digest()
            signature = signers[slot].sign(message)
            check(len(signature) == row['sig'], 'unexpected signature width')
            samples.append((message, signature, keys[slot]))
    check(len({entry[0] for entry in samples}) == count, 'repeated message')
    return samples


def verify_pass(jobs):
    cpu_start = time.process_time_ns()
    wall_start = time.perf_counter_ns()
    for verify, message, signature, key in jobs:
        if not verify(message, signature, key):
            raise ValueError('signature failed in measured corpus')
    wall_ns = time.perf_counter_ns() - wall_start
    cpu_ns = time.process_time_ns() - cpu_start
    return {'wall_ns': wall_ns, 'cpu_ns': cpu_ns}


def run():
    for scheme, row in PROFILES.items():
        denom = 6 * row['H']
        check(row['floor'] == (5 * BUDGET + denom - 1) // denom, 'R6.5 ceiling constant')
        for mode in MODES:
            steps, _ = make_plan((scheme,), mode)
            n = len(steps)
            if mode == REFERENCE:
                check(n == row['H'], 'historical reference count')
            elif mode == CEILING:
                check(n == BUDGET // row['floor'], 'single-scheme ceiling count')
            else:
                def wallet_cost(k):
                    return k * row['floor'] + ((k + GROUP - 1) // GROUP) * row['increment']
                check(wallet_cost(n) <= BUDGET < wallet_cost(n + 1), 'single-scheme wallet count')

    plans = {}
    rows = {}
    needed = Counter()
    for workload, pattern in PATTERNS.items():
        rows[workload] = {}
        for mode in MODES:
            steps, info = make_plan(pattern, mode)
            plans[workload, mode] = steps
            rows[workload][mode] = info
            for scheme, n in info['checks'].items():
                needed[scheme] = max(needed[scheme], n)
        wallet = plans[workload, WALLET]
        check(wallet == plans[workload, CEILING][:len(wallet)], 'unmatched wallet input order')

    samples = {scheme: prepare_signatures(scheme, needed[scheme]) for scheme in PROFILES}
    corpus_digest = hashlib.sha256()
    for entries in samples.values():
        for entry in entries:
            for field in entry:
                corpus_digest.update(len(field).to_bytes(4, 'big'))
                corpus_digest.update(field)

    orders = list(itertools.permutations(MODES))
    rng = random.Random(65041)
    rng.shuffle(orders)
    rounds = []
    with ExitStack() as stack:
        verify = {s: stack.enter_context(oqs.Signature(s)).verify for s in PROFILES}
        jobs = {label: [(verify[s], *samples[s][i]) for s, i in steps] for label, steps in plans.items()}
        for scheme, entries in samples.items():
            verify_pass([(verify[scheme], *entry) for entry in entries])
        for index, order in enumerate(orders):
            workloads = list(PATTERNS)
            rng.shuffle(workloads)
            times = {}
            for workload in workloads:
                times[workload] = {mode: verify_pass(jobs[workload, mode]) for mode in order}
            rounds.append({'round': index + 1, 'workload_order': workloads, 'mode_order': order, 'times': times})

    for workload in PATTERNS:
        for mode in MODES:
            result = rows[workload][mode]
            for clock in ('wall_ns', 'cpu_ns'):
                durations = [r['times'][workload][mode][clock] for r in rounds]
                controls = [r['times'][workload][REFERENCE][clock] for r in rounds]
                check(min(durations + controls) > 0, 'invalid duration')
                result['median_' + clock] = statistics.median(durations)
                result['median_paired_' + clock + '_ratio_to_reference'] = statistics.median(t / c for t, c in zip(durations, controls))
            print(workload, mode, result['checks'], 'median_wall_ns', result['median_wall_ns'], flush=True)
    return {
        'schema_version': 1, 'budget_WU': BUDGET, 'group_inputs': GROUP, 'keys_per_scheme': KEYS_PER_SCHEME,
        'profiles': PROFILES, 'group_schedule': PATTERNS, 'distinct_messages_by_scheme': dict(needed),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'turn41_draft_sha256': hashlib.sha256(DRAFT.read_bytes()).hexdigest(), 'signed_corpus_sha256': corpus_digest.hexdigest(),
        'host': {'platform': platform.platform(), 'machine': platform.machine(), 'python': platform.python_version(),
                 'liboqs': oqs.oqs_version(), 'affinity_cpus': sorted(os.sched_getaffinity(0))},
        'workloads': rows, 'rounds': rounds,
        'scope': 'Valid signatures, warmed serial Python/liboqs calls. All modes consume prefixes of the same signed sequence per workload. The mixed historical control uses the sum of checks divided by the corresponding Turn 33 H. R6.5 wallet accounting includes the Turn 41 first-use increments. The floor-only envelope omits them. Both omit non-input weight. Counts are maximal prefixes in the specified order. Timings exclude decoding, sighashing, other Bitcoin validation and network transport.'
    }


def main():
    receipt = run()
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as handle:
        temp = Path(handle.name)
    try:
        temp.write_text(json.dumps(receipt, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        saved = json.loads(temp.read_text(encoding='utf-8'))
        check(len(saved['rounds']) == 6 and len(saved['workloads']) == 3, 'incomplete timing receipt')
        os.replace(temp, OUTPUT)
    finally:
        temp.unlink(missing_ok=True)
    print('PASS', OUTPUT)


if __name__ == '__main__':
    main()

'''Red-Team audit: can Turn 1045's sorted WOTS+ chain schedule be priced into SLH-DSA verification budgets?

Turn 1045 sorted the 35 WOTS+ chains of each SLH-DSA-SHA2-128s layer by start
digit before 8-lane AVX2 hashing and measured a 1.695x median kernel speedup on
honest signatures. A spender signing their own coins picks the randomizer R and
can regrind until the WOTS+ digits are expensive.

Q1 (absolute): can sorting ever need more eight-lane compressions than the
    ordinary order? Z3 pigeonhole query plus counting identities.
Q2 (pricing): if the SLH floor debit were cut by the sorting speedup, how far
    above 1.2x honest work does a spender get with G signing attempts?

The Turn 1045 file is imported unmodified. Its nibbles(), reconstruct() and
expected_batches() are cross-checked against this vectorized model on fresh
liboqs signatures and, when present, on the Turn 1045 public fixtures.
Scope: WOTS+ chain kernel only (FORS, tree paths and WOTS public-key
compression excluded). Grinding cost uses liboqs reference signing time; an
optimized attacker may grind faster, which only strengthens the finding.
'''
import hashlib
import importlib.util
import json
import math
import statistics
import time
from pathlib import Path

import numpy as np
import z3

TARGET = Path('implementation/consensus/slh128s_distinct_key_chain_schedule.py')
DATASET = Path('benchmarks/slh128s_distinct_key_chain_schedule.json')
CHAINS = 35
LAYERS = 7
GROUPS = [(0, 8), (8, 16), (16, 24), (24, 32), (32, 35)]
MAX_JOB = 15 * len(GROUPS)
SEED = 1048
MC_CHUNK = 1 << 19
MC_CHUNKS = 16
GRIND = [1, 1 << 10, 1 << 16, 1 << 20]
BOUND = 1.2
FIXTURE_KEYS = 4


def load_target():
    spec = importlib.util.spec_from_file_location('t1045_schedule', TARGET)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def digits_from_nibbles(msg):
    n = len(msg)
    d = np.empty((n, CHAINS), dtype=np.uint8)
    d[:, :32] = msg
    cs = 15 * 32 - msg.astype(np.int32).sum(axis=1)
    d[:, 32] = (cs >> 8) & 15
    d[:, 33] = (cs >> 4) & 15
    d[:, 34] = cs & 15
    return d


def digits_from_nodes(nodes):
    msg = np.empty((len(nodes), 32), dtype=np.uint8)
    msg[:, 0::2] = nodes >> 4
    msg[:, 1::2] = nodes & 15
    return digits_from_nibbles(msg)


def batches(d, ordered):
    if ordered:
        d = np.sort(d, axis=1)
    total = np.zeros(len(d), dtype=np.int64)
    for a, b in GROUPS:
        total += 15 - d[:, a:b].min(axis=1).astype(np.int64)
    return total


def identities_hold(d):
    # sorted  = sum_t ceil(C_t / 8)            (C_t = #digits <= t)
    # ordinary = sum_t #groups holding a digit <= t
    srt = np.zeros(len(d), dtype=np.int64)
    occ = np.zeros(len(d), dtype=np.int64)
    for t in range(15):
        le = d <= t
        srt += (le.sum(axis=1) + 7) // 8
        for a, b in GROUPS:
            occ += le[:, a:b].any(axis=1)
    return bool(np.array_equal(srt, batches(d, True))) and bool(np.array_equal(occ, batches(d, False)))


def z3_queries():
    # For any threshold t, x_i = (digit_i <= t). Ordinary pays one batch per occupied
    # group, sorted pays ceil(count/8). unsat => sorted <= ordinary at every t, hence overall.
    x = [z3.Bool('x%d' % i) for i in range(CHAINS)]
    count = z3.Sum([z3.If(v, 1, 0) for v in x])
    occupied = z3.Sum([z3.If(z3.Or(x[a:b]), 1, 0) for a, b in GROUPS])
    out = {}
    for name, need in (('sorted_needs_more_than_ordinary', (count + 7) / 8),
                       ('control_capacity_7', (count + 6) / 7)):
        s = z3.Solver()
        s.set('timeout', 30000)
        s.add(occupied < need)
        t0 = time.perf_counter()
        r = s.check()
        if r == z3.unknown:
            raise RuntimeError('z3 unknown on ' + name)
        out[name] = {'result': str(r), 'seconds': round(time.perf_counter() - t0, 3)}
    return out


def exact_absolute_worst():
    # Sorted reaches 75 only if the 33rd smallest digit is 0 (>= 33 zeros of 35).
    # Three zero checksum nibbles mean checksum 0, i.e. all message digits 15, so with
    # <= 30 message zeros 33 zeros are impossible. Enumerate all messages with >= 31 zeros.
    rows = [np.zeros(32, dtype=np.uint8)]
    for pos in range(32):
        for v in range(1, 16):
            m = np.zeros(32, dtype=np.uint8)
            m[pos] = v
            rows.append(m)
    d = digits_from_nibbles(np.array(rows))
    s = batches(d, True)
    o = batches(d, False)
    hits = [i for i in range(len(rows)) if s[i] == MAX_JOB]
    return {'enumerated': len(rows), 'sorted_max_hits': len(hits),
            'only_all_zero_message': hits == [0],
            'all_zero_message_probability_log2': -128,
            'ordinary_max_hits_in_enumeration': int((o == MAX_JOB).sum())}


def emax(pmf, g):
    pmf = np.asarray(pmf, dtype=float)
    tail = np.cumsum(pmf[::-1])[::-1]
    above = np.append(tail[1:], 0.0)
    with np.errstate(divide='ignore'):
        log_f = np.log1p(-np.clip(above, 0.0, 1.0))
    fg = np.exp(g * log_f)
    return float(np.sum(1.0 - fg[:-1]))


def real_fixtures(mod):
    import oqs
    alg, legacy = mod.choose_algorithm()
    jobs, sign_s = [], []
    with oqs.Signature(alg) as verifier:
        for i in range(FIXTURE_KEYS):
            msg = hashlib.sha256(b'Sitoshi T1048 sorted-chain grind fixture' + bytes([i])).digest()
            with oqs.Signature(alg) as signer:
                pk = signer.generate_keypair()
                t0 = time.perf_counter()
                sig = signer.sign(msg)
                sign_s.append(time.perf_counter() - t0)
            assert verifier.verify(msg, sig, pk)
            assert not verifier.verify(msg + b'!', sig, pk)
            jobs.extend(mod.reconstruct(pk, msg, sig, legacy)[0])
    return alg, jobs, sign_s


def job_digits(jobs):
    return np.frombuffer(b''.join(j[32:67] for j in jobs), dtype=np.uint8).reshape(-1, CHAINS).copy()


def cross_check(mod, jobs):
    d = job_digits(jobs)
    assert identities_hold(d)
    counts = []
    for ordered in (False, True):
        mine = int(batches(d, ordered).sum())
        theirs = mod.expected_batches(jobs, ordered)
        assert mine == theirs, (ordered, mine, theirs)
        counts.append(mine)
    return counts


def main():
    if not __debug__:
        raise RuntimeError('verification requires Python assertions')
    started = time.perf_counter()
    mod = load_target()
    target_sha = hashlib.sha256(TARGET.read_bytes()).hexdigest()
    rng = np.random.default_rng(SEED)

    nodes = rng.integers(0, 256, (256, 16), dtype=np.uint8)
    d = digits_from_nodes(nodes)
    for i in range(256):
        assert bytes(d[i]) == mod.nibbles(bytes(nodes[i]))

    zq = z3_queries()
    assert zq['sorted_needs_more_than_ordinary']['result'] == 'unsat'
    assert zq['control_capacity_7']['result'] == 'sat'
    top = exact_absolute_worst()
    assert top['only_all_zero_message']

    alg, jobs, sign_s = real_fixtures(mod)
    fresh = cross_check(mod, jobs)
    prior = {'status': 'dataset not present on this host'}
    if DATASET.exists():
        data = json.loads(DATASET.read_bytes())
        legacy = data['algorithm'].lower().startswith('sphincs')
        pj = []
        for f in data['public_fixtures']:
            pk, msg, sig = (bytes.fromhex(f[k]) for k in ('public_key', 'message', 'signature'))
            pj.extend(mod.reconstruct(pk, msg, sig, legacy)[0])
        pc = cross_check(mod, pj)
        assert pc == [data['ordinary_eight_lane_compressions'], data['sorted_eight_lane_compressions']]
        prior = {'status': 'matched', 'jobs': len(pj), 'ordinary_sorted_batches': pc}

    h_o = np.zeros(MAX_JOB + 1, dtype=np.int64)
    h_s = np.zeros(MAX_JOB + 1, dtype=np.int64)
    for k in range(MC_CHUNKS):
        d = digits_from_nodes(rng.integers(0, 256, (MC_CHUNK, 16), dtype=np.uint8))
        if k == 0:
            assert identities_hold(d[:65536])
        o = batches(d, False)
        s = batches(d, True)
        assert bool(np.all(s <= o))
        h_o += np.bincount(o, minlength=MAX_JOB + 1)
        h_s += np.bincount(s, minlength=MAX_JOB + 1)
    n = MC_CHUNK * MC_CHUNKS
    vals = np.arange(MAX_JOB + 1)
    pmf_o = h_o / n
    pmf_s = h_s / n
    mean_o = float((vals * pmf_o).sum())
    mean_s = float((vals * pmf_s).sum())
    sd_s = math.sqrt(float((vals * vals * pmf_s).sum()) - mean_s * mean_s)
    assert 0 < mean_s < mean_o <= MAX_JOB
    p7_o, p7_s = pmf_o, pmf_s
    for _ in range(LAYERS - 1):
        p7_o = np.convolve(p7_o, pmf_o)
        p7_s = np.convolve(p7_s, pmf_s)

    med_sign = statistics.median(sign_s)
    grind = []
    for g in GRIND:
        e_s = emax(p7_s, g)
        e_o = emax(p7_o, g)
        e_l = LAYERS * emax(pmf_s, g)
        grind.append({'attempts': g,
                      'sign_core_seconds_liboqs': round(g * med_sign, 1),
                      'sorted_attacker_batches_per_signature': round(e_s, 2),
                      'ratio_if_floor_repriced_to_sorted_mean': round(e_s / (LAYERS * mean_s), 4),
                      'ratio_if_floor_kept_at_ordinary_mean': round(e_s / (LAYERS * mean_o), 4),
                      'ordinary_verifier_ratio': round(e_o / (LAYERS * mean_o), 4),
                      'per_layer_independent_upper_bound_ratio': round(e_l / (LAYERS * mean_s), 4),
                      'max_safe_discount_vs_ordinary_mean': round(LAYERS * mean_o * BOUND / e_s, 4)})
    first_break = next((r['attempts'] for r in grind
                        if r['ratio_if_floor_repriced_to_sorted_mean'] > BOUND), None)

    result = {
        'status': 'PASS',
        'target': str(TARGET), 'target_sha256': target_sha, 'target_modified': False,
        'algorithm': alg, 'seed': SEED,
        'cross_checks': {'nibbles_rows': 256, 'fresh_liboqs_jobs': len(jobs),
                         'fresh_ordinary_sorted_batches': fresh, 'turn_1045_receipt': prior},
        'z3': zq,
        'q1_absolute': {'sorted_never_exceeds_ordinary': True,
                        'max_batches_per_layer_both_schedules': MAX_JOB,
                        'exact_sorted_maximum': top,
                        'ratio_if_repriced_to_sorted_mean': round(MAX_JOB / mean_s, 4),
                        'max_safe_discount_absolute': round(mean_o * BOUND / MAX_JOB, 4)},
        'monte_carlo': {'samples': n, 'mean_ordinary_per_layer': round(mean_o, 4),
                        'mean_sorted_per_layer': round(mean_s, 4), 'sd_sorted_per_layer': round(sd_s, 4),
                        'compression_speedup_mean': round(mean_o / mean_s, 4),
                        'observed_max_ordinary': int(np.nonzero(h_o)[0].max()),
                        'observed_max_sorted': int(np.nonzero(h_s)[0].max())},
        'liboqs_sign_seconds': [round(x, 4) for x in sign_s],
        'q2_grinding': grind,
        'first_grind_budget_breaking_1p2x_if_repriced': first_break,
        'verdict': ('Sorting is DoS-safe as a verifier optimization: it never adds batches. The SLH '
                    'floor debit must stay priced at the ordinary or absolute-worst schedule. It '
                    'must not be discounted by the Turn 1045 median speedup unless the discount '
                    'stays within max_safe_discount for the assumed grind budget.'),
        'scope': ('WOTS+ chain kernel only, counted in eight-lane SHA-256 compressions. Grinding '
                  'modelled as best-of-G whole signatures (one R per attempt), with a per-layer '
                  'independent upper bound. MC tail beyond 2^-23 comes from convolution of '
                  'empirical pmfs. No Bitcoin Core block replay.'),
        'elapsed_s': round(time.perf_counter() - started, 2),
    }
    print(json.dumps(result, indent=1, sort_keys=True))


if __name__ == '__main__':
    main()

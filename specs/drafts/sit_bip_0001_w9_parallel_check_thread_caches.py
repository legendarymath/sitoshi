#!/usr/bin/env python3
'''SIT-BIP-0001 W9: per-thread prepared-key caches for parallel block validation.

W8 (Turn 2173) bounded a per-transaction ML-DSA-44 prepared-key cache at K = 16
records inside one checker thread. Bitcoin Core does not validate blocks that
way: its script-check queue hands individual input checks to up to 15 worker
threads plus the calling thread, so one transaction's inputs land on several
threads.

W9 rule (implementation policy, 0 consensus bytes): during block connection each
script-check thread MAY keep its own cache of prepared ML-DSA-44 public keys,
looked up by the full 1,312-byte key (compared byte for byte), holding at most K
records with LRU eviction, cleared when the block finishes. No cache is shared
between threads, so no locks are needed. A prepared key is a pure function of
the key bytes, so the verdict cannot depend on which thread holds it; every
check prepares at most one key, so preparation work never exceeds cacheless
checking; and memory is at most T x K records (T = 16, K = 16: 5,260,288 B).
Mempool acceptance checks one transaction in one thread, where W8 applies as is.

The verifier is Turn 2153's unmodified portable integer ML-DSA-44 code with one
appended extern function that runs real std::threads pulling input chunks from
a shared atomic counter, as CCheckQueue workers pull batches.
'''
import ctypes
import hashlib
import importlib.util
import json
import os
import random
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import oqs
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
W8_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0001_w8_bounded_prepared_key_cache.py'
SCHEME = 'ML-DSA-44'
K_REC = 16
T_CORE = 16            # MAX_SCRIPTCHECK_THREADS (15) workers + the calling thread
ML_DISCLOSE_WU = 3973
BLOCK_WU = 4_000_000
CAPS = [0, 1, 8, 16]
CHUNKS = [1, 4, 128]
THREADS = [1, 2, 4, 8, 16]
REPS = 3
TIME_ROUNDS = 7
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}

PARALLEL = r'''
#include <thread>
#include <atomic>
extern "C" int block_parallel(int threads, int cap, int chunk, int key_count, int inputs,
                              const Byte* keys, const Byte* slots, const Byte* msgs, const Byte* sigs,
                              int* builds_out, int* peak_out, int* checks_out) {
    if (threads < 1 || threads > 64 || cap < 0 || cap > 64 || chunk < 1 || key_count < 1 ||
        key_count > 255 || inputs < 1 || inputs > 4096) return -1;
    for (int i = 0; i < inputs; ++i) if (slots[i] >= key_count) return -1;
    std::atomic<int> next{0};
    std::atomic<bool> ok{true};
    std::atomic<bool> err{false};
    auto worker = [&](int t) {
        try {
            struct Entry { const Byte* key; long stamp; std::unique_ptr<Prepared> p; };
            std::vector<Entry> live;
            live.reserve(cap > 0 ? cap : 1);
            std::unique_ptr<Prepared> scratch(new Prepared());
            long clock = 0;
            int builds = 0, peak = 0, checks = 0;
            while (ok.load(std::memory_order_relaxed)) {
                int start = next.fetch_add(chunk);
                if (start >= inputs) break;
                int end = std::min(inputs, start + chunk);
                for (int i = start; i < end && ok.load(std::memory_order_relaxed); ++i) {
                    const Byte* key = keys + (size_t)slots[i] * PK;
                    const Prepared* p = nullptr;
                    ++clock;
                    if (cap == 0) {
                        scratch->build(key); ++builds; p = scratch.get();
                    } else {
                        Entry* hit = nullptr;
                        for (auto& e : live) if (std::memcmp(e.key, key, PK) == 0) { hit = &e; break; }
                        if (!hit) {
                            if ((int)live.size() < cap) {
                                live.push_back(Entry{key, clock, std::unique_ptr<Prepared>(new Prepared())});
                                hit = &live.back();
                            } else {
                                hit = &*std::min_element(live.begin(), live.end(),
                                    [](const Entry& a, const Entry& b) { return a.stamp < b.stamp; });
                                hit->key = key;
                            }
                            hit->p->build(key); ++builds;
                        }
                        hit->stamp = clock;
                        p = hit->p.get();
                        if ((int)live.size() > peak) peak = (int)live.size();
                    }
                    ++checks;
                    if (!verify(*p, msgs + (size_t)i * 32, sigs + (size_t)i * SIG)) ok.store(false);
                }
            }
            builds_out[t] = builds; peak_out[t] = peak; checks_out[t] = checks;
        } catch (...) { err.store(true); ok.store(false); }
    };
    std::vector<std::thread> pool;
    for (int t = 1; t < threads; ++t) pool.emplace_back(worker, t);
    worker(0);
    for (auto& th : pool) th.join();
    if (err.load()) return -1;
    return ok.load() ? 1 : 0;
}
'''


def log(msg):
    print(f'[w9 {time.time() - T0:6.2f}s] {msg}', file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def build(native_src, directory):
    src = directory / 'w9.cpp'
    lib = directory / 'w9.so'
    src.write_text(native_src + PARALLEL, encoding='utf-8')
    subprocess.run(['g++', '-O2', '-std=c++17', '-shared', '-fPIC', '-pthread', str(src), '-o', str(lib), '-lcrypto'], check=True)
    n = ctypes.CDLL(str(lib))
    n.block_parallel.argtypes = [ctypes.c_int] * 5 + [ctypes.c_char_p] * 4 + [ctypes.POINTER(ctypes.c_int)] * 3
    n.block_parallel.restype = ctypes.c_int
    n.slot_bytes.restype = ctypes.c_size_t
    return n


def block_order(w8):
    o = w8.orders()
    order, txs, base = [], [], 0
    for name in ('rtpk16_witness_32', 'lru_thrash_9x4', 't2158_shuffle_4x8'):
        seq = o[name]
        d = max(seq) + 1
        txs.append({'tx': name, 'first': len(order), 'inputs': len(seq), 'distinct_keys': d})
        order += [base + x for x in seq]
        base += d
    reuse = list(range(8)) * 2
    txs.append({'tx': 'cross_tx_reuse_8x2', 'first': len(order), 'inputs': len(reuse), 'distinct_keys': 8})
    order += reuse
    return order, base, txs


def fixtures(order, k):
    msgs = [hashlib.sha256(f'Sitoshi W9 block/{i}'.encode()).digest() for i in range(len(order))]
    keys, sigs, ok = [], [None] * len(order), True
    with oqs.Signature(SCHEME) as ver:
        for slot in range(k):
            with oqs.Signature(SCHEME) as s:
                pk = s.generate_keypair()
                keys.append(pk)
                for i, x in enumerate(order):
                    if x == slot:
                        sig = s.sign(msgs[i])
                        ok &= len(sig) == 2420 and ver.verify(msgs[i], sig, pk)
                        sigs[i] = sig
    ok &= len(set(keys)) == k and all(len(x) == 1312 for x in keys) and all(x is not None for x in sigs)
    return keys, msgs, sigs, ok


def main():
    checks = {}
    w8 = load(W8_PATH, 'w8_cache')
    t2153 = w8.load_t2153()
    record_b = w8.RECORD_B
    avail = len(os.sched_getaffinity(0))
    threads = [w for w in THREADS if w <= avail]
    order, k, txs = block_order(w8)
    n = len(order)
    keys, msgs, sigs, fix_ok = fixtures(order, k)
    checks['S1_liboqs_fixtures_valid'] = fix_ok
    checks['S2_block_116_inputs_29_keys'] = n == 116 and k == 29
    checks['S3_threads_tested_ge_4'] = max(threads) >= 4
    kb, ob, mb, sb = b''.join(keys), bytes(order), b''.join(msgs), b''.join(sigs)
    log(f'fixtures ok {fix_ok} n {n} keys {k} threads {threads} (avail {avail})')

    with tempfile.TemporaryDirectory() as tmp:
        native = build(t2153.NATIVE, Path(tmp))
        checks['S0_slot_bytes_match_w8'] = native.slot_bytes() == record_b

        def go(w, cap, chunk, o=ob, m=mb, s=sb):
            B, P, C = (ctypes.c_int * w)(), (ctypes.c_int * w)(), (ctypes.c_int * w)()
            r = native.block_parallel(w, cap, chunk, k, n, kb, o, m, s, B, P, C)
            return r, list(B), list(P), list(C)

        valid_ok = counts_ok = peaks_ok = serial_ok = True
        grid = {}
        for w in threads:
            for cap in CAPS:
                for chunk in CHUNKS:
                    seen, max_peak = [], 0
                    for rep in range(REPS):
                        r, B, P, C = go(w, cap, chunk)
                        valid_ok &= r == 1 and sum(C) == n
                        tb = sum(B)
                        if cap == 0:
                            counts_ok &= tb == n and max(P) == 0
                        else:
                            counts_ok &= k <= tb <= n
                        peaks_ok &= max(P) <= cap and sum(P) <= w * cap
                        if w == 1:
                            serial_ok &= (B[0], P[0]) == tuple(w8.lru_sim(order, cap))
                        seen.append(tb)
                        max_peak = max(max_peak, max(P))
                    grid[f'T{w}/K{cap}/c{chunk}'] = {'total_builds': seen, 'max_thread_peak': max_peak}
            row = ' '.join(f'K{c}:' + str(grid[f'T{w}/K{c}/c4']['total_builds']) for c in CAPS)
            log(f'T{w} chunk4 builds {row}')

        bad_sigs = sigs[:-1] + [bytes([sigs[-1][0] ^ 1]) + sigs[-1][1:]]
        hit_i = next(i for i in range(n) if order[i] in order[:i])
        bad_msgs = list(msgs)
        bad_msgs[hit_i] = bytes([msgs[hit_i][0] ^ 1]) + msgs[hit_i][1:]
        remap = list(order)
        remap[1] = order[0]
        neg_ok = order[0] != order[1]
        bsb, bmb, rob = b''.join(bad_sigs), b''.join(bad_msgs), bytes(remap)
        neg_runs = 0
        for w in threads:
            for cap in CAPS:
                for chunk in CHUNKS:
                    neg_ok &= go(w, cap, chunk, s=bsb)[0] == 0
                    neg_ok &= go(w, cap, chunk, m=bmb)[0] == 0
                    neg_ok &= go(w, cap, chunk, o=rob)[0] == 0
                    neg_runs += 3
        oob = bytes([k]) + ob[1:]
        neg_ok &= go(threads[-1], K_REC, 4, o=oob)[0] == -1
        log(f'negatives {neg_runs} runs ok {neg_ok} (hit index {hit_i})')

        timing = {}
        for w in threads:
            go(w, 0, 4)
            go(w, K_REC, 4)
            t0s, t16s = [], []
            for rd in range(TIME_ROUNDS):
                seq = [0, K_REC]
                random.Random(f'w9/{w}/{rd}').shuffle(seq)
                for cap in seq:
                    s0 = time.perf_counter_ns()
                    r = go(w, cap, 4)[0]
                    e = time.perf_counter_ns() - s0
                    valid_ok &= r == 1
                    (t0s if cap == 0 else t16s).append(e)
            ratios = [t16s[i] / t0s[i] for i in range(TIME_ROUNDS)]
            timing[w] = {'median_wall_us_K0': round(statistics.median(t0s) / 1000, 1),
                         'median_wall_us_K16': round(statistics.median(t16s) / 1000, 1),
                         'median_paired_ratio_K16_over_K0': round(statistics.median(ratios), 4)}
        log('timing ' + json.dumps(timing))

    checks['V1_accept_every_thread_cap_chunk'] = valid_ok
    checks['V2_builds_between_keys_and_inputs'] = counts_ok
    checks['V3_thread_peak_le_cap'] = peaks_ok
    checks['V4_single_thread_matches_lru_sim'] = serial_ok
    checks['N1_negative_controls_reject_everywhere'] = neg_ok

    per_tx_builds = sum(t['distinct_keys'] for t in txs)
    block_builds_64 = w8.lru_sim(order, 64)[0]
    serial_k16 = w8.lru_sim(order, K_REC)
    checks['C1_block_scope_reuses_keys_across_txs'] = block_builds_64 == k and per_tx_builds == 37 and k < per_tx_builds

    mem = {
        'record_B': record_b,
        'core_threads': T_CORE,
        'K_per_thread': K_REC,
        'block_bound_B': T_CORE * K_REC * record_b,
        'w8_per_tx_K16_B': K_REC * record_b,
        'rtpk16_single_tx_508_B': 508 * record_b,
        'shared_uncapped_block_B': (BLOCK_WU // ML_DISCLOSE_WU) * record_b,
    }
    checks['M1_block_bound_5260288'] = mem['block_bound_B'] == 5260288
    checks['M2_shared_uncapped_20671288'] = mem['shared_uncapped_block_B'] == 20671288

    Ls = [z3.Int(f'L{t}') for t in range(T_CORE)]
    s = z3.Solver()
    for L in Ls:
        s.add(L >= 0, L <= K_REC)
    s.add(z3.Sum(Ls) * record_b > T_CORE * K_REC * record_b)
    z_mem = str(s.check())
    bs = [z3.Int(f'b{t}') for t in range(T_CORE)]
    cs = [z3.Int(f'c{t}') for t in range(T_CORE)]
    nn = z3.Int('n')
    s = z3.Solver()
    for b, c in zip(bs, cs):
        s.add(b >= 0, c >= 0, b <= c)
    s.add(z3.Sum(cs) == nn, z3.Sum(bs) > nn)
    z_work = str(s.check())
    D = z3.Int('D')
    s = z3.Solver()
    s.add(D >= 1, D * ML_DISCLOSE_WU <= BLOCK_WU, D * record_b > T_CORE * K_REC * record_b)
    z_shared = str(s.check())
    checks['Z1_thread_caches_exceed_TK_unsat'] = z_mem == 'unsat'
    checks['Z2_parallel_work_exceeds_cacheless_unsat'] = z_work == 'unsat'
    checks['Z3_shared_uncapped_exceeds_TK_sat'] = z_shared == 'sat'
    checks['F_frozen_table'] = FROZEN == {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}

    fails = [key for key, v in checks.items() if not v]
    verdict = 'W9_PER_THREAD_CACHE_SAME_VERDICTS_BOUNDED_T_TIMES_K' if not fails else 'W9_FAIL'
    out = {
        'gate': 'SIT-BIP-0001 W9',
        'rule': 'Block connection: each script-check thread MAY keep its own prepared ML-DSA-44 key cache, looked up by full key bytes, at most K = 16 records, LRU, cleared at block end, never shared. Verdict must equal cacheless verification. Policy only; 0 consensus bytes.',
        'w8_source_sha256': hashlib.sha256(W8_PATH.read_bytes()).hexdigest(),
        'block': {'inputs': n, 'distinct_keys': k, 'txs': txs},
        'threads_tested': threads,
        'caps': CAPS,
        'chunks': CHUNKS,
        'reps': REPS,
        'grid': grid,
        'serial_K16_builds_peak': list(serial_k16),
        'cross_tx': {'block_scope_K64_builds': block_builds_64, 'w8_per_tx_builds': per_tx_builds},
        'negative_runs': neg_runs,
        'timing_ungated': timing,
        'memory': mem,
        'z3': {'thread_mem': z_mem, 'work': z_work, 'shared_uncapped': z_shared, 'version': z3.get_version_string()},
        'frozen_v1_2': FROZEN,
        'checks': checks,
        'fails': fails,
        'verdict': verdict,
        'scope': 'Real std::threads over Turn 2153 portable ML-DSA-44 verifier with OpenSSL SHAKE; chunked pulls from an atomic counter model CCheckQueue batching but not its exact batch-size formula. Wall-clock timings are reported, not gated. Allocator overhead, other CPUs and Bitcoin Core integration are outside this gate. 0 consensus bytes; frozen v1.2 table unchanged.',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    head = {'block_bound_B': mem['block_bound_B'], 'shared_uncapped_B': mem['shared_uncapped_block_B'],
            'threads': threads, 'block_K64_builds': block_builds_64, 'per_tx_builds': per_tx_builds,
            'negative_runs': neg_runs}
    if fails:
        print(f'FAIL: W9 | {verdict} | {json.dumps(head)} | failed {fails}')
        sys.exit(1)
    print(f'PASS: W9 | {verdict} | {json.dumps(head)} | failed []')


if __name__ == '__main__':
    main()

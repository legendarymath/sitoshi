#!/usr/bin/env python3
"""SIT-BIP-0001 W8: bounded per-transaction prepared-key cache for ML-DSA-44.

RT-PK16-N1 (Turn 2164): under the frozen v1.2 charges (ML disclosure 3,973 WU,
reference 3,907 WU) one 4 MWU transaction can force a release-after-last-use
cache to hold 508 prepared ML-DSA-44 keys (10,438,384 B).

W8 rule (implementation policy, 0 consensus bytes): a verifier MAY cache
prepared public keys within one transaction, but MUST hold at most K records
(recommended K = 16). On a miss with a full cache it evicts the least recently
used record and rebuilds the new key in that buffer. The verdict must equal the
cacheless verdict, and every input prepares at most one key, so the work never
exceeds the cacheless per-call verification.

The verifier is Turn 2153's unmodified portable integer ML-DSA-44 code
(implementation/consensus/mldsa44_transaction_prepared_keys.py, NATIVE string)
with one extra extern function appended in the same translation unit.
"""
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
T2153 = ROOT / 'implementation' / 'consensus' / 'mldsa44_transaction_prepared_keys.py'
SCHEME = 'ML-DSA-44'
RECORD_B = 20548           # Turn 2153 / RT-PK16 prepared-key slot bytes
ML_REF_WU = 3907
ML_DISCLOSE_WU = 3973
BLOCK_WU = 4_000_000
STD_TX_WU = 400_000
K_REC = 16
CAPS = [0, 1, 8, 16, 64]
ROUNDS = 12
TOL = 1.05
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}

CAPPED = r'''
extern "C" int panel_capped(int cap, int key_count, int inputs, const Byte* keys,
                            const Byte* slots, const Byte* msgs, const Byte* sigs,
                            int* builds_out, int* peak_out) {
    *builds_out = 0; *peak_out = 0;
    if (cap < 0 || cap > 64 || key_count < 1 || key_count > 64 || inputs < 1 || inputs > 128) return -1;
    try {
        struct Entry { int slot; int stamp; std::unique_ptr<Prepared> p; };
        std::vector<Entry> live;
        live.reserve(cap > 0 ? cap : 1);
        Prepared scratch;
        int builds = 0, peak = 0;
        for (int i = 0; i < inputs; ++i) {
            int slot = slots[i];
            if (slot >= key_count) return -1;
            const Byte* key = keys + slot * PK;
            const Prepared* p = nullptr;
            if (cap == 0) {
                scratch.build(key); ++builds; p = &scratch;
            } else {
                Entry* hit = nullptr;
                for (auto& e : live) if (e.slot == slot) { hit = &e; break; }
                if (!hit) {
                    if ((int)live.size() < cap) {
                        live.push_back(Entry{slot, i, std::make_unique<Prepared>()});
                        hit = &live.back();
                    } else {
                        hit = &*std::min_element(live.begin(), live.end(),
                            [](const Entry& a, const Entry& b) { return a.stamp < b.stamp; });
                        hit->slot = slot;
                    }
                    hit->p->build(key); ++builds;
                }
                hit->stamp = i;
                p = hit->p.get();
                if ((int)live.size() > peak) peak = (int)live.size();
            }
            if (!verify(*p, msgs + i * 32, sigs + i * SIG)) {
                *builds_out = builds; *peak_out = peak; return 0;
            }
        }
        *builds_out = builds; *peak_out = peak;
        return 1;
    } catch (...) { return -1; }
}
'''


def log(msg):
    print(f'[w8 {time.time() - T0:6.2f}s] {msg}', file=sys.stderr, flush=True)


def load_t2153():
    spec = importlib.util.spec_from_file_location('t2153_prepared', T2153)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def build(native_src, directory):
    src = directory / 'w8.cpp'
    lib = directory / 'w8.so'
    src.write_text(native_src + CAPPED, encoding='utf-8')
    subprocess.run(['g++', '-O2', '-std=c++17', '-shared', '-fPIC', str(src), '-o', str(lib), '-lcrypto'], check=True)
    n = ctypes.CDLL(str(lib))
    n.panel_capped.argtypes = [ctypes.c_int] * 3 + [ctypes.c_char_p] * 4 + [ctypes.POINTER(ctypes.c_int)] * 2
    n.panel_capped.restype = ctypes.c_int
    n.panel.argtypes = [ctypes.c_int] * 3 + [ctypes.c_char_p] * 4
    n.panel.restype = ctypes.c_int
    n.prepared_bytes.restype = ctypes.c_size_t
    n.slot_bytes.restype = ctypes.c_size_t
    return n


def lru_sim(order, cap):
    if cap == 0:
        return len(order), 0
    live, builds, peak = {}, 0, 0
    for i, k in enumerate(order):
        if k not in live:
            builds += 1
            if len(live) >= cap:
                victim = min(live, key=live.get)
                del live[victim]
        live[k] = i
        peak = max(peak, len(live))
    return builds, peak


def rgs(n):
    a = [0] * n
    def rec(i, m):
        if i == n:
            yield list(a)
            return
        for v in range(m + 2):
            a[i] = v
            yield from rec(i + 1, max(m, v))
    yield from rec(1, 0)


def rtpk16_witness(n):
    L = (n + 1) // 2
    o = list(range(L - 1)) + [L - 1] + list(range(L - 1))
    while len(o) < n:
        o.append(L - 1)
    return o


def orders():
    shuffle = [0, 1, 2, 3] * 8
    random.Random(2158).shuffle(shuffle)
    return {
        'rtpk16_witness_32': rtpk16_witness(32),
        'lru_thrash_9x4': list(range(9)) * 4,
        't2158_shuffle_4x8': shuffle,
    }


def fixtures(name, order):
    k = max(order) + 1
    msgs = [hashlib.sha256(f'Sitoshi W8 {name}/{i}'.encode()).digest() for i in range(len(order))]
    keys, sigs = [], [None] * len(order)
    ok = True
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
    ok &= len(set(keys)) == k and len(keys[0]) == 1312
    return keys, msgs, sigs, ok


def run(native, cap, keys, order, msgs, sigs):
    b, p = ctypes.c_int(), ctypes.c_int()
    r = native.panel_capped(cap, len(keys), len(order), b''.join(keys), bytes(order),
                            b''.join(msgs), b''.join(sigs), ctypes.byref(b), ctypes.byref(p))
    return r, b.value, p.value


def main():
    checks = {}
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    mod = load_t2153()
    t2153_sha = hashlib.sha256(T2153.read_bytes()).hexdigest()

    # E: exhaustive LRU-policy properties over every key order n <= 8
    ex_orders, ex_ok = 0, True
    for n in range(1, 9):
        for o in rgs(n):
            ex_orders += 1
            D = max(o) + 1
            prev = None
            for cap in range(1, 5):
                b, p = lru_sim(o, cap)
                ex_ok &= p <= cap and D <= b <= n
                if cap >= D:
                    ex_ok &= b == D
                if prev is not None:
                    ex_ok &= b <= prev
                prev = b
    checks['E1_exhaustive_n8_orders_5295'] = ex_orders == 5295
    checks['E2_peak_le_cap_builds_between_D_and_n_monotone'] = ex_ok
    log(f'E exhaustive orders {ex_orders} ok {ex_ok}')

    with tempfile.TemporaryDirectory() as tmp:
        native = build(mod.NATIVE, Path(tmp))
        prepared_b = native.prepared_bytes()
        slot_b = native.slot_bytes()
        checks['S0_slot_bytes_match_rtpk16'] = slot_b == RECORD_B
        panels = {}
        all_fix_ok = True
        counts_ok = True
        verdicts_ok = True
        neg_ok = True
        t2153_agree = True
        for name, order in orders().items():
            keys, msgs, sigs, ok = fixtures(name, order)
            all_fix_ok &= ok
            n, D = len(order), len(keys)
            rows = {}
            for cap in CAPS:
                r, b, p = run(native, cap, keys, order, msgs, sigs)
                sb, sp = lru_sim(order, cap)
                counts_ok &= (b, p) == (sb, sp)
                verdicts_ok &= r == 1
                rows[cap] = {'verdict': r, 'builds': b, 'peak_records': p, 'sim': [sb, sp]}
            # negative controls
            bad_last = sigs[:-1] + [bytes([sigs[-1][0] ^ 1]) + sigs[-1][1:]]
            hit_i = next(i for i in range(n) if order[i] in order[:i])
            bad_msgs = list(msgs)
            bad_msgs[hit_i] = bytes([msgs[hit_i][0] ^ 1]) + msgs[hit_i][1:]
            for cap in CAPS:
                neg_ok &= run(native, cap, keys, order, msgs, bad_last)[0] == 0
                neg_ok &= run(native, cap, keys, order, bad_msgs, sigs)[0] == 0
            oob = bytes([min(255, D)]) + bytes(order[1:])
            b0, p0 = ctypes.c_int(), ctypes.c_int()
            neg_ok &= native.panel_capped(16, D, n, b''.join(keys), oob, b''.join(msgs), b''.join(sigs),
                                          ctypes.byref(b0), ctypes.byref(p0)) == -1
            if n <= 32 and D <= 32:
                for c in (0, 1):
                    t2153_agree &= native.panel(c, D, n, b''.join(keys), bytes(order), b''.join(msgs), b''.join(sigs)) == 1
            # timing
            for cap in CAPS:
                run(native, cap, keys, order, msgs, sigs)
            times = {cap: [] for cap in CAPS}
            for rd in range(ROUNDS):
                seq = CAPS[:]
                random.Random(f'w8/{name}/{rd}').shuffle(seq)
                for cap in seq:
                    s = time.thread_time_ns()
                    r, _, _ = run(native, cap, keys, order, msgs, sigs)
                    e = time.thread_time_ns() - s
                    verdicts_ok &= r == 1 and e > 0
                    times[cap].append(e)
            for cap in CAPS:
                ratios = [times[cap][i] / times[0][i] for i in range(ROUNDS)]
                rows[cap]['median_ns'] = statistics.median(times[cap])
                rows[cap]['median_paired_ratio_vs_cap0'] = round(statistics.median(ratios), 6)
            panels[name] = {'inputs': n, 'distinct_keys': D, 'hit_control_index': hit_i, 'caps': rows}
            log(f'{name} n={n} D={D} ' + ' '.join(f'K{c}:b{rows[c]["builds"]}/p{rows[c]["peak_records"]}/x{rows[c]["median_paired_ratio_vs_cap0"]}' for c in CAPS))

    checks['S1_liboqs_fixtures_valid'] = all_fix_ok
    checks['N1_native_builds_and_peak_match_python_lru'] = counts_ok
    checks['N2_valid_verdict_1_at_every_cap'] = verdicts_ok
    checks['N3_negative_controls_reject_at_every_cap'] = neg_ok
    checks['N4_t2153_panel_agrees'] = t2153_agree
    th = panels['lru_thrash_9x4']['caps'][8]
    checks['T1_thrash_K8_rebuilds_every_input'] = th['builds'] == 36
    checks['T1b_thrash_K8_cpu_within_tol'] = th['median_paired_ratio_vs_cap0'] <= TOL
    worst = max(panels[p]['caps'][c]['median_paired_ratio_vs_cap0'] for p in panels for c in CAPS)
    checks['T2_all_caps_cpu_within_tol'] = worst <= TOL
    wit = panels['rtpk16_witness_32']['caps']
    checks['T3_witness_K16_builds16_peak16'] = wit[16]['builds'] == 16 and wit[16]['peak_records'] == 16
    checks['T3b_witness_K16_saves_cpu'] = wit[16]['median_paired_ratio_vs_cap0'] <= 0.90

    # cost model fit from the witness panel: t = b*P + n*V
    t0, t16 = wit[0]['median_ns'], wit[16]['median_ns']
    P = (t0 - t16) / 16.0
    V = t0 / 32.0 - P
    pred_err = {}
    for name, pn in panels.items():
        for c in CAPS:
            pr = pn['caps'][c]['builds'] * P + pn['inputs'] * V
            pred_err[f'{name}/K{c}'] = round(pr / pn['caps'][c]['median_ns'] - 1, 4)
    checks['F1_fit_positive'] = P > 0 and V > 0

    # Z3 lemmas
    Pi, Vi = max(1, int(round(P))), max(1, int(round(V)))
    b, n, D = z3.Ints('b n D')
    s = z3.Solver()
    s.add(n >= 1, D >= 1, D <= b, b <= n, b * Pi + n * Vi > n * (Pi + Vi))
    z_work = str(s.check())
    L = z3.Int('L')
    s = z3.Solver(); s.add(L >= 0, L <= K_REC, L * RECORD_B > K_REC * RECORD_B)
    z_mem_capped = str(s.check())
    s = z3.Solver(); s.add(D >= 1, D * ML_DISCLOSE_WU <= BLOCK_WU, D * RECORD_B > K_REC * RECORD_B)
    z_mem_uncapped = str(s.check())
    checks['Z1_capped_work_exceeds_cacheless_unsat'] = z_work == 'unsat'
    checks['Z2_capped_memory_exceeds_K_records_unsat'] = z_mem_capped == 'unsat'
    checks['Z3_uncapped_memory_exceeds_K_records_sat'] = z_mem_uncapped == 'sat'

    def max_live(cap):
        Lr = 0
        while (Lr + 1) * ML_DISCLOSE_WU + Lr * ML_REF_WU <= cap:
            Lr += 1
        return Lr
    live_blk, live_std = max_live(BLOCK_WU), max_live(STD_TX_WU)
    checks['M1_rtpk16_508_reproduced'] = live_blk == 508 and live_std == 51
    mem = {
        'K16_per_tx_B': K_REC * RECORD_B,
        'rtpk16_release_after_last_use_4MWU_B': live_blk * RECORD_B,
        'rtpk16_release_after_last_use_400kWU_B': live_std * RECORD_B,
        'no_release_4MWU_B': (BLOCK_WU // ML_DISCLOSE_WU) * RECORD_B,
        'reduction_vs_508': round(live_blk / K_REC, 4),
    }
    checks['M2_K16_328768'] = mem['K16_per_tx_B'] == 328768
    checks['F_frozen_ml'] = FROZEN['ML'] == ML_REF_WU

    fails = [k for k, v in checks.items() if not v]
    verdict = 'W8_BOUNDED_CACHE_K16_SAME_VERDICTS_NO_EXTRA_WORK' if not fails else 'W8_FAIL'
    out = {
        'gate': 'SIT-BIP-0001 W8',
        'rule': 'Per-transaction prepared-key cache: at most K records, LRU eviction, rebuild in place; verdict must equal cacheless verification. Recommended K = 16. Policy only; 0 consensus bytes.',
        't2153_source_sha256': t2153_sha,
        'cpu': cpu,
        'prepared_object_B': prepared_b,
        'slot_B': slot_b,
        'caps': CAPS,
        'panels': panels,
        'worst_median_ratio_vs_cap0': worst,
        'fit_ns': {'prepare_P': round(P, 1), 'verify_rest_V': round(V, 1)},
        'fit_relative_error': pred_err,
        'exhaustive_orders_n_le_8': ex_orders,
        'z3': {'work': z_work, 'mem_capped': z_mem_capped, 'mem_uncapped': z_mem_uncapped, 'version': z3.get_version_string()},
        'memory': mem,
        'frozen_v1_2': FROZEN,
        'checks': checks,
        'fails': fails,
        'verdict': verdict,
        'scope': 'One pinned x86 core, Turn 2153 portable integer ML-DSA-44 verifier with OpenSSL SHAKE, warm thread CPU time per transaction panel. Per-transaction cache in one checker thread; cross-thread sharing in Core\'s parallel script-check queue, allocator overhead and other CPUs are outside this gate. 0 consensus bytes; frozen v1.2 table unchanged.',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    head = {'K16_B': mem['K16_per_tx_B'], 'vs_508_B': mem['rtpk16_release_after_last_use_4MWU_B'],
            'thrash_K8_builds': th['builds'], 'thrash_K8_ratio': th['median_paired_ratio_vs_cap0'],
            'witness_K16_ratio': wit[16]['median_paired_ratio_vs_cap0'], 'worst_ratio': worst}
    if fails:
        print(f'FAIL: W8 | {verdict} | {json.dumps(head)} | failed {fails}')
        sys.exit(1)
    print(f'PASS: W8 | {verdict} | {json.dumps(head)} | failed []')


if __name__ == '__main__':
    main()

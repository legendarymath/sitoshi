#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-D2: re-check the frozen Falcon charge against the D1 distinct-fixture rule.

The archived native panel harness (implementation/consensus/pq_matched_falcon_denominator.py) builds
an 8-item fixture bank per scheme and times 64 checks per visit with bank.verify(offset + i), cycling
those 8 fixtures 8 times. D1 (T2498) requires distinct (key, message, signature) tuples for every
timing that sets or confirms a price, and D1.4 says a repeat-calibrated price holds only if
r <= (6/5)/d.

Under the F1-1 formula (C = smallest C with floor(4e6/C) * (1 + 1.5*delta_arch) <= 1.2*H,
H = 2306, delta_arch = 1.042%) the frozen Falcon charge 1,471 WU gives 2,719 checks and a slack of
2767.2 / (2719 * 1.01563) = 1.00206. Any ML-normalized repetition bias d_rel above 1.00206 in the
panel's 8-fixture cycle therefore breaks the 1.2x bound.

D2 times three layouts with one native liboqs verifier on one pinned core, using the same 8 keys:
  bank8      : 8 tuples cycled over 64 checks (the archived panel loop, byte for byte in shape)
  spread8    : the same 8 tuples copied into 64 slots (repeated values, 64 addresses)
  distinct64 : 64 distinct tuples, 8 messages per key (D1-compliant)

d8 = distinct64 / bank8 (median paired ratio), d_rel = d8(scheme) / d8(ML-DSA-44) (D1 L3).
C_D2 = smallest C with floor(4e6/C) * (1 + 1.5*delta_arch) * d_rel <= 1.2*H. Raise-only.
0 consensus bytes. No price changes here: adopting C_D2 requires a D1-compliant panel rerun.
'''
import json
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

BLOCK = 4_000_000
H_REF = 2306
LIMIT = Fr(6 * H_REF, 5)
C_FALCON = 1471
C_F1 = 1468
DELTA_ARCH = Fr(1042, 100000)
HEAD = 1 + Fr(3, 2) * DELTA_ARCH
D1_FALCON = Fr(10905, 10000)
D1_MLDSA = Fr(10087, 10000)
SCHEMES = [('Falcon-padded-512', 32), ('ML-DSA-44', 32), ('SLH_DSA_PURE_SHA2_128S', 2)]
ROUNDS = 11
LAYOUTS = ('bank8', 'spread8', 'distinct64')
SLOTS = 64

NATIVE = r'''
#include <oqs/oqs.h>
#include <sched.h>
#include <time.h>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

using Bytes = std::vector<uint8_t>;
struct Item { Bytes pk, msg, sig; };

static void require(bool ok, const char *why) { if (!ok) throw std::runtime_error(why); }
static uint64_t cpu_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "clock");
    return uint64_t(t.tv_sec) * 1000000000ULL + uint64_t(t.tv_nsec);
}

int main(int argc, char **argv) {
    try {
        require(argc == 5, "usage: scheme cpu passes rounds");
        const std::string name = argv[1];
        const int cpu = std::stoi(argv[2]), passes = std::stoi(argv[3]), rounds = std::stoi(argv[4]);
        const int K = 8, M = 8, SLOTS = 64;
        OQS_init();
        OQS_SIG *ctx = OQS_SIG_new(name.c_str());
        require(ctx != nullptr, "mechanism");
        std::vector<Bytes> pks(K);
        std::vector<std::vector<Bytes>> msgs(K), sigs(K);
        std::vector<int> made(K, 0);
        std::vector<std::thread> th;
        for (int k = 0; k < K; ++k) th.emplace_back([&, k] {
            OQS_SIG *c = OQS_SIG_new(name.c_str());
            if (!c) return;
            Bytes sk(c->length_secret_key);
            pks[k].resize(c->length_public_key);
            bool ok = OQS_SIG_keypair(c, pks[k].data(), sk.data()) == OQS_SUCCESS;
            for (int j = 0; ok && j < M; ++j) {
                Bytes m(32), s(c->length_signature);
                OQS_randombytes(m.data(), m.size());
                size_t n = s.size();
                ok = OQS_SIG_sign(c, s.data(), &n, m.data(), m.size(), sk.data()) == OQS_SUCCESS && n > 0 && n <= s.size();
                s.resize(n);
                msgs[k].push_back(m);
                sigs[k].push_back(s);
            }
            OQS_MEM_cleanse(sk.data(), sk.size());
            OQS_SIG_free(c);
            made[k] = ok ? 1 : 0;
        });
        for (auto &t : th) t.join();
        for (int k = 0; k < K; ++k) require(made[k] == 1, "keygen/sign");

        std::vector<Item> bank8, spread8, distinct64;
        for (int k = 0; k < K; ++k) bank8.push_back({pks[k], msgs[k][0], sigs[k][0]});
        for (int i = 0; i < SLOTS; ++i) {
            const int k = i % K, j = i / K;
            spread8.push_back({pks[k], msgs[k][0], sigs[k][0]});
            distinct64.push_back({pks[k], msgs[k][j], sigs[k][j]});
        }
        auto vf = [&](const Item &v, const Bytes &m, const Bytes &pk) {
            return OQS_SIG_verify(ctx, m.data(), m.size(), v.sig.data(), v.sig.size(), pk.data()) == OQS_SUCCESS;
        };
        bool all_ok = true, neg_ok = true;
        for (int i = 0; i < SLOTS; ++i) {
            const Item &v = distinct64[i];
            all_ok = all_ok && vf(v, v.msg, v.pk);
            Bytes bad = v.msg;
            bad[0] ^= 1;
            neg_ok = neg_ok && !vf(v, bad, v.pk);
            neg_ok = neg_ok && !vf(v, v.msg, pks[(i % K + 1) % K]);
        }
        std::set<Bytes> um, us, up, bs;
        for (auto &v : distinct64) { um.insert(v.msg); us.insert(v.sig); up.insert(v.pk); }
        for (auto &v : spread8) bs.insert(v.sig);

        cpu_set_t set;
        CPU_ZERO(&set);
        CPU_SET(cpu, &set);
        require(sched_setaffinity(0, sizeof(set), &set) == 0, "pin");
        require(sched_getcpu() == cpu, "pin check");
        std::cout << "META," << OQS_version() << "," << pks[0].size() << "," << sigs[0][0].size() << ","
                  << um.size() << "," << us.size() << "," << up.size() << "," << bs.size() << ","
                  << (all_ok ? 1 : 0) << "," << (neg_ok ? 1 : 0) << std::endl;

        const std::vector<Item> *L[3] = {&bank8, &spread8, &distinct64};
        auto visit = [&](const std::vector<Item> &lay, int &ok) {
            ok = 0;
            const size_t sz = lay.size();
            const uint64_t t0 = cpu_ns();
            for (int p = 0; p < passes; ++p)
                for (int i = 0; i < SLOTS; ++i) {
                    const Item &v = lay[size_t(i) % sz];
                    ok += OQS_SIG_verify(ctx, v.msg.data(), v.msg.size(), v.sig.data(), v.sig.size(), v.pk.data()) == OQS_SUCCESS;
                }
            return cpu_ns() - t0;
        };
        int ok = 0;
        for (int w = 0; w < 3; ++w) visit(*L[w], ok);
        for (int r = 0; r < rounds; ++r) {
            for (int s = 0; s < 3; ++s) {
                const int w = (r % 2 == 0) ? (r + s) % 3 : (r + 2 - s) % 3;
                const uint64_t ns = visit(*L[w], ok);
                std::cout << "R," << r << "," << w << "," << ns << "," << ok << std::endl;
            }
        }
        OQS_SIG_free(ctx);
        return 0;
    } catch (const std::exception &e) {
        std::cerr << "ERROR " << e.what() << std::endl;
        return 2;
    }
}
'''

CHECKS, FAILS = {}, []


def ck(name, ok, detail=None):
    CHECKS[name] = bool(ok)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def median(xs):
    ys = sorted(xs)
    return ys[len(ys) // 2]


def checks_at(c):
    return BLOCK // c


def price(f, start=1000):
    c = start
    while checks_at(c) * f > LIMIT:
        c += 1
    return c


def rv(fr):
    return z3.RealVal('%d/%d' % (fr.numerator, fr.denominator))


def z3_price_lemmas(c, f):
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n >= 0, n * c <= BLOCK, z3.ToReal(n) * rv(f) > rv(LIMIT))
    holds = str(s.check())
    s2 = z3.Solver()
    s2.add(n >= 0, n * (c - 1) <= BLOCK, z3.ToReal(n) * rv(f) > rv(LIMIT))
    minimal = str(s2.check())
    return {'violation_at_C': holds, 'violation_at_C_minus_1': minimal}


def pick_cpu():
    try:
        cpus = sorted(os.sched_getaffinity(0))
        return cpus[len(cpus) // 2]
    except Exception:
        return 0


def run_scheme(exe, name, cpu, passes):
    p = subprocess.run([str(exe), name, str(cpu), str(passes), str(ROUNDS)],
                       capture_output=True, text=True, timeout=600)
    if p.returncode != 0:
        raise RuntimeError('%s rc=%d %s' % (name, p.returncode, p.stderr[-300:]))
    meta, rows = None, []
    for line in p.stdout.splitlines():
        f = line.strip().split(',')
        if f[0] == 'META':
            meta = f
        elif f[0] == 'R':
            rows.append((int(f[1]), int(f[2]), int(f[3]), int(f[4])))
    return meta, rows


def main():
    t_start = time.time()
    rep = {'draft': 'SIT-BIP-0002 R6.5-D2 (bank8 panel re-check under D1)'}
    cpu = pick_cpu()
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / 'd2.cpp'
        exe = Path(tmp) / 'd2'
        src.write_text(NATIVE)
        b = subprocess.run(['g++', '-std=c++17', '-O2', '-pthread', str(src), '-loqs', '-o', str(exe)],
                           capture_output=True, text=True, timeout=180)
        if not ck('native_compiles', b.returncode == 0, b.stderr[-300:]):
            rep.update({'checks': CHECKS, 'failures': FAILS})
            print(json.dumps(rep, indent=1))
            print('FAIL: SIT-BIP-0002 R6.5-D2 | compile')
            return 1
        out, d8, dval, addr = {}, {}, {}, {}
        meta_ok = visits_ok = True
        for name, passes in SCHEMES:
            try:
                meta, rows = run_scheme(exe, name, cpu, passes)
            except Exception as e:
                ck('run_' + name, False, repr(e))
                continue
            ok_meta = (meta is not None and int(meta[4]) == SLOTS and int(meta[5]) == SLOTS and int(meta[6]) == 8
                       and int(meta[7]) == 8 and meta[8] == '1' and meta[9] == '1')
            meta_ok = meta_ok and ok_meta
            want = passes * SLOTS
            visits_ok = visits_ok and len(rows) == 3 * ROUNDS and all(ok == want and ns > 0 for _, _, ns, ok in rows)
            per = {r: {} for r in range(ROUNDS)}
            for r, w, ns, ok in rows:
                per[r][w] = max(ns, 1)
            full = all(len(per[r]) == 3 for r in range(ROUNDS))
            visits_ok = visits_ok and full
            if not full:
                continue
            r_d8 = [Fr(per[r][2], per[r][0]) for r in range(ROUNDS)]
            r_val = [Fr(per[r][2], per[r][1]) for r in range(ROUNDS)]
            r_addr = [Fr(per[r][1], per[r][0]) for r in range(ROUNDS)]
            d8[name], dval[name], addr[name] = median(r_d8), median(r_val), median(r_addr)
            out[name] = {
                'liboqs': meta[1] if meta else None,
                'pk_B': int(meta[2]) if meta else None, 'sig_B': int(meta[3]) if meta else None,
                'checks_per_visit': want,
                'median_ns_per_verify': {LAYOUTS[w]: median([per[r][w] for r in range(ROUNDS)]) / want for w in range(3)},
                'd8_distinct64_over_bank8': round(float(d8[name]), 5),
                'value_effect_distinct64_over_spread8': round(float(dval[name]), 5),
                'address_effect_spread8_over_bank8': round(float(addr[name]), 5),
                'd8_round_ratios': [round(float(x), 5) for x in r_d8],
            }
    ck('fixtures_distinct_verify_and_negatives', meta_ok)
    ck('every_timed_visit_verified_all_checks', visits_ok)
    ck('all_three_schemes_measured', len(d8) == 3, sorted(d8))

    slack = LIMIT / (checks_at(C_FALCON) * HEAD)
    ck('f1_1_formula_reproduces_1468', price(HEAD) == C_F1, price(HEAD))
    ck('frozen_1471_fits_without_bias', checks_at(C_FALCON) * HEAD <= LIMIT)
    ck('slack_1471_is_1_00206', round(float(slack), 5) == 1.00206, float(slack))
    c_ref = price(HEAD * D1_FALCON / D1_MLDSA)
    ck('d1_reference_price_1587', c_ref == 1587, c_ref)
    zref = z3_price_lemmas(c_ref, HEAD * D1_FALCON / D1_MLDSA)
    ck('z3_ref_holds_unsat', zref['violation_at_C'] == 'unsat', zref)
    ck('z3_ref_minimal_sat', zref['violation_at_C_minus_1'] == 'sat', zref)

    F, ML, SLH = 'Falcon-padded-512', 'ML-DSA-44', 'SLH_DSA_PURE_SHA2_128S'
    token, falcon = 'D2_INCOMPLETE', {}
    if len(d8) == 3:
        d_rel = d8[F] / d8[ML]
        f_meas = HEAD * d_rel
        c_d2 = price(f_meas)
        zm = z3_price_lemmas(c_d2, f_meas)
        ck('z3_measured_holds_unsat', zm['violation_at_C'] == 'unsat', zm)
        ck('z3_measured_minimal_sat', zm['violation_at_C_minus_1'] == 'sat', zm)
        breach = d_rel > slack
        ck('breach_iff_price_above_1471', breach == (c_d2 > C_FALCON), (float(d_rel), c_d2))
        token = 'D2_BANK8_FALCON_BREACH' if breach else 'D2_BANK8_WITHIN_SLACK'
        falcon = {
            'd_rel_falcon_over_mldsa': round(float(d_rel), 5),
            'slack_at_1471': round(float(slack), 5),
            'breach': breach,
            'C_D2_smallest_bound_holding': c_d2,
            'C_D2_raise_only_candidate': max(C_FALCON, c_d2),
            'checks_per_block_at_candidate': checks_at(max(C_FALCON, c_d2)),
            'corrected_ratio_at_1471': round(float(checks_at(C_FALCON) * f_meas / H_REF), 5),
            'slh_d_rel_over_mldsa': round(float(d8[SLH] / d8[ML]), 5),
            'z3': zm,
        }
    rep.update({
        'pinned_core': cpu,
        'schemes': out,
        'falcon_recheck': falcon,
        'reference_from_d1': {'d_rel': round(float(D1_FALCON / D1_MLDSA), 5), 'C': c_ref, 'z3': zref},
        'rules': {
            'D2.1': 'A price-setting or price-confirming harness that cycles a bank of b fixtures over v checks per visit is D1-compliant only if b >= v. The archived native panel (8-fixture bank, 64 checks per visit) is not.',
            'D2.2': 'The panel confirmation of Falcon at 1,471 WU stands only if the measured d_rel = d8(Falcon)/d8(ML-DSA-44) <= slack(1471) = 1.00206 (D1.4 on the F1-1 formula).',
            'D2.3': 'If breached, candidate C_D2 = smallest C with floor(4e6/C) * (1 + 1.5*delta_arch) * d_rel <= 1.2*H, raise-only. Adoption needs a D1-compliant rerun of the native panel by Benchmarker or Red-Team; this draft changes no price.',
            'D2.4': 'ML-DSA-44 is the normalization reference, so its own d cancels (D1 L3); SLH-DSA-128s d_rel is reported for the next SLH re-check.',
            'D2.5': '0 consensus bytes. Z9 intake freeze, F10 rows and 395,009 WU cap unchanged.',
        },
        'scope': 'One pinned core, one host, stock liboqs C verifier through a native C++17 harness. Synthetic random 32-byte messages; no adversarially ground fixtures. H = 2306 and delta_arch = 1.042% are taken as archived constants.',
        'veto_effect': 'Does not lift R6.5. If the token is D2_BANK8_FALCON_BREACH, the frozen Falcon charge needs a D1-compliant rerun before v1.4 can cite it.',
        'checks': CHECKS,
        'checks_passed': sum(1 for v in CHECKS.values() if v),
        'checks_total': len(CHECKS),
        'failures': FAILS,
        'token': token if not FAILS else 'D2_GATE_FAILED',
        'runtime_s': round(time.time() - t_start, 2),
    })
    print(json.dumps(rep, indent=1, default=str))
    if FAILS:
        print('FAIL: SIT-BIP-0002 R6.5-D2 | %s' % ','.join(FAILS))
        return 1
    print('PASS: SIT-BIP-0002 R6.5-D2 | %s | d8 F=%.4f ML=%.4f SLH=%.4f | Falcon d_rel=%.4f slack=%.5f | C_D2=%d | %d/%d checks' % (
        token, d8[F], d8[ML], d8[SLH], falcon['d_rel_falcon_over_mldsa'], falcon['slack_at_1471'],
        falcon['C_D2_smallest_bound_holding'], len(CHECKS), len(CHECKS)))
    return 0


if __name__ == '__main__':
    sys.exit(main())

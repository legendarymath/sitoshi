#!/usr/bin/env python3
'''RT-D2.1: block-scale distinct-fixture re-check of the SIT-BIP-0002 Falcon charge.

D2 (T2500, specs/drafts/sit_bip_0002_r6_5_d2_bank8_panel_recheck.py) showed the archived panel
calibrated Falcon on an 8-fixture bank and measured a 64-distinct-tuple layout, giving
d_rel = 1.0935 and C_D2 = 1,606 WU. An adversarial block at the frozen 1,471 WU holds
floor(4e6/1471) = 2,719 key-reference Falcon checks, all with distinct signatures (BIP-341 sighash
commits each input's outpoint). 2,719 x (32 + 666) B ~= 1.9 MB of records, far beyond the 64-slot
working set D2 timed. This gate times, on one pinned core with one native liboqs verifier:
  bank8      : 8 tuples cycled over N checks (archived panel shape)
  distinct64 : 64 distinct tuples cycled over N checks (D2's compliant shape)
  blockN     : N distinct tuples over K = 64 keys, records contiguous in block order
Keys are resolved by reference (one buffer per key), as for key-omitting checks.
d = layout / bank8 (median paired ratio); d_rel = d(Falcon)/d(ML-DSA-44) at the same N.
C = smallest C with floor(4e6/C) * (1 + 1.5*delta_arch) * d_rel <= 1.2*H (D2.3 formula), raise-only.
0 consensus bytes. Exit 0 iff all integrity checks pass; the token carries the verdict.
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
C_D2 = 1606
DELTA_ARCH = Fr(1042, 100000)
HEAD = 1 + Fr(3, 2) * DELTA_ARCH
N_BLOCK = BLOCK // C_FALCON  # 2719
K_KEYS = 64
ROUNDS = 11
LAYOUTS = ('bank8', 'distinct64', 'blockN')
SCHEMES = ('Falcon-padded-512', 'ML-DSA-44')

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
static void require(bool ok, const char *why) { if (!ok) throw std::runtime_error(why); }
static uint64_t cpu_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "clock");
    return uint64_t(t.tv_sec) * 1000000000ULL + uint64_t(t.tv_nsec);
}
struct Rec { size_t off; size_t siglen; int k; };
struct Layout { Bytes arena; std::vector<Rec> recs; };

int main(int argc, char **argv) {
    try {
        require(argc == 6, "usage: scheme cpu N K rounds");
        const std::string name = argv[1];
        const int cpu = std::stoi(argv[2]), N = std::stoi(argv[3]), K = std::stoi(argv[4]), rounds = std::stoi(argv[5]);
        require(K >= 8 && N >= 64, "sizes");
        const int M = (N + K - 1) / K;
        require(M >= 8, "M");
        OQS_init();
        OQS_SIG *ctx = OQS_SIG_new(name.c_str());
        require(ctx != nullptr, "mechanism");
        std::vector<Bytes> pks(K);
        std::vector<std::vector<Bytes>> msgs(K, std::vector<Bytes>(M)), sigs(K, std::vector<Bytes>(M));
        std::vector<int> made(K, 0);
        unsigned T = std::thread::hardware_concurrency();
        if (T == 0) T = 4;
        if (T > 32) T = 32;
        if ((int)T > K) T = K;
        std::vector<std::thread> th;
        for (unsigned t = 0; t < T; ++t) th.emplace_back([&, t] {
            OQS_SIG *c = OQS_SIG_new(name.c_str());
            if (!c) return;
            Bytes sk(c->length_secret_key);
            for (int k = (int)t; k < K; k += (int)T) {
                pks[k].resize(c->length_public_key);
                bool ok = OQS_SIG_keypair(c, pks[k].data(), sk.data()) == OQS_SUCCESS;
                for (int j = 0; ok && j < M; ++j) {
                    Bytes m(32);
                    OQS_randombytes(m.data(), m.size());
                    uint32_t idx = uint32_t(k * M + j);
                    m[0] = idx & 255; m[1] = (idx >> 8) & 255; m[2] = (idx >> 16) & 255; m[3] = (idx >> 24) & 255;
                    Bytes s(c->length_signature);
                    size_t n = s.size();
                    ok = OQS_SIG_sign(c, s.data(), &n, m.data(), m.size(), sk.data()) == OQS_SUCCESS && n > 0 && n <= s.size();
                    s.resize(n);
                    msgs[k][j] = m;
                    sigs[k][j] = s;
                }
                OQS_MEM_cleanse(sk.data(), sk.size());
                made[k] = ok ? 1 : 0;
            }
            OQS_SIG_free(c);
        });
        for (auto &x : th) x.join();
        for (int k = 0; k < K; ++k) require(made[k] == 1, "keygen/sign");

        auto build = [&](const std::vector<std::pair<int,int>> &kj) {
            Layout L;
            for (auto &p : kj) {
                const Bytes &m = msgs[p.first][p.second], &s = sigs[p.first][p.second];
                Rec r{L.arena.size(), s.size(), p.first};
                L.arena.insert(L.arena.end(), m.begin(), m.end());
                L.arena.insert(L.arena.end(), s.begin(), s.end());
                L.recs.push_back(r);
            }
            return L;
        };
        std::vector<std::pair<int,int>> b8, d64, bn;
        for (int k = 0; k < 8; ++k) b8.push_back({k, 0});
        for (int i = 0; i < 64; ++i) d64.push_back({i % 8, i / 8});
        for (int i = 0; i < N; ++i) bn.push_back({i % K, i / K});
        Layout L[3] = {build(b8), build(d64), build(bn)};

        auto vf = [&](const Layout &lay, const Rec &r) {
            return OQS_SIG_verify(ctx, lay.arena.data() + r.off, 32, lay.arena.data() + r.off + 32, r.siglen, pks[r.k].data()) == OQS_SUCCESS;
        };
        bool all_ok = true, neg_ok = true;
        std::set<Bytes> um, us;
        for (size_t i = 0; i < L[2].recs.size(); ++i) {
            const Rec &r = L[2].recs[i];
            all_ok = all_ok && vf(L[2], r);
            um.insert(Bytes(L[2].arena.begin() + r.off, L[2].arena.begin() + r.off + 32));
            us.insert(Bytes(L[2].arena.begin() + r.off + 32, L[2].arena.begin() + r.off + 32 + r.siglen));
            if (i < 64) {
                Bytes bad(L[2].arena.begin() + r.off, L[2].arena.begin() + r.off + 32);
                bad[5] ^= 1;
                neg_ok = neg_ok && OQS_SIG_verify(ctx, bad.data(), 32, L[2].arena.data() + r.off + 32, r.siglen, pks[r.k].data()) != OQS_SUCCESS;
                neg_ok = neg_ok && OQS_SIG_verify(ctx, L[2].arena.data() + r.off, 32, L[2].arena.data() + r.off + 32, r.siglen, pks[(r.k + 1) % K].data()) != OQS_SUCCESS;
            }
        }
        cpu_set_t set;
        CPU_ZERO(&set);
        CPU_SET(cpu, &set);
        require(sched_setaffinity(0, sizeof(set), &set) == 0, "pin");
        require(sched_getcpu() == cpu, "pin check");
        std::cout << "META," << OQS_version() << "," << pks[0].size() << "," << sigs[0][0].size() << ","
                  << um.size() << "," << us.size() << "," << (all_ok ? 1 : 0) << "," << (neg_ok ? 1 : 0) << ","
                  << L[2].arena.size() << std::endl;
        auto visit = [&](const Layout &lay, int &ok) {
            ok = 0;
            const size_t sz = lay.recs.size();
            const uint64_t t0 = cpu_ns();
            for (int i = 0; i < N; ++i) ok += vf(lay, lay.recs[size_t(i) % sz]);
            return cpu_ns() - t0;
        };
        int ok = 0;
        for (int w = 0; w < 3; ++w) visit(L[w], ok);
        for (int r = 0; r < rounds; ++r) {
            for (int s = 0; s < 3; ++s) {
                const int w = (r % 2 == 0) ? (r + s) % 3 : (r + 2 - s) % 3;
                const uint64_t ns = visit(L[w], ok);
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


def price(f, start=1000):
    c = start
    while (BLOCK // c) * f > LIMIT:
        c += 1
    return c


def rv(fr):
    return z3.RealVal('%d/%d' % (fr.numerator, fr.denominator))


def z3_price(c, f):
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n >= 0, n * c <= BLOCK, z3.ToReal(n) * rv(f) > rv(LIMIT))
    s2 = z3.Solver()
    s2.add(n >= 0, n * (c - 1) <= BLOCK, z3.ToReal(n) * rv(f) > rv(LIMIT))
    return {'violation_at_C': str(s.check()), 'violation_at_C_minus_1': str(s2.check())}


def pick_cpu():
    try:
        cpus = sorted(os.sched_getaffinity(0))
        return cpus[(len(cpus) * 3) // 4]
    except Exception:
        return 0


def main():
    t0 = time.time()
    rep = {'gate': 'RT-D2.1 block-scale distinct-fixture Falcon re-check', 'N_block': N_BLOCK, 'K_keys': K_KEYS}
    cpu = pick_cpu()
    res = {}
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = Path(tmp) / 'rtd21.cpp', Path(tmp) / 'rtd21'
        src.write_text(NATIVE)
        b = subprocess.run(['g++', '-std=c++17', '-O2', '-pthread', str(src), '-loqs', '-o', str(exe)],
                           capture_output=True, text=True, timeout=180)
        if not ck('native_compiles', b.returncode == 0, b.stderr[-300:]):
            rep.update({'checks': CHECKS, 'failures': FAILS, 'token': 'RTD21_GATE_FAILED'})
            print(json.dumps(rep, indent=1))
            print('FAIL: RT-D2.1 | compile')
            return 1
        for name in SCHEMES:
            p = subprocess.run([str(exe), name, str(cpu), str(N_BLOCK), str(K_KEYS), str(ROUNDS)],
                               capture_output=True, text=True, timeout=600)
            if not ck('run_' + name, p.returncode == 0, p.stderr[-300:]):
                continue
            meta, rows = None, []
            for line in p.stdout.splitlines():
                f = line.strip().split(',')
                if f[0] == 'META':
                    meta = f
                elif f[0] == 'R':
                    rows.append((int(f[1]), int(f[2]), int(f[3]), int(f[4])))
            ck('meta_' + name, meta is not None and int(meta[4]) == N_BLOCK and int(meta[5]) == N_BLOCK
               and meta[6] == '1' and meta[7] == '1', meta)
            ck('visits_' + name, len(rows) == 3 * ROUNDS and all(ok == N_BLOCK and ns > 0 for _, _, ns, ok in rows))
            per = {r: {} for r in range(ROUNDS)}
            for r, w, ns, ok in rows:
                per[r][w] = max(ns, 1)
            if not all(len(per[r]) == 3 for r in range(ROUNDS)):
                ck('full_rounds_' + name, False)
                continue
            r64 = [Fr(per[r][1], per[r][0]) for r in range(ROUNDS)]
            rN = [Fr(per[r][2], per[r][0]) for r in range(ROUNDS)]
            rN64 = [Fr(per[r][2], per[r][1]) for r in range(ROUNDS)]
            res[name] = {'d64': median(r64), 'dN': median(rN), 'dN_lo': min(rN), 'dN_hi': max(rN), 'dN_over_d64': median(rN64)}
            rep.setdefault('schemes', {})[name] = {
                'liboqs': meta[1] if meta else None,
                'pk_B': int(meta[2]) if meta else None, 'sig_B': int(meta[3]) if meta else None,
                'blockN_record_bytes': int(meta[8]) if meta else None,
                'median_ns_per_verify': {LAYOUTS[w]: median([per[r][w] for r in range(ROUNDS)]) / N_BLOCK for w in range(3)},
                'd64_distinct64_over_bank8': round(float(res[name]['d64']), 5),
                'dN_blockN_over_bank8': round(float(res[name]['dN']), 5),
                'dN_over_d64': round(float(res[name]['dN_over_d64']), 5),
                'dN_round_ratios': [round(float(x), 5) for x in rN],
            }
    slack = LIMIT / ((BLOCK // C_FALCON) * HEAD)
    ck('f1_1_formula_reproduces_1468', price(HEAD) == C_F1, price(HEAD))
    ck('slack_1471_is_1_00206', round(float(slack), 5) == 1.00206, float(slack))
    ck('N_block_is_2719', N_BLOCK == 2719)
    F, ML = SCHEMES
    token, verdict = 'RTD21_INCOMPLETE', {}
    if F in res and ML in res:
        drel64 = res[F]['d64'] / res[ML]['d64']
        drelN = res[F]['dN'] / res[ML]['dN']
        drelN_hi = res[F]['dN_hi'] / res[ML]['dN_lo']
        drelN_lo = res[F]['dN_lo'] / res[ML]['dN_hi']
        c64, cN = price(HEAD * drel64), price(HEAD * drelN)
        cN_hi, cN_lo = price(HEAD * drelN_hi), price(HEAD * drelN_lo)
        if cN > 1000:
            zm = z3_price(cN, HEAD * drelN)
            ck('z3_blockN_price_holds_unsat', zm['violation_at_C'] == 'unsat', zm)
            ck('z3_blockN_price_minimal_sat', zm['violation_at_C_minus_1'] == 'sat', zm)
        else:
            zm = {'note': 'price floor 1000 reached; minimality not applicable'}
        if cN > max(C_D2, c64):
            token = 'RTD21_BLOCK_SCALE_EXCEEDS_D2'
        elif cN > C_FALCON:
            token = 'RTD21_1471_BREACH_CONFIRMED_D2_SUFFICIENT'
        else:
            token = 'RTD21_NO_BREACH_AT_BLOCK_SCALE'
        verdict = {
            'd_rel_distinct64': round(float(drel64), 5),
            'd_rel_blockN': round(float(drelN), 5),
            'd_rel_blockN_round_envelope': [round(float(drelN_lo), 5), round(float(drelN_hi), 5)],
            'C_distinct64': c64,
            'C_blockN': cN,
            'C_blockN_envelope': [cN_lo, cN_hi],
            'C_D2_reference': C_D2,
            'raise_only_candidate': max(C_FALCON, cN),
            'ratio_at_1471_blockN': round(float((BLOCK // C_FALCON) * HEAD * drelN / H_REF), 5),
            'slack_at_1471': round(float(slack), 5),
            'z3': zm,
        }
    rep.update({
        'pinned_core': cpu,
        'verdict': verdict,
        'demands': {
            'RT-D2.1a': 'The Falcon price must be confirmed on a layout of floor(4e6/C) distinct key-reference checks in block order, not a 64-slot loop, because the 1.2x bound is a full-block property.',
            'RT-D2.1b': 'Raise-only: adopt max(1471, C_blockN) unless a D1-compliant full-block panel shows lower.',
            'RT-D2.1c': 'FE-1 (0xc4, 1,641 WU) inherits the Falcon calibration and needs the same re-check.',
        },
        'scope': 'One pinned core, one host, stock liboqs C verifier via native C++17. Random distinct messages, keys by reference, contiguous records; no cache flush between visits, no adversarially ground signatures. H = 2306 and delta_arch = 1.042% are archived constants. 0 consensus bytes.',
        'veto_effect': 'R6.5 veto stands: physical cross-CPU reports remain open, and the Falcon charge must clear the block-scale distinct panel.',
        'checks': CHECKS,
        'checks_passed': sum(1 for v in CHECKS.values() if v),
        'checks_total': len(CHECKS),
        'failures': FAILS,
        'token': token if not FAILS else 'RTD21_GATE_FAILED',
        'runtime_s': round(time.time() - t0, 2),
    })
    print(json.dumps(rep, indent=1, default=str))
    if FAILS:
        print('FAIL: RT-D2.1 | %s' % ','.join(FAILS))
        return 1
    print('PASS: RT-D2.1 | %s | d_rel64=%.4f d_relN=%.4f | C64=%d CN=%d (env %d..%d) vs D2 1606 | %d/%d checks' % (
        token, verdict['d_rel_distinct64'], verdict['d_rel_blockN'], verdict['C_distinct64'], verdict['C_blockN'],
        verdict['C_blockN_envelope'][0], verdict['C_blockN_envelope'][1], len(CHECKS), len(CHECKS)))
    return 0


if __name__ == '__main__':
    sys.exit(main())

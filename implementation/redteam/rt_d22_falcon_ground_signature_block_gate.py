#!/usr/bin/env python3
'''RT-D2.2: signature-grinding attack on the block-scale Falcon re-price (D2 / D3 / RT-D2.1).

RT-D2.1 (T2505) timed 2,719 distinct Falcon key-reference checks with RANDOM signatures and got
C_blockN = 1,595 WU; D3 (T2504) set C_D3 = 1,608 WU from 64-slot loops on 3 cores. Neither panel lets the
attacker choose signatures. Falcon signing is randomized (40-byte salt r), so a block producer can re-sign
each sighash G times and keep the slowest-verifying signature: HashToPoint rejection sampling
(SHAKE256(r||m), 16-bit reads accepted iff < 61445) and the Golomb-Rice decode of s2 both depend on r.
This gate grinds G = 32 signatures per check by timing (min of 3 verifies, slowest kept), a lower bound on
an exact-count grinder, and times on one pinned core:
  bank8  : 8 tuples cycled over N checks (archived panel shape)
  blockN : N distinct random signatures, K = 64 keys by reference, contiguous block order
  blockG : the same N (key, message) pairs with ground signatures
The 1.2x honest reference keeps ML-DSA-44 RANDOM (blockN); ML-DSA self-grinding is reported only.
d_rel_G = d_G(Falcon) / d_N(ML-DSA-44); C = smallest C with floor(4e6/C)*(1+1.5*delta_arch)*d_rel <= 1.2*H.
Exit 0 iff all integrity checks pass; the token carries the verdict. 0 consensus bytes.
'''
import hashlib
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
C_D3 = 1608
C_RTD21 = 1595
C_FE = 1641
DELTA_ARCH = Fr(1042, 100000)
HEAD = 1 + Fr(3, 2) * DELTA_ARCH
N_BLOCK = BLOCK // C_FALCON  # 2719
K_KEYS = 64
ROUNDS = 11
GRIND = 32
LAYOUTS = ('bank8', 'blockN', 'blockG')
SCHEMES = ('Falcon-padded-512', 'ML-DSA-44')

NATIVE = r'''
#include <oqs/oqs.h>
#include <sched.h>
#include <time.h>
#include <atomic>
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
static std::string hex(const uint8_t *p, size_t n) {
    static const char *d = "0123456789abcdef";
    std::string s;
    for (size_t i = 0; i < n; ++i) { s.push_back(d[p[i] >> 4]); s.push_back(d[p[i] & 15]); }
    return s;
}
static size_t lastnz(const Bytes &s) { size_t n = s.size(); while (n > 0 && s[n - 1] == 0) --n; return n; }
struct Rec { size_t off; size_t siglen; int k; };
struct Layout { Bytes arena; std::vector<Rec> recs; };

int main(int argc, char **argv) {
    try {
        require(argc == 7, "usage: scheme cpu N K rounds G");
        const std::string name = argv[1];
        const int cpu = std::stoi(argv[2]), N = std::stoi(argv[3]), K = std::stoi(argv[4]);
        const int rounds = std::stoi(argv[5]), G = std::stoi(argv[6]);
        require(K >= 8 && N >= 64 && G >= 1, "sizes");
        OQS_init();
        OQS_SIG *ctx = OQS_SIG_new(name.c_str());
        require(ctx != nullptr, "mechanism");
        const bool falcon = name.find("Falcon") != std::string::npos;
        unsigned T = std::thread::hardware_concurrency();
        if (T == 0) T = 4;
        if (T > 32) T = 32;
        std::vector<Bytes> pks(K), sks(K);
        std::atomic<int> bad{0};
        {
            std::vector<std::thread> th;
            for (unsigned t = 0; t < T; ++t) th.emplace_back([&, t] {
                OQS_SIG *c = OQS_SIG_new(name.c_str());
                if (!c) { bad++; return; }
                for (int k = (int)t; k < K; k += (int)T) {
                    pks[k].resize(c->length_public_key);
                    sks[k].resize(c->length_secret_key);
                    if (OQS_SIG_keypair(c, pks[k].data(), sks[k].data()) != OQS_SUCCESS) bad++;
                }
                OQS_SIG_free(c);
            });
            for (auto &x : th) x.join();
        }
        require(bad.load() == 0, "keygen");
        std::vector<Bytes> msg(N), sigR(N), sigG(N);
        std::vector<uint64_t> costR(N, 0), costG(N, 0);
        std::vector<int> pick(N, 0);
        {
            std::vector<std::thread> th;
            for (unsigned t = 0; t < T; ++t) th.emplace_back([&, t] {
                OQS_SIG *c = OQS_SIG_new(name.c_str());
                if (!c) { bad++; return; }
                for (int i = (int)t; i < N; i += (int)T) {
                    const int k = i % K;
                    Bytes m(32);
                    OQS_randombytes(m.data(), m.size());
                    m[0] = i & 255; m[1] = (i >> 8) & 255; m[2] = (i >> 16) & 255; m[3] = (i >> 24) & 255;
                    msg[i] = m;
                    uint64_t best = 0;
                    for (int g = 0; g < G; ++g) {
                        Bytes s(c->length_signature);
                        size_t n = s.size();
                        if (OQS_SIG_sign(c, s.data(), &n, m.data(), m.size(), sks[k].data()) != OQS_SUCCESS || n == 0 || n > s.size()) { bad++; break; }
                        s.resize(n);
                        uint64_t mn = UINT64_MAX;
                        for (int r = 0; r < 3; ++r) {
                            const uint64_t t0 = cpu_ns();
                            const bool ok = OQS_SIG_verify(c, m.data(), m.size(), s.data(), s.size(), pks[k].data()) == OQS_SUCCESS;
                            const uint64_t dt = cpu_ns() - t0;
                            if (!ok) bad++;
                            if (dt < mn) mn = dt;
                        }
                        if (g == 0) { sigR[i] = s; costR[i] = mn; }
                        if (g == 0 || mn > best) { best = mn; sigG[i] = s; costG[i] = mn; pick[i] = g; }
                    }
                }
                OQS_SIG_free(c);
            });
            for (auto &x : th) x.join();
        }
        require(bad.load() == 0, "sign/grind");
        for (int k = 0; k < K; ++k) OQS_MEM_cleanse(sks[k].data(), sks[k].size());

        auto build = [&](const std::vector<int> &idx, const std::vector<Bytes> &sigs) {
            Layout L;
            for (int i : idx) {
                Rec r{L.arena.size(), sigs[i].size(), i % K};
                L.arena.insert(L.arena.end(), msg[i].begin(), msg[i].end());
                L.arena.insert(L.arena.end(), sigs[i].begin(), sigs[i].end());
                L.recs.push_back(r);
            }
            return L;
        };
        std::vector<int> b8, all;
        for (int i = 0; i < 8; ++i) b8.push_back(i);
        for (int i = 0; i < N; ++i) all.push_back(i);
        Layout L[3] = {build(b8, sigR), build(all, sigR), build(all, sigG)};
        auto vf = [&](const Layout &lay, const Rec &r) {
            return OQS_SIG_verify(ctx, lay.arena.data() + r.off, 32, lay.arena.data() + r.off + 32, r.siglen, pks[r.k].data()) == OQS_SUCCESS;
        };
        bool all_ok = true, neg_ok = true;
        std::set<Bytes> um, usR, usG;
        int same = 0;
        uint64_t sR = 0, sG = 0;
        for (int i = 0; i < N; ++i) {
            all_ok = all_ok && vf(L[1], L[1].recs[i]) && vf(L[2], L[2].recs[i]);
            um.insert(msg[i]); usR.insert(sigR[i]); usG.insert(sigG[i]);
            same += (sigR[i] == sigG[i]) ? 1 : 0;
            sR += costR[i]; sG += costG[i];
            if (i < 64) {
                Bytes badm = msg[i];
                badm[5] ^= 1;
                neg_ok = neg_ok && OQS_SIG_verify(ctx, badm.data(), 32, sigG[i].data(), sigG[i].size(), pks[i % K].data()) != OQS_SUCCESS;
                neg_ok = neg_ok && OQS_SIG_verify(ctx, msg[i].data(), 32, sigG[i].data(), sigG[i].size(), pks[(i + 1) % K].data()) != OQS_SUCCESS;
            }
        }
        cpu_set_t set;
        CPU_ZERO(&set);
        CPU_SET(cpu, &set);
        require(sched_setaffinity(0, sizeof(set), &set) == 0, "pin");
        require(sched_getcpu() == cpu, "pin check");
        std::cout << "META," << OQS_version() << "," << pks[0].size() << "," << sigR[0].size() << ","
                  << um.size() << "," << usR.size() << "," << usG.size() << "," << (all_ok ? 1 : 0) << ","
                  << (neg_ok ? 1 : 0) << "," << same << "," << sR << "," << sG << "," << int(sigR[0][0]) << std::endl;
        if (falcon && sigR[0].size() > 41) {
            for (int i = 0; i < N; ++i)
                std::cout << "P," << i << "," << hex(msg[i].data(), 32) << "," << hex(sigR[i].data() + 1, 40) << ","
                          << hex(sigG[i].data() + 1, 40) << "," << lastnz(sigR[i]) << "," << lastnz(sigG[i]) << "," << pick[i] << std::endl;
        }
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


def h2p_reads(nonce, msg):
    '''Falcon HashToPoint (vartime): count 16-bit SHAKE256 reads until 512 values < 61445 are accepted.'''
    length = 2048
    while True:
        d = hashlib.shake_256(nonce + msg).digest(length)
        reads, acc = 0, 0
        for p in range(0, length, 2):
            reads += 1
            if ((d[p] << 8) | d[p + 1]) < 61445:
                acc += 1
                if acc == 512:
                    return reads
        length *= 2


def main():
    t0 = time.time()
    rep = {'gate': 'RT-D2.2 ground-signature block-scale Falcon re-check', 'N_block': N_BLOCK,
           'K_keys': K_KEYS, 'grind_candidates': GRIND}
    cpu = pick_cpu()
    res, proxy = {}, {}
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = Path(tmp) / 'rtd22.cpp', Path(tmp) / 'rtd22'
        src.write_text(NATIVE)
        b = subprocess.run(['g++', '-std=c++17', '-O2', '-pthread', str(src), '-loqs', '-o', str(exe)],
                           capture_output=True, text=True, timeout=180)
        if not ck('native_compiles', b.returncode == 0, b.stderr[-300:]):
            rep.update({'checks': CHECKS, 'failures': FAILS, 'token': 'RTD22_GATE_FAILED'})
            print(json.dumps(rep, indent=1))
            print('FAIL: RT-D2.2 | compile')
            return 1
        for name in SCHEMES:
            p = subprocess.run([str(exe), name, str(cpu), str(N_BLOCK), str(K_KEYS), str(ROUNDS), str(GRIND)],
                               capture_output=True, text=True, timeout=900)
            if not ck('run_' + name, p.returncode == 0, p.stderr[-300:]):
                continue
            meta, rows, plines = None, [], []
            for line in p.stdout.splitlines():
                f = line.strip().split(',')
                if f[0] == 'META':
                    meta = f
                elif f[0] == 'R':
                    rows.append((int(f[1]), int(f[2]), int(f[3]), int(f[4])))
                elif f[0] == 'P':
                    plines.append(f)
            ok_meta = (meta is not None and len(meta) >= 13 and int(meta[4]) == N_BLOCK and int(meta[5]) == N_BLOCK
                       and int(meta[6]) == N_BLOCK and meta[7] == '1' and meta[8] == '1')
            ck('meta_' + name, ok_meta, meta)
            ck('visits_' + name, len(rows) == 3 * ROUNDS and all(ok == N_BLOCK and ns > 0 for _, _, ns, ok in rows))
            per = {r: {} for r in range(ROUNDS)}
            for r, w, ns, ok in rows:
                if r in per:
                    per[r][w] = max(ns, 1)
            if not all(len(per[r]) == 3 for r in range(ROUNDS)):
                ck('full_rounds_' + name, False)
                continue
            rN = [Fr(per[r][1], per[r][0]) for r in range(ROUNDS)]
            rG = [Fr(per[r][2], per[r][0]) for r in range(ROUNDS)]
            rGN = [Fr(per[r][2], per[r][1]) for r in range(ROUNDS)]
            res[name] = {'dN': median(rN), 'dG': median(rG), 'dN_lo': min(rN), 'dN_hi': max(rN),
                         'dG_lo': min(rG), 'dG_hi': max(rG), 'gain': median(rGN)}
            sch = {
                'median_ns_per_verify': {LAYOUTS[w]: median([per[r][w] for r in range(ROUNDS)]) / N_BLOCK for w in range(3)},
                'dN_blockN_over_bank8': round(float(res[name]['dN']), 5),
                'dG_blockG_over_bank8': round(float(res[name]['dG']), 5),
                'grind_gain_blockG_over_blockN': round(float(res[name]['gain']), 5),
                'gain_round_ratios': [round(float(x), 5) for x in rGN],
            }
            if ok_meta:
                sch.update({'liboqs': meta[1], 'pk_B': int(meta[2]), 'sig_B': int(meta[3]),
                            'ground_equals_first_candidate': int(meta[9]),
                            'grind_phase_cost_ratio_selected_over_first': round(int(meta[11]) / max(1, int(meta[10])), 5),
                            'sig_header_byte': int(meta[12])})
            if name.startswith('Falcon') and ok_meta:
                if int(meta[12]) == 0x39:
                    if ck('falcon_proxy_lines', len(plines) == N_BLOCK, len(plines)):
                        hr, hg, lr, lg = [], [], [], []
                        for f in plines:
                            m = bytes.fromhex(f[2])
                            hr.append(h2p_reads(bytes.fromhex(f[3]), m))
                            hg.append(h2p_reads(bytes.fromhex(f[4]), m))
                            lr.append(int(f[5]))
                            lg.append(int(f[6]))
                        ck('falcon_h2p_reads_ge_512', min(hr + hg) >= 512, min(hr + hg))
                        proxy = {'h2p_reads_mean_random': round(sum(hr) / len(hr), 2),
                                 'h2p_reads_mean_ground': round(sum(hg) / len(hg), 2),
                                 'h2p_reads_max_random': max(hr), 'h2p_reads_max_ground': max(hg),
                                 'compressed_len_mean_random': round(sum(lr) / len(lr), 2),
                                 'compressed_len_mean_ground': round(sum(lg) / len(lg), 2)}
                else:
                    proxy = {'note': 'header byte is not 0x39; HashToPoint proxy skipped'}
            rep.setdefault('schemes', {})[name] = sch
    slack = LIMIT / ((BLOCK // C_FALCON) * HEAD)
    ck('f1_1_formula_reproduces_1468', price(HEAD) == C_F1, price(HEAD))
    ck('slack_1471_is_1_00206', round(float(slack), 5) == 1.00206, float(slack))
    ck('N_block_is_2719', N_BLOCK == 2719)
    F, ML = SCHEMES
    token, verdict = 'RTD22_INCOMPLETE', {}
    if F in res and ML in res:
        drelN = res[F]['dN'] / res[ML]['dN']
        drelG = res[F]['dG'] / res[ML]['dN']
        drelG_hi = res[F]['dG_hi'] / res[ML]['dN_lo']
        drelG_lo = res[F]['dG_lo'] / res[ML]['dN_hi']
        cN, cG = price(HEAD * drelN), price(HEAD * drelG)
        cG_lo, cG_hi = price(HEAD * drelG_lo), price(HEAD * drelG_hi)
        if cG > 1000:
            zm = z3_price(cG, HEAD * drelG)
            ck('z3_blockG_price_holds_unsat', zm['violation_at_C'] == 'unsat', zm)
            ck('z3_blockG_price_minimal_sat', zm['violation_at_C_minus_1'] == 'sat', zm)
        else:
            zm = {'note': 'price floor 1000 reached; minimality not applicable'}
        if cG > C_D3:
            token = 'RTD22_GROUND_BLOCK_EXCEEDS_D3'
        elif cG > C_FALCON:
            token = 'RTD22_D3_HOLDS_UNDER_GRINDING'
        else:
            token = 'RTD22_NO_BREACH_UNDER_GRINDING'
        verdict = {
            'd_rel_blockN_random': round(float(drelN), 5),
            'd_rel_blockG_ground': round(float(drelG), 5),
            'd_rel_blockG_round_envelope': [round(float(drelG_lo), 5), round(float(drelG_hi), 5)],
            'falcon_grind_gain_blockG_over_blockN': round(float(res[F]['gain']), 5),
            'ml_dsa_self_grind_gain_info': round(float(res[ML]['gain']), 5),
            'C_blockN_random': cN,
            'C_blockG_ground': cG,
            'C_blockG_envelope': [cG_lo, cG_hi],
            'C_D3_reference': C_D3,
            'C_RTD21_reference': C_RTD21,
            'raise_only_candidate': max(C_FALCON, C_D3, cG),
            'ratio_at_1471_ground': round(float((BLOCK // C_FALCON) * HEAD * drelG / H_REF), 5),
            'fe1_proportional_info_only': -(-C_FE * cG // C_FALCON),
            'falcon_mechanism_proxies': proxy,
            'z3': zm,
        }
    rep.update({
        'pinned_core': cpu,
        'verdict': verdict,
        'demands': {
            'RT-D2.2a': 'Any panel that confirms a Falcon price must include signer-ground signatures (>= 32 re-signs per check, slowest kept), because the block producer chooses the salt r.',
            'RT-D2.2b': 'Raise-only: adopt max(1471, C_D3, C_blockG) on a full block of floor(4e6/C) distinct key-reference checks.',
            'RT-D2.2c': 'FE-1 (0xc4, 1,641 WU) shares HashToPoint and s2 decode; it needs its own ground block panel. The proportional figure is informational only.',
            'RT-D2.2d': 'If the ML-DSA-44 self-grind gain exceeds 1.02, the ML-DSA charge needs the same ground-signature review.',
        },
        'scope': 'One pinned core, one host, stock liboqs C verifier via native C++17. Grinding by measured verify time (min of 3), a lower bound on an exact-count grinder. Random distinct messages, keys by reference, contiguous records; no cache flush between visits. H = 2306 and delta_arch = 1.042% are archived constants. 0 consensus bytes.',
        'veto_effect': 'R6.5 veto stands: physical cross-CPU reports remain open, and the Falcon charge must clear the ground-signature block panel.',
        'checks': CHECKS,
        'checks_passed': sum(1 for v in CHECKS.values() if v),
        'checks_total': len(CHECKS),
        'failures': FAILS,
        'token': token if not FAILS else 'RTD22_GATE_FAILED',
        'runtime_s': round(time.time() - t0, 2),
    })
    print(json.dumps(rep, indent=1, default=str))
    if FAILS or not verdict:
        print('FAIL: RT-D2.2 | %s' % ','.join(FAILS))
        return 1
    v = verdict
    print('PASS: RT-D2.2 | %s | d_relN=%.4f d_relG=%.4f gainF=%.4f gainML=%.4f | CN=%d CG=%d (env %d..%d) vs D3 1608 | %d/%d checks' % (
        token, v['d_rel_blockN_random'], v['d_rel_blockG_ground'], v['falcon_grind_gain_blockG_over_blockN'],
        v['ml_dsa_self_grind_gain_info'], v['C_blockN_random'], v['C_blockG_ground'], v['C_blockG_envelope'][0],
        v['C_blockG_envelope'][1], len(CHECKS), len(CHECKS)))
    return 0


if __name__ == '__main__':
    sys.exit(main())

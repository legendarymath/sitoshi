#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-D3: price Falcon from D1-compliant timings on three pinned cores.

D2 (T2500) found that the archived native panel cycles 8 fixtures over 64 checks, and that
64 distinct (key, message, signature) tuples cost Falcon-padded-512 d_rel = 1.0935x more than
that cycle relative to ML-DSA-44. The frozen 1,471 WU charge has slack 1.00206 under the F1-1
formula, so D2 produced a raise-only candidate of 1,606 WU from one core and one layout.

D3 turns that candidate into a price rule:
  * three pinned cores, each in its own process, so one noisy core cannot set the price alone
    and one quiet core cannot hide a slowdown;
  * two D1-compliant layouts: distinct64 (8 keys x 8 messages, D2's layout) and distinct64k
    (64 keys x 1 message, the shape of a block with no key references);
  * C_D3 = max over every (core, layout) cell of the smallest C with
    floor(4e6/C) * (1 + 1.5*delta_arch) * d_rel <= 1.2*H, never below 1,471 (raise-only).
The maximum, not the median, is used because the 1.2x bound must hold on every measured core.
0 new consensus bytes. Adopting C_D3 changes one charge constant and needs an independent rerun.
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
D2_D_REL = Fr(10935, 10000)
DELTA_ARCH = Fr(1042, 100000)
HEAD = 1 + Fr(3, 2) * DELTA_ARCH
FALCON, MLDSA = 'Falcon-padded-512', 'ML-DSA-44'
SCHEMES = [(FALCON, 32), (MLDSA, 32)]
ROUNDS = 11
LAYOUTS = ('bank8', 'distinct64', 'distinct64k')
DLAYS = ('distinct64', 'distinct64k')
SLOTS = 64
N_CORES = 3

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
        const int K = 64, B = 8, SLOTS = 64;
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
            const int M = (k < B) ? B : 1;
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

        std::vector<Item> bank8, d64, d64k;
        for (int k = 0; k < B; ++k) bank8.push_back({pks[k], msgs[k][0], sigs[k][0]});
        for (int i = 0; i < SLOTS; ++i) {
            const int k = i % B, j = i / B;
            d64.push_back({pks[k], msgs[k][j], sigs[k][j]});
            d64k.push_back({pks[i], msgs[i][0], sigs[i][0]});
        }
        auto vf = [&](const Bytes &sig, const Bytes &m, const Bytes &pk) {
            return OQS_SIG_verify(ctx, m.data(), m.size(), sig.data(), sig.size(), pk.data()) == OQS_SUCCESS;
        };
        bool all_ok = true, neg_ok = true;
        const std::vector<Item> *D[2] = {&d64, &d64k};
        int uniq[2][3];
        for (int q = 0; q < 2; ++q) {
            std::set<Bytes> um, us, up;
            for (int i = 0; i < SLOTS; ++i) {
                const Item &v = (*D[q])[i];
                um.insert(v.msg);
                us.insert(v.sig);
                up.insert(v.pk);
                if (!vf(v.sig, v.msg, v.pk)) all_ok = false;
                Bytes bad = v.msg;
                bad[0] ^= 1;
                if (vf(v.sig, bad, v.pk)) neg_ok = false;
                if (vf(v.sig, v.msg, pks[(i + 1) % K])) neg_ok = false;
            }
            uniq[q][0] = int(um.size());
            uniq[q][1] = int(us.size());
            uniq[q][2] = int(up.size());
        }

        cpu_set_t set;
        CPU_ZERO(&set);
        CPU_SET(cpu, &set);
        require(sched_setaffinity(0, sizeof(set), &set) == 0, "pin");
        require(sched_getcpu() == cpu, "pin check");
        std::cout << "META," << OQS_version() << "," << pks[0].size() << "," << sigs[0][0].size();
        for (int q = 0; q < 2; ++q)
            for (int z = 0; z < 3; ++z) std::cout << "," << uniq[q][z];
        std::cout << "," << (all_ok ? 1 : 0) << "," << (neg_ok ? 1 : 0) << std::endl;

        const std::vector<Item> *LAY[3] = {&bank8, &d64, &d64k};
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
        for (int w = 0; w < 3; ++w) visit(*LAY[w], ok);
        for (int r = 0; r < rounds; ++r) {
            for (int s = 0; s < 3; ++s) {
                const int w = (r % 2 == 0) ? (r + s) % 3 : (r + 2 - s) % 3;
                const uint64_t ns = visit(*LAY[w], ok);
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


def z3_holds(c, f):
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n >= 0, n * c <= BLOCK, z3.ToReal(n) * rv(f) > rv(LIMIT))
    return str(s.check())


def z3_price_lemmas(c, f):
    return {'violation_at_C': z3_holds(c, f), 'violation_at_C_minus_1': z3_holds(c - 1, f)}


def pick_cpus(n):
    try:
        cpus = sorted(os.sched_getaffinity(0))
    except Exception:
        cpus = [0]
    if len(cpus) <= n:
        return cpus
    idx = [len(cpus) * (i + 1) // (n + 1) for i in range(n)]
    return sorted(set(cpus[i] for i in idx))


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
    rep = {'draft': 'SIT-BIP-0002 R6.5-D3 (Falcon price from D1-compliant timings on three pinned cores)'}
    cpus = pick_cpus(N_CORES)
    try:
        avail = len(os.sched_getaffinity(0))
    except Exception:
        avail = 1
    d, out = {}, {}
    meta_ok = visits_ok = True
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / 'd3.cpp'
        exe = Path(tmp) / 'd3'
        src.write_text(NATIVE)
        b = subprocess.run(['g++', '-std=c++17', '-O2', '-pthread', str(src), '-loqs', '-o', str(exe)],
                           capture_output=True, text=True, timeout=180)
        if not ck('native_compiles', b.returncode == 0, b.stderr[-300:]):
            rep.update({'checks': CHECKS, 'failures': FAILS})
            print(json.dumps(rep, indent=1))
            print('FAIL: SIT-BIP-0002 R6.5-D3 | compile')
            return 1
        for cpu in cpus:
            for name, passes in SCHEMES:
                try:
                    meta, rows = run_scheme(exe, name, cpu, passes)
                except Exception as e:
                    ck('run_%s_cpu%d' % (name, cpu), False, repr(e))
                    continue
                ok_meta = (meta is not None and len(meta) >= 12
                           and [int(x) for x in meta[4:10]] == [64, 64, 8, 64, 64, 64]
                           and meta[10] == '1' and meta[11] == '1')
                meta_ok = meta_ok and ok_meta
                want = passes * SLOTS
                visits_ok = visits_ok and len(rows) == 3 * ROUNDS and all(ok == want and ns > 0 for _, _, ns, ok in rows)
                per = {r: {} for r in range(ROUNDS)}
                for r, w, ns, ok in rows:
                    if r in per:
                        per[r][w] = max(ns, 1)
                if not all(len(per[r]) == 3 for r in range(ROUNDS)):
                    visits_ok = False
                    continue
                r64 = [Fr(per[r][1], per[r][0]) for r in range(ROUNDS)]
                rk = [Fr(per[r][2], per[r][0]) for r in range(ROUNDS)]
                d[(cpu, name)] = {'distinct64': median(r64), 'distinct64k': median(rk)}
                out.setdefault(str(cpu), {})[name] = {
                    'liboqs': meta[1] if meta else None,
                    'pk_B': int(meta[2]) if meta else None,
                    'sig_B': int(meta[3]) if meta else None,
                    'checks_per_visit': want,
                    'median_ns_per_verify': {LAYOUTS[w]: median([per[r][w] for r in range(ROUNDS)]) / want for w in range(3)},
                    'd_distinct64_over_bank8': round(float(median(r64)), 5),
                    'd_distinct64k_over_bank8': round(float(median(rk)), 5),
                }

    cells = {}
    for cpu in cpus:
        if (cpu, FALCON) in d and (cpu, MLDSA) in d:
            for lay in DLAYS:
                d_rel = d[(cpu, FALCON)][lay] / d[(cpu, MLDSA)][lay]
                f = HEAD * d_rel
                cells[(cpu, lay)] = {'d_rel': d_rel, 'f': f, 'C': price(f)}

    ck('fixtures_distinct_verify_and_negatives', meta_ok)
    ck('every_timed_visit_verified_all_checks', visits_ok)
    need = min(N_CORES, avail)
    ck('all_cores_and_layouts_measured', len(cpus) >= need and len(cells) == 2 * len(cpus), (cpus, len(cells)))
    slack = LIMIT / (checks_at(C_FALCON) * HEAD)
    ck('f1_1_formula_reproduces_1468', price(HEAD) == C_F1, price(HEAD))
    ck('slack_1471_is_1_00206', round(float(slack), 5) == 1.00206, float(slack))
    ck('d2_candidate_1606_reproduces', price(HEAD * D2_D_REL) == C_D2, price(HEAD * D2_D_REL))

    token, falcon = 'D3_INCOMPLETE', {}
    if cells and len(cells) == 2 * len(cpus):
        arg = max(cells, key=lambda k: (cells[k]['C'], cells[k]['d_rel']))
        c_star = cells[arg]['C']
        c_d3 = max(C_FALCON, c_star)
        holds = {'cpu%d/%s' % k: z3_holds(c_d3, v['f']) for k, v in cells.items()}
        ck('z3_every_cell_holds_at_C_D3', all(x == 'unsat' for x in holds.values()), holds)
        zl = z3_price_lemmas(c_star, cells[arg]['f'])
        ck('z3_argmax_holds_at_C_star', zl['violation_at_C'] == 'unsat', zl)
        ck('z3_argmax_minimal_sat', zl['violation_at_C_minus_1'] == 'sat', zl)
        ck('raise_only', c_d3 >= C_FALCON, c_d3)
        dr = {lay: [cells[(c, lay)]['d_rel'] for c in cpus] for lay in DLAYS}
        spread = {lay: max(v) / min(v) for lay, v in dr.items()}
        key_effect = {str(c): round(float(d[(c, FALCON)]['distinct64k'] / d[(c, FALCON)]['distinct64']), 5) for c in cpus}
        med64 = median(dr['distinct64'])
        token = 'D3_FALCON_RAISE_CANDIDATE' if c_d3 > C_FALCON else 'D3_FALCON_1471_HOLDS'
        falcon = {
            'cells': {'cpu%d/%s' % k: {'d_rel': round(float(v['d_rel']), 5), 'C': v['C']} for k, v in cells.items()},
            'argmax_cell': 'cpu%d/%s' % arg,
            'C_star_smallest_bound_on_all_cells': c_star,
            'C_D3_raise_only': c_d3,
            'checks_per_block_at_C_D3': checks_at(c_d3),
            'worst_ratio_at_1471': round(float(max(checks_at(C_FALCON) * v['f'] for v in cells.values()) / H_REF), 5),
            'worst_ratio_at_C_D3': round(float(max(checks_at(c_d3) * v['f'] for v in cells.values()) / H_REF), 5),
            'median_distinct64_d_rel_vs_d2_1_0935': [round(float(med64), 5), round(float(med64 / D2_D_REL), 5)],
            'core_spread': {lay: round(float(s), 5) for lay, s in spread.items()},
            'core_spread_within_21_20': {lay: bool(20 * s < 21) for lay, s in spread.items()},
            'falcon_64_keys_over_8_keys': key_effect,
            'z3_cells_at_C_D3': holds,
            'z3_argmax': zl,
        }
    rep.update({
        'pinned_cores': cpus,
        'schemes': out,
        'falcon_price': falcon,
        'rules': {
            'D3.1': 'C_D3 = max over 3 pinned cores and layouts {distinct64: 8 keys x 8 messages, distinct64k: 64 keys x 1 message} of the smallest C with floor(4e6/C) * (1 + 1.5*delta_arch) * d_rel <= 1.2*H, d_rel = d(Falcon)/d(ML-DSA-44) against the archived bank8 cycle; never below 1,471 WU.',
            'D3.2': 'Maximum, not median: the 1.2x bound must hold on every measured core and layout.',
            'D3.3': 'Adoption as the Falcon row needs an independent D1-compliant rerun by Benchmarker or Red-Team; the adopted price is the maximum of both runs. v1.4 may not cite 1,471 WU as D1-compliant.',
            'D3.4': 'ML-DSA-44 is the normalization reference (D1 L3). SLH-DSA-128s stays unchanged: D2 measured d_rel 0.98588 < 1 and prices only rise.',
            'D3.5': 'FE-1 (0xc4, 1,641 WU) is coupled to the same Falcon timing family and must be re-derived under D1 once C_D3 is adopted. D1, D2 and D3 use 3 of the 6 turns Directive 9 allows; D4 must freeze.',
            'D3.6': '0 new consensus bytes; adopting C_D3 changes one charge constant. Z9 intake freeze and 395,009 WU cap unchanged.',
        },
        'scope': 'Stock liboqs C verifier through a native C++17 harness on one host. Each core runs in its own process and is timed in sequence. Random 32-byte messages; no adversarially ground fixtures. H = 2306 and delta_arch = 1.042% are archived constants.',
        'veto_effect': 'Does not lift R6.5. Answers D2 with a price rule over cores and key counts. Physical arm64/apple_m/riscv64 reports under Z9 remain the blocker.',
        'checks': CHECKS,
        'checks_passed': sum(1 for v in CHECKS.values() if v),
        'checks_total': len(CHECKS),
        'failures': FAILS,
        'token': token if not FAILS else 'D3_GATE_FAILED',
        'runtime_s': round(time.time() - t_start, 2),
    })
    print(json.dumps(rep, indent=1, default=str))
    if FAILS:
        print('FAIL: SIT-BIP-0002 R6.5-D3 | %s' % ','.join(FAILS))
        return 1
    print('PASS: SIT-BIP-0002 R6.5-D3 | %s | C_D3=%d argmax=%s | d_rel64 median=%.4f (D2 1.0935) | spread64=%.4f spread64k=%.4f | %d/%d checks' % (
        token, falcon['C_D3_raise_only'], falcon['argmax_cell'], falcon['median_distinct64_d_rel_vs_d2_1_0935'][0],
        falcon['core_spread']['distinct64'], falcon['core_spread']['distinct64k'], len(CHECKS), len(CHECKS)))
    return 0


if __name__ == '__main__':
    sys.exit(main())

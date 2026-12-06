#!/usr/bin/env python3
'''Red-Team R629-F7/F8/F9: audit Turn 1582's ML-DSA-44 key-reuse verifier against R6.29.

R6.29 charges a repeated ML-DSA-44 key reference 2,658 WU instead of 3,256 WU. The block
cap is normalized to stock liboqs verification, so 1,504 references at 2,658 WU stay inside
the R6.5 cap (1,228.5 stock verifies) only if one reference costs at most 0.8168 of a stock
OQS_SIG_verify. This audit compiles Turn 1582's C++ source unchanged inside a second harness
and measures on one pinned core:
  F7  reference cost of the reuse path against stock liboqs, not against its own scalar path;
  F8  the skippable share when expansion runs on a different Keccak than the verify it is
      divided by (Turn 1583 reported 1.79, which cannot be a share of one verify);
  F9  cache-cold references: 1,024 cached expansions (more than the 1,006 first-use
      disclosures of 3,973 WU that fit in one block) referenced in a shuffled order instead
      of seven consecutive references per key.
'''
import hashlib
import json
import math
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / 'implementation' / 'consensus' / 'mldsa44_transaction_expansion_replay.cpp'
BLOCK_WU = 4_000_000
STOCK_REF_WU = 3256
R629_REF_WU = 2658
DISCLOSURE_WU = 3973
SLOTS = 1024
ROUNDS = 8
MODES = ('stock', 'fresh', 'warm', 'cold', 'expand')
T1582_FULL_REF_OVER_STOCK = (2.10662447, 2.11198862)
T1583_SHARES = {'conservative': Fraction(17917, 10000), 'median': Fraction(17982, 10000)}
T1583_LINEAR_FLOOR_WU = -2577
T0 = time.time()

HARNESS = r'''
#include <oqs/oqs.h>
#include <openssl/evp.h>
#include <openssl/crypto.h>
#include <sched.h>
#include <sys/utsname.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
#define main turn1582_original_main
#include "@SRC@"
#undef main

namespace {
struct Cached { Matrix a; Parts p; };
constexpr int kSlots = @SLOTS@;
constexpr int kRounds = @ROUNDS@;
}

int main() try {
    int cpu = pin_cpu();
    OQS_init();
    SigHandle api(OQS_SIG_new("ML-DSA-44"), OQS_SIG_free);
    require(bool(api), "ML-DSA-44 unavailable");
    auto panel = fixtures(api.get());
    self_test(api.get(), panel);
    std::vector<Cached> slots(kSlots);
    for (int s = 0; s < kSlots; ++s) {
        expand_matrix(panel[s % groups].key, slots[s].a);
        expand_parts(panel[s % groups].key, slots[s].p);
    }
    int integrity = 0;
    for (int s = 0; s < kSlots; s += 37) {
        auto fresh = std::make_unique<Cached>();
        expand_matrix(panel[s % groups].key, fresh->a);
        expand_parts(panel[s % groups].key, fresh->p);
        require(fresh->a == slots[s].a && fresh->p.tr == slots[s].p.tr &&
                fresh->p.shifted_t1_ntt == slots[s].p.shifted_t1_ntt, "cached expansion differs");
        ++integrity;
    }
    std::vector<int> order(kSlots);
    std::iota(order.begin(), order.end(), 0);
    std::mt19937 rng(1582);
    std::shuffle(order.begin(), order.end(), rng);
    const double warm_refs = double(groups) * (spends - 1);
    const double cold_refs = double(kSlots) * (spends - 1);
    auto work = std::make_unique<Cached>();
    unsigned sink = 0;
    auto run = [&](int mode) -> double {
        Cached& c = *work;
        if (mode == 0) {
            uint64_t t0 = cpu_ns();
            for (int g = 0; g < groups; ++g) for (int j = 1; j < spends; ++j)
                require(stock(api.get(), panel[g].key, panel[g].msg[j], panel[g].sig[j]), "stock rejected");
            return double(cpu_ns() - t0) / warm_refs;
        }
        if (mode == 1) {
            uint64_t t0 = cpu_ns();
            for (int g = 0; g < groups; ++g) for (int j = 1; j < spends; ++j) {
                expand_matrix(panel[g].key, c.a); expand_parts(panel[g].key, c.p);
                require(verify_expanded(c.a, c.p, panel[g].msg[j], panel[g].sig[j]), "fresh rejected");
            }
            return double(cpu_ns() - t0) / warm_refs;
        }
        if (mode == 2) {
            uint64_t total = 0;
            for (int g = 0; g < groups; ++g) {
                expand_matrix(panel[g].key, c.a); expand_parts(panel[g].key, c.p);
                uint64_t t0 = cpu_ns();
                for (int j = 1; j < spends; ++j)
                    require(verify_expanded(c.a, c.p, panel[g].msg[j], panel[g].sig[j]), "warm rejected");
                total += cpu_ns() - t0;
            }
            return double(total) / warm_refs;
        }
        if (mode == 3) {
            uint64_t t0 = cpu_ns();
            for (int j = 1; j < spends; ++j) for (int s : order) {
                const auto& tx = panel[s % groups];
                require(verify_expanded(slots[s].a, slots[s].p, tx.msg[j], tx.sig[j]), "cold rejected");
            }
            return double(cpu_ns() - t0) / cold_refs;
        }
        uint64_t t0 = cpu_ns();
        for (int g = 0; g < groups; ++g) for (int j = 1; j < spends; ++j) {
            expand_matrix(panel[g].key, c.a); expand_parts(panel[g].key, c.p);
            sink += unsigned(c.a[j % 4][g % 4][g]) ^ c.p.tr[j];
        }
        return double(cpu_ns() - t0) / warm_refs;
    };
    for (int m = 0; m < 5; ++m) run(m);
    std::cout << std::setprecision(12);
    std::cout << "SETUP " << cpu << ' ' << integrity << ' ' << kSlots << ' ' << groups << ' ' << spends
              << ' ' << sizeof(Cached) << ' ' << (sink & 1u) << std::endl;
    for (int r = 0; r < kRounds; ++r) {
        std::array<double, 5> t{};
        for (int k = 0; k < 5; ++k) { int m = (r + k) % 5; t[m] = run(m); }
        std::cout << "ROUND " << r;
        for (double x : t) std::cout << ' ' << x;
        std::cout << std::endl;
    }
    std::cout << "LIBOQS " << OQS_version() << std::endl;
    return 0;
} catch (const std::exception& e) { std::cerr << e.what() << std::endl; return 1; }
'''


def log(msg):
    print('[rt-r629f7 %5.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def build(tmp):
    cpp = tmp / 'r629_f7_harness.cpp'
    cpp.write_text(HARNESS.replace('@SRC@', str(SRC)).replace('@SLOTS@', str(SLOTS)).replace('@ROUNDS@', str(ROUNDS)))
    binary = tmp / 'r629_f7_harness'
    base = ['g++', '-std=c++17', '-O3', str(cpp), '-o', str(binary)]
    errors = []
    for libs in (['-loqs', '-lcrypto', '-pthread'], ['-loqs', '-pthread', '-lcrypto', '-ldl']):
        p = subprocess.run(base + libs, capture_output=True, text=True)
        if p.returncode == 0:
            return binary, ['-std=c++17', '-O3'] + libs
        errors.append(p.stderr[-1500:])
    raise RuntimeError('harness build failed: ' + ' || '.join(errors))


def run(binary):
    p = subprocess.run([str(binary)], capture_output=True, text=True, timeout=1200)
    require(p.returncode == 0, 'harness failed: ' + p.stderr[-2000:])
    setup, rounds, liboqs = None, [], ''
    for line in p.stdout.splitlines():
        parts = line.split()
        if not parts:
            continue
        if parts[0] == 'SETUP':
            keys = ('cpu', 'integrity_checks', 'slots', 'keys', 'spends', 'cache_entry_B', 'sink_bit')
            setup = dict(zip(keys, map(int, parts[1:8])))
        elif parts[0] == 'ROUND':
            rounds.append(dict(zip(MODES, map(float, parts[2:7]))))
        elif parts[0] == 'LIBOQS':
            liboqs = ' '.join(parts[1:])
    require(setup is not None, 'missing SETUP line')
    return setup, rounds, liboqs


def frac(x):
    return Fraction(x).limit_denominator(10 ** 12)


def z3_over_cap(rho, refs, cap):
    q = frac(rho)
    s = z3.Solver()
    r = z3.Real('rho')
    s.add(r == z3.Q(q.numerator, q.denominator))
    s.add(z3.RealVal(refs) * r > z3.Q(cap.numerator, cap.denominator))
    return str(s.check())


def z3_share_is_fraction(x):
    s = z3.Solver()
    v = z3.Real('share')
    s.add(v == z3.Q(x.numerator, x.denominator), v >= 0, v < 1)
    return str(s.check())


def z3_nonnegative_charge(c):
    s = z3.Solver()
    w = z3.Int('charge_WU')
    s.add(w == c, w >= 0)
    return str(s.check())


def main():
    require(SRC.is_file(), 'Turn 1582 source missing: %s' % SRC)
    src_sha = hashlib.sha256(SRC.read_bytes()).hexdigest()
    log('Turn 1582 source sha256 %s' % src_sha)
    with tempfile.TemporaryDirectory() as d:
        binary, flags = build(Path(d))
        log('built harness with %s' % ' '.join(flags))
        setup, rounds, liboqs = run(binary)
    log('setup %s' % setup)
    require(len(rounds) == ROUNDS, 'expected %d rounds, got %d' % (ROUNDS, len(rounds)))
    require(setup['slots'] == SLOTS and setup['integrity_checks'] > 0, 'slot cache integrity not shown')
    col = {m: [r[m] for r in rounds] for m in MODES}
    require(all(x > 0 for m in MODES for x in col[m]), 'non-positive timing')
    med = {m: statistics.median(col[m]) for m in MODES}

    def band(num, den):
        return {'low': min(col[num]) / max(col[den]), 'median': med[num] / med[den], 'high': max(col[num]) / min(col[den])}

    ratios = {
        'warm_ref_over_stock': band('warm', 'stock'),
        'cold_ref_over_stock': band('cold', 'stock'),
        'cold_ref_over_warm_ref': band('cold', 'warm'),
        'warm_ref_over_scalar_fresh': band('warm', 'fresh'),
        'expand_share_of_stock_verify': band('expand', 'stock'),
        'expand_share_of_scalar_fresh_verify': band('expand', 'fresh'),
    }
    refs = BLOCK_WU // R629_REF_WU
    cap = Fraction(BLOCK_WU, STOCK_REF_WU)
    rho_max = cap / refs
    max_disclosures = BLOCK_WU // DISCLOSURE_WU
    warm_low = ratios['warm_ref_over_stock']['low']
    cold_low = ratios['cold_ref_over_stock']['low']
    z3_res = {
        'warm_low_refs_over_cap': z3_over_cap(warm_low, refs, cap),
        'cold_low_refs_over_cap': z3_over_cap(cold_low, refs, cap),
        't1583_conservative_share_in_0_1': z3_share_is_fraction(T1583_SHARES['conservative']),
        't1583_median_share_in_0_1': z3_share_is_fraction(T1583_SHARES['median']),
        't1583_linear_floor_nonnegative': z3_nonnegative_charge(T1583_LINEAR_FLOOR_WU),
    }
    z3_ok = (
        (z3_res['warm_low_refs_over_cap'] == 'sat') == (refs * frac(warm_low) > cap)
        and (z3_res['cold_low_refs_over_cap'] == 'sat') == (refs * frac(cold_low) > cap)
        and z3_res['t1583_conservative_share_in_0_1'] == 'unsat'
        and z3_res['t1583_median_share_in_0_1'] == 'unsat'
        and z3_res['t1583_linear_floor_nonnegative'] == 'unsat'
    )
    require(z3_ok, 'z3 results inconsistent: %s' % z3_res)
    log('z3 %s' % z3_res)

    f7_over_cap = warm_low > float(rho_max)
    f9_cold_penalty = ratios['cold_ref_over_warm_ref']['low'] > 1.0
    f8_reproduced = ratios['expand_share_of_stock_verify']['low'] > 1.0
    t1582_mid = sum(T1582_FULL_REF_OVER_STOCK) / 2
    t1582_reproduced = abs(ratios['warm_ref_over_stock']['median'] - t1582_mid) / t1582_mid < 0.25
    floor = {
        'refs_per_block_at_2658_WU': refs,
        'stock_cap_units': float(cap),
        'max_reference_cost_over_stock': float(rho_max),
        'max_first_use_disclosures_per_block': max_disclosures,
        'warm_excess_over_cap': float(refs * frac(warm_low) / cap),
        'cold_excess_over_cap': float(refs * frac(cold_low) / cap),
        'linear_charge_for_this_verifier_warm_WU': math.ceil(STOCK_REF_WU * ratios['warm_ref_over_stock']['high']),
        'linear_charge_for_this_verifier_cold_WU': math.ceil(STOCK_REF_WU * ratios['cold_ref_over_stock']['high']),
        'cache_bytes_at_max_disclosures': max_disclosures * setup['cache_entry_B'],
    }
    blockers = []
    if f7_over_cap:
        blockers.append('R629-F7: Turn 1582 reuse verifier costs %.4fx a stock liboqs verify per reference (attack-robust low bound); R6.29 needs <= %.4fx, so a node running it does %.3fx the R6.5 cap at 2,658 WU' % (warm_low, float(rho_max), floor['warm_excess_over_cap']))
    blockers.append('R629-F8: Turn 1583 share %s and %s exceed 1 and its %d WU floor is negative; both are void as evidence. Cross-provider expand/stock share here: low %.4f (exceeds 1: %s)' % (T1583_SHARES['conservative'], T1583_SHARES['median'], T1583_LINEAR_FLOOR_WU, ratios['expand_share_of_stock_verify']['low'], f8_reproduced))
    if f9_cold_penalty:
        blockers.append('R629-F9: shuffled references over %d cached keys (%d B per entry) cost %.4fx consecutive references; R6.29 timings are cache-warm' % (SLOTS, setup['cache_entry_B'], ratios['cold_ref_over_warm_ref']['low']))
    blockers.append('R-H1: accept/reject parity on the R6.28.1 byte-sweep corpus is unshown; Turn 1582 checked 1,024 valid and 512 invalid signatures')
    blockers.append('R-H3: x86 only; ARM64 NEON with and without FEAT_SHA3 still open (bounty T-R629-ARM64)')
    report = {
        'audit': 'R629-F7/F8/F9 Turn 1582 reuse verifier cost against stock liboqs',
        'turn1582_source_sha256': src_sha,
        'build_flags': flags,
        'liboqs': liboqs,
        'setup': setup,
        'per_reference_thread_cpu_ns': {m: {'min': min(col[m]), 'median': med[m], 'max': max(col[m])} for m in MODES},
        'mode_meaning': {
            'stock': 'OQS_SIG_verify public API; key expanded inside every call',
            'fresh': 'Turn 1582 scalar verifier; ExpandA, tr and t1 NTT on every reference',
            'warm': 'Turn 1582 scalar verifier; expansion cached; 7 consecutive references per key (Turn 1582 order)',
            'cold': '1,024 cached expansions; references in a fixed shuffled order',
            'expand': 'ExpandA, tr and t1 NTT only: the work a reference skips',
        },
        'ratios': ratios,
        'floor': floor,
        'z3': z3_res,
        'z3_version': z3.get_version_string(),
        'verdicts': {
            'f7_reuse_verifier_over_cap_at_2658': f7_over_cap,
            'f8_cross_provider_share_exceeds_1': f8_reproduced,
            'f9_cache_cold_penalty': f9_cold_penalty,
            't1582_ratio_reproduced_within_25pct': t1582_reproduced,
        },
        'blockers': blockers,
        'required_fixes_R6_29b': {
            'R-H6': 'implement reuse inside the optimized verifier the cap is normalized to (liboqs AVX2 / NEON) and price rho = T_reuse / T_stock from the same build; a scalar verifier priced against its own fresh path is not evidence',
            'R-H7': 'measure any skippable share with the same Keccak provider as the verify it divides, and assert 0 <= share < 1 in the harness',
            'R-H8': 'price references from shuffled-order timings over at least 1,006 cached keys (the most first-use disclosures a block holds), not seven consecutive references',
        },
        'scope': 'single RunPod x86-64 host; g++ -O3 without -march; Turn 1582 source compiled unchanged; thread CPU time; valid signatures only; 1,024 cached entries may still fit in a large L3; ARM64 not measured',
        'checks': {
            'harness_built': True,
            'turn1582_self_test_passed': True,
            'slot_cache_matches_fresh_expansion': True,
            'all_timed_verifies_accepted': True,
            'rounds_complete': True,
            'z3_consistent': True,
        },
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1))
    print('PASS: warm/stock %.4f cold/stock %.4f cold/warm %.4f expand/stock %.4f vs rho_max %.4f; F7 %s F8 %s F9 %s' % (
        ratios['warm_ref_over_stock']['median'], ratios['cold_ref_over_stock']['median'],
        ratios['cold_ref_over_warm_ref']['median'], ratios['expand_share_of_stock_verify']['median'],
        float(rho_max), f7_over_cap, f8_reproduced, f9_cold_penalty))


if __name__ == '__main__':
    main()

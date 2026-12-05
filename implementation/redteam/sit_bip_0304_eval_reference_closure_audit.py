#!/usr/bin/env python3
'''Red-Team: can Turn 1094's evaluation-domain Falcon kernel close SIT-BIP-0304 blocker B4?

Turn 1096 showed that R2 charges each 0xc4 key reference the 1,446 WU Falcon floor,
which is only safe if a reference costs at most one stock Falcon check (r_ref <= 1).
Turn 1094 timed an evaluation-domain kernel at ~0.47 stock checks, but warm, with
32 keys and only honest / changed-message inputs. Turn 1103's audit and the first
version of this file both hit the 175 s verify timeout without output. This version
keeps every per-case check native, bounds the native run with an explicit timeout,
and streams progress to stderr so a slow host fails loudly instead of silently.

  1. Differential: the unmodified T1094 kernel (only `main` renamed) vs stock
     liboqs Falcon-padded-512 on ~57k adversarial cases (all single-bit flips,
     header bytes, zeroed tails, minus-zero / overflow / max coefficients, random
     and well-formed random bodies, wrong keys, message flips, nonce swaps).
  2. Wire check: FE-1's committed evaluations E_j = h(psi^(2j+1)) (T1075
     convention, pack14 MSB-first) vs the kernel's cache with no transform; the
     T1089 PSI=49 convention is reported alongside.
  3. r_ref: lookup + verify over 256 keys x 2 signatures in shuffled order, warm
     and with each key's cache lines clflushed before every reference, 11
     alternating paired passes per mode. Timer overhead is inside both arms, which
     biases the ratio toward 1 (conservative against the kernel). The worst ratio
     is kept as an exact fraction of integer nanoseconds.
  4. Z3 worst-case block at the 1,446 WU charge using the worst measured r_ref.
B5 (native typed table rejecting repeated disclosures) is NOT tested here.
'''
import hashlib
import importlib.util
import json
import os
import platform
import statistics
import struct
import subprocess
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
T1094 = ROOT / 'implementation' / 'consensus' / 'fe1_cached_evaluation_reference_cost.py'
T1089 = ROOT / 'implementation' / 'consensus' / 'falcon_fe1_reference_key_cache.py'
T1075 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_falcon_evaluation_committed_key.py'
R621 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_21_fd1_falcon_key_frame.py'
R2 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r2_typed_reference_namespace.py'
W_FE_MIN = 1483             # FE-1 minimum legal input weight (T1080 R1, R2)
R_FE = F(9632, 10000)       # max adversarial FE-1 disclosure CPU ratio (T1081)
FD1_WU = 1780
NKEYS, PER, TPASSES, TK, PROBE = 256, 2, 11, 8, 4
WALL_LIMIT_S = 165
MAIN_MARKER = 'int main(int argc, char** argv) try {'

HARNESS = r'''
#include <x86intrin.h>
#include <random>
#include <unordered_map>
#include <string>
#include <cstring>
#include <cstdio>

namespace redteam {
constexpr int NKEYS = 256, PER = 2, TPASSES = 11, TK = 8, PROBE = 4;
struct Oqs;
typedef Oqs* (*NewFn)(const char*);
typedef void (*FreeFn)(Oqs*);
typedef int (*KeypairFn)(const Oqs*, Byte*, Byte*);
typedef int (*SignFn)(const Oqs*, Byte*, size_t*, const Byte*, size_t, const Byte*);
typedef int (*VerifyFn)(const Oqs*, const Byte*, size_t, const Byte*, size_t, const Byte*);

double wall() {
    timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return double(t.tv_sec) + 1e-9 * double(t.tv_nsec);
}
void progress(const char* what, double t0) {
    std::fprintf(stderr, "[harness] %s at %.1fs\n", what, wall() - t0);
    std::fflush(stderr);
}

struct Cat {
    std::string name;
    uint64_t cases = 0, stock_acc = 0, kern_acc = 0, dis = 0, skipped = 0;
    std::string first;
    explicit Cat(const char* n) : name(n) {}
};

struct BitW {
    std::vector<Byte> buf;
    size_t at = 0;
    explicit BitW(size_t n) : buf(n, 0) {}
    bool put(unsigned v, int n) {
        while (n--) {
            if (at >= buf.size() * 8) return false;
            if ((v >> n) & 1u) buf[at / 8] |= Byte(0x80u >> (at % 8));
            ++at;
        }
        return true;
    }
};

// kind 0 canonical; 1 minus zero at idx; 2 high-part overflow at idx; 3 |s_idx| = 2047
bool encode(const Poly& s, int idx, int kind, const Sig& base, Sig& out) {
    out = base;
    BitW w(625);
    for (int i = 0; i < N; ++i) {
        int v = s[i];
        unsigned neg = v < 0 ? 1u : 0u;
        unsigned m = v < 0 ? unsigned(-v) : unsigned(v);
        if (i == idx && kind == 1) { neg = 1; m = 0; }
        if (i == idx && kind == 2) { m = 2048u + (m & 127u); }
        if (i == idx && kind == 3) { m = 2047u; }
        if (!w.put(neg, 1) || !w.put(m & 127u, 7)) return false;
        for (unsigned h = m >> 7; h; --h) if (!w.put(0, 1)) return false;
        if (!w.put(1, 1)) return false;
    }
    std::memcpy(out.data() + 41, w.buf.data(), 625);
    return true;
}

void flush(const void* p, size_t n) {
    const char* c = static_cast<const char*>(p);
    for (size_t i = 0; i < n; i += 64) _mm_clflush(c + i);
    _mm_clflush(c + n - 1);
}

void sha256(const Byte* d, size_t n, Byte* out) {
    unsigned int l = 0;
    need(EVP_Digest(d, n, out, &l, EVP_sha256(), nullptr) == 1 && l == 32, "sha256");
}

std::string hex(const Byte* d, size_t n) {
    static const char* x = "0123456789abcdef";
    std::string s;
    s.reserve(2 * n);
    for (size_t i = 0; i < n; ++i) { s += x[d[i] >> 4]; s += x[d[i] & 15]; }
    return s;
}
}  // namespace redteam

int main(int argc, char** argv) try {
    using namespace redteam;
    const double t0 = wall();
    need(argc == 2, "expected liboqs path");
    void* lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    need(lib != nullptr, "dlopen liboqs");
    auto mk = symbol<NewFn>(lib, "OQS_SIG_new");
    auto fr = symbol<FreeFn>(lib, "OQS_SIG_free");
    auto kp = symbol<KeypairFn>(lib, "OQS_SIG_keypair");
    auto sg = symbol<SignFn>(lib, "OQS_SIG_sign");
    auto vf = symbol<VerifyFn>(lib, "OQS_SIG_verify");
    Oqs* alg = mk("Falcon-padded-512");
    need(alg != nullptr, "Falcon-padded-512 unavailable");
    Ring ring;

    std::vector<Pk> keys(NKEYS);
    std::vector<Poly> cache(NKEYS);
    std::vector<std::array<Msg, PER>> msgs(NKEYS);
    std::vector<std::array<Sig, PER>> sigs(NKEYS);
    std::vector<Byte> sk(4096);
    EVP_MD_CTX* fx = EVP_MD_CTX_new();
    need(fx && EVP_DigestInit_ex(fx, EVP_sha256(), nullptr) == 1, "fixture digest");
    const char tag[] = "SIT-BIP-0304 red-team eval reference closure";
    for (int k = 0; k < NKEYS; ++k) {
        need(kp(alg, keys[k].data(), sk.data()) == 0, "keypair");
        cache[k] = ring.evaluations(decode_key(keys[k]));
        for (int j = 0; j < PER; ++j) {
            std::vector<Byte> pre(tag, tag + sizeof(tag) - 1);
            pre.push_back(Byte(k >> 8)); pre.push_back(Byte(k & 255)); pre.push_back(Byte(j));
            pre.insert(pre.end(), keys[k].begin(), keys[k].end());
            sha256(pre.data(), pre.size(), msgs[k][j].data());
            size_t len = 0;
            need(sg(alg, sigs[k][j].data(), &len, msgs[k][j].data(), 32, sk.data()) == 0 && len == 666, "sign");
        }
        EVP_DigestUpdate(fx, keys[k].data(), keys[k].size());
        for (int j = 0; j < PER; ++j) {
            EVP_DigestUpdate(fx, msgs[k][j].data(), 32);
            EVP_DigestUpdate(fx, sigs[k][j].data(), 666);
        }
    }
    Byte fd[32]; unsigned int fl = 0;
    need(EVP_DigestFinal_ex(fx, fd, &fl) == 1 && fl == 32, "fixture final");
    EVP_MD_CTX_free(fx);
    progress("keys and signatures generated", t0);

    auto stock = [&](const Pk& pk, const Msg& m, const Sig& s) {
        return vf(alg, m.data(), 32, s.data(), 666, pk.data()) == 0;
    };
    int honest = 0;
    for (int k = 0; k < NKEYS; ++k)
        for (int j = 0; j < PER; ++j) {
            need(stock(keys[k], msgs[k][j], sigs[k][j]) && cached_verify(ring, cache[k], msgs[k][j], sigs[k][j]),
                 "honest signature rejected");
            ++honest;
        }
    progress("honest signatures accepted by both verifiers", t0);

    std::vector<Cat> cats;
    const char* names[] = {"bit_flip", "header_byte", "tail_zeroed", "minus_zero", "coeff_overflow",
                           "coeff_max_2047", "random_body", "random_wellformed", "wrong_key",
                           "message_bit_flip", "nonce_swap"};
    for (const char* n : names) cats.emplace_back(n);
    auto diff = [&](int ci, const Pk& pk, const Poly& E, const Msg& m, const Sig& s, int k, int a1) {
        bool a = stock(pk, m, s), b = cached_verify(ring, E, m, s);
        Cat& c = cats[ci];
        c.cases++; c.stock_acc += a; c.kern_acc += b;
        if (a != b) {
            if (!c.dis) { char t[96]; std::snprintf(t, sizeof t, "key%d_arg%d_stock%d_kernel%d", k, a1, int(a), int(b)); c.first = t; }
            c.dis++;
        }
    };
    std::mt19937_64 rng(0x1104);
    int roundtrips = 0;
    for (int k = 0; k < TK; ++k) {
        const Msg& m = msgs[k][0];
        const Sig& s0 = sigs[k][0];
        Poly s;
        need(decode_signature(s0, s), "decode honest");
        Sig t;
        need(encode(s, -1, 0, s0, t) && t == s0, "encoder round trip");
        ++roundtrips;
        for (int bit = 0; bit < 666 * 8; ++bit) { t = s0; t[bit / 8] ^= Byte(0x80u >> (bit % 8)); diff(0, keys[k], cache[k], m, t, k, bit); }
        for (int v = 0; v < 256; ++v) { if (v == 0x39) continue; t = s0; t[0] = Byte(v); diff(1, keys[k], cache[k], m, t, k, v); }
        for (int c = 41; c < 666; ++c) { t = s0; std::memset(t.data() + c, 0, 666 - c); diff(2, keys[k], cache[k], m, t, k, c); }
        for (int kind = 1; kind <= 3; ++kind)
            for (int i = 0; i < 32; ++i) {
                int idx = i * 16 + (k % 16);
                if (encode(s, idx, kind, s0, t)) diff(2 + kind, keys[k], cache[k], m, t, k, idx);
                else cats[2 + kind].skipped++;
            }
        for (int r = 0; r < 256; ++r) {
            t[0] = 0x39;
            for (int i = 1; i < 666; ++i) t[i] = Byte(rng());
            diff(6, keys[k], cache[k], m, t, k, r);
        }
        for (int r = 0; r < 256; ++r) {
            Poly z;
            for (int i = 0; i < N; ++i) z[i] = int(rng() % 401) - 200;
            if (encode(z, -1, 0, s0, t)) diff(7, keys[k], cache[k], m, t, k, r); else cats[7].skipped++;
        }
        for (int i = 1; i <= 64; ++i) { int k2 = (k + i) % NKEYS; diff(8, keys[k2], cache[k2], m, s0, k, k2); }
        for (int bit = 0; bit < 256; ++bit) { Msg mm = m; mm[bit / 8] ^= Byte(0x80u >> (bit % 8)); diff(9, keys[k], cache[k], mm, s0, k, bit); }
        t = s0; std::memcpy(t.data() + 1, sigs[k][1].data() + 1, 40); diff(10, keys[k], cache[k], m, t, k, 0);
        progress("differential key done", t0);
    }

    std::vector<std::pair<int, int>> order;
    for (int k = 0; k < NKEYS; ++k) for (int j = 0; j < PER; ++j) order.push_back({k, j});
    std::mt19937 orng(1104);
    std::shuffle(order.begin(), order.end(), orng);
    std::unordered_map<std::string, int> index;
    std::vector<std::string> ids(NKEYS);
    for (int k = 0; k < NKEYS; ++k) {
        Byte h[32]; sha256(keys[k].data(), keys[k].size(), h);
        ids[k] = std::string(reinterpret_cast<const char*>(h), 32);
        need(index.emplace(ids[k], k).second, "duplicate key id");
    }
    auto pass = [&](bool kernel, bool cold) -> uint64_t {
        uint64_t sum = 0; int acc = 0;
        for (const auto& r : order) {
            const int k = r.first, j = r.second;
            if (cold) {
                if (kernel) flush(cache[k].data(), sizeof(Poly)); else flush(keys[k].data(), keys[k].size());
                _mm_mfence();
            }
            const uint64_t a0 = cpu_ns();
            const int kk = index.find(ids[k])->second;
            const bool ok = kernel ? cached_verify(ring, cache[kk], msgs[k][j], sigs[k][j]) : stock(keys[kk], msgs[k][j], sigs[k][j]);
            const uint64_t a1 = cpu_ns();
            sum += a1 - a0; acc += ok;
        }
        need(acc == int(order.size()) && sum > 0, "timed pass rejected");
        return sum;
    };
    uint64_t ov = 0;
    for (size_t i = 0; i < order.size(); ++i) { uint64_t a = cpu_ns(); uint64_t b = cpu_ns(); ov += b - a; }
    std::vector<std::pair<uint64_t, uint64_t>> tp[2];
    for (int mode = 0; mode < 2; ++mode) {
        const bool cold = mode == 0;
        pass(false, cold); pass(true, cold);
        for (int p = 0; p < TPASSES; ++p) {
            uint64_t st, kt;
            if (p % 2) { kt = pass(true, cold); st = pass(false, cold); }
            else { st = pass(false, cold); kt = pass(true, cold); }
            tp[mode].push_back({st, kt});
        }
        progress(cold ? "cold timing done" : "warm timing done", t0);
    }

    std::printf("{\"fixture_sha256\":\"%s\",\"keys\":%d,\"per\":%d,\"tk\":%d,\"tpasses\":%d,\"honest\":%d,\"roundtrips\":%d,\"refs_per_pass\":%zu,",
                hex(fd, 32).c_str(), NKEYS, PER, TK, TPASSES, honest, roundtrips, order.size());
    std::printf("\"timer_overhead_ns_per_ref\":%.3f,\"categories\":[", double(ov) / order.size());
    for (size_t i = 0; i < cats.size(); ++i) {
        const Cat& c = cats[i];
        std::printf("%s{\"name\":\"%s\",\"cases\":%llu,\"stock_accepts\":%llu,\"kernel_accepts\":%llu,\"disagreements\":%llu,\"skipped\":%llu,\"first\":\"%s\"}",
                    i ? "," : "", c.name.c_str(), (unsigned long long)c.cases, (unsigned long long)c.stock_acc,
                    (unsigned long long)c.kern_acc, (unsigned long long)c.dis, (unsigned long long)c.skipped, c.first.c_str());
    }
    std::printf("],\"timing\":{");
    for (int mode = 0; mode < 2; ++mode) {
        std::printf("%s\"%s\":[", mode ? "," : "", mode ? "warm" : "cold");
        for (size_t i = 0; i < tp[mode].size(); ++i)
            std::printf("%s[%llu,%llu]", i ? "," : "", (unsigned long long)tp[mode][i].first, (unsigned long long)tp[mode][i].second);
        std::printf("]");
    }
    std::printf("},\"probe\":[");
    for (int k = 0; k < PROBE; ++k) {
        std::printf("%s{\"pk\":\"%s\",\"cache\":[", k ? "," : "", hex(keys[k].data(), keys[k].size()).c_str());
        for (int i = 0; i < N; ++i) std::printf("%s%d", i ? "," : "", cache[k][i]);
        std::printf("]}");
    }
    std::printf("]}\n");
    std::fflush(stdout);
    fr(alg);
    progress("done", t0);
    return 0;
} catch (const std::exception& e) { std::fprintf(stderr, "%s\n", e.what()); return 1; }
'''


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def const(src, name):
    for line in src.splitlines():
        if '=' in line and line.split('=')[0].strip() == name:
            return int(line.split('=')[1].split('#')[0].strip())
    raise SystemExit('FAIL: constant ' + name)


def qr(fr):
    fr = F(fr)
    return z3.Q(fr.numerator, fr.denominator)


def worst_block(r_ref, r_fd1, floor, block):
    o = z3.Optimize()
    a, b, c, d = z3.Ints('a b c d')
    o.add(a >= 0, b >= 0, c >= 0, d >= 0,
          FD1_WU * a + W_FE_MIN * b + floor * c + floor * d <= block,
          z3.Implies(d > 0, b > 0))
    cpu = (z3.ToReal(a) * qr(r_fd1) + z3.ToReal(b) * qr(R_FE) + z3.ToReal(c)
           + z3.ToReal(d) * qr(r_ref))
    o.maximize(cpu)
    require(o.check() == z3.sat, 'z3 optimizer')
    mdl = o.model()
    v = mdl.eval(cpu)
    val = F(v.numerator_as_long(), v.denominator_as_long())
    return val, {str(x): mdl[x].as_long() for x in (a, b, c, d)}


def main():
    t0 = time.monotonic()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    k94 = load(T1094, 't1094_kernel')          # imports oqs, maps liboqs
    t75 = load(T1075, 't1075_spec')
    t89 = load(T1089, 't1089_cache')
    native = k94.NATIVE
    require(native.count(MAIN_MARKER) == 1, 'T1094 NATIVE main signature changed')
    source = native.replace(MAIN_MARKER, 'int t1094_main(int argc, char** argv) try {') + HARNESS
    library = k94.loaded_oqs()

    src = R621.read_text()
    FLOOR, H, BLOCK = const(src, 'FLOOR_WU'), const(src, 'H_FALCON'), const(src, 'BLOCK_WU')
    require(FLOOR == 1446, 'R6.5 Falcon floor')
    require(t75.FD1_INPUT_WU == FD1_WU, 'FD-1 input weight')
    budget = F(12, 10) * H
    if t75.T1032_DATA.exists():
        d = json.loads(t75.T1032_DATA.read_text())['profiles']
        base = F(d['standard']['median_cpu_ns_per_payment'])
        extra = F(d['radix_stream32']['median_paired_extra_cpu_ns_per_payment'])
    else:
        base, extra = F(37813.6328125), F(1570.4453125)
    r_fd1 = (base + extra) / base

    with tempfile.TemporaryDirectory() as tmp:
        cpp = Path(tmp) / 'eval_reference_closure.cpp'
        binary = Path(tmp) / 'eval_reference_closure'
        cpp.write_text(source)
        subprocess.run(['g++', '-O3', '-std=c++11', str(cpp), '-o', str(binary), '-lcrypto', '-ldl'], check=True)
        print('[driver] compiled at %.1fs' % (time.monotonic() - t0), file=__import__('sys').stderr, flush=True)
        remaining = min(150.0, WALL_LIMIT_S - (time.monotonic() - t0))
        require(remaining > 20, 'not enough wall time left after compile')
        try:
            run = subprocess.run([str(binary), str(library)], stdin=subprocess.DEVNULL,
                                 stdout=subprocess.PIPE, timeout=remaining)
        except subprocess.TimeoutExpired:
            raise SystemExit('FAIL: native harness exceeded %.0f s (see [harness] progress lines)' % remaining)
        require(run.returncode == 0, 'native harness exit code %d' % run.returncode)
    res = json.loads(run.stdout)

    require((res['keys'], res['per'], res['tk'], res['tpasses']) == (NKEYS, PER, TK, TPASSES), 'harness constants')
    require(res['honest'] == NKEYS * PER and res['roundtrips'] == TK, 'honest / encoder controls')
    require(res['refs_per_pass'] == NKEYS * PER, 'reference count')
    cats = res['categories']
    total_cases = sum(c['cases'] for c in cats)
    disagreements = sum(c['disagreements'] for c in cats)
    require(total_cases > 50000, 'differential coverage')
    bitflip = next(c for c in cats if c['name'] == 'bit_flip')
    require(bitflip['cases'] == TK * 666 * 8, 'all single-bit flips exercised')

    # Wire check against the FE-1 committed evaluation vector.
    wire = []
    for p in res['probe']:
        pk = bytes.fromhex(p['pk'])
        cache = [int(x) for x in p['cache']]
        require(len(pk) == 897 and len(cache) == 512, 'probe shape')
        E = t75.evals(t75.key_from_pk(pk))
        packed = int.from_bytes(t75.pack14(E), 'big')
        unpacked = [(packed >> (14 * (511 - j))) & 16383 for j in range(512)]
        e89 = list(struct.unpack('<512H', t89.evaluations(pk)))
        wire.append({'t1075_evals_equal_cache': E == cache,
                     'pack14_roundtrip_equal_cache': unpacked == cache,
                     't1089_psi49_equal_cache': e89 == cache})
    wire_ok = all(w['t1075_evals_equal_cache'] and w['pack14_roundtrip_equal_cache'] for w in wire)

    timing = {}
    worst = None
    for mode in ('cold', 'warm'):
        pairs = res['timing'][mode]
        require(len(pairs) == TPASSES and all(len(x) == 2 and x[0] > 0 and x[1] > 0 for x in pairs), 'timing series ' + mode)
        ratios = [F(kt, st) for st, kt in pairs]
        mx = max(ratios)
        if worst is None or mx > worst:
            worst = mx
        n = res['refs_per_pass']
        timing[mode] = {'stock_us_per_ref_median': round(statistics.median(st for st, _ in pairs) / n / 1000, 3),
                        'kernel_us_per_ref_median': round(statistics.median(kt for _, kt in pairs) / n / 1000, 3),
                        'r_ref_min_median_max': [round(float(min(ratios)), 4), round(float(statistics.median(ratios)), 4),
                                                 round(float(mx), 4)],
                        'passes_kernel_le_stock': sum(r <= 1 for r in ratios), 'raw_pairs': pairs}

    val, argmax = worst_block(worst, r_fd1, FLOOR, BLOCK)
    n_ref = (BLOCK - W_FE_MIN) // FLOOR
    lb = max(F(BLOCK // FLOOR), R_FE + n_ref * worst)
    require(val >= lb, 'z3 below closed-form lower bound')
    over = val > budget
    break_even = (budget - R_FE) / n_ref

    b4_closed = disagreements == 0 and wire_ok and not over
    blockers = {'B5': 'Not tested here: the native reference table must reject repeated (0xc4, K_E) disclosures (FE-1.4.2).'}
    if disagreements:
        blockers['B4a'] = 'T1094 kernel disagrees with stock liboqs Falcon on %d adversarial cases.' % disagreements
    if not wire_ok:
        blockers['B4b'] = 'Kernel cache differs from the FE-1 committed evaluations (T1075 convention); a transform is needed and is untimed.'
    if over:
        blockers['B4'] = 'Worst measured r_ref = %.4f exceeds the ~%.5f break-even; the 1,446 WU charge breaks the 1.2x block budget.' % (float(worst), float(break_even))

    out = {
        'status': 'PASS',
        'audit': 'SIT-BIP-0304 B4: T1094 evaluation-domain kernel vs stock Falcon (differential, wire, cold/warm r_ref, Z3)',
        'imports': {'t1094_sha256': sha_file(T1094), 't1075_sha256': sha_file(T1075), 't1089_sha256': sha_file(T1089),
                    'r621_sha256': sha_file(R621), 'r2_sha256': sha_file(R2),
                    'native_source_sha256': hashlib.sha256(source.encode()).hexdigest()},
        'fixture_sha256': res['fixture_sha256'],
        'differential': {'total_cases': total_cases, 'disagreements': disagreements, 'categories': cats},
        'wire_check': {'t1075_psi': t75.PSI, 't1089_psi': t89.PSI, 'probes': wire, 'all_match_t1075': wire_ok},
        'timer_overhead_ns_per_ref': res['timer_overhead_ns_per_ref'],
        'timing': timing,
        'r_ref_worst': {'fraction': '%d/%d' % (worst.numerator, worst.denominator), 'float': round(float(worst), 6)},
        'z3_worst_block': {'max_cpu_stock_checks': round(float(val), 3), 'budget_checks_1p2x': float(budget),
                           'over_1p2x': over, 'argmax': argmax, 'closed_form_lower_bound': round(float(lb), 3),
                           'r_ref_break_even_approx': round(float(break_even), 6), 'r_fd1': round(float(r_fd1), 4)},
        'verdict': {'b4_closed_by_t1094_kernel': b4_closed, 'b5_tested': False},
        'blockers': blockers,
        'platform': platform.platform(), 'cpu_affinity': [cpu], 'z3_version': z3.get_version_string(),
        'scope': ('One pinned core; T1094 NATIVE compiled unmodified except main renamed; stock liboqs via dlopen of the '
                  'mapped library; lookup via unordered_map in both arms; cold = clflush of key material before each '
                  'reference. Disclosure verification, witness parsing and B5 table semantics excluded.'),
        'elapsed_s': round(time.monotonic() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))


if __name__ == '__main__':
    main()

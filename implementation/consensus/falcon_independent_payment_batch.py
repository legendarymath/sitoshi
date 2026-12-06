"""Benchmark full public verification of independent, fixed-frame Falcon payments.

Run from the repository with python3 implementation/consensus/falcon_independent_payment_batch.py.
The eight-wide path shares a transform schedule. Every lane retains its own public
key, hash point, polynomial product, squared norm and verdict. No key cache is used.
"""
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import statistics
import subprocess
import tempfile


NATIVE = r'''
#include <oqs/oqs.h>
#include <openssl/evp.h>
#include <openssl/opensslv.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>

namespace {
const int N = 512, Q = 12289, PANEL = 1024;
const int64_t NORM_LIMIT = 34034726;
typedef std::vector<uint8_t> Bytes;
struct Payment { Bytes key, sig; std::array<uint8_t, 32> digest; };

void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}
int mul(int a, int b) { return a * b % Q; }
int power(int a, int exponent) {
    int result = 1;
    while (exponent) {
        if (exponent & 1) result = mul(result, a);
        a = mul(a, a);
        exponent >>= 1;
    }
    return result;
}
struct Tables {
    int rev[N], twist[N], unscale[N], forward[N], inverse[N];
    Tables() {
        int psi = 0;
        for (int base = 2; base < Q; ++base) {
            int candidate = power(base, (Q - 1) / (2 * N));
            if (power(candidate, N) == Q - 1) { psi = candidate; break; }
        }
        check(psi != 0, "no primitive twist");
        int ninv = power(N, Q - 2), backwards = power(psi, Q - 2);
        for (int i = 0; i < N; ++i) {
            rev[i] = 0;
            for (int j = 0; j < 9; ++j) rev[i] = 2 * rev[i] + ((i >> j) & 1);
            twist[i] = power(psi, i);
            unscale[i] = mul(ninv, power(backwards, i));
        }
        for (int half = 1; half < N; half *= 2) {
            int step = power(psi, N / half), back = power(step, Q - 2);
            for (int j = 0; j < half; ++j) {
                forward[half + j] = power(step, j);
                inverse[half + j] = power(back, j);
            }
        }
    }
};
const Tables tables;
template<int L> struct Matrix { alignas(32) int a[N][L]; };

template<int L> void transform(Matrix<L>& x, const int* roots) {
    for (int i = 0; i < N; ++i) {
        if (i < tables.rev[i]) std::swap(x.a[i], x.a[tables.rev[i]]);
    }
    for (int half = 1; half < N; half *= 2) {
        for (int base = 0; base < N; base += 2 * half) {
            for (int j = 0; j < half; ++j) {
                int* lo = x.a[base + j];
                int* hi = x.a[base + j + half];
                for (int lane = 0; lane < L; ++lane) {
                    int u = lo[lane], v = mul(hi[lane], roots[half + j]);
                    lo[lane] = u + v >= Q ? u + v - Q : u + v;
                    hi[lane] = u < v ? u - v + Q : u - v;
                }
            }
        }
    }
}
template<int L> void product(Matrix<L>& a, Matrix<L>& b) {
    for (int i = 0; i < N; ++i) for (int l = 0; l < L; ++l) {
        a.a[i][l] = mul(a.a[i][l], tables.twist[i]);
        b.a[i][l] = mul(b.a[i][l], tables.twist[i]);
    }
    transform(a, tables.forward);
    transform(b, tables.forward);
    for (int i = 0; i < N; ++i) for (int l = 0; l < L; ++l)
        a.a[i][l] = mul(a.a[i][l], b.a[i][l]);
    transform(a, tables.inverse);
    for (int i = 0; i < N; ++i) for (int l = 0; l < L; ++l)
        a.a[i][l] = mul(a.a[i][l], tables.unscale[i]);
}
void arithmetic_check() {
    Matrix<8> left, right;
    uint32_t state = 17;
    for (int i = 0; i < N; ++i) for (int l = 0; l < 8; ++l) {
        state = state * 1664525u + 1013904223u;
        left.a[i][l] = state % Q;
        state = state * 1664525u + 1013904223u;
        right.a[i][l] = state % Q;
    }
    Matrix<8> a = left, b = right;
    product(a, b);
    for (int l = 0; l < 8; ++l) {
        int64_t ref[N] = {};
        for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) {
            int term = left.a[i][l] * right.a[j][l];
            if (i + j < N) ref[i + j] += term;
            else ref[i + j - N] -= term;
        }
        for (int i = 0; i < N; ++i)
            check(a.a[i][l] == (ref[i] % Q + Q) % Q, "schoolbook product disagreement");
    }
}

struct Reader {
    const Bytes& bytes;
    size_t bit;
    int take(unsigned n) {
        if (bit + n > bytes.size() * 8) return -1;
        unsigned out = 0;
        while (n--) {
            out = 2 * out + ((bytes[bit / 8] >> (7 - bit % 8)) & 1);
            ++bit;
        }
        return int(out);
    }
    bool zero_tail() {
        while (bit % 8) if (take(1) != 0) return false;
        return std::all_of(bytes.begin() + bit / 8, bytes.end(), [](uint8_t b){ return b == 0; });
    }
};
void hash_point(const Payment& p, int* point) {
    // SHAKE256(nonce || message). Extend the same XOF prefix if rejection
    // sampling ever exhausts the first buffer, without cutting off valid inputs.
    size_t count = 1224;
    Bytes buffer(count);
    for (;;) {
        typedef std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)> Context;
        Context ctx(EVP_MD_CTX_new(), EVP_MD_CTX_free);
        check(ctx && EVP_DigestInit_ex(ctx.get(), EVP_shake256(), NULL) == 1 &&
              EVP_DigestUpdate(ctx.get(), p.sig.data() + 1, 40) == 1 &&
              EVP_DigestUpdate(ctx.get(), p.digest.data(), p.digest.size()) == 1 &&
              EVP_DigestFinalXOF(ctx.get(), buffer.data(), count) == 1, "SHAKE256 failed");
        int used = 0;
        for (size_t j = 0; j < count; j += 2) {
            int word = 256 * buffer[j] + buffer[j + 1];
            if (word < 5 * Q) point[used++] = word % Q;
            if (used == N) return;
        }
        count *= 2;
        buffer.resize(count);
    }
}
template<int L> bool decode(const Payment& p, int lane, Matrix<L>& h, Matrix<L>& s,
                            int* point, int64_t& norm) {
    if (p.key.size() != 897 || p.sig.size() != 666 || p.key[0] != 9 || p.sig[0] != 0x39)
        return false;
    Reader pub = {p.key, 8}, sig = {p.sig, 41 * 8};
    for (int i = 0; i < N; ++i) {
        int coeff = pub.take(14), head = sig.take(8);
        if (coeff < 0 || coeff >= Q || head < 0) return false;
        int magnitude = head & 127;
        for (;;) {
            int bit = sig.take(1);
            if (bit == 1) break;
            if (bit < 0 || magnitude + 128 > 2047) return false;
            magnitude += 128;
        }
        if ((head & 128) && magnitude == 0) return false;
        h.a[i][lane] = coeff;
        s.a[i][lane] = (head & 128) ? Q - magnitude : magnitude;
        norm += magnitude * magnitude;
    }
    if (!sig.zero_tail()) return false;
    hash_point(p, point);
    return true;
}
template<int L> void verify_group(const Payment* const* inputs, uint8_t* verdicts) {
    Matrix<L> h = {}, s = {};
    int points[L][N] = {};
    int64_t norms[L] = {};
    for (int l = 0; l < L; ++l)
        verdicts[l] = decode(*inputs[l], l, h, s, points[l], norms[l]);
    product(h, s);
    for (int l = 0; l < L; ++l) {
        for (int i = 0; i < N; ++i) {
            int d = points[l][i] - h.a[i][l];
            if (d > Q / 2) d -= Q;
            if (d < -Q / 2) d += Q;
            norms[l] += d * d;
        }
        verdicts[l] = verdicts[l] && norms[l] <= NORM_LIMIT;
    }
}
void run(int mode, OQS_SIG* alg, const std::vector<const Payment*>& input, Bytes& out) {
    size_t i = 0;
    if (mode == 0) {
        for (; i < input.size(); ++i) {
            const Payment& p = *input[i];
            out[i] = p.key.size() == 897 && p.sig.size() == 666 &&
                OQS_SIG_verify(alg, p.digest.data(), p.digest.size(), p.sig.data(),
                               p.sig.size(), p.key.data()) == OQS_SUCCESS;
        }
        return;
    }
    if (mode == 2) for (; i + 8 <= input.size(); i += 8)
        verify_group<8>(input.data() + i, out.data() + i);
    for (; i < input.size(); ++i) verify_group<1>(input.data() + i, out.data() + i);
}
void compare(OQS_SIG* alg, const std::vector<const Payment*>& input, const Bytes& expected) {
    Bytes out(input.size());
    for (int mode = 0; mode < 3; ++mode) {
        run(mode, alg, input, out);
        check(out == expected, "per-payment differential failed");
    }
}
void controls(OQS_SIG* alg, const std::vector<Payment>& panel) {
    std::vector<const Payment*> all;
    for (const Payment& p : panel) all.push_back(&p);
    compare(alg, all, Bytes(panel.size(), 1));
    // Every position in a full group and its scalar tail is invalid in turn.
    for (unsigned bad = 0; bad < 9; ++bad) for (int kind = 0; kind < 6; ++kind) {
        std::vector<const Payment*> group(all.begin(), all.begin() + 9);
        Payment changed = *group[bad];
        switch (kind) {
            case 0: changed.digest[0] ^= 1; break;
            case 1: changed.key = panel[bad + 1].key; break;
            case 2: changed.sig[1] ^= 1; break;
            case 3: changed.sig[0] = 0; break;
            case 4: changed.sig.pop_back(); break;
            case 5: changed.key[1] = changed.key[2] = 255; break;
        }
        group[bad] = &changed;
        Bytes expected(9, 1);
        expected[bad] = 0;
        compare(alg, group, expected);
    }
    // All eight-wide masks exercise simultaneous accept/reject decisions.
    std::array<Payment, 8> wrong;
    for (int i = 0; i < 8; ++i) { wrong[i] = panel[i]; wrong[i].digest[31] ^= 1; }
    for (int mask = 0; mask < 256; ++mask) {
        std::vector<const Payment*> group(8);
        Bytes expected(8);
        for (int i = 0; i < 8; ++i) {
            expected[i] = (mask >> i) & 1;
            group[i] = expected[i] ? &panel[i] : &wrong[i];
        }
        compare(alg, group, expected);
    }
}
int bench() {
    arithmetic_check();
    std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> alg(OQS_SIG_new("Falcon-padded-512"), OQS_SIG_free);
    check(bool(alg), "Falcon-padded-512 unavailable");
    check(alg->length_public_key == 897 && alg->length_signature == 666, "unexpected Falcon frame");
    std::vector<Payment> panel(PANEL);
    Bytes secret(alg->length_secret_key);
    for (int i = 0; i < PANEL; ++i) {
        Payment& p = panel[i];
        p.key.resize(897); p.sig.resize(666);
        for (size_t j = 0; j < p.digest.size(); ++j) p.digest[j] = uint8_t(31 * j + i);
        p.digest[0] = uint8_t(i); p.digest[1] = uint8_t(i >> 8);
        size_t written = 0;
        check(OQS_SIG_keypair(alg.get(), p.key.data(), secret.data()) == OQS_SUCCESS, "keygen failed");
        check(OQS_SIG_sign(alg.get(), p.sig.data(), &written, p.digest.data(), p.digest.size(),
                           secret.data()) == OQS_SUCCESS && written == 666, "signing failed");
    }
    OQS_MEM_cleanse(secret.data(), secret.size());
    controls(alg.get(), panel);
    std::cout << OQS_version() << '\n' << OPENSSL_VERSION_TEXT << '\n';
    const int sizes[] = {1, 7, 8, 9, 16, 64, 256, 1024};
    for (int count : sizes) {
        for (int round = 0; round < 9; ++round) {
            std::vector<const Payment*> input;
            for (int j = 0; j < count; ++j) input.push_back(&panel[(113 * round + j) % PANEL]);
            Bytes out(count), expected(count, 1);
            for (int pos = 0; pos < 3; ++pos) {
                int mode = (round + pos) % 3;
                auto start = std::chrono::steady_clock::now();
                run(mode, alg.get(), input, out);
                auto end = std::chrono::steady_clock::now();
                check(out == expected, "timed verdict mismatch");
                int64_t ns = std::chrono::duration_cast<std::chrono::nanoseconds>(end - start).count();
                std::cout << count << ' ' << round << ' ' << mode << ' ' << ns << '\n';
            }
        }
    }
    return 0;
}
}
int main() {
    try { return bench(); }
    catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
}
'''

SIZES = (1, 7, 8, 9, 16, 64, 256, 1024)
MODES = ('stock_liboqs', 'scalar_integer', 'eight_wide_integer')


def library_flags():
    if shutil.which('pkg-config'):
        result = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs', 'libcrypto'], capture_output=True, text=True)
        if result.returncode == 0:
            return shlex.split(result.stdout)
    return ['-I/usr/local/include', '-L/usr/local/lib', '-loqs', '-lcrypto']


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    compiler = shlex.split(os.environ.get('CXX') or 'g++')
    flags = ['-std=c++11', '-O3', '-march=native']
    libs = library_flags()
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = Path(tmp) / 'batch.cpp', Path(tmp) / 'batch'
        src.write_text(NATIVE, encoding='utf-8')
        subprocess.run([*compiler, *flags, str(src), '-o', str(exe), *libs], check=True)
        lines = subprocess.check_output([str(exe)], text=True).splitlines()
    oqs_version, openssl_headers, *samples = lines
    times = {}
    for line in samples:
        count, rnd, mode, ns = map(int, line.split())
        key = (count, rnd, mode)
        if ns <= 0 or key in times:
            raise ValueError(f'invalid timing sample {line}')
        times[key] = ns
    if set(times) != set(itertools.product(SIZES, range(9), range(3))):
        raise ValueError('timing panel incomplete')
    rows = []
    first_faster = dict.fromkeys(MODES[:2])
    for count in SIZES:
        raw = {name: [times[count, r, m] for r in range(9)] for m, name in enumerate(MODES)}
        paired = {name: statistics.median(a / b for a, b in zip(raw[name], raw[MODES[2]])) for name in MODES[:2]}
        for name, speedup in paired.items():
            if count >= 8 and first_faster[name] is None and speedup > 1:
                first_faster[name] = count
        rows.append({'payments': count, 'batch_wall_ns': raw, 'median_ns_per_payment': {k: statistics.median(v) / count for k, v in raw.items()}, 'paired_median_baseline_over_eight_wide': paired})
    cpuinfo = Path('/proc/cpuinfo').read_text().split('\n\n')
    fields = [dict(line.split(':', 1) for line in stanza.splitlines() if ':' in line) for stanza in cpuinfo]
    info = next(({k.strip(): v.strip() for k, v in rec.items()} for rec in fields if any(k.strip() == 'processor' and v.strip() == str(cpu) for k, v in rec.items())), {})
    dataset = {
        'status': 'PASS', 'scheme': 'Falcon-padded-512', 'proposal': 'sit-bip-0002-committed-key-pq-tapleaf',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'logical_cpu': cpu,
        'cpu_model': info.get('model name'), 'machine': platform.machine(), 'kernel': platform.release(),
        'compiler': subprocess.check_output([*compiler, '--version'], text=True).splitlines()[0],
        'compiler_flags': flags, 'library_flags': libs, 'liboqs_version': oqs_version, 'openssl_headers': openssl_headers,
        'independent_keypairs': 1024, 'schoolbook_coefficients_checked': 4096,
        'nine_payment_control_batches': 54, 'eight_payment_verdict_masks_checked': 256,
        'timed_scope': 'Warm in-memory verification of valid 32-byte fixture digests, including key and signature decoding, hash-to-point, product and norm. Transaction sighash construction and node validation are outside the timer. Partial groups use the scalar verifier.',
        'first_tested_size_with_paired_median_speedup_over_one': first_faster, 'rows': rows,
    }
    dest = Path(__file__).resolve().parents[2] / 'benchmarks' / 'falcon_independent_payment_batch.json'
    with tempfile.NamedTemporaryFile(mode='w', dir=dest.parent, delete=False, encoding='utf-8') as out:
        pending = Path(out.name)
        json.dump(dataset, out, indent=2, allow_nan=False)
        out.write('\n')
    try:
        if json.loads(pending.read_text(encoding='utf-8')) != dataset:
            raise ValueError('dataset round trip failed')
        os.replace(pending, dest)
    finally:
        if pending.exists():
            pending.unlink()
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + dest.name, 'first_faster': first_faster, 'median_ns_per_payment': {r['payments']: r['median_ns_per_payment'] for r in rows}}))


if __name__ == '__main__':
    main()

"""Measure Falcon-padded-512 verification with a research-only recovery operand.

The operand contains the minimally byte-aligned compressed s1 polynomial, followed
by little-endian field elements for the zero evaluations of s2 in natural root
order. The commitment is SHA256 of the standard 897-byte public key. This is a
standalone experiment outside the R6.21 leaf. Messages are fixed 32-byte digests.
The Python encoder uses schoolbook multiplication and direct polynomial evaluation.
The native verifier recovers the key with twisted NTTs and one batch inversion.
"""
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import os
import platform
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

Q, N = 12289, 512
BOUND = 34034726
PSI = next(x for x in range(2, Q) if pow(x, N, Q) == Q - 1)
ROOTS = tuple(pow(PSI, 2 * i + 1, Q) for i in range(N))
SCHEME = 'Falcon-padded-512'
MODES = ('standard', 'recover_and_stock', 'recover_fused')
SOURCE = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <vector>
#include <openssl/evp.h>
#include <openssl/sha.h>

using Byte = unsigned char;
constexpr int Q = 12289, N = 512, BOUND = 34034726;
using Poly = std::array<int, N>;
using Key = std::array<Byte, 897>;
using StockVerify = int (*)(const void*, const Byte*, size_t, const Byte*, size_t, const Byte*);
int mul(int a, int b) { return (a * b) % Q; }
int power(int a, int n) {
    int out = 1;
    for (; n; n >>= 1, a = mul(a, a)) if (n & 1) out = mul(out, a);
    return out;
}
struct Tables {
    Poly twist{}, untwist{}, roots{}, invroots{}, reversed{};
    Tables() {
        int psi = 2;
        while (power(psi, N) != Q - 1) ++psi;
        for (int i = 0; i < N; ++i) {
            twist[i] = power(psi, i);
            untwist[i] = mul(power(twist[i], Q - 2), power(N, Q - 2));
            roots[i] = power(psi, 2 * i);
            invroots[i] = power(roots[i], Q - 2);
            int k = i;
            for (int j = 0; j < 9; ++j, k >>= 1) reversed[i] = 2 * reversed[i] + (k & 1);
        }
    }
};
const Tables tables;
void transform(Poly& a, bool inverse) {
    if (!inverse) for (int i = 0; i < N; ++i) a[i] = mul((a[i] + Q) % Q, tables.twist[i]);
    for (int i = 0; i < N; ++i) if (i < tables.reversed[i]) std::swap(a[i], a[tables.reversed[i]]);
    const auto& roots = inverse ? tables.invroots : tables.roots;
    for (int len = 2; len <= N; len *= 2) {
        for (int base = 0; base < N; base += len) {
            for (int j = 0; j < len / 2; ++j) {
                int u = a[base + j], v = mul(a[base + j + len / 2], roots[j * (N / len)]);
                a[base + j] = (u + v) % Q;
                a[base + j + len / 2] = (u - v + Q) % Q;
            }
        }
    }
    if (inverse) for (int i = 0; i < N; ++i) a[i] = mul(a[i], tables.untwist[i]);
}
struct Reader {
    const Byte* data;
    size_t size, bit = 0;
    int take() {
        if (bit / 8 >= size) return -1;
        size_t pos = bit++;
        return (data[pos / 8] >> (7 - pos % 8)) & 1;
    }
    bool decode(Poly& out, int limit) {
        for (int& x : out) {
            int sign = take(), low = 0;
            if (sign < 0) return false;
            for (int j = 0; j < 7; ++j) {
                int b = take();
                if (b < 0) return false;
                low = 2 * low + b;
            }
            int b;
            while ((b = take()) == 0) {
                low += 128;
                if (low > limit) return false;
            }
            if (b < 0 || low > limit || (sign && !low)) return false;
            x = sign ? -low : low;
        }
        while (bit % 8) if (take() != 0) return false;
        return true;
    }
};
bool hash_point(const Byte* nonce, const Byte* msg, Poly& c) {
    for (size_t size = 1152; ; size *= 2) {
        std::vector<Byte> bytes(size);
        EVP_MD_CTX* ctx = EVP_MD_CTX_new();
        if (!ctx) return false;
        bool ok = EVP_DigestInit_ex(ctx, EVP_shake256(), nullptr) == 1 &&
                  EVP_DigestUpdate(ctx, nonce, 40) == 1 && EVP_DigestUpdate(ctx, msg, 32) == 1 &&
                  EVP_DigestFinalXOF(ctx, bytes.data(), size) == 1;
        EVP_MD_CTX_free(ctx);
        if (!ok) return false;
        size_t n = 0;
        for (size_t i = 0; i < size; i += 2) {
            int x = 256 * bytes[i] + bytes[i + 1];
            if (x < 5 * Q) c[n++] = x % Q;
            if (n == N) return true;
        }
        if (size > SIZE_MAX / 2) return false;
    }
}
bool recover(Poly& residual, const Poly& den, const Byte* tail, size_t size) {
    Poly prefix{};
    int prod = 1;
    for (int i = 0; i < N; ++i) {
        prefix[i] = prod;
        if (den[i]) {
            prod = mul(prod, den[i]);
        } else {
            if (residual[i] || size < 2) return false;
            int v = tail[0] + 256 * tail[1];
            if (v >= Q) return false;
            residual[i] = v;
            tail += 2;
            size -= 2;
        }
    }
    if (size) return false;
    int inv = power(prod, Q - 2);
    for (int i = N - 1; i >= 0; --i) if (den[i]) {
        residual[i] = mul(residual[i], mul(inv, prefix[i]));
        inv = mul(inv, den[i]);
    }
    return true;
}
void pack_key(const Poly& h, Key& key) {
    key[0] = 9;
    for (int i = 0; i < N; i += 4) {
        uint64_t word = 0;
        for (int k = 0; k < 4; ++k) word = (word << 14) | unsigned(h[i + k]);
        for (int k = 6; k >= 0; --k, word >>= 8) key[1 + 7 * (i / 4) + k] = Byte(word);
    }
}
bool committed(const Byte* key, const Byte* expected) {
    Byte digest[32];
    return SHA256(key, 897, digest) && std::memcmp(digest, expected, 32) == 0;
}
extern "C" int singular_test() {
    Poly den{}, h{}, num{};
    for (int i = 0; i < N; ++i) {
        den[i] = i == 0 || i == 307 || i == 511 ? 0 : i + 1;
        h[i] = (19 * i + 7) % Q;
        num[i] = mul(den[i], h[i]);
    }
    std::array<Byte, 6> tail{};
    int k = 0;
    for (int i : {0, 307, 511}) { tail[k++] = Byte(h[i]); tail[k++] = Byte(h[i] >> 8); }
    Poly a = num;
    if (!recover(a, den, tail.data(), tail.size()) || a != h) return 0;
    a = num;
    if (recover(a, den, tail.data(), tail.size() - 1)) return 0;
    a = num;
    a[307] = 1;
    if (recover(a, den, tail.data(), tail.size())) return 0;
    a = num;
    tail[0] = Byte(Q); tail[1] = Byte(Q >> 8);
    return !recover(a, den, tail.data(), tail.size());
}
extern "C" int check(int mode, const void* ctx, StockVerify stock, const Byte* msg,
                     const Byte* sig, size_t ns, const Byte* item, size_t ni, const Byte* commit) {
    if (ns != 666 || sig[0] != 0x39) return 0;
    if (mode == 0) return ni == 897 && committed(item, commit) && stock(ctx, msg, 32, sig, ns, item) == 0;
    if ((mode != 1 && mode != 2) || ni > 6144) return 0;
    Reader signature{sig + 41, ns - 41}, operand{item, ni};
    Poly s1{}, s2{}, c{};
    if (!signature.decode(s2, 2047) || !operand.decode(s1, Q / 2)) return 0;
    for (size_t i = signature.bit / 8; i < signature.size; ++i) if (signature.data[i]) return 0;
    int64_t norm = 0;
    for (int i = 0; i < N; ++i) norm += int64_t(s1[i]) * s1[i] + int64_t(s2[i]) * s2[i];
    if (norm > BOUND || !hash_point(sig + 1, msg, c)) return 0;
    for (int i = 0; i < N; ++i) c[i] = (c[i] + Q - s1[i]) % Q;
    transform(c, false);
    transform(s2, false);
    size_t used = operand.bit / 8;
    if (!recover(c, s2, item + used, ni - used)) return 0;
    transform(c, true);
    Key key{};
    pack_key(c, key);
    if (!committed(key.data(), commit)) return 0;
    return mode == 2 || stock(ctx, msg, 32, sig, ns, key.data()) == 0;
}
'''


def require(value, message):
    if not value:
        raise ValueError(message)


def compression(values):
    bits = ''.join(f'{int(x < 0)}{abs(x) % 128:07b}' + '0' * (abs(x) // 128) + '1' for x in values)
    bits += '0' * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, 'big')


def signature_poly(sig):
    require(len(sig) == 666 and sig[0] == 0x39, 'signature header')
    bits = ''.join(f'{v:08b}' for v in sig[41:])
    pos, out = 0, []
    for _ in range(N):
        start = pos + 8
        end = bits.index('1', start)
        x = int(bits[pos + 1:start], 2) + 128 * (end - start)
        require(x <= 2047 and (x or bits[pos] == '0'), 'signature coefficient')
        out.append(-x if bits[pos] == '1' else x)
        pos = end + 1
    require('1' not in bits[pos:], 'signature padding')
    return out


def evaluate(coeffs, root):
    value = 0
    for x in reversed(coeffs):
        value = (value * root + x) % Q
    return value


def make_operand(pk, sig, msg):
    require(len(pk) == 897 and pk[0] == 9 and len(msg) == 32, 'fixture dimensions')
    word = int.from_bytes(pk[1:], 'big')
    h = [(word >> (14 * (N - 1 - i))) & 16383 for i in range(N)]
    require(max(h) < Q, 'public key coefficient')
    s2 = signature_poly(sig)
    product = [0] * (2 * N)
    for i, x in enumerate(s2):
        for j, y in enumerate(h):
            product[i + j] += x * y
    size = 1152
    while True:
        buf = hashlib.shake_256(sig[1:41] + msg).digest(size)
        words = (int.from_bytes(buf[i:i + 2], 'big') for i in range(0, size, 2))
        c = [x % Q for x in words if x < 5 * Q][:N]
        if len(c) == N:
            break
        size *= 2
    s1 = [(c[i] - product[i] + product[i + N] + Q // 2) % Q - Q // 2 for i in range(N)]
    norm = sum(x * x for x in s1 + s2)
    tail = [evaluate(h, r) for r in ROOTS if evaluate(s2, r) == 0]
    frame = compression(s1) + b''.join(x.to_bytes(2, 'little') for x in tail)
    return frame, norm, len(tail)


def new_fixtures():
    rows = []
    for i in range(48):
        msg = hashlib.sha256(b'Sitoshi/fused-Falcon/public-payment/' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature(SCHEME) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        op, norm, zeros = make_operand(pk, sig, msg)
        require(norm <= BOUND, 'genuine signature exceeded norm')
        rows.append(dict(pk=pk.hex(), sig=sig.hex(), msg=msg.hex(), operand=op.hex(), zero_slots=zeros))
    return rows


def load_native(tmp):
    src, so = tmp / 'verify.cpp', tmp / 'verify.so'
    src.write_text(SOURCE)
    compiler = shutil.which('g++')
    require(compiler, 'g++ is required')
    subprocess.run([compiler, '-std=c++17', '-O3', '-fPIC', '-shared', str(src), '-o', str(so), '-lcrypto'], check=True)
    native = ct.CDLL(str(so))
    require(native.singular_test() == 1, 'singular evaluation controls')
    byteptr = ct.c_char_p
    native.check.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, byteptr, byteptr, ct.c_size_t, byteptr, ct.c_size_t, byteptr]
    native.check.restype = ct.c_int
    paths = {line.split(None, 5)[5].strip() for line in Path('/proc/self/maps').read_text().splitlines() if '/liboqs.so' in line}
    require(len(paths) == 1, 'expected one loaded liboqs shared library')
    oqslib = ct.CDLL(paths.pop())
    oqslib.OQS_SIG_new.argtypes = [byteptr]
    oqslib.OQS_SIG_new.restype = ct.c_void_p
    oqslib.OQS_SIG_free.argtypes = [ct.c_void_p]
    oqslib.OQS_SIG_free.restype = None
    oqslib.OQS_version.restype = byteptr
    return native, oqslib, subprocess.check_output([compiler, '--version'], text=True).splitlines()[0]


def exercise(rows, native, lib, context, timed):
    verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    def check(mode, msg, sig, item, digest):
        return native.check(mode, context, verify, msg, sig, len(sig), item, len(item), digest)
    batches = [[], [], []]
    for i, row in enumerate(rows):
        pk, sig, msg, op = (bytes.fromhex(row[field]) for field in ('pk', 'sig', 'msg', 'operand'))
        digest = hashlib.sha256(pk).digest()
        expected, norm, zeros = make_operand(pk, sig, msg)
        require(expected == op and norm <= BOUND and zeros == row['zero_slots'], 'public fixture replay')
        wrong_msg = bytes([msg[0] ^ 1]) + msg[1:]
        wrong_digest = bytes([digest[0] ^ 1]) + digest[1:]
        for mode, item in enumerate((pk, op, op)):
            require(check(mode, msg, sig, item, digest) == 1, f'genuine fixture {i}, mode {mode}')
            for m, s, k, d in ((wrong_msg, sig, item, digest), (msg, sig, item, wrong_digest),
                               (msg, sig[:-1], item, digest), (msg, sig, item[:-1], digest),
                               (msg, sig, item + b'\x00', digest)):
                require(check(mode, m, s, k, d) == 0, 'negative control')
            batches[mode].append((msg, sig, item, digest))
        if i == 0:
            # The equation and key commitment hold for this vector. Only shortness is missing.
            body = compression([1] + [0] * (N - 1))
            high_norm_sig = sig[:41] + body.ljust(625, b'\x00')
            high_op, high_norm, _ = make_operand(pk, high_norm_sig, msg)
            require(high_norm > BOUND, 'norm control must exceed bound')
            for mode, item in enumerate((pk, high_op, high_op)):
                require(check(mode, msg, high_norm_sig, item, digest) == 0, 'norm control')
    if not timed:
        return []
    samples = []
    for order in list(itertools.permutations(range(3))) * 2:
        ns = {}
        for mode in order:
            start = time.thread_time_ns()
            count = sum(check(mode, *args) for args in batches[mode])
            elapsed = time.thread_time_ns() - start
            require(count == len(rows) and elapsed > 0, 'timed pass')
            ns[MODES[mode]] = elapsed
        samples.append(dict(order=[MODES[i] for i in order], batch_thread_ns=ns))
    return samples


def summarize(rows, samples):
    orders = list(itertools.permutations(MODES)) * 2
    require(len(samples) == len(orders), 'timing pass count')
    for row, order in zip(samples, orders):
        ns = row['batch_thread_ns']
        require(row['order'] == list(order) and set(ns) == set(MODES) and all(type(x) is int and x > 0 for x in ns.values()), 'timing record')
    median = statistics.median
    values = [r['batch_thread_ns'] for r in samples]
    return dict(keys=len(rows), keys_with_zero_slots=sum(r['zero_slots'] > 0 for r in rows),
                median_recovery_operand_bytes=median(len(bytes.fromhex(r['operand'])) for r in rows),
                median_us_per_payment={k: median(r[k] for r in values) / (1000 * len(rows)) for k in MODES},
                paired_median_stock_plus_recovery_over_fused=median(r[MODES[1]] / r[MODES[2]] for r in values),
                paired_median_fused_over_standard=median(r[MODES[2]] / r[MODES[0]] for r in values))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument('--write', type=Path)
    action.add_argument('--replay', type=Path)
    args = parser.parse_args()
    source_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    if args.replay:
        data = json.loads(args.replay.read_text())
        require(data['source_sha256'] == source_hash, 'source digest')
        rows = data['fixtures']
    else:
        rows = new_fixtures()
    require(len(rows) == 48 and len({r['pk'] for r in rows}) == 48, 'distinct keys')
    with tempfile.TemporaryDirectory() as temp:
        native, lib, compiler = load_native(Path(temp))
        context = lib.OQS_SIG_new(SCHEME.encode())
        require(context, 'Falcon-padded-512 unavailable')
        try:
            samples = exercise(rows, native, lib, context, args.write is not None)
        finally:
            lib.OQS_SIG_free(context)
    if args.replay:
        summary = summarize(rows, data['samples'])
        require(summary == data['summary'], 'recorded statistics')
        path = args.replay
    else:
        summary = summarize(rows, samples)
        path = args.write
        data = dict(schema=1, source_sha256=source_hash, fixtures=rows, samples=samples, summary=summary,
                    algorithm=SCHEME, cpu_id=cpu, machine=platform.machine(), compiler=compiler,
                    liboqs=lib.OQS_version().decode(), cpu_model=next((x.partition(':')[2].strip() for x in Path('/proc/cpuinfo').read_text().splitlines() if x.startswith('model name')), 'unknown'),
                    scope='Single pinned core, hot valid payments. Includes Python-to-native call, message hashing, commitment and per-path checks. Excludes signing, transaction parsing and IBD. The operand is experimental. Replay checks public fixtures and stored statistics independently of elapsed time.')
        path.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')
    print(json.dumps(dict(status='PASS', replay=bool(args.replay), dataset_sha256=hashlib.sha256(path.read_bytes()).hexdigest(), **summary), sort_keys=True))


if __name__ == '__main__':
    main()

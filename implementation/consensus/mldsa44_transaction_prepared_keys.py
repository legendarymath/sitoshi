"""Measure transaction-scoped ML-DSA-44 public-key preparation on valid payments.

The caller has already resolved each input to its immutable transaction-local
key slot. Both paths execute the same portable integer verifier. Only the
lifetime of the expanded public key changes. The native interface is private
to this fixed-width fixture driver. Messages are synthetic 32-byte digests.
"""
import base64
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
import time

import oqs


NATIVE = r'''
#include <openssl/evp.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <initializer_list>
#include <memory>
#include <optional>
#include <stdexcept>
#include <vector>

namespace {
using Byte = unsigned char;
using Poly = std::array<int, 256>;
constexpr int Q = 8380417;
constexpr int G2 = (Q - 1) / 88;
constexpr int PK = 1312;
constexpr int SIG = 2420;
struct Part { const Byte* data; size_t size; };

void xof(const EVP_MD* algorithm, std::initializer_list<Part> parts,
         Byte* output, size_t size) {
    std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)>
        ctx(EVP_MD_CTX_new(), EVP_MD_CTX_free);
    if (!ctx || EVP_DigestInit_ex(ctx.get(), algorithm, nullptr) != 1)
        throw std::runtime_error("SHAKE init");
    for (auto p : parts)
        if (EVP_DigestUpdate(ctx.get(), p.data, p.size) != 1)
            throw std::runtime_error("SHAKE input");
    if (EVP_DigestFinalXOF(ctx.get(), output, size) != 1)
        throw std::runtime_error("SHAKE output");
}

int plusq(int a, int b) { int s = a + b; return s >= Q ? s - Q : s; }
int minusq(int a, int b) { int s = a - b; return s < 0 ? s + Q : s; }
int mulq(int a, int b) { return int(int64_t(a) * b % Q); }
int power(int a, int e) {
    int out = 1;
    while (e) {
        if (e & 1) out = mulq(out, a);
        a = mulq(a, a);
        e >>= 1;
    }
    return out;
}

const Poly& roots() {
    static const Poly table = [] {
        Poly t{};
        for (int i = 1; i < 256; ++i) {
            int rev = 0;
            for (int j = 0; j < 8; ++j) rev = (rev << 1) | ((i >> j) & 1);
            t[i] = power(1753, rev);
        }
        return t;
    }();
    return table;
}

void forward(Poly& p) {
    const auto& z = roots();
    int k = 0;
    for (int len = 128; len; len >>= 1) {
        for (int base = 0; base < 256; base += 2 * len) {
            int w = z[++k];
            for (int i = base; i < base + len; ++i) {
                int a = p[i], b = mulq(w, p[i + len]);
                p[i] = plusq(a, b);
                p[i + len] = minusq(a, b);
            }
        }
    }
}

void inverse(Poly& p) {
    const auto& z = roots();
    int k = 256;
    for (int len = 1; len < 256; len <<= 1) {
        for (int base = 0; base < 256; base += 2 * len) {
            int w = Q - z[--k];
            for (int i = base; i < base + len; ++i) {
                int a = p[i], b = p[i + len];
                p[i] = plusq(a, b);
                p[i + len] = mulq(w, minusq(a, b));
            }
        }
    }
    static const int scale = power(256, Q - 2);
    for (int& v : p) v = mulq(v, scale);
}

void unpack(const Byte* input, int width, Poly& out) {
    unsigned acc = 0;
    int bits = 0;
    for (int& v : out) {
        while (bits < width) {
            acc |= unsigned(*input++) << bits;
            bits += 8;
        }
        v = int(acc & ((1u << width) - 1));
        acc >>= width;
        bits -= width;
    }
}

void expand_entry(const Byte* rho, int row, int col, Poly& out) {
    Byte suffix[] = {Byte(col), Byte(row)};
    for (size_t count = 840; ; count *= 2) {
        std::vector<Byte> buf(count);
        xof(EVP_shake128(), {{rho, 32}, {suffix, 2}}, buf.data(), count);
        size_t used = 0;
        for (size_t j = 0; j + 2 < count; j += 3) {
            int v = buf[j] | (buf[j + 1] << 8) | ((buf[j + 2] & 127) << 16);
            if (v < Q) out[used++] = v;
            if (used == out.size()) return;
        }
    }
}

struct Prepared {
    Poly matrix[4][4];
    Poly shifted_t1[4];
    Byte tr[64];
    void build(const Byte* pk) {
        xof(EVP_shake256(), {{pk, PK}}, tr, sizeof(tr));
        for (int row = 0; row < 4; ++row) {
            for (int col = 0; col < 4; ++col)
                expand_entry(pk, row, col, matrix[row][col]);
            Poly& t = shifted_t1[row];
            unpack(pk + 32 + 320 * row, 10, t);
            for (int& v : t) v <<= 13;
            forward(t);
        }
    }
};

Poly challenge(const Byte* seed) {
    for (size_t count = 136; ; count *= 2) {
        std::vector<Byte> buf(count);
        xof(EVP_shake256(), {{seed, 32}}, buf.data(), count);
        Poly c{};
        size_t pos = 8;
        int i = 217;
        for (; i < 256; ++i) {
            while (pos < count && buf[pos] > i) ++pos;
            if (pos == count) break;
            int pick = buf[pos++], bit = i - 217;
            c[i] = c[pick];
            c[pick] = ((buf[bit / 8] >> (bit % 8)) & 1) ? Q - 1 : 1;
        }
        if (i == 256) return c;
    }
}

int high_bits(int value, bool hint) {
    int high = (value + G2 - 1) / (2 * G2);
    int low = value - high * (2 * G2);
    if (high == 44) { high = 0; low = value - Q; }
    if (!hint) return high;
    return (high + (low > 0 ? 1 : 43)) % 44;
}

bool verify(const Prepared& pk, const Byte* msg, const Byte* sig) {
    bool hints[4][256]{};
    const Byte* hint = sig + 32 + 4 * 576;
    int used = 0;
    for (int row = 0; row < 4; ++row) {
        int end = hint[80 + row];
        if (end < used || end > 80) return false;
        int prev = -1;
        while (used < end) {
            int index = hint[used++];
            if (index <= prev) return false;
            hints[row][index] = true;
            prev = index;
        }
    }
    while (used < 80) if (hint[used++] != 0) return false;

    Poly z[4];
    for (int col = 0; col < 4; ++col) {
        unpack(sig + 32 + col * 576, 18, z[col]);
        for (int& v : z[col]) {
            v = (1 << 17) - v;
            constexpr int limit = (1 << 17) - 78;
            if (v <= -limit || v >= limit) return false;
            if (v < 0) v += Q;
        }
        forward(z[col]);
    }
    Poly c = challenge(sig);
    forward(c);
    Byte packed[768];
    size_t pos = 0;
    for (int row = 0; row < 4; ++row) {
        Poly w;
        for (int i = 0; i < 256; ++i) {
            int v = 0;
            for (int col = 0; col < 4; ++col)
                v = plusq(v, mulq(pk.matrix[row][col][i], z[col][i]));
            w[i] = minusq(v, mulq(c[i], pk.shifted_t1[row][i]));
        }
        inverse(w);
        unsigned acc = 0;
        int bits = 0;
        for (int i = 0; i < 256; ++i) {
            acc |= unsigned(high_bits(w[i], hints[row][i])) << bits;
            bits += 6;
            if (bits >= 8) {
                packed[pos++] = Byte(acc);
                acc >>= 8;
                bits -= 8;
            }
        }
    }
    const Byte domain[2]{}; // Pure ML-DSA with an empty context.
    Byte mu[64], check[32];
    xof(EVP_shake256(), {{pk.tr, 64}, {domain, 2}, {msg, 32}}, mu, 64);
    xof(EVP_shake256(), {{mu, 64}, {packed, sizeof(packed)}}, check, 32);
    return std::memcmp(check, sig, 32) == 0;
}
} // namespace

extern "C" size_t prepared_bytes() { return sizeof(Prepared); }
extern "C" size_t slot_bytes() { return sizeof(std::optional<Prepared>); }
extern "C" int panel(int cache, int key_count, int inputs, const Byte* keys,
                     const Byte* slots, const Byte* msgs, const Byte* sigs) {
    if (key_count < 1 || key_count > 32 || inputs < 1 || inputs > 32) return -1;
    try {
        std::vector<std::optional<Prepared>> entries(cache ? key_count : 0);
        Prepared scratch;
        for (int i = 0; i < inputs; ++i) {
            int slot = slots[i];
            if (slot >= key_count) return -1;
            const Byte* key = keys + slot * PK;
            const Prepared* p;
            if (cache) {
                auto& entry = entries[slot];
                if (!entry) entry.emplace().build(key);
                p = &*entry;
            } else {
                scratch.build(key);
                p = &scratch;
            }
            if (!verify(*p, msgs + i * 32, sigs + i * SIG)) return 0;
        }
        return 1;
    } catch (...) { return -1; }
}
'''


INPUTS = 32
ROUNDS = 12
SCHEME = 'ML-DSA-44'


def require(test, message):
    if not test:
        raise RuntimeError(message)


def encode(data):
    return base64.b64encode(data).decode('ascii')


def build_native(directory):
    source = directory / 'prepared.cpp'
    library = directory / 'prepared.so'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['g++', '-O2', '-std=c++17', '-shared', '-fPIC', str(source), '-o', str(library), '-lcrypto'], check=True)
    native = ctypes.CDLL(str(library))
    native.panel.argtypes = [ctypes.c_int] * 3 + [ctypes.c_char_p] * 4
    native.panel.restype = ctypes.c_int
    native.prepared_bytes.restype = ctypes.c_size_t
    native.slot_bytes.restype = ctypes.c_size_t
    return native


def check_controls(native, verifier, keys, slots, messages, signatures):
    good = signatures[0]
    bad_c = bytes([good[0] ^ 1]) + good[1:]
    bad_z = bytearray(good)
    bad_z[32:34] = b'\x00\x00'
    bad_z[34] &= 252
    bad_h = good[:-1] + bytes([81])
    wrong_key = bytearray(keys[slots[0]])
    wrong_key[-1] ^= 1
    msg = messages[0]
    pk = keys[slots[0]]
    cases = [(msg, bad_c, pk), (msg, bytes(bad_z), pk), (msg, bad_h, pk),
             (messages[1], good, pk), (msg, good, bytes(wrong_key))]
    for m, sig, key in cases:
        require(not verifier.verify(m, sig, key), 'liboqs accepted a mutated fixture')
        for cached in (0, 1):
            require(native.panel(cached, 1, 1, key, b'\x00', m, sig) == 0, 'native mutation verdict')
    # Exercise a hit with a modified second message after a valid first input.
    for cached in (0, 1):
        require(native.panel(cached, 1, 2, pk, b'\x00\x00', msg + messages[1], good + good) == 0,
                'second payment accepted a signature for the first message')


def measure(native, key_count):
    slots = list(range(key_count)) * (INPUTS // key_count)
    random.Random(2146 + key_count).shuffle(slots)
    messages = [hashlib.sha256(f'Sitoshi prepared ML-DSA {key_count}/{i}'.encode()).digest() for i in range(INPUTS)]
    signatures = [None] * INPUTS
    keys = []
    with oqs.Signature(SCHEME) as verifier:
        for slot in range(key_count):
            with oqs.Signature(SCHEME) as signer:
                pk = signer.generate_keypair()
                require(len(pk) == 1312, 'unexpected public key length')
                keys.append(pk)
                for i, index in enumerate(slots):
                    if index == slot:
                        sig = signer.sign(messages[i])
                        require(len(sig) == 2420 and verifier.verify(messages[i], sig, pk), 'liboqs fixture failure')
                        signatures[i] = sig
        require(len(set(keys)) == key_count, 'duplicate fixture public key')
        check_controls(native, verifier, keys, slots, messages, signatures)
    args = (key_count, INPUTS, b''.join(keys), bytes(slots), b''.join(messages), b''.join(signatures))
    for cached in (0, 1):
        require(native.panel(cached, *args) == 1, 'native/liboqs disagreement on valid panel')
    orders = [0, 1] * (ROUNDS // 2)
    random.Random(31000 + key_count).shuffle(orders)
    pairs = []
    for first in orders:
        times = {}
        for mode in (first, 1 - first):
            start = time.thread_time_ns()
            accepted = native.panel(mode, *args)
            elapsed = time.thread_time_ns() - start
            require(accepted == 1 and elapsed > 0, 'timed verifier failure')
            times[mode] = elapsed
        pairs.append({'first': 'prepared' if first else 'per_input', 'per_input_ns': times[0], 'prepared_ns': times[1]})
    savings = [p['per_input_ns'] - p['prepared_ns'] for p in pairs]
    ratios = [p['prepared_ns'] / p['per_input_ns'] for p in pairs]
    return {'distinct_keys': key_count, 'inputs': INPUTS, 'pairs': pairs,
            'median_paired_ns_saved_per_input': statistics.median(savings) / INPUTS,
            'median_paired_prepared_over_per_input': statistics.median(ratios),
            'pairs_with_lower_prepared_cpu': sum(x > 0 for x in savings),
            'prepared_slot_storage_bytes': key_count * native.slot_bytes(),
            'public_fixtures': {'slots': slots, 'keys_b64': list(map(encode, keys)),
                                'messages_b64': list(map(encode, messages)), 'signatures_b64': list(map(encode, signatures))}}


def main():
    root = Path(__file__).resolve().parents[2]
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as temp:
        native = build_native(Path(temp))
        panels = [measure(native, count) for count in (1, 4, 32)]
        data = {'schema': 1, 'scheme': SCHEME, 'status': 'PASS', 'cpu': cpu,
                'machine': platform.machine(), 'kernel': platform.release(),
                'cpu_model': next((s.split(':', 1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')), 'unknown'),
                'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
                'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                'prepared_object_bytes': native.prepared_bytes(), 'cache_slot_bytes': native.slot_bytes(),
                'clock': 'CLOCK_THREAD_CPUTIME_ID via Python thread_time_ns',
                'scope': 'Portable integer verifier with OpenSSL SHAKE. Each timed call starts with an empty cache and includes its allocation, preparation and destruction. Slot resolution and transaction parsing precede this benchmark. Stock liboqs supplies signatures and independent acceptance checks. Slot storage excludes allocator overhead and scratch space.',
                'panels': panels}
    path = root / 'benchmarks' / 'mldsa44_transaction_prepared_keys.json'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=path.parent, delete=False) as out:
        temporary = Path(out.name)
        try:
            json.dump(data, out, sort_keys=True, indent=2, allow_nan=False)
            out.write('\n')
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temporary.read_text()) == data, 'dataset round trip')
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)
    fields = ('distinct_keys', 'median_paired_ns_saved_per_input', 'median_paired_prepared_over_per_input', 'pairs_with_lower_prepared_cpu', 'prepared_slot_storage_bytes')
    print(json.dumps({'status': 'PASS', 'dataset': str(path.relative_to(root)),
                      'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                      'panels': [{k: panel[k] for k in fields} for panel in panels]}))


if __name__ == '__main__':
    main()

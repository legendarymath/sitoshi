"""Measure ML-DSA-44 seed expansion with an accumulator borrowed from key outputs.

Run as a standalone Linux process. All seeds are public test fixtures. The two
native paths use the same sampler, multiplication, NTT and stock serialization.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


NATIVE = r'''
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>

using U = uint32_t;
using B = uint8_t;
using W = uint64_t;
constexpr U Q = 8380417;
constexpr U reduce(U x) { return x >= Q ? x - Q : x; }
constexpr U mul(U a, U b) { return U(W(a) * b % Q); }
constexpr U power(U a, U n) {
    U v = 1;
    while (n) {
        if (n & 1) v = mul(v, a);
        a = mul(a, a);
        n >>= 1;
    }
    return v;
}
constexpr auto make_roots() {
    std::array<U, 256> table{};
    for (U i = 0; i < 256; ++i) {
        U rev = 0;
        for (unsigned bit = 0; bit < 8; ++bit) rev = 2 * rev + ((i >> bit) & 1);
        table[i] = power(1753, rev);
    }
    return table;
}
constexpr auto roots = make_roots();
void ntt(U *a) {
    unsigned k = 0;
    for (unsigned width = 128; width; width >>= 1) {
        for (unsigned start = 0; start < 256; start += 2 * width) {
            U z = roots[++k];
            for (unsigned i = start; i < start + width; ++i) {
                U u = a[i], v = mul(z, a[i + width]);
                a[i] = reduce(u + v);
                a[i + width] = reduce(u + Q - v);
            }
        }
    }
}
void inverse(U *a) {
    unsigned k = 256;
    for (unsigned width = 1; width < 256; width <<= 1) {
        for (unsigned start = 0; start < 256; start += 2 * width) {
            U z = Q - roots[--k];
            for (unsigned i = start; i < start + width; ++i) {
                U u = a[i], v = a[i + width];
                a[i] = reduce(u + v);
                a[i + width] = mul(z, reduce(u + Q - v));
            }
        }
    }
    constexpr U scale = power(256, Q - 2);
    for (unsigned i = 0; i < 256; ++i) a[i] = mul(a[i], scale);
}

constexpr W rc[] = {
    0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
    0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
    0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,0x8000808bULL,
    0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
    0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,
    0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,
    0x80000001ULL,0x8000000080008008ULL
};
constexpr unsigned rot[] = {0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
W rol(W x, unsigned n) { return n ? ((x << n) | (x >> (64 - n))) : x; }
void permute(W *a) {
    W c[5], b[25];
    for (W constant : rc) {
        for (int x = 0; x < 5; ++x) c[x] = a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        for (int y = 0; y < 5; ++y) for (int x = 0; x < 5; ++x) {
            W d = c[(x+4)%5] ^ rol(c[(x+1)%5], 1);
            b[y + 5*((2*x+3*y)%5)] = rol(a[x+5*y] ^ d, rot[x+5*y]);
        }
        for (int y = 0; y < 5; ++y) for (int x = 0; x < 5; ++x)
            a[x+5*y] = b[x+5*y] ^ ((~b[(x+1)%5+5*y]) & b[(x+2)%5+5*y]);
        a[0] ^= constant;
    }
}
struct Shake {
    W a[25]{};
    unsigned rate, pos = 0;
    explicit Shake(unsigned r) : rate(r) {}
    void inject(unsigned at, B v) { a[at/8] ^= W(v) << (8*(at%8)); }
    void absorb(const B *p, size_t n) {
        for (size_t i = 0; i < n; ++i) {
            inject(pos++, p[i]);
            if (pos == rate) { permute(a); pos = 0; }
        }
    }
    void finish() { inject(pos, 0x1f); inject(rate-1, 0x80); pos = rate; }
    B next() {
        if (pos == rate) { permute(a); pos = 0; }
        unsigned j = pos++;
        return B(a[j/8] >> (8*(j%8)));
    }
    void read(B *p, size_t n) { for (size_t i = 0; i < n; ++i) p[i] = next(); }
};

// Eight fixed-width fields use exactly 'bits' bytes, with no tail or overread.
template<unsigned bits> void pack8(B *dst, const U *src) {
    U bucket = 0; unsigned used = 0;
    for (unsigned i = 0; i < 8; ++i) {
        bucket |= src[i] << used; used += bits;
        while (used >= 8) { *dst++ = B(bucket); bucket >>= 8; used -= 8; }
    }
}
template<unsigned bits> void unpack8(const B *src, U *dst) {
    U bucket = 0; unsigned used = 0;
    for (unsigned i = 0; i < 8; ++i) {
        while (used < bits) { bucket |= U(*src++) << used; used += 8; }
        dst[i] = bucket & ((1u << bits)-1); bucket >>= bits; used -= bits;
    }
}
void small_poly(const B *rhoprime, B nonce, B *out) {
    Shake x(136); B suffix[] = {nonce, 0};
    x.absorb(rhoprime,64); x.absorb(suffix,2); x.finish();
    U chunk[8]; unsigned accepted = 0;
    while (accepted < 256) {
        B byte = x.next();
        for (unsigned shift : {0u,4u}) {
            U v = (byte >> shift) & 15;
            if (v == 15) continue;
            chunk[accepted%8] = v%5;
            if (++accepted % 8 == 0) { pack8<3>(out,chunk); out += 3; }
            if (accepted == 256) break;
        }
    }
}
U uniform(Shake &x) {
    for (;;) {
        U lo = x.next(); U mid = x.next(); U hi = x.next();
        U v = lo | (mid << 8) | ((hi & 127) << 16);
        if (v < Q) return v;
    }
}
constexpr unsigned rows = 4, pklen = 1312, sklen = 2560;
constexpr unsigned pkrow = 320, skrow = 416, t0off = 896;
static_assert(8*(pkrow + skrow) == 256*23 && Q < (1u << 23));
static_assert(32 + rows*pkrow == pklen && t0off + rows*skrow == sklen);

// 'work' contains one transform polynomial, followed in baseline mode only by
// one accumulator. pk and sk are separate writable outputs owned by this call.
template<bool borrowed> void expand(const B *seed, U *work, B *pk, B *sk) {
    B material[128];
    {
        Shake x(136); const B dims[] = {4,4};
        x.absorb(seed,32); x.absorb(dims,2); x.finish(); x.read(material,128);
    }
    std::memcpy(pk,material,32); std::memcpy(sk,material,32);
    std::memcpy(sk+32,material+96,32);
    for (unsigned i = 0; i < 8; ++i) small_poly(material+32,B(i),sk+128+96*i);
    B *lowrow = pk + 32 + 3*pkrow;
    B *highrow = sk + t0off + 3*skrow;
    for (unsigned r = 0; r < rows; ++r) {
        for (unsigned col = 0; col < 4; ++col) {
            for (unsigned g = 0; g < 32; ++g) {
                U *part = work+8*g;
                unpack8<3>(sk+128+96*col+3*g,part);
                for (unsigned j = 0; j < 8; ++j) part[j] = reduce(Q+2-part[j]);
            }
            ntt(work);
            Shake matrix(168); B index[] = {B(col),B(r)};
            matrix.absorb(material,32); matrix.absorb(index,2); matrix.finish();
            for (unsigned g = 0; g < 32; ++g) {
                U lo[8], hi[8];
                if constexpr (borrowed) {
                    if (col) { unpack8<10>(lowrow+10*g,lo); unpack8<13>(highrow+13*g,hi); }
                }
                for (unsigned j = 0; j < 8; ++j) {
                    unsigned i = 8*g+j;
                    U sum = mul(work[i],uniform(matrix));
                    if (col) {
                        U prev;
                        if constexpr (borrowed) prev = lo[j] | (hi[j] << 10);
                        else prev = work[256+i];
                        sum = reduce(prev+sum);
                    }
                    if (col == 3) work[i] = sum;
                    else if constexpr (borrowed) { lo[j] = sum & 1023; hi[j] = sum >> 10; }
                    else work[256+i] = sum;
                }
                if constexpr (borrowed) {
                    if (col != 3) { pack8<10>(lowrow+10*g,lo); pack8<13>(highrow+13*g,hi); }
                }
            }
        }
        // The fourth column moved every coefficient to work. The last output
        // row is now free, including when this iteration writes the final row.
        inverse(work);
        for (unsigned g = 0; g < 32; ++g) {
            U high[8], low[8], s2[8];
            unpack8<3>(sk+128+96*(4+r)+3*g,s2);
            for (unsigned j = 0; j < 8; ++j) {
                U a = reduce(work[8*g+j] + reduce(Q+2-s2[j]));
                high[j] = (a+4095) >> 13;
                low[j] = 4096 + (high[j] << 13) - a;
            }
            pack8<10>(pk+32+pkrow*r+10*g,high);
            pack8<13>(sk+t0off+skrow*r+13*g,low);
        }
    }
    Shake tr(136); tr.absorb(pk,pklen); tr.finish(); tr.read(sk+64,64);
}
extern "C" int restore(const B *seed, unsigned mode, U *arena, size_t words, B *pk, B *sk) {
    if (!seed || !arena || !pk || !sk || mode > 1 || words < (mode ? 256u : 512u)) return 0;
    if (mode) expand<true>(seed,arena,pk,sk); else expand<false>(seed,arena,pk,sk);
    return 1;
}
'''


ALG = 'ML-DSA-44'
MODES = ('separate', 'borrowed')
WORDS = (512, 256)
PK, SK = 1312, 2560
FLAGS = ['-std=c++17', '-O2', '-fPIC', '-fstack-usage', '-Wall', '-Wextra', '-Werror']


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def stock_pairs(seeds):
    # Use the library actually mapped by liboqs-python. Only key generation in
    # this standalone process sees the deterministic entropy callback.
    maps = Path('/proc/self/maps').read_text().splitlines()
    libs = {line.split()[-1] for line in maps if '/liboqs.so' in line}
    require(len(libs) == 1, 'expected one mapped liboqs.so')
    lib = ct.CDLL(libs.pop())
    callback = ct.CFUNCTYPE(None, ct.c_void_p, ct.c_size_t)
    lib.OQS_randombytes_custom_algorithm.argtypes = [callback]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_randombytes_switch_algorithm.argtypes = [ct.c_char_p]
    lib.OQS_randombytes_switch_algorithm.restype = ct.c_int
    pairs = []
    for seed in seeds:
        requests = []

        @callback
        def entropy(dst, n):
            requests.append(n)
            ct.memmove(dst, seed if n == 32 else bytes(n), n)

        with oqs.Signature(ALG) as signer:
            lib.OQS_randombytes_custom_algorithm(entropy)
            try:
                pk = signer.generate_keypair()
                sk = signer.export_secret_key()
            finally:
                require(lib.OQS_randombytes_switch_algorithm(b'system') == 0, 'restore system RNG')
        require(requests == [32], f'unexpected stock RNG transcript {requests}')
        require((len(pk), len(sk)) == (PK, SK), 'stock key dimensions')
        pairs.append((bytes(pk), bytes(sk)))
    return pairs


class Guarded:
    def __init__(self, size, fill):
        self.size = size
        self.buf = ct.create_string_buffer(size + 32)
        self.ptr = ct.addressof(self.buf) + 16
        self.fill = fill
        ct.memset(ct.addressof(self.buf), fill, size + 32)

    def guards_ok(self):
        guard = bytes([self.fill]) * 16
        return self.buf.raw[:16] == guard and self.buf.raw[-16:] == guard

    def value(self):
        return ct.string_at(self.ptr, self.size)


def buffers(mode, fill):
    return tuple(Guarded(size, fill) for size in (4 * WORDS[mode], PK, SK))


def invoke(fn, seed, mode, bufs, shortage=0):
    arena, pk, sk = bufs
    return fn(seed, mode, arena.ptr, WORDS[mode] - shortage, pk.ptr, sk.ptr)


def validate(fn, seeds, pairs):
    exact = 0
    short = 0
    signed = 0
    for index, (seed, expected) in enumerate(zip(seeds, pairs)):
        message = b'Sitoshi borrowed-row restore test\0' + index.to_bytes(4, 'little')
        for mode in range(2):
            for fill in (0x35, 0xca):
                bufs = buffers(mode, fill)
                require(invoke(fn, seed, mode, bufs, shortage=1) == 0, 'short arena accepted')
                require(all(b.buf.raw == bytes([fill]) * (b.size + 32) for b in bufs), 'write on short arena')
                short += 1
                require(invoke(fn, seed, mode, bufs) == 1, 'restore failed')
                require(all(b.guards_ok() for b in bufs), 'guard changed')
                pair = (bufs[1].value(), bufs[2].value())
                require(pair == expected, f'key bytes differ at fixture {index} mode {mode}')
                exact += 1
            with oqs.Signature(ALG, secret_key=pair[1]) as signer:
                sig = signer.sign(message)
                require(signer.verify(message, sig, expected[0]), 'restored signer failed')
                require(not signer.verify(message+b'!', sig, expected[0]), 'wrong message accepted')
            signed += 1
    return dict(exact_keypair_matches=exact, short_arena_rejections=short,
                stock_signature_checks=signed, wrong_message_rejections=signed)


def measure(fn, seeds, pairs):
    live = [buffers(mode, 0x59) for mode in range(2)]
    raw = {m: [] for m in MODES}
    for trial in range(12):
        order = tuple((trial + i) % len(seeds) for i in range(len(seeds)))
        for mode in ((0, 1) if trial % 2 == 0 else (1, 0)):
            bufs = live[mode]
            begin = time.thread_time_ns()
            for i in order:
                if invoke(fn, seeds[i], mode, bufs) != 1:
                    raise RuntimeError('timed restore failed')
            elapsed = time.thread_time_ns() - begin
            require((bufs[1].value(), bufs[2].value()) == pairs[order[-1]], 'timed output mismatch')
            require(all(b.guards_ok() for b in bufs), 'timed guard changed')
            raw[MODES[mode]].append(elapsed / len(order))
    return raw


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    seeds = [bytes(32), bytes([255])*32] + [hashlib.sha256(f'sitoshi/borrowed-output/v1/{i}'.encode()).digest() for i in range(22)]
    pairs = stock_pairs(seeds)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root/'restore.cpp').write_text(NATIVE)
        compiler = subprocess.check_output(['c++', '--version'], text=True).splitlines()[0]
        subprocess.run(['c++', *FLAGS, '-c', 'restore.cpp', '-o', 'restore.o'], cwd=root, check=True)
        subprocess.run(['c++', '-shared', 'restore.o', '-o', 'restore.so'], cwd=root, check=True)
        lib = ct.CDLL(str(root/'restore.so'))
        fn = lib.restore
        fn.argtypes = [ct.c_void_p, ct.c_uint, ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_void_p]
        fn.restype = ct.c_int
        counts = validate(fn, seeds, pairs)
        raw = measure(fn, seeds, pairs)
        frames = [line for file in sorted(root.glob('*.su')) for line in file.read_text().splitlines()]
        require(frames, 'missing compiler stack receipt')
    delta = [b-a for a, b in zip(raw['separate'], raw['borrowed'])]
    result = dict(status='PASS', algorithm=ALG, stock_seeds=len(seeds), **counts,
                  explicit_polynomial_bytes=dict(zip(MODES, [4*w for w in WORDS])),
                  borrowed_bytes_inside_outputs=320+416, input_seed_bytes=32,
                  output_bytes={'public': PK, 'secret': SK}, forward_ntts_per_mode_per_restore=16,
                  input_plus_outputs_plus_polynomial_bytes=dict(zip(MODES, [32+PK+SK+4*w for w in WORDS])),
                  per_restore_thread_ns=raw, paired_median_borrowed_minus_separate_ns=statistics.median(delta),
                  compiler_stack_frames=frames, compiler=compiler, flags=FLAGS,
                  cpu_affinity=cpu, machine=platform.machine(), liboqs=oqs.oqs_version(),
                  stock_public_corpus_sha256=hashlib.sha256(b''.join(pk for pk, _ in pairs)).hexdigest(),
                  native_source_sha256=hashlib.sha256(NATIVE.encode()).hexdigest(),
                  scope='Seed expansion into caller-owned volatile outputs. Timing includes Python dispatch on one pinned Linux core. Explicit byte totals count the seed, two key outputs and caller polynomial arena. SHAKE state, compiler frames, root table and host overhead are separate. Physical device peak SRAM, secure erasure, leakage and durable backup writes are unmeasured.')
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()

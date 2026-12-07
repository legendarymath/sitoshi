"""Compare two ML-DSA-44 seed restores. All fixtures are public test keys.

Run with Python 3, liboqs, liboqs-python and a C++17 compiler. The child
process supplies public test randomness to stock key generation and exits.
The parent uses the ordinary system RNG for stock signing. The native code
is a measurement implementation. It has no hardware leakage assessment.
"""
import ctypes as ct
import ctypes.util
import hashlib
import json
import os
import platform
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time


ALG = 'ML-DSA-44'
PK = 1312
SK = 2560
N = 24
U8 = ct.c_uint8
PTR = ct.POINTER(U8)
WORDS = {'retained': 5 * 256, 'packed': 2 * 256}
FLAGS = ['-std=c++17', '-O2', '-shared', '-fPIC', '-Wall', '-Wextra', '-Werror', '-fstack-usage']


SOURCE = r'''
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>

using u8 = std::uint8_t;
using u32 = std::uint32_t;
using u64 = std::uint64_t;
constexpr u32 Q = 8380417;
constexpr unsigned N = 256;

static u64 rot(u64 x, unsigned n) {
    return n == 0 ? x : (x << n) | (x >> (64 - n));
}

static void permute(u64 *a) {
    static constexpr unsigned rho[25] = {
        0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14
    };
    u8 lfsr = 1;
    for (unsigned round = 0; round < 24; ++round) {
        u64 col[5] = {}, b[25];
        for (unsigned i = 0; i < 25; ++i) col[i % 5] ^= a[i];
        for (unsigned y = 0; y < 5; ++y) {
            for (unsigned x = 0; x < 5; ++x) {
                unsigned i = x + 5*y;
                u64 theta = a[i] ^ col[(x+4)%5] ^ rot(col[(x+1)%5], 1);
                b[y + 5*((2*x + 3*y)%5)] = rot(theta, rho[i]);
            }
        }
        for (unsigned y = 0; y < 5; ++y) {
            for (unsigned x = 0; x < 5; ++x) {
                a[5*y+x] = b[5*y+x] ^ (~b[5*y+(x+1)%5] & b[5*y+(x+2)%5]);
            }
        }
        for (unsigned j = 0; j < 7; ++j) {
            if (lfsr & 1) a[0] ^= u64(1) << ((1u << j)-1);
            lfsr = u8((unsigned(lfsr) << 1) ^ ((lfsr & 128) ? 0x71u : 0u));
        }
    }
}

struct Shake {
    u64 state[25] = {};
    unsigned pos = 0;
    unsigned rate;
    explicit Shake(unsigned r) : rate(r) {}
    void mix(unsigned i, u8 value) { state[i/8] ^= u64(value) << (8*(i%8)); }
    void put(u8 value) {
        mix(pos++, value);
        if (pos == rate) { permute(state); pos = 0; }
    }
    void absorb(const u8 *p, unsigned n) { for (unsigned i=0; i<n; ++i) put(p[i]); }
    void finish() { mix(pos, 31); mix(rate-1, 128); pos = rate; }
    u8 take() {
        if (pos == rate) { permute(state); pos = 0; }
        unsigned i = pos++;
        return u8(state[i/8] >> (8*(i%8)));
    }
    void read(u8 *out, unsigned n) { for (unsigned i=0; i<n; ++i) out[i] = take(); }
};

static u32 product(u32 a, u32 b) { return u32((u64(a)*b) % Q); }
static u32 add(u32 a, u32 b) { u32 v = a+b; return v >= Q ? v-Q : v; }
static u32 sub(u32 a, u32 b) { return a >= b ? a-b : a+Q-b; }
static u32 power(u32 x, u32 n) {
    u32 result = 1;
    while (n) {
        if (n & 1) result = product(result, x);
        x = product(x, x);
        n >>= 1;
    }
    return result;
}

static const std::array<u32,N>& roots() {
    static const auto table = [] {
        std::array<u32,N> result{};
        for (unsigned i=0; i<N; ++i) {
            unsigned rev = 0;
            for (unsigned j=0; j<8; ++j) rev = 2*rev + ((i>>j)&1);
            result[i] = power(1753, rev);
        }
        return result;
    }();
    return table;
}

static void forward(u32 *p) {
    const auto& z = roots();
    unsigned k = 0;
    for (unsigned len=N/2; len; len/=2) {
        for (unsigned off=0; off<N; off+=2*len) {
            u32 w = z[++k];
            for (unsigned j=off; j<off+len; ++j) {
                u32 a=p[j], t=product(w,p[j+len]);
                p[j]=add(a,t); p[j+len]=sub(a,t);
            }
        }
    }
}

static void inverse(u32 *p) {
    const auto& z = roots();
    unsigned k = N;
    for (unsigned len=1; len<N; len*=2) {
        for (unsigned off=0; off<N; off+=2*len) {
            u32 w = Q-z[--k];
            for (unsigned j=off; j<off+len; ++j) {
                u32 a=p[j], b=p[j+len];
                p[j]=add(a,b); p[j+len]=product(w,sub(a,b));
            }
        }
    }
    static const u32 scale = power(N,Q-2);
    for (unsigned j=0; j<N; ++j) p[j]=product(p[j],scale);
}

struct Writer {
    u8 *out;
    u32 pending = 0;
    unsigned bits = 0;
    void write(u32 value, unsigned width) {
        pending |= value << bits;
        bits += width;
        while (bits >= 8) {
            *out++ = u8(pending); pending >>= 8; bits -= 8;
        }
    }
};

static u32 from_eta_digit(unsigned d) { return d <= 2 ? 2-d : Q+2-d; }

static u32 unpack_small(const u8 *packed, unsigned i) {
    const u8 *p = packed + 3*(i/8);
    u32 word = u32(p[0]) | (u32(p[1])<<8) | (u32(p[2])<<16);
    return from_eta_digit((word >> (3*(i%8))) & 7);
}

static void sample_small(const u8 *noise, unsigned nonce, u8 *packed, u32 *poly) {
    Shake x(136);
    x.absorb(noise,64); x.put(u8(nonce)); x.put(u8(nonce>>8)); x.finish();
    Writer writer{packed};
    unsigned n = 0;
    while (n < N) {
        unsigned byte = x.take();
        for (unsigned shift=0; shift<=4 && n<N; shift+=4) {
            unsigned t = (byte >> shift) & 15;
            if (t == 15) continue;
            unsigned digit = t%5;
            writer.write(digit,3);
            if (poly != nullptr) poly[n] = from_eta_digit(digit);
            ++n;
        }
    }
}

static void accumulate(const u8 *rho, unsigned row, unsigned col, const u32 *s, u32 *acc) {
    Shake x(168);
    x.absorb(rho,32); x.put(u8(col)); x.put(u8(row)); x.finish();
    unsigned j = 0;
    while (j < N) {
        u32 v=x.take(); v |= u32(x.take())<<8; v |= u32(x.take() & 127)<<16;
        if (v >= Q) continue;
        acc[j]=add(acc[j],product(v,s[j]));
        ++j;
    }
}

extern "C" int restore(const u8 *seed, unsigned packed_mode, u32 *arena,
                        std::size_t words, u8 *pk, u8 *sk) {
    if (packed_mode > 1 || words != (packed_mode ? 2u : 5u)*N) return 0;
    u8 expanded[128];
    {
        Shake x(136);
        x.absorb(seed,32); x.put(4); x.put(4); x.finish(); x.read(expanded,128);
    }
    const u8 *rho = expanded, *noise = expanded+32;
    std::memcpy(pk,rho,32); std::memcpy(sk,rho,32); std::memcpy(sk+32,expanded+96,32);
    u32 *acc = arena, *work = arena+N;
    u8 *s1 = sk+128, *s2 = s1+4*96, *t0 = s2+4*96;
    for (unsigned c=0; c<4; ++c) {
        u32 *cached = packed_mode ? nullptr : work+c*N;
        sample_small(noise,c,s1+96*c,cached);
        if (cached) forward(cached);
        sample_small(noise,4+c,s2+96*c,nullptr);
    }
    for (unsigned r=0; r<4; ++r) {
        std::memset(acc,0,N*sizeof(*acc));
        for (unsigned c=0; c<4; ++c) {
            const u32 *transformed = work;
            if (packed_mode) {
                for (unsigned j=0; j<N; ++j) work[j]=unpack_small(s1+96*c,j);
                forward(work);
            } else {
                transformed = work+c*N;
            }
            accumulate(rho,r,c,transformed,acc);
        }
        inverse(acc);
        Writer high{pk+32+320*r}, low{t0+416*r};
        for (unsigned j=0; j<N; ++j) {
            u32 value=add(acc[j],unpack_small(s2+96*r,j));
            u32 hi=(value+4095)>>13;
            int lo=int(value)-int(hi<<13);
            high.write(hi,10); low.write(u32(4096-lo),13);
        }
    }
    Shake h(136); h.absorb(pk,1312); h.finish(); h.read(sk+64,64);
    return 1;
}
'''


def public_seeds():
    label = b'Sitoshi public ML-DSA packed-s1 restore fixture v1/'
    return [bytes(32), bytes([255])*32] + [hashlib.sha256(label + bytes([i])).digest() for i in range(N-2)]


def reference_child():
    lib = ct.CDLL(ctypes.util.find_library('oqs') or 'liboqs.so')
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_keypair.argtypes = [ct.c_void_p, PTR, PTR]
    lib.OQS_SIG_keypair.restype = ct.c_int
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    callback_t = ct.CFUNCTYPE(None, PTR, ct.c_size_t)
    lib.OQS_randombytes_custom_algorithm.argtypes = [callback_t]
    lib.OQS_randombytes_custom_algorithm.restype = None
    handle = lib.OQS_SIG_new(ALG.encode())
    if not handle:
        raise RuntimeError('stock ML-DSA-44 unavailable')
    seed = b''
    used = 0

    @callback_t
    def fixture_random(out, size):
        nonlocal used
        if size > len(seed)-used:
            os._exit(65)
        ct.memmove(out, seed[used:used+size], size)
        used += size

    rows = []
    lib.OQS_randombytes_custom_algorithm(fixture_random)
    for seed in public_seeds():
        used = 0
        pk, sk = (U8*PK)(), (U8*SK)()
        if lib.OQS_SIG_keypair(handle, pk, sk) or used != 32:
            raise RuntimeError('unexpected stock key generation or entropy consumption')
        rows.append([bytes(pk).hex(), bytes(sk).hex()])
    lib.OQS_SIG_free(handle)
    print(json.dumps(rows))


def run():
    import oqs
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    fixture_data = subprocess.check_output([sys.executable, __file__, '--stock-fixtures'], text=True)
    rows = [(seed, bytes.fromhex(pk), bytes.fromhex(sk)) for seed, (pk, sk) in zip(public_seeds(), json.loads(fixture_data), strict=True)]
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp)/'seed_restore.cpp'
        so = Path(tmp)/'seed_restore.so'
        src.write_text(SOURCE)
        subprocess.run(['g++', *FLAGS, src.name, '-o', so.name], cwd=tmp, check=True)
        native = ct.CDLL(str(so)).restore
        native.argtypes = [PTR, ct.c_uint, ct.POINTER(ct.c_uint32), ct.c_size_t, PTR, PTR]
        native.restype = ct.c_int
        jobs = []
        for seed, pk, sk in rows:
            jobs.append(((U8*32).from_buffer_copy(seed), hashlib.sha256(pk).digest(), pk, sk))
        arenas = {mode: (ct.c_uint32*(words+2))() for mode, words in WORDS.items()}
        pointers = {mode: ct.cast(ct.byref(arena, 4), ct.POINTER(ct.c_uint32)) for mode, arena in arenas.items()}
        pk_out, sk_out = (U8*PK)(), (U8*SK)()
        marker = 0x3C3C3C3C
        for arena in arenas.values():
            arena[0] = arena[-1] = marker

        def rebuild(mode, seed, descriptor):
            ok = native(seed, int(mode == 'packed'), pointers[mode], WORDS[mode], pk_out, sk_out)
            if ok != 1:
                raise RuntimeError('native restore refused its assigned workspace')
            return hashlib.sha256(pk_out).digest() == descriptor

        signatures = 0
        with oqs.Signature(ALG) as verifier:
            for index, (seed, descriptor, pk, sk) in enumerate(jobs):
                message = hashlib.sha256(b'public restore payment' + bytes([index])).digest()
                for mode in WORDS:
                    ct.memset(pk_out, 0xA5, PK)
                    ct.memset(sk_out, 0xA5, SK)
                    assert rebuild(mode, seed, descriptor)
                    assert bytes(pk_out) == pk and bytes(sk_out) == sk
                    assert bytes(sk_out[32:64]) == hashlib.shake_256(bytes(seed)+b'\x04\x04').digest(128)[96:]
                    with oqs.Signature(ALG, secret_key=bytes(sk_out)) as signer:
                        sig = signer.sign(message)
                    assert verifier.verify(message, sig, pk)
                    assert not verifier.verify(message+b'!', sig, pk)
                    signatures += 1
                    changed = (U8*32).from_buffer_copy(seed)
                    changed[index%32] ^= 1 << (index%8)
                    assert not rebuild(mode, changed, descriptor)
                    assert not rebuild(mode, seed, jobs[(index+1)%N][1])
                    assert native(seed, int(mode == 'packed'), pointers[mode], WORDS[mode]-1, pk_out, sk_out) == 0
                    assert arenas[mode][0] == arenas[mode][-1] == marker

        raw = {mode: [] for mode in WORDS}
        modes = tuple(WORDS)
        for r in range(10):
            for mode in (modes if r%2 == 0 else modes[::-1]):
                start = time.thread_time_ns()
                for seed, descriptor, _, _ in jobs:
                    if not rebuild(mode, seed, descriptor):
                        raise RuntimeError('timed descriptor mismatch')
                raw[mode].append((time.thread_time_ns()-start)/len(jobs))
        stack = sorted(line for path in Path(tmp).glob('*.su') for line in path.read_text().splitlines())
        if not stack:
            raise RuntimeError('compiler omitted stack-usage records')
        result = {
            'status': 'PASS', 'algorithm': ALG, 'stock_keys': len(jobs), 'exact_keypair_matches': 2*len(jobs),
            'stock_signed_and_verified': signatures, 'wrong_message_rejections': signatures,
            'wrong_seed_or_descriptor_rejections': 4*len(jobs), 'undersized_arena_rejections': 2*len(jobs),
            'seed_bytes': 32, 'external_test_descriptor_bytes': 32, 'public_output_bytes': PK, 'secret_output_bytes': SK,
            'polynomial_arena_bytes': {mode: 4*words for mode, words in WORDS.items()},
            'packed_s1_bytes_reused_inside_secret_output': 384, 'forward_ntts_per_restore': {'retained': 4, 'packed': 16},
            'raw_thread_ns_per_restore': raw, 'median_thread_ns_per_restore': {k: statistics.median(v) for k,v in raw.items()},
            'paired_median_packed_minus_retained_ns': statistics.median(p-r for p,r in zip(raw['packed'], raw['retained'])),
            'compiler_stack_rows': stack, 'cpu_affinity': cpu, 'machine': platform.machine(), 'liboqs': oqs.oqs_version(),
            'compiler': subprocess.check_output(['g++','--version'], text=True).splitlines()[0], 'flags': FLAGS,
            'native_sha256': hashlib.sha256(SOURCE.encode()).hexdigest(),
            'corpus_public_sha256': hashlib.sha256(b''.join(pk for _,pk,_ in rows)).hexdigest(),
            'scope': 'Both paths start with a public test seed and emit both complete stock keys. Warm Linux timings include native key generation, Python dispatch and SHA-256 comparison with a separately supplied descriptor. Sizes cover explicit polynomial arrays. Key I/O, the shared root table, SHAKE state and compiler stack frames are separate. The descriptor tests assume an independently preserved digest. Device SRAM, secure erasure, physical leakage and wallet backup authentication are outside this measurement.'
        }
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with executable assertions enabled')
    if sys.argv[1:] == ['--stock-fixtures']:
        reference_child()
    elif not sys.argv[1:]:
        run()
    else:
        raise SystemExit('unexpected argument')

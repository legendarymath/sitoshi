"""Measure two ML-DSA-44 expanded-key restore schedules against stock liboqs.

The caller supplies an independently saved SHA-256 commitment to the raw public
key. This experiment checks public-key consistency. Authenticated backup storage
also needs to protect the private signing-randomness field K. Never log keys.
"""
import ctypes as ct
import hashlib
import hmac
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
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#define N 256u
#define Q 8380417u
#define K 4u
#define RATE 168u

static uint32_t twiddle[N], inv_n;

static uint32_t mul(uint32_t a, uint32_t b) {
    return (uint32_t)(((uint64_t)a * b) % Q);
}
static uint32_t add(uint32_t a, uint32_t b) {
    uint32_t x = a + b;
    return x >= Q ? x - Q : x;
}
static uint32_t sub(uint32_t a, uint32_t b) {
    return a >= b ? a - b : a + Q - b;
}
static uint32_t power(uint32_t base, uint32_t exp) {
    uint32_t value = 1;
    while (exp) {
        if (exp & 1u) value = mul(value, base);
        base = mul(base, base);
        exp >>= 1;
    }
    return value;
}
void init_tables(void) {
    for (unsigned i = 0; i < N; ++i) {
        unsigned rev = 0;
        for (unsigned b = 0; b < 8; ++b) rev = (rev << 1) | ((i >> b) & 1u);
        twiddle[i] = power(1753, rev);
    }
    inv_n = power(N, Q - 2);
}
static void forward(uint32_t *a) {
    unsigned k = 0;
    for (unsigned half = N/2; half; half >>= 1) {
        for (unsigned start = 0; start < N; start += 2*half) {
            uint32_t z = twiddle[++k];
            for (unsigned j = start; j < start + half; ++j) {
                uint32_t u = a[j], v = mul(z, a[j + half]);
                a[j] = add(u, v);
                a[j + half] = sub(u, v);
            }
        }
    }
}
static void inverse(uint32_t *a) {
    unsigned k = N;
    for (unsigned half = 1; half < N; half <<= 1) {
        for (unsigned start = 0; start < N; start += 2*half) {
            uint32_t z = Q - twiddle[--k];
            for (unsigned j = start; j < start + half; ++j) {
                uint32_t u = a[j], v = a[j + half];
                a[j] = add(u, v);
                a[j + half] = mul(z, sub(u, v));
            }
        }
    }
    for (unsigned j = 0; j < N; ++j) a[j] = mul(a[j], inv_n);
}

/* SHAKE128 over the fixed 34-byte ExpandA input. The cursor can squeeze
   arbitrarily many rate blocks, including when rejection sampling runs long. */
typedef struct { uint64_t lane[25]; unsigned pos; } xof;
static uint64_t rol(uint64_t x, unsigned r) { return (x << r) | (x >> (64-r)); }
static void permute(uint64_t *a) {
    static const uint64_t rc[24] = {
        0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
        0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
        0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
        0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
        0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
        0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL
    };
    static const unsigned dst[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
    static const unsigned rot[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
    uint64_t c[5];
    for (unsigned r = 0; r < 24; ++r) {
        for (unsigned x = 0; x < 5; ++x) c[x] = a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        for (unsigned x = 0; x < 5; ++x) {
            uint64_t t = c[(x+4)%5] ^ rol(c[(x+1)%5], 1);
            for (unsigned j = x; j < 25; j += 5) a[j] ^= t;
        }
        uint64_t t = a[1];
        for (unsigned i = 0; i < 24; ++i) {
            uint64_t old = a[dst[i]];
            a[dst[i]] = rol(t, rot[i]);
            t = old;
        }
        for (unsigned j = 0; j < 25; j += 5) {
            memcpy(c, a+j, sizeof(c));
            for (unsigned x = 0; x < 5; ++x) a[j+x] = c[x] ^ ((~c[(x+1)%5]) & c[(x+2)%5]);
        }
        a[0] ^= rc[r];
    }
}
static void start_xof(xof *s, const uint8_t *rho, unsigned row, unsigned col) {
    memset(s, 0, sizeof(*s));
    for (unsigned j = 0; j < 32; ++j) s->lane[j/8] |= (uint64_t)rho[j] << (8*(j%8));
    s->lane[4] = col | ((uint64_t)row << 8) | ((uint64_t)31 << 16);
    s->lane[20] = (uint64_t)128 << 56;
    permute(s->lane);
}
static unsigned byte(xof *s) {
    if (s->pos == RATE) { permute(s->lane); s->pos = 0; }
    unsigned p = s->pos++;
    return (unsigned)((s->lane[p/8] >> (8*(p%8))) & 255);
}
void xof_probe(const uint8_t *rho, unsigned row, unsigned col, uint8_t *out, size_t n) {
    xof s;
    start_xof(&s, rho, row, col);
    for (size_t i = 0; i < n; ++i) out[i] = (uint8_t)byte(&s);
}
static uint32_t coefficient(xof *s) {
    uint32_t v;
    do {
        v = byte(s);
        v |= byte(s) << 8;
        v |= (byte(s) & 127u) << 16;
    } while (v >= Q);
    return v;
}
static unsigned bits(const uint8_t *p, unsigned index, unsigned width) {
    unsigned v = 0, start = index * width;
    for (unsigned b = 0; b < width; ++b) {
        unsigned at = start + b;
        v |= ((p[at/8] >> (at%8)) & 1u) << b;
    }
    return v;
}
static int eta(const uint8_t *p, unsigned i, uint32_t *out) {
    unsigned v = bits(p, i, 3);
    if (v > 4) return 0;
    *out = sub(2, v);
    return 1;
}
size_t arena_words(unsigned full) { return (K + 1 + (full ? K*K : 0))*N; }

/* The arena holds transformed s1, a row accumulator and the optional matrix.
   I/O and automatic frames are outside it. Output is valid only on success. */
int restore_pk(const uint8_t *sk, size_t sklen, uint8_t *pk, size_t pklen,
               uint32_t *arena, size_t words, unsigned full) {
    if (sklen != 2560 || pklen != 1312 || full > 1 || words != arena_words(full)) return 0;
    uint32_t *acc = arena + K*N;
    uint32_t *matrix = acc + N;
    xof s;
    for (unsigned col = 0; col < K; ++col) {
        uint32_t *v = arena + col*N;
        for (unsigned j = 0; j < N; ++j) if (!eta(sk+128+96*col,j,v+j)) return 0;
        forward(v);
    }
    if (full) {
        for (unsigned row = 0; row < K; ++row) for (unsigned col = 0; col < K; ++col) {
            start_xof(&s, sk, row, col);
            uint32_t *entry = matrix + (row*K+col)*N;
            for (unsigned j = 0; j < N; ++j) entry[j] = coefficient(&s);
        }
    }
    memcpy(pk, sk, 32);
    memset(pk+32, 0, pklen-32);
    for (unsigned row = 0; row < K; ++row) {
        memset(acc, 0, N*sizeof(*acc));
        for (unsigned col = 0; col < K; ++col) {
            const uint32_t *v = arena + col*N;
            const uint32_t *entry = full ? matrix + (row*K+col)*N : NULL;
            if (!full) start_xof(&s, sk, row, col);
            for (unsigned j = 0; j < N; ++j) {
                uint32_t a = full ? entry[j] : coefficient(&s);
                acc[j] = add(acc[j], mul(a, v[j]));
            }
        }
        inverse(acc);
        for (unsigned j = 0; j < N; ++j) {
            uint32_t e;
            if (!eta(sk+512+96*row,j,&e)) return 0;
            uint32_t t = add(acc[j], e), hi = (t + 4095) >> 13;
            int32_t lo = (int32_t)t - (int32_t)(hi << 13);
            if ((unsigned)(4096-lo) != bits(sk+896+416*row,j,13)) return 0;
            unsigned offset = 10*j;
            for (unsigned b = 0; b < 10; ++b) {
                unsigned at = offset + b;
                pk[32+320*row+at/8] |= (uint8_t)(((hi >> b)&1u) << (at%8));
            }
        }
    }
    return 1;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def build(directory):
    source = directory / 'restore.c'
    source.write_text(NATIVE, encoding='ascii')
    flags = ['-std=c11', '-O2', '-fPIC', '-fstack-usage', '-Wall', '-Wextra', '-Werror']
    subprocess.run(['cc', *flags, '-c', 'restore.c', '-o', 'restore.o'], cwd=directory, check=True)
    subprocess.run(['cc', '-shared', 'restore.o', '-o', 'restore.so'], cwd=directory, check=True)
    lib = ct.CDLL(str(directory / 'restore.so'))
    buf = ct.POINTER(ct.c_uint8)
    lib.init_tables.argtypes = []
    lib.init_tables.restype = None
    lib.init_tables()
    lib.arena_words.argtypes = [ct.c_uint]
    lib.arena_words.restype = ct.c_size_t
    lib.restore_pk.argtypes = [ct.c_char_p, ct.c_size_t, buf, ct.c_size_t, ct.POINTER(ct.c_uint32), ct.c_size_t, ct.c_uint]
    lib.restore_pk.restype = ct.c_int
    lib.xof_probe.argtypes = [ct.c_char_p, ct.c_uint, ct.c_uint, buf, ct.c_size_t]
    lib.xof_probe.restype = None
    return lib, flags, (directory / 'restore.su').read_text().splitlines()


class Restore:
    def __init__(self, lib, full):
        self.lib = lib
        self.full = full
        self.arena = (ct.c_uint32 * lib.arena_words(full))()
        self.output = (ct.c_uint8 * 1312)()

    def checked(self, sk, commitment):
        if not self.lib.restore_pk(sk, len(sk), self.output, len(self.output), self.arena, len(self.arena), self.full):
            return None
        pk = bytes(self.output)
        if not hmac.compare_digest(hashlib.shake_256(pk).digest(64), sk[64:128]):
            return None
        return pk if hmac.compare_digest(hashlib.sha256(pk).digest(), commitment) else None


def changed(data, pos, mask=1):
    return data[:pos] + bytes([data[pos] ^ mask]) + data[pos+1:]


def check_xof(lib):
    rho = bytes(range(32))
    expected_size = 5 * 168 + 1
    for row in range(4):
        for col in range(4):
            out = (ct.c_uint8 * expected_size)()
            lib.xof_probe(rho, row, col, out, len(out))
            expected = hashlib.shake_128(rho + bytes([col, row])).digest(len(out))
            require(bytes(out) == expected, 'SHAKE128 cursor or matrix domain mismatch')


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as temp:
        lib, flags, frames = build(Path(temp))
        check_xof(lib)
        paths = {'materialized': Restore(lib, 1), 'streamed': Restore(lib, 0)}
        rows = []
        negative_checks = private_field_controls = stock_checks = 0
        for i in range(24):
            digest = hashlib.sha256(b'Sitoshi/ML-DSA-44/descriptor-restore/' + i.to_bytes(4, 'big')).digest()
            with oqs.Signature('ML-DSA-44') as signer:
                pk = signer.generate_keypair()
                sk = signer.export_secret_key()
                sig = signer.sign(digest)
                commitment = hashlib.sha256(pk).digest()
                for path in paths.values():
                    got = path.checked(sk, commitment)
                    require(got == pk and signer.verify(digest, sig, got), 'stock public-key or payment mismatch')
                    stock_checks += 1
                    for pos in (0, 64, 128, 512, 896, 2559):
                        require(path.checked(changed(sk, pos), commitment) is None, f'accepted changed byte {pos}')
                        negative_checks += 1
                    for bad in (sk[:-1], sk + b'\x00', sk[:128] + bytes([sk[128] | 7]) + sk[129:]):
                        require(path.checked(bad, commitment) is None, 'accepted malformed backup')
                        negative_checks += 1
                    require(path.checked(sk, changed(commitment, 0)) is None, 'accepted wrong descriptor')
                    negative_checks += 1
                    require(path.checked(changed(sk, 32), commitment) == pk, 'unexpected public binding of K')
                    private_field_controls += 1
            rows.append((sk, commitment, pk))
        times = {name: [] for name in paths}
        for trial in range(10):
            order = list(paths) if trial % 2 == 0 else list(reversed(paths))
            for name in order:
                start = time.thread_time_ns()
                for sk, commitment, pk in rows:
                    require(paths[name].checked(sk, commitment) == pk, 'timed restore mismatch')
                times[name].append((time.thread_time_ns() - start) / len(rows))
        arena_bytes = {name: ct.sizeof(path.arena) for name, path in paths.items()}
        require(arena_bytes['streamed'] < arena_bytes['materialized'], 'matrix buffer still allocated')
        print(json.dumps({
            'status': 'PASS', 'algorithm': 'ML-DSA-44', 'keys': len(rows), 'stock_payment_checks': stock_checks,
            'rejected_controls': negative_checks, 'private_K_changes_with_same_descriptor': private_field_controls,
            'polynomial_arena_bytes': arena_bytes, 'arena_bytes_saved': arena_bytes['materialized'] - arena_bytes['streamed'],
            'input_sk_bytes': len(rows[0][0]), 'output_pk_bytes': len(rows[0][2]),
            'compiler_stack_usage_rows': frames, 'thread_ns_per_restore': times,
            'median_thread_ns_per_restore': {k: statistics.median(v) for k, v in times.items()},
            'paired_median_stream_minus_materialized_ns': statistics.median(a-b for a,b in zip(times['streamed'], times['materialized'])),
            'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0], 'flags': flags,
            'liboqs': oqs.oqs_version(), 'machine': platform.machine(), 'cpu': cpu,
            'native_source_sha256': hashlib.sha256(NATIVE.encode('ascii')).hexdigest(),
            'public_corpus_sha256': hashlib.sha256(b''.join(pk for _, _, pk in rows)).hexdigest(),
            'scope': 'Fresh software keys. Timing includes C reconstruction, Python dispatch, public-key copies, both descriptor checks and equality with the stock key. Buffers are reused between runs. Arena counts cover explicit polynomial storage. Compiler rows describe individual native frames. Total device SRAM, signing latency and physical leakage require separate measurements. This benchmark retains test keys in host memory.'
        }, sort_keys=True))


if __name__ == '__main__':
    main()

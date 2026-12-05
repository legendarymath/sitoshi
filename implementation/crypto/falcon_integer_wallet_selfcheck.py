"""Measure a Falcon-padded-512 post-signature check on the Core pod.

The C path implements the historical padded Falcon wire format. It uses public
inputs, a streaming SHAKE256 challenge, and schoolbook negacyclic multiplication.
It calls neither liboqs nor a floating-point routine. liboqs supplies independent
signatures and comparison verdicts. RunPod timings describe the host CPU.
"""
import ctypes as ct
import hashlib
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


C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>

#define N 512
#define Q 12289
#define RATE 136

struct xof { uint64_t a[25]; size_t pos; };
struct work { struct xof x; uint16_t h[N]; int16_t s2[N]; };
struct reader { const uint8_t *p; size_t bit, end; };

static uint64_t rol(uint64_t x, unsigned n) {
    return (x << n) | (x >> (64 - n));
}

static void permute(uint64_t a[25]) {
    static const unsigned rot[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
    static const unsigned dst[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
    static const uint64_t rc[24] = {
        0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
        0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
        0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
        0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
        0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
        0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
    uint64_t t[5];
    for (unsigned r = 0; r < 24; ++r) {
        for (unsigned x = 0; x < 5; ++x)
            t[x] = a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20];
        for (unsigned x = 0; x < 5; ++x) {
            uint64_t d = t[(x+4)%5] ^ rol(t[(x+1)%5], 1);
            for (unsigned y = 0; y < 25; y += 5) a[y+x] ^= d;
        }
        uint64_t carry = a[1];
        for (unsigned i = 0; i < 24; ++i) {
            uint64_t old = a[dst[i]];
            a[dst[i]] = rol(carry, rot[i]);
            carry = old;
        }
        for (unsigned y = 0; y < 25; y += 5) {
            for (unsigned x = 0; x < 5; ++x) t[x] = a[y+x];
            for (unsigned x = 0; x < 5; ++x) a[y+x] = t[x] ^ (~t[(x+1)%5] & t[(x+2)%5]);
        }
        a[0] ^= rc[r];
    }
}

static void xor_byte(struct xof *x, size_t i, uint8_t b) {
    x->a[i/8] ^= (uint64_t)b << (8*(i%8));
}
static void absorb(struct xof *x, const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        xor_byte(x, x->pos++, p[i]);
        if (x->pos == RATE) { permute(x->a); x->pos = 0; }
    }
}
static void finish(struct xof *x) {
    xor_byte(x, x->pos, 0x1f);
    xor_byte(x, RATE-1, 0x80);
    x->pos = RATE;
}
static uint8_t squeeze(struct xof *x) {
    if (x->pos == RATE) { permute(x->a); x->pos = 0; }
    size_t i = x->pos++;
    return (uint8_t)(x->a[i/8] >> (8*(i%8)));
}
void shake_test(const uint8_t *p, size_t n, uint8_t *out, size_t count) {
    struct xof x = {0};
    absorb(&x, p, n);
    finish(&x);
    for (size_t i = 0; i < count; ++i) out[i] = squeeze(&x);
}
static unsigned point(struct xof *x) {
    unsigned v;
    do {
        v = (unsigned)squeeze(x) << 8;
        v |= squeeze(x);
    } while (v >= 5*Q);
    return v % Q;
}
static int bits(struct reader *r, unsigned width) {
    if (width > r->end - r->bit) return -1;
    int v = 0;
    for (unsigned j = 0; j < width; ++j) {
        size_t i = r->bit++;
        v = 2*v + ((r->p[i/8] >> (7-i%8)) & 1);
    }
    return v;
}
static int unpack(struct work *w, const uint8_t *pk, const uint8_t *sig) {
    struct reader key = {pk+1, 0, 896*8};
    struct reader s = {sig+41, 0, 625*8};
    for (unsigned i = 0; i < N; ++i) {
        int h = bits(&key, 14);
        if (h < 0 || h >= Q) return 0;
        w->h[i] = (uint16_t)h;
        int lo = bits(&s, 8);
        if (lo < 0) return 0;
        int mag = lo & 127;
        int stop;
        while ((stop = bits(&s, 1)) == 0) {
            mag += 128;
            if (mag > 2047) return 0;
        }
        if (stop < 0 || ((lo & 128) && mag == 0)) return 0;
        w->s2[i] = (int16_t)((lo & 128) ? -mag : mag);
    }
    while (s.bit < s.end) if (bits(&s, 1) != 0) return 0;
    return 1;
}
size_t workspace_bytes(void) { return sizeof(struct work); }
int check(struct work *w, const uint8_t *pk, size_t pn, const uint8_t *sig,
          size_t sn, const uint8_t *msg, size_t mn) {
    if (pn != 897 || sn != 666 || pk[0] != 0x09 || sig[0] != 0x39) return 0;
    if (!unpack(w, pk, sig)) return 0;
    w->x = (struct xof){0};
    absorb(&w->x, sig+1, 40);
    absorb(&w->x, msg, mn);
    finish(&w->x);
    uint64_t norm = 0;
    for (int i = 0; i < N; ++i) {
        int64_t residual = point(&w->x);
        /* X^N = -1. The sum needs more than 32 signed bits. */
        for (int j = 0; j <= i; ++j) residual -= (int64_t)w->h[i-j] * w->s2[j];
        for (int j = i+1; j < N; ++j) residual += (int64_t)w->h[N+i-j] * w->s2[j];
        residual %= Q;
        if (residual > Q/2) residual -= Q;
        if (residual < -Q/2) residual += Q;
        int64_t z = w->s2[i];
        norm += (uint64_t)(residual*residual + z*z);
        if (norm > 34034726ULL) return 0;
    }
    return 1;
}
'''


def require(condition, description):
    if not condition:
        raise RuntimeError(description)


def median_us(fn, repetitions=21):
    require(fn(), 'timing warmup rejected the valid spend digest')
    samples = []
    for _ in range(repetitions):
        start = time.perf_counter_ns()
        valid = fn()
        samples.append(time.perf_counter_ns() - start)
        require(valid, 'timed verification failed')
    return statistics.median(samples) / 1000


def run(build):
    compiler = shutil.which('gcc')
    require(compiler, 'gcc required for the per-function stack report')
    (build / 'check.c').write_text(C_SOURCE, encoding='utf-8')
    flags = ['-std=c11', '-O2', '-fPIC', '-fno-inline', '-fstack-usage', '-Wall', '-Wextra', '-Werror']
    subprocess.run([compiler, *flags, '-c', 'check.c', '-o', 'check.o'], cwd=build, check=True)
    subprocess.run([compiler, '-shared', 'check.o', '-o', 'check.so'], cwd=build, check=True)
    lib = ct.CDLL(str(build / 'check.so'))
    lib.workspace_bytes.argtypes = []
    lib.workspace_bytes.restype = ct.c_size_t
    lib.check.argtypes = [ct.c_void_p, ct.c_char_p, ct.c_size_t, ct.c_char_p, ct.c_size_t, ct.c_char_p, ct.c_size_t]
    lib.check.restype = ct.c_int
    lib.shake_test.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_void_p, ct.c_size_t]
    lib.shake_test.restype = None
    scratch_bytes = lib.workspace_bytes()
    scratch = (ct.c_uint64 * ((scratch_bytes + 7) // 8))()

    def independent(pk, sig, msg):
        return bool(lib.check(scratch, pk, len(pk), sig, len(sig), msg, len(msg)))

    shake_lengths = (0, 1, 32, 135, 136, 137, 271, 272, 273)
    for n in shake_lengths:
        msg = hashlib.shake_256(str(n).encode()).digest(n)
        out = ct.create_string_buffer(513)
        lib.shake_test(msg, n, out, len(out))
        require(out.raw == hashlib.shake_256(msg).digest(len(out)), f'SHAKE256 failed at {n} bytes')

    algo = 'Falcon-padded-512'
    counts = {}
    rows = []
    with oqs.Signature(algo) as signer, oqs.Signature(algo) as other:
        pk = signer.generate_keypair()
        second_pk = other.generate_keypair()
        for n in (1, 32, 95, 96, 97, 232, 273):
            msg = hashlib.shake_256(f'Sitoshi/Falcon-wallet-check/{n}'.encode()).digest(n)
            for key, device, foreign in ((pk, signer, second_pk), (second_pk, other, pk)):
                sig = device.sign(msg)
                require((len(key), len(sig)) == (897, 666), 'unexpected provider format')
                controls = [
                    ('valid', key, sig, msg, True),
                    ('different_message', key, sig, msg + b'!', False),
                    ('different_key', foreign, sig, msg, False),
                    ('changed_nonce', key, sig[:1] + bytes([sig[1] ^ 1]) + sig[2:], msg, False),
                ]
                for name, k, s, m, expected in controls:
                    require(independent(k, s, m) == expected, f'C verdict failed: {name}/{n}')
                    require(bool(device.verify(m, s, k)) == expected, f'liboqs verdict failed: {name}/{n}')
                    counts[name] = counts.get(name, 0) + 1
                if n == 32:
                    rows.append({'input_sha256': hashlib.sha256(key + sig + msg).hexdigest(),
                                 'integer_median_us': median_us(lambda: independent(key, sig, msg)),
                                 'liboqs_median_us': median_us(lambda: device.verify(msg, sig, key))})
    stack = (build / 'check.su').read_text().splitlines()
    require(any(':check\t' in line for line in stack), 'missing verifier stack frame')
    return {'algorithm': algo, 'provider_version': oqs.oqs_version(), 'host': platform.machine(),
            'cpu': next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.processor()),
            'compiler': subprocess.check_output([compiler, '-dumpfullversion'], text=True).strip(),
            'flags': flags, 'integer_verifier_source_sha256': hashlib.sha256(C_SOURCE.encode()).hexdigest(),
            'caller_workspace_bytes': scratch_bytes, 'compiler_stack_frames': stack,
            'memory_scope': 'Workspace excludes caller-owned input buffers and stack. GCC lists individual frames, not a measured device stack peak.',
            'timing_scope': 'Valid 32-byte messages, 21 calls per key per verifier, warm host CPU, Python binding overhead included.',
            'shake_input_lengths': shake_lengths, 'matched_verdicts_by_control': counts,
            'timing_by_fresh_key': rows, 'scope': 'Historical padded Falcon verification after signing. Device signing, sampler and FN-DSA interoperability remain open.'}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(run(Path(os.path.abspath(directory))), sort_keys=True))

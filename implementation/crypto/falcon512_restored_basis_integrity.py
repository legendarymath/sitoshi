"""Check a disposable Falcon-padded-512 backup against its expected public key.

The key format and signing oracle are the installed liboqs Falcon implementation.
The native path uses one byte per recovered G coefficient. NumPy independently
unpacks the keys and evaluates the same relations using ordinary convolution.
Run as a benchmark on public research fixtures only. The checker is variable-time.
"""
import ctypes
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np
import oqs


ALG = 'Falcon-padded-512'
N = 512
Q = 12289
F_OFFSET = 769
C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>

#define N 512
#define Q 12289

/* Return codes: 0 valid, 1 framing, 2 encoding, 3 nonunit f,
   4 public relation, 5 G out of range, 6 integer determinant. */
static unsigned field(const uint8_t *p, unsigned i, unsigned width) {
    unsigned bit = i * width;
    unsigned offset = bit / 8;
    unsigned have = 8 - bit % 8;
    unsigned v = p[offset] & ((1u << have) - 1u);
    while (have < width) {
        v = (v << 8) | p[++offset];
        have += 8;
    }
    return v >> (have - width);
}

static int signed_field(unsigned v, int modulus) {
    return v >= (unsigned)(modulus / 2) ? (int)v - modulus : (int)v;
}

static int small(const uint8_t *p, unsigned i) {
    return signed_field(field(p, i, 6), 64);
}

static int large(const uint8_t *p, unsigned i) {
    return signed_field(p[i], 256);
}

static int residue(int64_t x) {
    int r = (int)(x % Q);
    return r < 0 ? r + Q : r;
}

static int modpow(int x, unsigned e) {
    int y = 1;
    while (e) {
        if (e & 1) y = y * x % Q;
        x = x * x % Q;
        e >>= 1;
    }
    return y;
}

static int unit_f(const uint8_t *f) {
    /* Q-1 = 12 * 1024. Check every root of X^512+1 in F_Q. */
    int psi = 0;
    for (int base = 2; base < Q; ++base) {
        psi = modpow(base, 12);
        if (modpow(psi, N) == Q - 1) break;
    }
    if (modpow(psi, N) != Q - 1) return 0;
    int step = psi * psi % Q;
    int x = psi;
    for (int j = 0; j < N; ++j) {
        int y = 0;
        for (int i = N - 1; i >= 0; --i) y = (y * x + small(f, i)) % Q;
        if (y == 0) return 0;
        x = x * step % Q;
    }
    return 1;
}

static int check_rows(const uint8_t *sk, const uint8_t *pk, int8_t *G) {
    const uint8_t *f = sk + 1, *g = sk + 385, *F = sk + 769, *h = pk + 1;
    for (int i = 0; i < N; ++i) {
        if (small(f, i) == -32 || small(g, i) == -32 || large(F, i) == -128 ||
            field(h, i, 14) >= Q) return 2;
    }
    if (!unit_f(f)) return 3;
    for (int k = 0; k < N; ++k) {
        int64_t fh = 0, Fh = 0;
        for (int i = 0; i < N; ++i) {
            int j = k - i;
            int coeff = (int)field(h, (unsigned)(j < 0 ? j + N : j), 14);
            if (j < 0) coeff = -coeff;
            fh += small(f, i) * coeff;
            Fh += large(F, i) * coeff;
        }
        if (residue(fh - small(g, k)) != 0) return 4;
        int v = residue(Fh);
        if (v > Q / 2) v -= Q;
        if (v < -127 || v > 127) return 5;
        G[k] = (int8_t)v;
    }
    for (int k = 0; k < N; ++k) {
        int64_t d = 0;
        for (int i = 0; i < N; ++i) {
            int j = k - i;
            int idx = j < 0 ? j + N : j;
            int term = small(f, i) * G[idx] - small(g, i) * large(F, idx);
            d += j < 0 ? -term : term;
        }
        if (d != (k == 0 ? Q : 0)) return 6;
    }
    return 0;
}

int check_backup(const uint8_t *sk, size_t sklen, const uint8_t *pk, size_t pklen) {
    if (!sk || !pk || sklen != 1281 || pklen != 897 || sk[0] != 0x59 || pk[0] != 9)
        return 1;
    int8_t G[N];
    int result = check_rows(sk, pk, G);
    volatile int8_t *wipe = G;
    for (size_t i = 0; i < sizeof G; ++i) wipe[i] = 0;
    return result;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def unpack(data, width, signed=False):
    bits = np.unpackbits(np.frombuffer(data, dtype=np.uint8)).reshape(N, width)
    values = bits @ (1 << np.arange(width - 1, -1, -1, dtype=np.int64))
    if signed:
        values = np.where(values >= 1 << (width - 1), values - (1 << width), values)
    return values


def ring_mul(a, b):
    product = np.convolve(a, b)
    low = product[:N].copy()
    low[:-1] -= product[N:]
    return low


def oracle(sk, pk, roots):
    if len(sk) != 1281 or len(pk) != 897 or sk[0] != 0x59 or pk[0] != 9:
        return 1
    f = unpack(sk[1:385], 6, True)
    g = unpack(sk[385:F_OFFSET], 6, True)
    big_f = np.frombuffer(sk[F_OFFSET:], dtype=np.int8).astype(np.int64)
    h = unpack(pk[1:], 14)
    if np.any(f == -32) or np.any(g == -32) or np.any(big_f == -128) or np.any(h >= Q):
        return 2
    values = np.zeros(N, dtype=np.int64)
    for coefficient in reversed(f):
        values = (values * roots + coefficient) % Q
    if np.any(values == 0):
        return 3
    if np.any((ring_mul(f, h) - g) % Q):
        return 4
    big_g = (ring_mul(big_f, h) + Q // 2) % Q - Q // 2
    if np.any(np.abs(big_g) > 127):
        return 5
    determinant = ring_mul(f, big_g) - ring_mul(g, big_f)
    return 0 if determinant[0] == Q and np.all(determinant[1:] == 0) else 6


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    # Independent exhaustive enumeration avoids relying on the C root generator.
    roots = np.array([x for x in range(1, Q) if pow(x, N, Q) == Q - 1], dtype=np.int64)
    require(len(roots) == N, 'wrong number of negacyclic roots')
    rows = []
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        (work / 'basis.c').write_text(C_SOURCE, encoding='ascii')
        flags = ['-std=c99', '-O2', '-fPIC', '-fstack-usage']
        subprocess.run(['gcc', *flags, '-c', 'basis.c', '-o', 'basis.o'], cwd=work, check=True)
        subprocess.run(['gcc', '-shared', 'basis.o', '-o', 'basis.so'], cwd=work, check=True)
        frames = (work / 'basis.su').read_text().splitlines()
        library = ctypes.CDLL(str(work / 'basis.so'))
        check = library.check_backup
        check.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p, ctypes.c_size_t]
        check.restype = ctypes.c_int

        def run(sk, pk):
            return check(sk, len(sk), pk, len(pk))

        for fixture in range(24):
            with oqs.Signature(ALG) as source:
                pk = source.generate_keypair()
                sk = source.export_secret_key()
            require(len(sk) == 1281 and len(pk) == 897, 'unexpected stock key lengths')
            # Only ephemeral locally generated keys enter this process.
            digest = hashlib.sha256(b'Sitoshi Falcon backup check v1' + fixture.to_bytes(4, 'big') + pk).digest()
            with oqs.Signature(ALG, secret_key=sk) as restored:
                sig = restored.sign(digest)
                require(len(sig) == 666 and restored.verify(digest, sig, pk), 'restored signing failed')
            controls = [
                ('original', sk, pk, 0),
                ('lost_F', sk[:F_OFFSET] + bytes(N), pk, 6),
                ('forbidden_F', sk[:F_OFFSET] + b'\x80' + sk[F_OFFSET + 1:], pk, 2),
                ('nonunit_f', sk[:1] + bytes(384) + sk[385:], pk, 3),
                ('short_backup', sk[:-1], pk, 1),
                ('short_public_key', sk, pk[:-1], 1),
                ('wrong_public_header', sk, bytes([8]) + pk[1:], 1),
            ]
            for name, candidate, expected_pk, expected in controls:
                result = run(candidate, expected_pk)
                require(result == oracle(candidate, expected_pk, roots) == expected,
                        f'fixture {fixture}, control {name}, result {result}, expected {expected}')
            # This public coefficient change is canonical and changes f*h because f is a unit.
            h0 = int.from_bytes(pk[1:3], 'big') >> 2
            prefix = (((h0 + 1) % Q) << 2) | (pk[2] & 3)
            other_pk = pk[:1] + prefix.to_bytes(2, 'big') + pk[3:]
            require(oracle(sk, other_pk, roots) == run(sk, other_pk) == 4, 'receiving key mismatch missed')
            samples = []
            for _ in range(7):
                start = time.thread_time_ns()
                result = run(sk, pk)
                samples.append(time.thread_time_ns() - start)
                require(result == 0, 'timed check failed')
            rows.append({'fixture': fixture, 'public_key_sha256': hashlib.sha256(pk).hexdigest(),
                         'valid_backup_cpu_ns': samples})
    print(json.dumps({'status': 'PASS', 'scheme': ALG, 'stock_keys': len(rows),
                      'controls_per_key_including_original': len(controls) + 1,
                      'lost_F_native_and_oracle_code': 6, 'explicit_G_scratch_bytes': N,
                      'median_per_key_median_cpu_ns': statistics.median(
                          statistics.median(row['valid_backup_cpu_ns']) for row in rows),
                      'cpu_affinity': cpu, 'host_arch': platform.machine(), 'liboqs_version': oqs.oqs_version(),
                      'gcc': subprocess.check_output(['gcc', '-dumpversion'], text=True).strip(),
                      'cflags': flags, 'compiler_stack_frames': frames,
                      'native_source_sha256': hashlib.sha256(C_SOURCE.encode('ascii')).hexdigest(),
                      'scope': 'Stock Falcon backup consistency with supplied public key. Timing includes the Python/native call. Compiler frames are individual functions. Target-device high-water RAM, leakage, exact backup authentication and FN-DSA conformance remain open.',
                      'rows': rows}, sort_keys=True))


if __name__ == '__main__':
    main()

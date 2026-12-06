"""Measure output-backed accumulation in the ML-DSA-44 enrolled-key restore kernel.

The public t1 and private t0 fields together provide 23 bits per coefficient.
Until rounding, those bits can hold any residue modulo q. Each matrix element
is sampled on demand. The two layouts use identical arithmetic and traversal.
Only disposable keys are used. This is a variable-time host experiment.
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

ALG = 'ML-DSA-44'
Q = 8380417
GUARD = 32
MODES = {'resident': 1280, 'output': 256}

C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#define Q 8380417
#define N 256
static const int32_t zeta[N] = { ZETA_VALUES };

static int32_t addq(int32_t a, int32_t b) {
    int32_t x = a + b;
    return x >= Q ? x - Q : x;
}
static int32_t subq(int32_t a, int32_t b) {
    int32_t x = a - b;
    return x < 0 ? x + Q : x;
}
static int32_t mulq(int32_t a, int32_t b) {
    return (int32_t)(((int64_t)a * b) % Q);
}
static void transform(int32_t *a, int inverse) {
    unsigned k = inverse ? N : 0;
    for (unsigned stage = 0; stage < 8; ++stage) {
        unsigned len = inverse ? (1u << stage) : (128u >> stage);
        for (unsigned start = 0; start < N; start += 2 * len) {
            int32_t z = inverse ? Q - zeta[--k] : zeta[++k];
            for (unsigned j = start; j < start + len; ++j) {
                int32_t x = a[j], y = a[j + len];
                if (inverse) {
                    a[j] = addq(x, y);
                    a[j + len] = mulq(z, subq(x, y));
                } else {
                    int32_t t = mulq(z, y);
                    a[j] = addq(x, t);
                    a[j + len] = subq(x, t);
                }
            }
        }
    }
    if (inverse) {
        const int32_t inv_n = Q - (Q - 1) / N;
        for (unsigned j = 0; j < N; ++j) a[j] = mulq(a[j], inv_n);
    }
}

/* Little-endian fixed-width fields. Read and write only bytes of this field. */
static unsigned get_field(const uint8_t *p, unsigned j, unsigned width) {
    unsigned start = j * width, shift = start % 8, word = 0;
    p += start / 8;
    for (unsigned b = 0; b < (shift + width + 7) / 8; ++b)
        word |= (unsigned)p[b] << (8 * b);
    return (word >> shift) & ((1u << width) - 1);
}
static void put_field(uint8_t *p, unsigned j, unsigned width, unsigned value) {
    unsigned start = j * width, shift = start % 8;
    unsigned mask = ((1u << width) - 1) << shift;
    value <<= shift;
    p += start / 8;
    for (unsigned b = 0; b < (shift + width + 7) / 8; ++b) {
        p[b] = (uint8_t)((p[b] & ~(mask >> (8 * b))) |
                           ((value & mask) >> (8 * b)));
    }
}

/* SHAKE128 specialized to the 34-byte public matrix seed and indices. */
typedef struct { uint64_t s[25]; unsigned pos; } matrix_stream;
static uint64_t rol(uint64_t x, unsigned k) { return (x << k) | (x >> (64-k)); }
static void permute(uint64_t *s) {
    static const uint64_t rc[24] = {
      0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
      0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
      0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
      0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
      0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
      0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
    static const unsigned rot[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
    static const unsigned dest[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
    uint64_t t[5];
    for (unsigned r = 0; r < 24; ++r) {
        for (unsigned x = 0; x < 5; ++x)
            t[x] = s[x] ^ s[x+5] ^ s[x+10] ^ s[x+15] ^ s[x+20];
        for (unsigned x = 0; x < 5; ++x) {
            uint64_t d = t[(x+4)%5] ^ rol(t[(x+1)%5], 1);
            for (unsigned y = 0; y < 25; y += 5) s[y+x] ^= d;
        }
        uint64_t v = s[1];
        for (unsigned i = 0; i < 24; ++i) {
            unsigned j = dest[i]; uint64_t next = s[j];
            s[j] = rol(v, rot[i]); v = next;
        }
        for (unsigned y = 0; y < 25; y += 5) {
            for (unsigned x = 0; x < 5; ++x) t[x] = s[y+x];
            for (unsigned x = 0; x < 5; ++x)
                s[y+x] = t[x] ^ ((~t[(x+1)%5]) & t[(x+2)%5]);
        }
        s[0] ^= rc[r];
    }
}
static void begin_stream(matrix_stream *x, const uint8_t *rho, unsigned col, unsigned row) {
    memset(x, 0, sizeof(*x));
    for (unsigned i = 0; i < 32; ++i) x->s[i/8] |= (uint64_t)rho[i] << (8*(i%8));
    x->s[4] = col | (row << 8) | (0x1fu << 16);
    x->s[20] |= UINT64_C(1) << 63;
    x->pos = 168;
}
static unsigned next_byte(matrix_stream *x) {
    if (x->pos == 168) { permute(x->s); x->pos = 0; }
    unsigned i = x->pos++;
    return (unsigned)(x->s[i/8] >> (8*(i%8))) & 255u;
}
static int32_t next_residue(matrix_stream *x) {
    unsigned v;
    do {
        v = next_byte(x);
        v |= next_byte(x) << 8;
        v |= (next_byte(x) & 127u) << 16;
    } while (v >= Q);
    return (int32_t)v;
}

/* sk contains rho, K and the eight validated short polynomials on entry.
   pk and the final t0 slots in sk may contain arbitrary previous bytes. */
int rows(uint8_t *sk, uint8_t *pk, int32_t *work, size_t words, int packed) {
    if ((packed != 0 && packed != 1) || words != (packed ? 256u : 1280u)) return -1;
    memcpy(pk, sk, 32);
    for (unsigned col = 0; col < 4; ++col) {
        const uint8_t *s1 = sk + 128 + 96*col;
        for (unsigned j = 0; j < N; ++j) {
            int digit = (int)get_field(s1, j, 3);
            if (digit > 4) return -2;
            work[j] = subq(2, digit);
        }
        transform(work, 0);
        for (unsigned row = 0; row < 4; ++row) {
            matrix_stream stream;
            begin_stream(&stream, sk, col, row);
            uint8_t *high = pk + 32 + 320*row, *low = sk + 896 + 416*row;
            for (unsigned j = 0; j < N; ++j) {
                unsigned slot = N + row*N + j;
                int32_t previous = 0;
                if (col && packed)
                    previous = (int32_t)((get_field(high,j,10)<<13) | get_field(low,j,13));
                else if (col) previous = work[slot];
                int32_t sum = addq(previous, mulq(next_residue(&stream),work[j]));
                if (packed) {
                    put_field(high,j,10,(unsigned)sum >> 13);
                    put_field(low,j,13,(unsigned)sum & 8191u);
                } else work[slot] = sum;
            }
        }
    }
    for (unsigned row = 0; row < 4; ++row) {
        uint8_t *high = pk + 32 + 320*row, *low = sk + 896 + 416*row;
        const uint8_t *s2 = sk + 512 + 96*row;
        for (unsigned j = 0; j < N; ++j) {
            if (packed) work[j] = (int32_t)((get_field(high,j,10)<<13) | get_field(low,j,13));
            else work[j] = work[N + row*N + j];
        }
        transform(work, 1);
        for (unsigned j = 0; j < N; ++j) {
            int digit = (int)get_field(s2,j,3);
            if (digit > 4) return -2;
            int32_t a = addq(work[j],subq(2,digit));
            int32_t hi = (a+4095) >> 13;
            put_field(high,j,10,(unsigned)hi);
            put_field(low,j,13,(unsigned)(4096 - (a-hi*8192)));
        }
    }
    return 0;
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def archive(sk):
    payload = bytearray(sk[:64])
    for start in range(128, 896, 96):
        packed = int.from_bytes(sk[start:start+96], 'little')
        digits = [(packed >> (3*j)) & 7 for j in range(256)]
        require(max(digits) <= 4, 'stock eta encoding')
        value = 0
        for digit in reversed(digits):
            value = 5*value + digit
        payload.extend(value.to_bytes(75, 'little'))
    return bytes(payload)


def stage(payload, fill):
    require(len(payload) == 664, 'archive length')
    sk = bytearray([fill]) * 2560
    sk[:64] = payload[:64]
    for row in range(8):
        offset = 64 + 75*row
        value = int.from_bytes(payload[offset:offset+75], 'little')
        packed = 0
        for j in range(256):
            value, digit = divmod(value, 5)
            packed |= digit << (3*j)
        require(value == 0, 'noncanonical archive')
        offset = 128 + 96*row
        sk[offset:offset+96] = packed.to_bytes(96, 'little')
    return sk


class Guarded:
    def __init__(self, data):
        self.n = len(data)
        self.buf = (ct.c_ubyte * (self.n + 2*GUARD))()
        self.buf[:] = b'\xa7'*GUARD + bytes(data) + b'\x5d'*GUARD
        self.ptr = ct.addressof(self.buf) + GUARD

    def check(self):
        require(bytes(self.buf[:GUARD]) == b'\xa7'*GUARD and
                bytes(self.buf[-GUARD:]) == b'\x5d'*GUARD, 'buffer guard changed')

    def read(self):
        return bytes(self.buf[GUARD:GUARD+self.n])


def build(directory):
    roots = [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(256)]
    src = directory / 'rows.c'
    src.write_text(C_SOURCE.replace('ZETA_VALUES', ','.join(map(str, roots))))
    lib = directory / 'rows.so'
    flags = ['-std=c99', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared']
    subprocess.run(['cc', *flags, str(src), '-o', str(lib)], check=True)
    dll = ct.CDLL(str(lib))
    dll.rows.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_int]
    dll.rows.restype = ct.c_int
    return dll, flags


def run_layout(dll, mode, payload, poison, expected_pk, expected_sk):
    sk = Guarded(stage(payload, poison))
    pk = Guarded(bytes([poison]) * 1312)
    words = MODES[mode]
    work = Guarded(bytes([poison]) * (words*ct.sizeof(ct.c_int32)))
    require(work.ptr % ct.alignment(ct.c_int32) == 0, 'unaligned work buffer')
    args = (sk.ptr, pk.ptr, work.ptr, words, int(mode == 'output'))
    started = time.thread_time_ns()
    result = dll.rows(*args)
    elapsed = time.thread_time_ns() - started
    require(result == 0, 'native row restore failed')
    for buf in (sk, pk, work):
        buf.check()
    public = pk.read()
    private = bytearray(sk.read())
    private[64:128] = hashlib.shake_256(public).digest(64)
    require(public == expected_pk and private == expected_sk, 'stock key mismatch')
    return elapsed, bytes(private)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    panels = []
    valid = rejected = 0
    with tempfile.TemporaryDirectory() as tmp:
        dll, flags = build(Path(tmp))
        for case in range(8):
            with oqs.Signature(ALG) as signer:
                pk = signer.generate_keypair()
                sk = signer.export_secret_key()
            require((len(pk), len(sk)) == (1312, 2560), 'unexpected stock dimensions')
            payload = archive(sk)
            require(len(payload) == 664, 'wrong payload size')
            restored = {}
            for mode in MODES:
                _, restored[mode] = run_layout(dll, mode, payload, 0x53, pk, sk)
            trials = []
            for trial in range(8):
                order = list(MODES)
                if (case + trial) % 2:
                    order.reverse()
                sample = {'first': order[0]}
                for mode in order:
                    ns, _ = run_layout(dll, mode, payload, (29*trial + 17*case) & 255, pk, sk)
                    sample[mode] = ns
                trials.append(sample)
            message = b'Sitoshi/ML-DSA-44/restore/payment/' + bytes([case])
            with oqs.Signature(ALG, secret_key=restored['output']) as signer:
                sig = signer.sign(message)
                require(signer.verify(message, sig, pk), 'original payment rejected')
                valid += 1
                require(not signer.verify(message+b'!', sig, pk), 'changed payment accepted')
                rejected += 1
            panels.append({'case': case, 'thread_ns': trials,
                           'median_paired_output_over_resident': statistics.median(
                               t['output']/t['resident'] for t in trials)})
    print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'machine': platform.machine(),
        'cpu': cpu, 'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
        'flags': flags, 'liboqs': oqs.oqs_version(), 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'payload_bytes': len(payload), 'polynomial_workspace_bytes': {m: 4*n for m,n in MODES.items()},
        'combined_key_output_bytes': len(pk)+len(sk), 'forward_transforms_each': 4, 'inverse_transforms_each': 4,
        'exact_stock_keypairs_per_layout': len(panels), 'valid_payments': valid, 'changed_payments_rejected': rejected,
        'median_of_key_median_paired_ratios': statistics.median(p['median_paired_output_over_resident'] for p in panels),
        'raw': panels, 'scope': 'Both destinations are resident in both layouts. The byte comparison counts explicit polynomial work buffers. Timings cover native row reconstruction and ctypes dispatch. Archive staging, authentication, tr hashing, signing, device peak RAM and leakage are outside that measurement.'}))


if __name__ == '__main__':
    main()

"""Measure the polynomial-storage tradeoff in native ML-DSA-44 wallet restore.

Input to the native kernel is authenticated plaintext. The experiment defines its
own radix-five byte order. It checks interoperability at the stock key boundary.
All signing keys in this benchmark are disposable.
"""
import ctypes as ct
import hashlib
import hmac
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

Q = 8380417
N = 256
U8 = ct.c_uint8
I32 = ct.c_int32

NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include "roots.h"

enum { N=256, Q=8380417, KEY_BYTES=2560 };
typedef struct { uint64_t a[25]; unsigned pos, rate; } Sponge;

static uint64_t rol(uint64_t x, unsigned n) {
    return n ? (x << n) | (x >> (64-n)) : x;
}

static void permute(uint64_t a[25]) {
    static const unsigned rotation[25] = {
        0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14
    };
    uint64_t b[25], c[5];
    uint8_t lfsr = 1;
    for (int round=0; round<24; ++round) {
        for (int x=0; x<5; ++x)
            c[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        for (int x=0; x<5; ++x) {
            uint64_t d=c[(x+4)%5]^rol(c[(x+1)%5],1);
            for (int y=0; y<5; ++y) {
                int i=x+5*y;
                b[y+5*((2*x+3*y)%5)]=rol(a[i]^d,rotation[i]);
            }
        }
        for (int y=0; y<5; ++y)
            for (int x=0; x<5; ++x)
                a[x+5*y]=b[x+5*y]^(~b[(x+1)%5+5*y]&b[(x+2)%5+5*y]);
        for (unsigned j=0; j<7; ++j) {
            if (lfsr&1) a[0]^=UINT64_C(1)<<((1u<<j)-1);
            lfsr=(uint8_t)((lfsr<<1)^((lfsr&128)?0x71:0));
        }
    }
}

static void start(Sponge *s, unsigned rate) {
    memset(s,0,sizeof(*s));
    s->rate=rate;
}
static void mix_byte(Sponge *s, unsigned pos, uint8_t value) {
    s->a[pos/8]^=(uint64_t)value<<(8*(pos%8));
}
static void absorb(Sponge *s, const uint8_t *p, size_t size) {
    for (size_t i=0; i<size; ++i) {
        mix_byte(s,s->pos++,p[i]);
        if (s->pos==s->rate) { permute(s->a); s->pos=0; }
    }
}
static void finish(Sponge *s) {
    mix_byte(s,s->pos,31);
    mix_byte(s,s->rate-1,128);
    permute(s->a);
    s->pos=0;
}
static uint8_t take(Sponge *s) {
    if (s->pos==s->rate) { permute(s->a); s->pos=0; }
    unsigned pos=s->pos++;
    return (uint8_t)(s->a[pos/8]>>(8*(pos%8)));
}
void shake_test(unsigned rate, const uint8_t *p, size_t n, uint8_t *out, size_t m) {
    Sponge s;
    start(&s,rate); absorb(&s,p,n); finish(&s);
    for (size_t i=0; i<m; ++i) out[i]=take(&s);
}

static int32_t modq(int64_t value) {
    int32_t r=(int32_t)(value%Q);
    return r<0 ? r+Q : r;
}
static void forward(int32_t *v) {
    unsigned k=0;
    for (int width=128; width; width/=2)
        for (int begin=0; begin<N; begin+=2*width) {
            int32_t z=roots[++k];
            for (int i=begin; i<begin+width; ++i) {
                int32_t a=v[i], b=modq((int64_t)z*v[i+width]);
                v[i]=modq(a+b); v[i+width]=modq(a-b);
            }
        }
}
static void inverse(int32_t *v) {
    unsigned k=256;
    for (int width=1; width<N; width*=2)
        for (int begin=0; begin<N; begin+=2*width) {
            int32_t z=-roots[--k];
            for (int i=begin; i<begin+width; ++i) {
                int32_t a=v[i], b=v[i+width];
                v[i]=modq(a+b); v[i+width]=modq((int64_t)z*(a-b));
            }
        }
    for (int i=0; i<N; ++i) v[i]=modq((int64_t)v[i]*inverse_n);
}

/* Destination fields are zeroed before their first bit is written. */
static void put(uint8_t *dst, unsigned index, unsigned width, unsigned v) {
    for (unsigned j=0; j<width; ++j) {
        unsigned bit=index*width+j;
        dst[bit/8]|=(uint8_t)(((v>>j)&1u)<<(bit%8));
    }
}
static unsigned digit(const uint8_t *p, unsigned index) {
    unsigned bit=3*index, shift=bit%8, v=p[bit/8]>>shift;
    if (shift>5) v|=(unsigned)p[bit/8+1]<<(8-shift);
    return v&7;
}
static int expand_short(const uint8_t *archive, uint8_t *out) {
    uint8_t number[75];
    memcpy(number,archive,sizeof(number));
    for (unsigned i=0; i<N; ++i) {
        unsigned carry=0;
        for (int j=74; j>=0; --j) {
            unsigned value=256*carry+number[j];
            number[j]=(uint8_t)(value/5); carry=value%5;
        }
        put(out,i,3,carry);
    }
    unsigned residue=0;
    for (unsigned j=0; j<75; ++j) residue|=number[j];
    return residue==0;
}
static void transform_short(const uint8_t *packed, int32_t *v) {
    for (unsigned i=0; i<N; ++i) v[i]=2-(int32_t)digit(packed,i);
    forward(v);
}
static void add_product(const uint8_t *rho, int row, int col,
                        const int32_t *v, int32_t *acc) {
    Sponge matrix;
    uint8_t suffix[2]={(uint8_t)col,(uint8_t)row};
    start(&matrix,168); absorb(&matrix,rho,32); absorb(&matrix,suffix,2); finish(&matrix);
    for (int i=0; i<N;) {
        unsigned u=take(&matrix);
        u|=(unsigned)take(&matrix)<<8;
        u|=((unsigned)take(&matrix)&127)<<16;
        if (u<Q) { acc[i]=modq(acc[i]+(int64_t)u*v[i]); ++i; }
    }
}

/* Test ABI. All buffers are disjoint. enrolled_tr comes from separate storage. */
int restore(const uint8_t *archive, size_t size, const uint8_t *enrolled_tr,
            uint8_t *key, int32_t *bank, size_t words, int cached) {
    memset(key,0,KEY_BYTES);
    if (size!=664 || (cached!=1 && cached!=4) || words!=(size_t)(cached+1)*N) return 0;
    memcpy(key,archive,64);
    for (int i=0; i<8; ++i)
        if (!expand_short(archive+64+75*i,key+128+96*i)) goto reject;
    if (cached==4)
        for (int col=0; col<4; ++col) transform_short(key+128+96*col,bank+N*col);
    int32_t *acc=bank+cached*N;
    Sponge tr;
    start(&tr,136); absorb(&tr,key,32);
    for (int row=0; row<4; ++row) {
        uint8_t high_row[320]={0};
        memset(acc,0,N*sizeof(*acc));
        for (int col=0; col<4; ++col) {
            int32_t *v=cached==1 ? bank : bank+N*col;
            if (cached==1) transform_short(key+128+96*col,v);
            add_product(key,row,col,v,acc);
        }
        inverse(acc);
        for (int i=0; i<N; ++i) {
            int32_t t=modq(acc[i]+2-(int32_t)digit(key+128+96*(4+row),i));
            int32_t high=(t+4095)>>13, low=t-high*8192;
            put(high_row,i,10,(unsigned)high);
            put(key+896+416*row,i,13,(unsigned)(4096-low));
        }
        absorb(&tr,high_row,sizeof(high_row));
    }
    finish(&tr);
    for (int i=0; i<64; ++i) key[64+i]=take(&tr);
    if (memcmp(key+64,enrolled_tr,64)==0) return 1;
reject:
    memset(key,0,KEY_BYTES);
    return 0;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def compact(sk):
    result = bytearray(sk[:64])
    for offset in range(128, 896, 96):
        packed = int.from_bytes(sk[offset:offset + 96], 'little')
        digits = [(packed >> (3 * i)) & 7 for i in range(N)]
        require(max(digits) <= 4, 'stock eta field out of range')
        number = 0
        for d in reversed(digits):
            number = 5 * number + d
        result.extend(number.to_bytes(75, 'little'))
    require(len(result) == 664, 'archive width')
    return bytes(result)


def native_build(directory):
    gcc = shutil.which('gcc')
    require(gcc is not None, 'gcc required')
    roots = [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(N)]
    (directory / 'roots.h').write_text('static const int32_t roots[256]={' + ','.join(map(str, roots)) + '};\nstatic const int32_t inverse_n=' + str(pow(N, -1, Q)) + ';\n')
    (directory / 'restore.c').write_text(NATIVE)
    flags = ['-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-fstack-usage']
    subprocess.run([gcc, *flags, '-c', 'restore.c', '-o', 'restore.o'], cwd=directory, check=True)
    subprocess.run([gcc, '-shared', 'restore.o', '-o', 'restore.so'], cwd=directory, check=True)
    lib = ct.CDLL(str(directory / 'restore.so'))
    bp = ct.POINTER(U8)
    lib.restore.argtypes = [bp, ct.c_size_t, bp, bp, ct.POINTER(I32), ct.c_size_t, ct.c_int]
    lib.restore.restype = ct.c_int
    lib.shake_test.argtypes = [ct.c_uint, bp, ct.c_size_t, bp, ct.c_size_t]
    lib.shake_test.restype = None
    stack = (directory / 'restore.su').read_text().splitlines()
    require(stack and any('restore\t' in line for line in stack), 'missing compiler stack report')
    compiler = subprocess.check_output([gcc, '--version'], text=True).splitlines()[0]
    return lib, stack, compiler, flags


def buf(data):
    return (U8 * len(data)).from_buffer_copy(data)


def shake_gate(lib):
    count = 0
    for rate, reference in [(168, hashlib.shake_128), (136, hashlib.shake_256)]:
        for size in [0, 1, rate - 1, rate, rate + 1, 2 * rate]:
            message = bytes(i % 251 for i in range(size))
            out = (U8 * (2 * rate + 1))()
            lib.shake_test(rate, buf(message), size, out, len(out))
            require(bytes(out) == reference(message).digest(len(out)), 'SHAKE differential')
            count += 1
    return count


def run_key(lib, index):
    alg = 'ML-DSA-44'
    with oqs.Signature(alg) as enrolled:
        pk = enrolled.generate_keypair()
        sk = enrolled.export_secret_key()
    require((len(pk), len(sk)) == (1312, 2560), 'stock key widths')
    archive = compact(sk)
    trusted = hashlib.shake_256(pk).digest(64)
    require(hmac.compare_digest(trusted, sk[64:128]), 'stock public-key digest')
    record, anchor = buf(archive), buf(trusted)
    keys = {c: (U8 * 2560)() for c in (1, 4)}
    banks = {c: (I32 * ((c + 1) * N))() for c in (1, 4)}

    def restore(c, src=record, expected=anchor, words=None):
        return lib.restore(src, len(src), expected, keys[c], banks[c], len(banks[c]) if words is None else words, c)

    message = b'Sitoshi/ML-DSA-44/restore/payment-fixture/' + index.to_bytes(4, 'big')
    for c in (1, 4):
        require(restore(c) == 1 and bytes(keys[c]) == sk, 'stock private-key mismatch')
        with oqs.Signature(alg, secret_key=bytes(keys[c])) as signer, oqs.Signature(alg) as verifier:
            signature = signer.sign(message)
            require(verifier.verify(message, signature, pk), 'restored payment failed')
            require(not verifier.verify(message + b'!', signature, pk), 'changed payment accepted')
        invalid = archive[:64] + (5**N).to_bytes(75, 'little') + archive[139:]
        for src, expected, words in [(buf(invalid), anchor, len(banks[c])), (buf(archive[:-1]), anchor, len(banks[c])), (record, buf(bytes([trusted[0] ^ 1]) + trusted[1:]), len(banks[c])), (record, anchor, len(banks[c]) - 1)]:
            require(restore(c, src, expected, words) == 0 and not any(keys[c]), 'invalid restore released key')

    # K controls signing randomization. Enrollment alone cannot authenticate K.
    changed_k = archive[:32] + bytes([archive[32] ^ 1]) + archive[33:]
    require(restore(1, buf(changed_k)) == 1 and bytes(keys[1]) != sk, 'K-binding control')
    mac_key = os.urandom(32)
    tag = hmac.digest(mac_key, archive, 'sha256')
    require(not hmac.compare_digest(tag, hmac.digest(mac_key, changed_k, 'sha256')), 'archive authentication control')

    trials = []
    for trial in range(8):
        order = (1, 4) if (index + trial) % 2 == 0 else (4, 1)
        sample = {'first_cached_polynomials': order[0]}
        for c in order:
            start = time.thread_time_ns()
            ok = restore(c)
            sample[str(c)] = time.thread_time_ns() - start
            require(ok == 1 and bytes(keys[c]) == sk, 'timed restore mismatch')
        trials.append(sample)
    return {'case': index, 'trials_ns': trials, 'median_one_over_four': statistics.median(t['1'] / t['4'] for t in trials)}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory(prefix='mldsa-restore-') as tmp:
        lib, stack, compiler, flags = native_build(Path(tmp))
        shake_cases = shake_gate(lib)
        rows = [run_key(lib, i) for i in range(8)]
    print(json.dumps({'status': 'PASS', 'algorithm': 'ML-DSA-44', 'machine': platform.machine(), 'cpu': cpu, 'liboqs': oqs.oqs_version(), 'compiler': compiler, 'cflags': flags, 'keys': len(rows), 'stock_payment_checks_per_layout': len(rows), 'shake_differentials': shake_cases, 'archive_bytes': 664, 'destination_bytes': 2560, 'independent_enrollment_digest_bytes': 64, 'polynomial_arena_bytes': {str(c): ct.sizeof(I32) * (c + 1) * N for c in (1, 4)}, 'root_table_bytes': 1024, 'compiler_stack_report_per_function': stack, 'median_of_per_key_paired_time_ratios_one_over_four': statistics.median(row['median_one_over_four'] for row in rows), 'raw': rows, 'scope': 'Pinned host CPU. Timings include ctypes dispatch, radix-five expansion, SHAKE matrix generation, polynomial arithmetic and enrollment validation. Archive authentication, storage IO and signing are outside the timed interval. The arena figures count polynomial buffers only. Compiler frames are per function. Device peak RAM, physical leakage and production suitability remain unmeasured.'}))


if __name__ == '__main__':
    main()

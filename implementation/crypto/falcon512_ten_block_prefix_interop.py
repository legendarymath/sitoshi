'''Measure a Falcon-512 HashToPoint implementation option on stock signed payments.

The fixed prefix is local to the verifier. Both readers return the first 512
eligible residues of the same SHAKE256 stream. Timings cover HashToPoint only.
'''
import ctypes as ct
import hashlib
import json
import os
import platform
import random
import shutil
import statistics
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np
import oqs

Q = 12289
N = 512
RATE = 136
PREFIX = 10
NATIVE = r'''
#include <stdint.h>
#include <stddef.h>

typedef uint64_t u64;
static const u64 rc[24] = {
    0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
    0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
    0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
    0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
    0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
    0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL
};
static const unsigned rot[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
static const unsigned dst[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
static inline u64 rol(u64 x, unsigned n) { return (x << n) | (x >> (64-n)); }
static void permute(u64 a[25]) {
    for (unsigned r=0; r<24; ++r) {
        u64 col[5];
        for (unsigned x=0; x<5; ++x)
            col[x] = a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        for (unsigned x=0; x<5; ++x) {
            u64 v = col[(x+4)%5] ^ rol(col[(x+1)%5],1);
            for (unsigned i=x; i<25; i+=5) a[i] ^= v;
        }
        u64 carry = a[1];
        for (unsigned i=0; i<24; ++i) {
            u64 next = a[dst[i]];
            a[dst[i]] = rol(carry,rot[i]);
            carry = next;
        }
        for (unsigned row=0; row<25; row+=5) {
            for (unsigned x=0; x<5; ++x) col[x] = a[row+x];
            for (unsigned x=0; x<5; ++x)
                a[row+x] = col[x] ^ ((~col[(x+1)%5]) & col[(x+2)%5]);
        }
        a[0] ^= rc[r];
    }
}

/* Input is exactly nonce[40] || payment_digest[32]. Slot 512 is a sink.
   skip is zero for every payment and timing. Tests can mark initial pages
   ineligible while still advancing the sponge through those pages. */
unsigned challenge(const unsigned char input[72], unsigned fixed, unsigned skip,
                   uint16_t out[513]) {
    u64 state[25] = {0};
    for (unsigned i=0; i<72; ++i)
        state[i/8] |= (u64)input[i] << (8*(i%8));
    state[9] ^= 0x1fULL;
    state[16] ^= 0x8000000000000000ULL;
    unsigned filled=0, pages=0;
    do {
        permute(state);
        ++pages;
        if (pages <= skip) continue;
        for (unsigned j=0; j<68; ++j) {
            uint16_t little = (uint16_t)(state[j/4] >> (16*(j%4)));
            unsigned w = (little >> 8) | ((little & 255U) << 8);
            out[filled] = (uint16_t)(w % 12289U);
            filled += (w < 61445U) & (filled < 512U);
            if (!fixed && filled == 512U) break;
        }
    } while (filled < 512U || (fixed && pages < 10U));
    return pages;
}

u64 batch(const unsigned char *inputs, unsigned count, unsigned repeats, unsigned fixed) {
    u64 sum = 0;
    uint16_t out[513];
    for (unsigned r=0; r<repeats; ++r) {
        for (unsigned i=0; i<count; ++i) {
            challenge(inputs + (size_t)72*i, fixed, 0, out);
            sum += out[(i+r)%512];
        }
    }
    return sum;
}
'''


def oracle(seed, skip=0):
    pages = skip + PREFIX
    while True:
        data = hashlib.shake_256(seed).digest(pages * RATE)
        coeff = []
        for off in range(skip * RATE, len(data), 2):
            word = int.from_bytes(data[off:off+2], 'big')
            if word < 5 * Q:
                coeff.append(word % Q)
                if len(coeff) == N:
                    return coeff, off // RATE + 1
        pages *= 2


def check_mapping(lib, seed, skip=0):
    expected, needed = oracle(seed, skip)
    for fixed in (0, 1):
        output = (ct.c_uint16 * (N+1))()
        pages = lib.challenge(seed, fixed, skip, output)
        expected_pages = max(PREFIX, needed) if fixed else needed
        if list(output[:N]) != expected or pages != expected_pages:
            raise ValueError(f'challenge mismatch at skip={skip}, fixed={fixed}, pages={pages}')
    return expected, needed


def public_poly(pk):
    if len(pk) != 897 or pk[0] != 9:
        raise ValueError('unexpected stock public-key encoding')
    packed = int.from_bytes(pk[1:], 'big')
    h = np.array([(packed >> (14*i)) & 16383 for i in reversed(range(N))], dtype=np.int64)
    if np.any(h >= Q):
        raise ValueError('invalid public-key coefficient')
    return h


def signed_poly(sig):
    if len(sig) != 666 or sig[0] != 0x39:
        raise ValueError('unexpected stock signature encoding')
    bits = ''.join(format(b, '08b') for b in sig[41:])
    s2 = []
    pos = 0
    for _ in range(N):
        end = bits.find('1', pos+8)
        if end < 0:
            raise ValueError('unterminated signed coefficient')
        mag = int(bits[pos+1:pos+8], 2) + 128 * (end-pos-8)
        negative = bits[pos] == '1'
        if mag > 2047 or (negative and mag == 0):
            raise ValueError('invalid signed coefficient')
        s2.append(-mag if negative else mag)
        pos = end + 1
    if '1' in bits[pos:]:
        raise ValueError('nonzero signature padding')
    return np.array(s2, dtype=np.int64)


def equation_ok(h, s2, coeff):
    product = np.convolve(h, s2)
    folded = product[:N].copy()
    folded[:-1] -= product[N:]
    s1 = (np.asarray(coeff, dtype=np.int64) - folded + Q//2) % Q - Q//2
    return int(s1 @ s1 + s2 @ s2) <= 34034726


def profile(lib, inputs, rng):
    batch = b''.join(inputs)
    count = len(inputs)
    repeats = max(2, 256 // count)
    args = (batch, count, repeats)
    if lib.batch(*args, 0) != lib.batch(*args, 1):
        raise ValueError('timing batch checksums disagree')
    samples = []
    for _ in range(11):
        order = [0, 1]
        rng.shuffle(order)
        pair = [0.0, 0.0]
        for mode in order:
            start = time.thread_time_ns()
            lib.batch(*args, mode)
            pair[mode] = (time.thread_time_ns()-start) / (count*repeats)
        samples.append(pair)
    return {'inputs': count, 'repeats': repeats, 'paired_ns_per_input': samples,
            'adaptive_median_ns': statistics.median(a for a,b in samples),
            'prefix_median_ns': statistics.median(b for a,b in samples),
            'paired_median_prefix_over_adaptive': statistics.median(b/a for a,b in samples)}


def run(lib, cc):
    lib.challenge.argtypes = [ct.c_char_p, ct.c_uint, ct.c_uint, ct.POINTER(ct.c_uint16)]
    lib.challenge.restype = ct.c_uint
    lib.batch.argtypes = [ct.c_char_p, ct.c_uint, ct.c_uint, ct.c_uint]
    lib.batch.restype = ct.c_uint64
    groups = defaultdict(list)
    corpus_hash = hashlib.sha256()
    with oqs.Signature('Falcon-padded-512') as signer:
        for key_index in range(4):
            pk = signer.generate_keypair()
            h = public_poly(pk)
            for tx_index in range(32):
                msg = hashlib.sha256(f'Sitoshi/H2P/payment/{key_index}/{tx_index}'.encode()).digest()
                sig = signer.sign(msg)
                seed = sig[1:41] + msg
                coeff, pages = check_mapping(lib, seed)
                s2 = signed_poly(sig)
                if not signer.verify(msg, sig, pk) or not equation_ok(h, s2, coeff):
                    raise ValueError('valid stock payment failed verification')
                other = bytes([msg[0]^1]) + msg[1:]
                changed, _ = check_mapping(lib, sig[1:41] + other)
                if signer.verify(other, sig, pk) or equation_ok(h, s2, changed):
                    raise ValueError('changed payment passed verification')
                groups[pages].append(seed)
                corpus_hash.update(pk + msg + sig)
    # Only this test injects ineligible pages. It exercises continuation
    # and stream position without assuming a rare stock nonce was observed.
    continuation = Counter()
    for i in range(32):
        seed = hashlib.shake_256(f'Sitoshi/H2P/continuation/{i}'.encode()).digest(72)
        for skipped in (3, 7):
            _, pages = check_mapping(lib, seed, skipped)
            if pages <= PREFIX:
                raise ValueError('fixture missed the continuation')
            continuation[pages] += 1
    cpu = max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rng = random.Random(2042)
    inputs = [s for group in groups.values() for s in group]
    rng.shuffle(inputs)
    timings = {'all': profile(lib, inputs, rng)}
    for pages, group in sorted(groups.items()):
        timings[str(pages)] = profile(lib, group, rng)
    print(json.dumps({'status':'PASS', 'algorithm':'Falcon-padded-512',
        'signed_payments':len(inputs), 'corpus_sha256':corpus_hash.hexdigest(),
        'stock_adaptive_pages':{k:len(v) for k,v in groups.items()},
        'synthetic_continuation_pages':dict(continuation), 'cpu':cpu,
        'machine':platform.machine(), 'compiler':subprocess.check_output([cc,'--version'],text=True).splitlines()[0],
        'compiler_flags':['-std=c11','-O3','-shared','-fPIC'],
        'timing_scope':'HashToPoint only, same portable Keccak for both readers, thread CPU time',
        'timings':timings}, sort_keys=True))


if __name__ == '__main__':
    cc = shutil.which('cc') or shutil.which('gcc')
    if cc is None:
        raise RuntimeError('a C11 compiler is required')
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / 'h2p.c'
        so = Path(tmp) / 'h2p.so'
        src.write_text(NATIVE, encoding='ascii')
        subprocess.run([cc,'-std=c11','-O3','-shared','-fPIC',str(src),'-o',str(so)], check=True)
        run(ct.CDLL(str(so)), cc)

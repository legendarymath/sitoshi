"""Measure the RAM/time tradeoff of rereading a padded Falcon-512 signature.

Run with python3 on the council pod. --save and --replay preserve public fixtures.
The C verifiers take immutable, random-access inputs. They implement the padded
Falcon submission profile. Neither verifier signs or calls the liboqs verifier.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs


C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>

#define N 512
#define Q 12289
#define PK_BYTES 897
#define SIG_BYTES 666
#define SIG_HEADER 41
#define PAYLOAD_BITS ((SIG_BYTES - SIG_HEADER) * 8u)
#define BAD_COEFF (-4096)
#define RATE 136u

typedef struct { uint64_t a[25]; unsigned pos; } Sponge;
typedef struct { const uint8_t *bytes; unsigned pos; } Reader;

static const uint64_t rc[24] = {
    0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
    0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
    0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
    0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
    0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
    0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL
};
static const unsigned rot[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
static const unsigned dst[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};

static uint64_t rol(uint64_t x, unsigned n) { return (x << n) | (x >> (64u-n)); }

static void permute(uint64_t a[25]) {
    uint64_t row[5];
    for (unsigned r = 0; r < 24; ++r) {
        for (unsigned x = 0; x < 5; ++x)
            row[x] = a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20];
        for (unsigned x = 0; x < 5; ++x) {
            uint64_t t = row[(x+4)%5] ^ rol(row[(x+1)%5], 1);
            for (unsigned y = 0; y < 25; y += 5) a[y+x] ^= t;
        }
        uint64_t prev = a[1];
        for (unsigned i = 0; i < 24; ++i) {
            uint64_t next = a[dst[i]];
            a[dst[i]] = rol(prev, rot[i]);
            prev = next;
        }
        for (unsigned y = 0; y < 25; y += 5) {
            for (unsigned x = 0; x < 5; ++x) row[x] = a[y+x];
            for (unsigned x = 0; x < 5; ++x)
                a[y+x] = row[x] ^ ((~row[(x+1)%5]) & row[(x+2)%5]);
        }
        a[0] ^= rc[r];
    }
}

static void absorb(Sponge *s, const uint8_t *in, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        s->a[s->pos/8] ^= (uint64_t)in[i] << (8*(s->pos%8));
        if (++s->pos == RATE) { permute(s->a); s->pos = 0; }
    }
}

static void finish(Sponge *s) {
    s->a[s->pos/8] ^= (uint64_t)31 << (8*(s->pos%8));
    s->a[(RATE-1)/8] ^= (uint64_t)128 << (8*((RATE-1)%8));
    permute(s->a);
    s->pos = 0;
}

static unsigned squeeze(Sponge *s) {
    if (s->pos == RATE) { permute(s->a); s->pos = 0; }
    unsigned i = s->pos++;
    return (unsigned)((s->a[i/8] >> (8*(i%8))) & 255u);
}

void xof_test(const uint8_t *in, size_t len, uint8_t *out, size_t outlen) {
    Sponge s = {0};
    absorb(&s, in, len);
    finish(&s);
    for (size_t i = 0; i < outlen; ++i) out[i] = (uint8_t)squeeze(&s);
}

static int challenge_word(Sponge *s) {
    for (;;) {
        unsigned hi = squeeze(s);
        unsigned v = 256u*hi + squeeze(s);
        if (v < 5u*Q) return (int)(v % Q);
    }
}

static int bit(Reader *r) {
    if (r->pos >= PAYLOAD_BITS) return -1;
    unsigned p = r->pos++;
    return (r->bytes[p/8] >> (7-(p%8))) & 1;
}

static int coeff(Reader *r) {
    int sign = bit(r), magnitude = 0;
    if (sign < 0) return BAD_COEFF;
    for (unsigned i = 0; i < 7; ++i) {
        int b = bit(r);
        if (b < 0) return BAD_COEFF;
        magnitude = 2*magnitude + b;
    }
    for (;;) {
        int b = bit(r);
        if (b < 0) return BAD_COEFF;
        if (b) break;
        magnitude += 128;
        if (magnitude > 2047) return BAD_COEFF;
    }
    if (sign && !magnitude) return BAD_COEFF;
    return sign ? -magnitude : magnitude;
}

/* Offset is relative to the packed public polynomial after its header. */
static unsigned pk_coeff(const uint8_t *pk, unsigned i) {
    unsigned start = 14*i, offset = start%8;
    const uint8_t *p = pk + start/8;
    unsigned word = ((unsigned)p[0] << 8) | p[1];
    if (offset <= 2) return (word >> (2-offset)) & 16383u;
    return (((word << 8) | p[2]) >> (10-offset)) & 16383u;
}

static int verify_body(const uint8_t *pk, size_t pklen, const uint8_t *sig,
                       size_t siglen, const uint8_t *msg, size_t msglen, int16_t *saved) {
    if (pklen != PK_BYTES || siglen != SIG_BYTES || pk[0] != 9 || sig[0] != 0x39) return 0;
    ++pk;
    Reader check = {sig + SIG_HEADER, 0};
    uint64_t norm = 0;
    for (unsigned i = 0; i < N; ++i) {
        if (pk_coeff(pk, i) >= Q) return 0;
        int v = coeff(&check);
        if (v == BAD_COEFF) return 0;
        norm += (uint64_t)(v*v);
        if (saved) saved[i] = (int16_t)v;
    }
    while (check.pos < PAYLOAD_BITS) if (bit(&check) != 0) return 0;
    Sponge s = {0};
    absorb(&s, sig + 1, 40);
    absorb(&s, msg, msglen);
    finish(&s);
    for (unsigned k = 0; k < N; ++k) {
        Reader replay = {sig + SIG_HEADER, 0};
        int64_t product = 0;
        for (unsigned j = 0; j < N; ++j) {
            /* Initial decode validated the entire immutable coefficient stream. */
            int v = saved ? saved[j] : coeff(&replay);
            unsigned index = (k + N - j) % N;
            int64_t term = (int64_t)v * pk_coeff(pk, index);
            product += j <= k ? term : -term;
        }
        int centered = (int)(((int64_t)challenge_word(&s) - product) % Q);
        if (centered > Q/2) centered -= Q;
        if (centered < -Q/2) centered += Q;
        norm += (uint64_t)(centered*centered);
    }
    return norm <= 34034726u;
}

int buffered(const uint8_t *pk, size_t a, const uint8_t *sig, size_t b,
             const uint8_t *msg, size_t c) {
    int16_t polynomial[N];
    return verify_body(pk, a, sig, b, msg, c, polynomial);
}

int reread(const uint8_t *pk, size_t a, const uint8_t *sig, size_t b,
           const uint8_t *msg, size_t c) {
    return verify_body(pk, a, sig, b, msg, c, (int16_t *)0);
}
'''


# All direct C callees reachable from either verification entry. The object is
# also checked for external references. Sum GCC frame sizes along the largest
# call path. This is a static estimate for the instrumented build.
EDGES = {
    'buffered': ('verify_body',), 'reread': ('verify_body',),
    'verify_body': ('pk_coeff', 'coeff', 'bit', 'absorb', 'finish', 'challenge_word'),
    'coeff': ('bit',), 'challenge_word': ('squeeze',),
    'absorb': ('permute',), 'finish': ('permute',), 'squeeze': ('permute',),
    'permute': ('rol',),
}


def build(directory):
    cc = shutil.which('gcc')
    if not cc:
        raise RuntimeError('GCC is required for the stack report')
    (directory / 'verify.c').write_text(C_SOURCE, encoding='ascii')
    flags = ['-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-ffreestanding',
             '-fno-builtin', '-fno-inline', '-fno-ipa-cp', '-fno-ipa-sra',
             '-fno-optimize-sibling-calls', '-fstack-usage']
    subprocess.run([cc, *flags, '-c', 'verify.c', '-o', 'verify.o'], cwd=directory, check=True)
    undefined = subprocess.check_output(['nm', '-u', 'verify.o'], cwd=directory, text=True).splitlines()
    if any(line.split()[-1] != '_GLOBAL_OFFSET_TABLE_' for line in undefined if line.strip()):
        raise RuntimeError(f'Unaccounted external call or data dependency: {undefined}')
    subprocess.run([cc, '-shared', '-Wl,-Bsymbolic', 'verify.o', '-o', 'verify.so'], cwd=directory, check=True)
    frames = {}
    for line in (directory / 'verify.su').read_text().splitlines():
        name, size, kind = line.split('\t')
        name = name.rsplit(':', 1)[-1]
        if kind not in ('static', 'dynamic,bounded'):
            raise RuntimeError(f'Unbounded stack entry: {line}')
        frames[name] = int(size)

    def path_size(name):
        return frames[name] + max((path_size(child) for child in EDGES.get(name, ())), default=0)

    report = {'compiler': subprocess.check_output([cc, '--version'], text=True).splitlines()[0],
              'flags': flags, 'gcc_frame_bytes': frames,
              'estimated_call_path_bytes': {name: path_size(name) for name in ('buffered', 'reread')},
              'c_source_sha256': hashlib.sha256(C_SOURCE.encode('ascii')).hexdigest()}
    lib = ct.CDLL(str(directory / 'verify.so'))
    for name in ('buffered', 'reread'):
        function = getattr(lib, name)
        function.argtypes = [ct.c_char_p, ct.c_size_t] * 3
        function.restype = ct.c_int
    lib.xof_test.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_void_p, ct.c_size_t]
    lib.xof_test.restype = None
    return lib, report


def check_xof(lib):
    lengths = (0, 1, 72, 135, 136, 137, 271, 272, 273)
    for length in lengths:
        msg = bytes(i % 251 for i in range(length))
        out = ct.create_string_buffer(521)
        lib.xof_test(msg, len(msg), out, len(out))
        if out.raw != hashlib.shake_256(msg).digest(len(out)):
            raise RuntimeError(f'SHAKE256 mismatch at {length} input bytes')
    return len(lengths)


def fixtures(scheme, args):
    if args.replay:
        rows = json.loads(args.replay.read_text())
        cases = [tuple(bytes.fromhex(row[k]) for k in ('pk', 'sig', 'msg')) for row in rows]
    else:
        cases = []
        for i in range(8):
            pk = scheme.generate_keypair()
            msg = hashlib.sha256(b'Sitoshi/falcon-readonly-v1/' + i.to_bytes(4, 'big')).digest()
            cases.append((pk, scheme.sign(msg), msg))
    if len(cases) < 2 or len({pk for pk, _, _ in cases}) != len(cases):
        raise ValueError('Expected distinct wallet keys for the cross-key control')
    if any((len(pk), len(sig), len(msg)) != (897, 666, 32) for pk, sig, msg in cases):
        raise ValueError('Unexpected public fixture lengths')
    if args.save:
        with args.save.open('x') as out:
            json.dump([dict(zip(('pk', 'sig', 'msg'), (p.hex() for p in case))) for case in cases], out)
    return cases


def run(lib, scheme, cases):
    def invoke(name, pk, sig, msg):
        if name == 'liboqs':
            return bool(scheme.verify(msg, sig, pk))
        return bool(getattr(lib, name)(pk, len(pk), sig, len(sig), msg, len(msg)))

    names = ('reread', 'buffered', 'liboqs')
    samples = {name: [] for name in names}
    paired_deltas = []
    for i, (pk, sig, msg) in enumerate(cases):
        other_pk = cases[(i + 1) % len(cases)][0]
        other_msg = bytes([msg[0] ^ 1]) + msg[1:]
        for name in names:
            for key, message, expected in ((pk, msg, True), (pk, other_msg, False), (other_pk, msg, False)):
                if invoke(name, key, sig, message) != expected:
                    raise RuntimeError(f'{name} disagrees on fixture {i}, expected {expected}')
        per_key = {name: [] for name in names}
        for rep in range(6):
            order = (i + rep) % len(names)
            for name in names[order:] + names[:order]:
                begin = time.thread_time_ns()
                accepted = invoke(name, pk, sig, msg)
                elapsed = time.thread_time_ns() - begin
                if not accepted:
                    raise RuntimeError(f'{name} failed repeat verification')
                per_key[name].append(elapsed)
        paired_deltas.append(statistics.median(per_key['reread']) - statistics.median(per_key['buffered']))
        for name in names:
            samples[name].append(per_key[name])
    return {'thread_cpu_ns_by_fixture': samples, 'reread_minus_buffered_median_ns_by_fixture': paired_deltas,
            'median_thread_cpu_ns': {name: statistics.median(x for row in rows for x in row)
                                     for name, rows in samples.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--save', type=Path, help='create a new public fixture file')
    group.add_argument('--replay', type=Path, help='use the exact public fixtures from a prior run')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp, oqs.Signature('Falcon-padded-512') as scheme:
        lib, build_report = build(Path(tmp))
        vectors = check_xof(lib)
        cases = fixtures(scheme, args)
        timings = run(lib, scheme, cases)
    estimates = build_report['estimated_call_path_bytes']
    print(json.dumps({'status': 'PASS', 'profile': 'Falcon-padded-512', 'public_key_bytes': 897,
          'signature_bytes': 666, 'cpu': cpu, 'arch': platform.machine(), 'liboqs': oqs.oqs_version(),
          'xof_vectors': vectors, 'wallets': len(cases), 'positive_cases_per_verifier': len(cases),
          'wrong_key_or_digest_cases_per_verifier': 2*len(cases),
          'fixture_sha256': hashlib.sha256(b''.join(b''.join(c) for c in cases)).hexdigest(),
          'build': build_report, 'estimated_stack_bytes_saved': estimates['buffered'] - estimates['reread'],
          'timings': timings,
          'scope': 'Both C implementations use direct negacyclic multiplication and include decoding, SHAKE256 and the norm check. Stack estimates exclude the caller, read-only inputs, firmware and interrupts. A device receiving the signature once must retain it or have a trusted replayable source. CPU timings include Python binding overhead. This tests verification only. Physical signing RAM, leakage, FN-DSA conformance and deployment remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()

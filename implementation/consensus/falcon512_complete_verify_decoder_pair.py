"""Measure the effect of the coefficient reader on complete clean Falcon verification.

Both binaries use the same upstream padded Falcon verification entry point. The
input is the fixed-width signature and public-key fields after witness framing.
Bitcoin transaction parsing, sighash construction and FE-1 are outside this test.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import re
import shlex
import shutil
import statistics as stats
import subprocess
import tempfile
import time

import oqs

ALG = 'Falcon-padded-512'
N = 256
ROUNDS = 32
STRIDE = 32 + 897 + 666
SCHEMA = 'sitoshi.falcon512.complete-verify-decoder-pair.v1'
FLAGS = ['-O3', '-std=c99', '-fPIC', '-shared', '-fvisibility=hidden', '-ffunction-sections', '-fdata-sections', '-Wl,--gc-sections', '-Wl,-Bsymbolic-functions', '-Wl,-z,defs']


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


WORD = r'''
size_t WORD_NAME(int16_t *out, unsigned logn, const void *in, size_t len) {
    const uint8_t *p = (const uint8_t *)in;
    size_t bit = 0;
    if (logn > 10) return 0;
    for (size_t j = 0; j < ((size_t)1 << logn); ++j) {
        size_t off = bit >> 3;
        if (off >= len) return 0;
        size_t left = len - off;
        uint32_t w = (uint32_t)p[off] << 24;
        if (left >= 2) w |= (uint32_t)p[off+1] << 16;
        if (left >= 3) w |= (uint32_t)p[off+2] << 8;
        if (left >= 4) w |= p[off+3];
        unsigned skip = (unsigned)(bit & 7);
        w <<= skip;
        uint32_t unary = w << 8;
        if (!unary) return 0;
        unsigned hi = (unsigned)__builtin_clz(unary);
        if (hi > 15) return 0;
        unsigned used = 9 + hi;
        if (left < 4 && used + skip > 8 * left) return 0;
        unsigned mag = ((w >> 24) & 127) + (hi << 7);
        if ((w >> 31) && !mag) return 0;
        out[j] = (int16_t)((w >> 31) ? -(int)mag : (int)mag);
        bit += used;
    }
    unsigned rem = (unsigned)(bit & 7);
    if (rem && (p[bit >> 3] & ((1u << (8-rem)) - 1u))) return 0;
    return (bit + 7) >> 3;
}
'''

DRIVER = r'''
#include <stdint.h>
#include "api.h"
__attribute__((visibility("default")))
unsigned panel(const uint8_t *rows, const uint16_t *order, unsigned n) {
    unsigned accepted = 0;
    for (unsigned j=0; j<n; ++j) {
        const uint8_t *msg = rows + (size_t)order[j] * (32+897+666);
        const uint8_t *pk = msg + 32;
        const uint8_t *sig = pk + 897;
        accepted += sig[0] == 0x39 && pk[0] == 0x09 &&
                    VERIFY_NAME(sig, 666, msg, 32, pk) == 0;
    }
    return accepted;
}
'''

# Some liboqs installations hide the internal SHAKE symbols used by PQClean.
# For those builds, supply the incremental PQClean interface using OpenSSL EVP.
# Its output cache affects absolute timings. Record the backend and use the
# identical implementation for both members of every pair.
EVP_HEADER = r'''
#ifndef SITOSHI_BENCH_FIPS202_H
#define SITOSHI_BENCH_FIPS202_H
#include <openssl/evp.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
typedef struct { EVP_MD_CTX *ctx; unsigned char *buf; size_t cap, pos; } shake256incctx;
static inline void shake256_inc_init(shake256incctx *s) {
    s->ctx = EVP_MD_CTX_new(); s->buf = NULL; s->cap = s->pos = 0;
    if (!s->ctx || EVP_DigestInit_ex(s->ctx, EVP_shake256(), NULL) != 1) abort();
}
static inline void shake256_inc_absorb(shake256incctx *s, const uint8_t *p, size_t n) {
    if (EVP_DigestUpdate(s->ctx, p, n) != 1) abort();
}
static inline void shake256_inc_finalize(shake256incctx *s) { (void)s; }
static inline void shake256_inc_squeeze(uint8_t *p, size_t n, shake256incctx *s) {
    if (n > SIZE_MAX - s->pos) abort();
    size_t end = s->pos + n;
    if (end > s->cap) {
        size_t cap = end < 1440 ? 1440 : end;
        if (s->cap && s->cap <= SIZE_MAX / 2 && cap < 2*s->cap) cap = 2*s->cap;
        unsigned char *buf = realloc(s->buf, cap);
        EVP_MD_CTX *copy = EVP_MD_CTX_new();
        if (!buf || !copy || EVP_MD_CTX_copy_ex(copy, s->ctx) != 1 ||
            EVP_DigestFinalXOF(copy, buf, cap) != 1) abort();
        EVP_MD_CTX_free(copy); s->buf = buf; s->cap = cap;
    }
    if (n) memcpy(p, s->buf + s->pos, n);
    s->pos = end;
}
static inline void shake256_inc_ctx_release(shake256incctx *s) {
    free(s->buf); EVP_MD_CTX_free(s->ctx);
}
#endif
'''


def source_dir():
    leaf = 'pqclean_falcon-padded-512_clean'
    roots = [Path(s) for s in (os.getenv('LIBOQS_SRC'), '/workspace/sitoshi/liboqs', '/workspace/liboqs', '/opt/liboqs', '/tmp/liboqs') if s]
    for root in roots:
        for candidate in (root, root / 'src/sig/falcon' / leaf):
            if candidate.name == leaf and (candidate / 'codec.c').is_file():
                return candidate.resolve()
    for root in map(Path, ['/workspace', '/opt', '/tmp']):
        for hit in root.rglob(leaf + '/codec.c'):
            if (hit.parent / 'api.h').is_file():
                return hit.parent.resolve()
    raise FileNotFoundError('liboqs padded Falcon clean sources missing; set LIBOQS_SRC')


def build_pair(tmp):
    src = source_dir()
    tree = src.parents[3]
    api = (src / 'api.h').read_text()
    m = re.search(r'\b(PQCLEAN_\w+_crypto_sign_verify)\s*\(', api)
    check(m, 'detached Falcon API unavailable')
    verify = m.group(1)
    reader = verify.removesuffix('crypto_sign_verify') + 'comp_decode'
    codec = src / 'codec.c'
    check(reader in codec.read_text(), 'stock reader namespace differs')
    driver = tmp / 'driver.c'
    driver.write_text(DRIVER.replace('VERIFY_NAME', verify))
    changed = tmp / 'changed_codec.c'
    changed.write_text('#define ' + reader + ' unused_stock_reader\n#include "codec.c"\n#undef ' + reader + '\n' + WORD.replace('WORD_NAME', reader))
    wrappers = [p for p in src.glob('*.c') if re.search(r'\b' + verify + r'\s*\(', p.read_text())]
    check(len(wrappers) == 1, 'expected one source defining detached verification')
    common = [wrappers[0], src / 'common.c', src / 'vrfy.c', driver]
    compiler = shutil.which('gcc') or shutil.which('cc')
    check(compiler, 'C compiler required')
    evp = tmp / 'evp'
    evp.mkdir()
    (evp / 'fips202.h').write_text(EVP_HEADER)
    (evp / 'randombytes.h').write_text('#include <stdint.h>\n#include <stddef.h>\nint randombytes(uint8_t *, size_t);\n')
    loaded = sorted({Path(row.split()[-1]) for row in Path('/proc/self/maps').read_text().splitlines() if '/' in row and 'liboqs.so' in row.split()[-1]})
    check(len(loaded) == 1 and loaded[0].is_file(), 'identify one loaded liboqs shared library')
    lib = loaded[0]
    inc = [tree / 'src/common/pqclean_shims', tree / 'build/include', lib.parent.parent / 'include', Path('/usr/local/include')]
    backends = [('liboqs-pqclean-shim', inc, [str(lib)]), ('openssl-evp-incremental-cache', [evp], ['-lcrypto'])]
    failures = []
    for backend, headers, libs in backends:
        funcs = {}
        for name, source in [('stock', codec), ('word', changed)]:
            so = tmp / (backend + '-' + name + '.so')
            cmd = [compiler, *FLAGS, *['-I' + str(d) for d in headers], '-I' + str(src), *map(str, common), str(source), *libs, '-o', str(so)]
            proc = subprocess.run(cmd, capture_output=True, text=True)
            if proc.returncode:
                failures.append(shlex.join(cmd) + '\n' + proc.stderr[-2000:])
                if name == 'word':
                    raise RuntimeError(failures[-1])
                break
            dll = ct.CDLL(str(so))
            func = dll.panel
            func.argtypes = [ct.POINTER(ct.c_uint8), ct.POINTER(ct.c_uint16), ct.c_uint]
            func.restype = ct.c_uint
            funcs[name] = func
        if len(funcs) == 2:
            deps = sorted(set([codec, *common[:-1], *src.glob('*.h')]))
            metadata = {'backend': backend, 'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0], 'flags': FLAGS, 'upstream_sha256': {p.name: sha(p.read_bytes()) for p in deps}, 'liboqs_path': str(lib), 'liboqs_sha256': sha(lib.read_bytes()), 'harness_sha256': sha(Path(__file__).read_bytes())}
            return funcs, metadata
    raise RuntimeError('\n'.join(failures))


def make_rows():
    rows = []
    for i in range(N):
        msg = hashlib.sha256(b'Sitoshi/full-verify/padded/v1/' + i.to_bytes(4, 'little')).digest()
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        check((len(msg), len(pk), len(sig)) == (32, 897, 666), 'unexpected field width')
        rows.append((msg + pk + sig).hex())
    return rows


def prepare(records, funcs):
    rows = [bytes.fromhex(s) for s in records]
    check(len(rows) == N and all(len(r) == STRIDE for r in rows), 'fixture layout')
    check(len({r[:32] for r in rows}) == N and len({r[32:929] for r in rows}) == N, 'duplicate digest or key')
    wrong = [rows[(i+1) % N][:32] + r[32:] for i, r in enumerate(rows)]
    with oqs.Signature(ALG) as verifier:
        for r, bad in zip(rows, wrong):
            check(verifier.verify(r[:32], r[929:], r[32:929]), 'stock liboqs rejected payment')
            check(not verifier.verify(bad[:32], r[929:], r[32:929]), 'stock accepted wrong digest')
    order = (ct.c_uint16 * N)(*range(N))
    buffers = [(ct.c_uint8 * (N*STRIDE)).from_buffer_copy(b''.join(group)) for group in (rows, wrong)]
    for name, func in funcs.items():
        check(func(buffers[0], order, N) == N and func(buffers[1], order, N) == 0, name + ' interop failed')
    return buffers[0]


def schedule():
    rng = random.Random(19720003)
    first = ['stock', 'word'] * (ROUNDS // 2)
    rng.shuffle(first)
    for name in first:
        indices = list(range(N))
        rng.shuffle(indices)
        yield name, indices


def measure(buf, funcs):
    samples = []
    for first, indices in schedule():
        order = (ct.c_uint16 * N)(*indices)
        row = {'first': first, 'order': indices}
        second = 'word' if first == 'stock' else 'stock'
        for name in (first, second):
            func = funcs[name]
            t = time.thread_time_ns()
            count = func(buf, order, N)
            row[name] = time.thread_time_ns() - t
            check(count == N, 'timed full check rejected a payment')
        samples.append(row)
    return samples


def summary(rows):
    check(len(rows) == ROUNDS, 'incomplete pairs')
    for row, (first, indices) in zip(rows, schedule()):
        check(row['first'] == first and row['order'] == indices, 'pair schedule changed')
        check(all(type(row[k]) is int and row[k] > 0 for k in ('stock', 'word')), 'bad CPU sample')
    return {'median_complete_check_ns': {k: stats.median(r[k] for r in rows)/N for k in ('stock', 'word')}, 'median_paired_saved_ns_per_check': stats.median((r['stock']-r['word'])/N for r in rows), 'median_paired_word_over_stock': stats.median(r['word']/r['stock'] for r in rows), 'pairs_word_faster': sum(r['word'] < r['stock'] for r in rows), 'pairs': ROUNDS}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['measure', 'replay'])
    ap.add_argument('dataset', type=Path)
    args = ap.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    check(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    with tempfile.TemporaryDirectory() as td:
        funcs, build = build_pair(Path(td))
        if args.mode == 'measure':
            records = make_rows()
            samples = measure(prepare(records, funcs), funcs)
            data = {'schema': SCHEMA, 'algorithm': ALG, 'row_encoding': 'hex(msg32 || pk897 || padded_sig666)', 'platform': platform.platform(), 'cpu': cpu, 'clock': 'thread_time_ns', 'build': build, 'public_rows': records, 'samples': samples, 'summary': summary(samples)}
            args.dataset.write_text(json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n')
        else:
            data = json.loads(args.dataset.read_text())
            check(data['schema'] == SCHEMA and data['algorithm'] == ALG and data['build'] == build, 'dataset or build identity')
            prepare(data['public_rows'], funcs)
            check(summary(data['samples']) == data['summary'], 'stored result differs from raw pairs')
    print(json.dumps({'status': 'PASS', 'mode': args.mode, 'dataset_sha256': sha(args.dataset.read_bytes()), 'backend': build['backend'], **data['summary']}, sort_keys=True))


if __name__ == '__main__':
    main()

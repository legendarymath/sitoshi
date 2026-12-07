"""Run from the repository root on the x86-64 Linux Core pod. Uses fresh test keys."""
import ctypes as ct
import hashlib
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


ALG = 'Falcon-padded-512'
SOURCE = Path('/workspace/sitoshi/tools/liboqs-r625-src/src/sig/falcon/pqclean_falcon-padded-512_clean')
FLAGS = ['-std=gnu11', '-O2', '-fPIC', '-fno-lto', '-mgeneral-regs-only', '-mno-80387', '-D__NO_INLINE__=1']

# The Falcon sources use the incremental PQClean interface. Keeping the sponge state
# inside the context also permits ordinary C copies of a context. This test adapter
# is part of the measured restricted build. Its output is checked against hashlib.
FIPS202_H = r'''
#ifndef SURVEY_FIPS202_H
#define SURVEY_FIPS202_H
#include <stddef.h>
#include <stdint.h>
typedef struct { uint64_t lanes[25]; size_t pos; } shake256incctx;
void shake256_inc_init(shake256incctx *s);
void shake256_inc_absorb(shake256incctx *s, const uint8_t *data, size_t n);
void shake256_inc_finalize(shake256incctx *s);
void shake256_inc_squeeze(uint8_t *out, size_t n, shake256incctx *s);
void shake256_inc_ctx_release(shake256incctx *s);
#endif
'''
RANDOM_H = r'''
#ifndef SURVEY_RANDOM_H
#define SURVEY_RANDOM_H
#include <stddef.h>
#include <stdint.h>
#define randombytes survey_randombytes
int survey_randombytes(uint8_t *out, size_t n);
#endif
'''
BRIDGE_C = r'''
#include "fips202.h"
#include "randombytes.h"
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>

static const uint64_t rc[24] = {
  0x0000000000000001ULL,0x0000000000008082ULL,0x800000000000808aULL,0x8000000080008000ULL,
  0x000000000000808bULL,0x0000000080000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
  0x000000000000008aULL,0x0000000000000088ULL,0x0000000080008009ULL,0x000000008000000aULL,
  0x000000008000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
  0x8000000000008002ULL,0x8000000000000080ULL,0x000000000000800aULL,0x800000008000000aULL,
  0x8000000080008081ULL,0x8000000000008080ULL,0x0000000080000001ULL,0x8000000080008008ULL
};
static const unsigned rotations[25] = {
  0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14
};
static uint64_t rol(uint64_t v, unsigned n) { return (v << n) | (v >> ((64-n)&63)); }
static void permute(uint64_t a[25]) {
  uint64_t c[5], b[25];
  for (int round=0; round<24; ++round) {
    for (int x=0; x<5; ++x) c[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
    for (int y=0; y<5; ++y) for (int x=0; x<5; ++x) {
      int i=x+5*y;
      uint64_t d=c[(x+4)%5]^rol(c[(x+1)%5],1);
      b[y+5*((2*x+3*y)%5)] = rol(a[i]^d, rotations[i]);
    }
    for (int y=0; y<5; ++y) for (int x=0; x<5; ++x) {
      a[x+5*y]=b[x+5*y]^((~b[(x+1)%5+5*y])&b[(x+2)%5+5*y]);
    }
    a[0]^=rc[round];
  }
}
static void inject(shake256incctx *s, size_t i, uint8_t v) {
  s->lanes[i/8] ^= (uint64_t)v << (8*(i%8));
}
void shake256_inc_init(shake256incctx *s) { memset(s,0,sizeof *s); }
void shake256_inc_absorb(shake256incctx *s, const uint8_t *p, size_t n) {
  while (n--) {
    inject(s,s->pos++,*p++);
    if (s->pos==136) { permute(s->lanes); s->pos=0; }
  }
}
void shake256_inc_finalize(shake256incctx *s) {
  inject(s,s->pos,31); inject(s,135,128); s->pos=136;
}
void shake256_inc_squeeze(uint8_t *p, size_t n, shake256incctx *s) {
  while (n--) {
    if (s->pos==136) { permute(s->lanes); s->pos=0; }
    size_t i=s->pos++;
    *p++=(uint8_t)(s->lanes[i/8] >> (8*(i%8)));
  }
}
void shake256_inc_ctx_release(shake256incctx *s) {
  volatile uint8_t *p=(volatile uint8_t *)s;
  for (size_t i=0; i<sizeof *s; ++i) p[i]=0;
}
int survey_randombytes(uint8_t *out, size_t n) {
  while (n) {
    ssize_t k=getrandom(out,n,0);
    if (k<0 && errno==EINTR) continue;
    if (k<=0) abort();
    out+=k; n-=(size_t)k;
  }
  return 0;
}
void survey_xof(const uint8_t *in, size_t n, uint8_t *out, size_t m) {
  shake256incctx s;
  shake256_inc_init(&s);
  for (size_t i=0; i<n;) {
    size_t step=n-i<17?n-i:17;
    shake256_inc_absorb(&s,in+i,step); i+=step;
  }
  shake256_inc_finalize(&s);
  for (size_t i=0; i<m;) {
    size_t step=m-i<29?m-i:29;
    shake256_inc_squeeze(out+i,step,&s); i+=step;
  }
  shake256_inc_ctx_release(&s);
}
'''


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def run(*args):
    return subprocess.check_output([str(arg) for arg in args], text=True)


def disassembly(obj):
    listing = run('objdump', '-d', '--no-show-raw-insn', '-M', 'intel', obj)
    rows = re.findall(r'^\s*[0-9a-f]+:\s+([^\n]+)', listing, re.M)
    need(rows, f'empty disassembly: {obj.name}')
    registers = re.compile(r'\b(?:[xyz]mm\d+|mm[0-7]|st(?:\(\d\))?|k[0-7]|tmm\d+)\b', re.I)
    special = re.compile(r'^(?:f\w+|vzero\w+|emms|wait|ldmxcsr|stmxcsr|xsave\w*|xrstor\w*)\b', re.I)
    bad = []
    for row in rows:
        insn = row.partition('#')[0].strip()
        insn = re.sub(r'<[^>]*>', '', insn)
        if registers.search(insn) or special.match(insn):
            bad.append(insn)
    return len(rows), bad


def bind(lib, name, result, *args):
    fn = getattr(lib, name)
    fn.argtypes = list(args)
    fn.restype = result
    return fn


def build(tmp):
    cc = shutil.which('gcc')
    need(cc and shutil.which('objdump'), 'gcc and objdump required')
    api = (SOURCE / 'api.h').read_text()
    prefix = re.search(r'\b(PQCLEAN_[A-Z0-9_]+)_crypto_sign_keypair\s*\(', api).group(1)
    sizes = []
    for field in ['PUBLICKEYBYTES', 'SECRETKEYBYTES', 'BYTES']:
        pattern = rf'^\s*#define\s+{prefix}_CRYPTO_{field}\s+(\d+)\b'
        sizes.append(int(re.search(pattern, api, re.M).group(1)))
    for name, value in [('fips202.h', FIPS202_H), ('randombytes.h', RANDOM_H), ('survey_bridge.c', BRIDGE_C)]:
        (tmp / name).write_text(value)
    # Exercise the instruction filter on real SSE and x87 opcodes first.
    sentinel = tmp / 'audit_control.s'
    sentinel.write_text('.text\ncontrol:\n pxor %xmm0,%xmm0\n fld1\n ret\n')
    control = tmp / 'audit_control.o'
    run(cc, '-c', sentinel, '-o', control)
    need(len(disassembly(control)[1]) == 2, 'instruction-audit positive controls')
    sources = sorted(SOURCE.glob('*.c'))
    need(sources, 'no clean Falcon translation units')
    objects, counts = [], {}
    for src in [*sources, tmp / 'survey_bridge.c']:
        obj = tmp / (src.stem + '.o')
        run(cc, *FLAGS, '-I', tmp, '-I', SOURCE, '-c', src, '-o', obj)
        counts[src.name], bad = disassembly(obj)
        need(not bad, f'{src.name}: unexpected floating-point/vector instructions {bad[:5]}')
        objects.append(obj)
    so = tmp / 'survey_falcon.so'
    run(cc, '-shared', '-Wl,-Bsymbolic,-z,defs', *objects, '-o', so)
    lib = ct.CDLL(str(so), mode=os.RTLD_LOCAL | os.RTLD_NOW)
    manifest = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(SOURCE.iterdir()) if p.suffix in {'.h', '.c'}}
    return lib, prefix, sizes, {'compiler': run(cc, '--version').splitlines()[0], 'flags': FLAGS, 'instructions_by_object': counts, 'source_sha256': manifest, 'restricted_library_sha256': hashlib.sha256(so.read_bytes()).hexdigest()}


def exercise(tmp):
    lib, prefix, sizes, audit = build(tmp)
    ptr, length = ct.c_void_p, ct.c_size_t
    keypair = bind(lib, prefix + '_crypto_sign_keypair', ct.c_int, ptr, ptr)
    sign = bind(lib, prefix + '_crypto_sign_signature', ct.c_int, ptr, ct.POINTER(length), ptr, length, ptr)
    verify = bind(lib, prefix + '_crypto_sign_verify', ct.c_int, ptr, length, ptr, length, ptr)
    xof = bind(lib, 'survey_xof', None, ptr, length, ptr, length)
    for n in [0, 1, 135, 136, 137, 271, 272, 273, 666]:
        data = bytes(i % 251 for i in range(n))
        out = ct.create_string_buffer(513)
        xof(data, n, out, len(out))
        need(out.raw == hashlib.shake_256(data).digest(len(out)), f'SHAKE256 mismatch at {n}')
    pklen, sklen, siglen = sizes
    with oqs.Signature(ALG) as checker:
        expected = [checker.details[k] for k in ['length_public_key', 'length_secret_key', 'length_signature']]
        need(sizes == expected and (pklen, siglen) == (897, 666), 'Falcon API size mismatch')
        def restricted_keygen():
            pk, sk = ct.create_string_buffer(pklen), ct.create_string_buffer(sklen)
            need(keypair(pk, sk) == 0, 'restricted keygen failed')
            return pk.raw, sk.raw
        def stock_keygen():
            with oqs.Signature(ALG) as signer:
                return signer.generate_keypair(), signer.export_secret_key()
        def restricted_sign(msg, sk):
            out, used = ct.create_string_buffer(siglen), length()
            need(sign(out, ct.byref(used), msg, len(msg), sk) == 0 and used.value == siglen, 'restricted signing failed')
            return out.raw
        def restricted_verify(msg, sig, pk):
            return verify(sig, len(sig), msg, len(msg), pk) == 0
        def stock_verify(msg, sig, pk):
            return checker.verify(msg, sig, pk)
        samples = {}
        def timed(operation, backend, fn, *args):
            start = time.thread_time_ns()
            value = fn(*args)
            samples.setdefault(operation, {}).setdefault(backend, []).append(time.thread_time_ns() - start)
            return value
        origins = ['stock', 'restricted', 'restricted', 'stock']
        keys = [timed('keygen_export', origin, stock_keygen if origin == 'stock' else restricted_keygen) for origin in origins]
        need(len({pk for pk, sk in keys}) == len(keys), 'duplicate enrollment')
        accepted = rejected = 0
        for index, (pk, sk) in enumerate(keys):
            need((len(pk), len(sk)) == (pklen, sklen), 'serialized key length')
            # The generating context has been discarded. Each signer receives only
            # the serialized secret. Avoid key import and payment hashing in timings.
            restored = memoryview(sk).tobytes()
            with oqs.Signature(ALG, secret_key=restored) as stock:
                for trial in range(4):
                    msg = hashlib.sha256(b'Sitoshi/Falcon/interop/' + bytes([index, trial]) + pk).digest()
                    order = ['stock', 'restricted'] if (index + trial) % 2 == 0 else ['restricted', 'stock']
                    for backend in order:
                        sig = timed('sign', backend, stock.sign, msg) if backend == 'stock' else timed('sign', backend, restricted_sign, msg, restored)
                        need(len(sig) == siglen, 'padded signature length')
                        verifiers = [('stock', stock_verify), ('restricted', restricted_verify)]
                        for name, fn in (verifiers if trial % 2 == 0 else reversed(verifiers)):
                            need(timed('verify', name, fn, msg, sig, pk), f'{origins[index]} key / {backend} signer / {name} verifier')
                            accepted += 1
                            controls = [(msg, sig, keys[(index+1) % len(keys)][0]), (bytes([msg[0]^1])+msg[1:], sig, pk), (msg, bytes([sig[0]^255])+sig[1:], pk)]
                            for args in controls:
                                need(not fn(*args), f'{name} accepted changed key, digest or signature header')
                                rejected += 1
    need((accepted, rejected) == (64, 192), 'incomplete interoperation panel')
    medians = {op: {name: statistics.median(ns) for name, ns in backends.items()} for op, backends in samples.items()}
    return {'status': 'PASS', 'algorithm': ALG, 'architecture': platform.machine(), 'cpu': min(os.sched_getaffinity(0)), 'liboqs': oqs.oqs_version(), 'key_origins': origins, 'public_secret_signature_bytes': sizes, 'valid_checks': accepted, 'negative_checks': rejected, 'median_thread_ns': medians, 'thread_ns_samples': samples, 'build_audit': audit, 'scope': 'Synthetic 32-byte digests on one Linux host. Restricted timings include the test SHAKE adapter and system RNG. Stock uses its configured backends. The instruction audit covers the named objects. libc, the kernel, and stock liboqs are outside it. No device RAM, leakage, physical erasure or FIPS conformance measurement.'}


if __name__ == '__main__':
    need(platform.system() == 'Linux' and platform.machine() == 'x86_64', 'requires x86-64 Linux for this object audit')
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(exercise(Path(tmp)), sort_keys=True))

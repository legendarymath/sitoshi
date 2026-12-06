"""Measure portable Falcon-padded-512 on a calibrated x86-64 SysV stack.

Both signers authorize synthetic BIP341 SIGHASH_DEFAULT digests. This is a
primitive interop test, not Bitcoin script execution. Stack measurements are
observed writes. Host timings include the ctypes call and alternate-stack entry.
The scalar SHAKE and entropy adapter below are benchmark fixtures only.
"""
import ctypes as C
import hashlib
import json
import mmap
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import tempfile
import time

import oqs


SOURCE = Path('/workspace/sitoshi/tools/liboqs-r625-src/src/sig/falcon/pqclean_falcon-padded-512_clean')
CAPACITY = 256 * 1024
MECHANISM = 'Falcon-padded-512'
PTR = C.c_void_p
SIZE = C.c_size_t
FLAGS = ['-std=c99', '-O2', '-fPIC', '-mgeneral-regs-only', '-ffreestanding',
         '-fno-builtin', '-fno-tree-vectorize', '-fno-tree-loop-distribute-patterns',
         '-fno-stack-protector', '-fno-lto', '-U_FORTIFY_SOURCE', '-D__NO_INLINE__=1']


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


HEADER = r'''#pragma once
#include <stdint.h>
#include <stddef.h>
typedef struct { uint64_t a[25]; size_t pos; } shake256incctx;
void shake256_inc_init(shake256incctx *);
void shake256_inc_absorb(shake256incctx *, const uint8_t *, size_t);
void shake256_inc_finalize(shake256incctx *);
void shake256_inc_squeeze(uint8_t *, size_t, shake256incctx *);
void shake256_inc_ctx_release(shake256incctx *);
void shake256_inc_ctx_clone(shake256incctx *, const shake256incctx *);
void shake256(uint8_t *, size_t, const uint8_t *, size_t);
'''
SCALAR = r'''#include "fips202.h"
#include "randombytes.h"
#include <string.h>
void *memcpy(void *dst, const void *src, size_t n) {
    unsigned char *d = dst; const unsigned char *s = src;
    for (size_t i = 0; i < n; ++i) d[i] = s[i];
    return dst;
}
void *memmove(void *dst, const void *src, size_t n) {
    unsigned char *d = dst; const unsigned char *s = src;
    if ((uintptr_t)d <= (uintptr_t)s) return memcpy(dst, src, n);
    while (n) { --n; d[n] = s[n]; }
    return dst;
}
void *memset(void *dst, int value, size_t n) {
    unsigned char *d = dst;
    for (size_t i = 0; i < n; ++i) d[i] = (unsigned char)value;
    return dst;
}
int memcmp(const void *a, const void *b, size_t n) {
    const unsigned char *x = a, *y = b;
    for (size_t i = 0; i < n; ++i) if (x[i] != y[i]) return (int)x[i] - y[i];
    return 0;
}
static uint64_t rol(uint64_t x, unsigned r) { return (x << r) | (x >> (64-r)); }
static void permute(uint64_t a[25]) {
    static const uint64_t rc[24] = {
        0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
        0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
        0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
        0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
        0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
        0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
    for (unsigned round = 0; round < 24; ++round) {
        uint64_t col[5], row[5];
        for (unsigned x = 0; x < 5; ++x) col[x] = a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        for (unsigned x = 0; x < 5; ++x) {
            uint64_t d = col[(x+4)%5] ^ rol(col[(x+1)%5], 1);
            for (unsigned y = 0; y < 5; ++y) a[x+5*y] ^= d;
        }
        unsigned x = 1, y = 0; uint64_t carry = a[1];
        for (unsigned t = 0; t < 24; ++t) {
            unsigned nx = y, ny = (2*x+3*y)%5, j = nx+5*ny;
            uint64_t next = a[j]; a[j] = rol(carry, ((t+1)*(t+2)/2)%64);
            carry = next; x = nx; y = ny;
        }
        for (y = 0; y < 5; ++y) {
            for (x = 0; x < 5; ++x) row[x] = a[x+5*y];
            for (x = 0; x < 5; ++x) a[x+5*y] = row[x] ^ (~row[(x+1)%5] & row[(x+2)%5]);
        }
        a[0] ^= rc[round];
    }
}
static void mix(shake256incctx *s, size_t p, uint8_t b) {
    s->a[p/8] ^= (uint64_t)b << (8*(p%8));
}
void shake256_inc_init(shake256incctx *s) { memset(s, 0, sizeof(*s)); }
void shake256_inc_absorb(shake256incctx *s, const uint8_t *in, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        mix(s, s->pos++, in[i]);
        if (s->pos == 136) { permute(s->a); s->pos = 0; }
    }
}
void shake256_inc_finalize(shake256incctx *s) {
    mix(s, s->pos, 0x1f); mix(s, 135, 0x80); s->pos = 136;
}
void shake256_inc_squeeze(uint8_t *out, size_t n, shake256incctx *s) {
    for (size_t i = 0; i < n; ++i) {
        if (s->pos == 136) { permute(s->a); s->pos = 0; }
        size_t p = s->pos++; out[i] = (uint8_t)(s->a[p/8] >> (8*(p%8)));
    }
}
void shake256_inc_ctx_release(shake256incctx *s) { memset(s, 0, sizeof(*s)); }
void shake256_inc_ctx_clone(shake256incctx *d, const shake256incctx *s) { *d = *s; }
void shake256(uint8_t *out, size_t n, const uint8_t *in, size_t len) {
    shake256incctx s; shake256_inc_init(&s); shake256_inc_absorb(&s, in, len);
    shake256_inc_finalize(&s); shake256_inc_squeeze(out, n, &s); shake256_inc_ctx_release(&s);
}
static const uint8_t *entropy;
static size_t left;
static int exhausted;
void supply(const uint8_t *in, size_t n) { entropy = in; left = n; exhausted = 0; }
int randombytes(uint8_t *out, size_t n) {
    if (n > left) { exhausted = 1; memset(out, 0, n); return -1; }
    memcpy(out, entropy, n); entropy += n; left -= n; return 0;
}
#include "api.h"
struct job { uint8_t *sig; size_t n; const uint8_t *msg, *key; };
int do_sign(struct job *j) {
    int r = PREFIX_crypto_sign_signature(j->sig, &j->n, j->msg, 32, j->key);
    return exhausted ? -2 : r;
}
int do_verify(struct job *j) { return PREFIX_crypto_sign_verify(j->sig, j->n, j->msg, 32, j->key); }
'''
STACK = r'''.text
.globl on_stack
.type on_stack,@function
on_stack:
    push %rbp
    mov %rsp,%rbp
    mov %rdi,%rsp
    mov %rdx,%rdi
    call *%rsi
    mov %rbp,%rsp
    pop %rbp
    ret
.globl empty_call
.type empty_call,@function
empty_call:
    xor %eax,%eax
    ret
.globl deep_call
.type deep_call,@function
deep_call:
    sub $4096,%rsp
    movb $0x3c,(%rsp)
    add $4096,%rsp
    xor %eax,%eax
    ret
.section .note.GNU-stack,"",@progbits
'''


def build(folder):
    api = (SOURCE / 'api.h').read_text()
    prefix = re.search(r'\b([A-Z0-9_]+)_crypto_sign_signature\s*\(', api).group(1)
    (folder / 'fips202.h').write_text(HEADER)
    (folder / 'randombytes.h').write_text('#pragma once\n#include <stdint.h>\n#include <stddef.h>\nint randombytes(uint8_t *, size_t);\n')
    (folder / 'scalar.c').write_text(SCALAR.replace('PREFIX_crypto_', prefix + '_crypto_'))
    (folder / 'stack.S').write_text(STACK)
    units = sorted(SOURCE.glob('*.c'))
    require(units, f'no portable Falcon sources in {SOURCE}')
    elf = folder / 'falcon.so'
    subprocess.run(['gcc', *FLAGS, '-I', str(folder), '-I', str(SOURCE), '-shared', '-nostdlib',
                    '-Wl,-Bsymbolic,-z,defs,-z,noexecstack', *map(str, units), str(folder / 'scalar.c'),
                    str(folder / 'stack.S'), '-o', str(elf)], check=True)
    imports = subprocess.check_output(['nm', '-D', '-u', str(elf)], text=True).strip()
    require(not imports, f'unexpected imports: {imports}')
    dis = subprocess.check_output(['objdump', '-d', '-M', 'intel', '--no-show-raw-insn', str(elf)], text=True)
    ops = re.findall(r'^\s*[0-9a-f]+:\s+([^\n]+)', dis, re.M)
    require(ops, 'empty disassembly')
    suspect = re.compile(r'\b(?:[xyz]mm\d+|mm\d+|st\([0-7]\)|k[0-7])\b|^(?:f\w*|v\w*|emms|ldmxcsr|stmxcsr|xsave\w*|xrstor\w*|syscall)\b')
    bad = [line for line in ops if suspect.search(line.split('#')[0].lower())]
    require(not bad, f'non-scalar or external instruction: {bad[:3]}')
    sources = sorted([*units, *SOURCE.glob('*.h')], key=lambda p: p.name)
    hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    return C.CDLL(str(elf)), {'gcc': subprocess.check_output(['gcc', '-dumpfullversion'], text=True).strip(),
                              'flags': FLAGS, 'inspected_instructions': len(ops), 'undefined_symbols': 0,
                              'elf_sha256': hashlib.sha256(elf.read_bytes()).hexdigest(), 'source_sha256': hashes}


class Job(C.Structure):
    _fields_ = [('sig', PTR), ('n', SIZE), ('msg', PTR), ('key', PTR)]


def bind(lib, name, args, result):
    f = getattr(lib, name)
    f.argtypes, f.restype = args, result
    return f


def digest(pk, index):
    h = lambda b: hashlib.sha256(b).digest()
    le = lambda x, n: x.to_bytes(n, 'little')
    marker = h(pk + le(index, 4))
    script = b'\x51\x20' + bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
    spk = bytes([len(script)]) + script
    sigmsg = (b'\x00' + le(2, 4) + le(0, 4) + h(marker + le(0, 4)) + h(le(100000, 8))
              + h(spk) + h(le(0xfffffffd, 4)) + h(le(99000-index, 8) + spk) + b'\x00' + le(0, 4))
    tag = h(b'TapSighash')
    return h(tag + tag + b'\x00' + sigmsg)


def run(lib, region):
    base = C.addressof(C.c_char.from_buffer(region))
    page = mmap.PAGESIZE
    start, top = base + page, base + page + CAPACITY
    protect = bind(C.CDLL(None, use_errno=True), 'mprotect', [PTR, SIZE, C.c_int], C.c_int)
    for address in (base, top):
        require(protect(address, page, 0) == 0, f'mprotect failed: {C.get_errno()}')
    invoke = bind(lib, 'on_stack', [PTR, PTR, PTR], C.c_int)
    supply = bind(lib, 'supply', [PTR, SIZE], None)
    shake = bind(lib, 'shake256', [PTR, SIZE, PTR, SIZE], None)
    for length in (0, 1, 135, 136, 137, 272, 511):
        msg = bytes(i % 251 for i in range(length))
        out = C.create_string_buffer(401)
        shake(out, len(out), msg, len(msg))
        require(out.raw == hashlib.shake_256(msg).digest(len(out)), f'SHAKE mismatch at {length}')

    def measure(target, job, paint):
        C.memset(start, paint, CAPACITY)
        ptr = C.byref(job) if job is not None else None
        before = time.thread_time_ns()
        rc = invoke(top, target, ptr)
        elapsed = time.thread_time_ns() - before
        used = len(C.string_at(start, CAPACITY).lstrip(bytes([paint])))
        return rc, elapsed, used

    empty_times, controls = [], []
    for paint in (0xa5, 0x5a) * 4:
        rc, ns, shallow = measure(lib.empty_call, None, paint)
        require(rc == 0 and 1 <= shallow <= 8, f'empty control rc={rc}, observed={shallow}, expected 1..8')
        rc, _, deep = measure(lib.deep_call, None, paint)
        require(rc == 0 and deep == 4104, f'depth control rc={rc}, observed={deep}, expected 4104')
        controls.append([shallow, deep]); empty_times.append(ns)
    print(json.dumps({'stage': 'stack_calibrated', 'observed_bytes': controls}), flush=True)
    samples = {'sign': [], 'verify': []}
    seen = set()
    for k in range(16):
        with oqs.Signature(MECHANISM) as stock:
            pub = stock.generate_keypair()
            pubbuf = C.create_string_buffer(pub)
            secbuf = C.create_string_buffer(stock.export_secret_key())
            require(pub not in seen, 'duplicate public key'); seen.add(pub)
            for i in range(4):
                msg = digest(pub, i)
                msgbuf = C.create_string_buffer(msg)
                altered = bytes([msg[0] ^ 1]) + msg[1:]
                other = C.create_string_buffer(altered)
                entropy = os.urandom(4096)
                supply(entropy, len(entropy))
                sig = C.create_string_buffer(666)
                job = Job(C.addressof(sig), len(sig), C.addressof(msgbuf), C.addressof(secbuf))
                paint = (0xa5, 0x5a)[(k+i)%2]
                rc, elapsed, used = measure(lib.do_sign, job, paint)
                require(rc == 0 and job.n == 666 and 8 < used < CAPACITY,
                        f'sign key={k} index={i} rc={rc} bytes={job.n} stack={used}')
                require(stock.verify(msg, sig.raw, pub) and not stock.verify(altered, sig.raw, pub),
                        'stock verifier interop or message-binding failure')
                samples['sign'].append([elapsed, used])
                stock_sig = stock.sign(msg)
                require(len(stock_sig) == 666, 'stock padded length')
                stockbuf = C.create_string_buffer(stock_sig)
                job = Job(C.addressof(stockbuf), len(stock_sig), C.addressof(msgbuf), C.addressof(pubbuf))
                rc, elapsed, used = measure(lib.do_verify, job, paint)
                require(rc == 0 and 8 < used < CAPACITY, f'verify key={k} index={i} rc={rc} stack={used}')
                samples['verify'].append([elapsed, used])
                job.msg = C.addressof(other)
                require(invoke(top, lib.do_verify, C.byref(job)) != 0, 'scalar verifier accepted changed digest')
    supply(None, 0)
    for name, rows in samples.items():
        require(len(rows) == 64, f'incomplete {name} panel')
    return {'stack_capacity_bytes': CAPACITY, 'calibration_bytes': controls,
            'empty_call_median_thread_ns': statistics.median(empty_times), 'fresh_keys': len(seen),
            'sha256_payment_digests': 64, 'changed_digest_rejections_each_direction': 64,
            'measurements': {name: {'samples': len(rows), 'median_thread_ms': statistics.median(r[0] for r in rows)/1e6,
                                    'max_observed_stack_write_depth_bytes': max(r[1] for r in rows),
                                    'raw_thread_ns_and_observed_depth_bytes': rows} for name, rows in samples.items()}}


def main():
    require(platform.system() == 'Linux' and platform.machine() == 'x86_64', 'requires Linux x86-64 SysV')
    cpu = min(os.sched_getaffinity(0)); os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity failed')
    with tempfile.TemporaryDirectory(prefix='falcon-scalar-') as tmp:
        lib, build_info = build(Path(tmp))
        with mmap.mmap(-1, CAPACITY + 2*mmap.PAGESIZE, prot=mmap.PROT_READ | mmap.PROT_WRITE) as region:
            panel = run(lib, region)
    print(json.dumps({'status': 'PASS', 'mechanism': MECHANISM, 'cpu': cpu, 'kernel': platform.release(),
                      'liboqs': oqs.oqs_version(), 'build': build_info, 'panel': panel,
                      'scope': 'Host detached signatures, prefetched signing entropy, scalar benchmark SHAKE. No key generation, target-device or physical leakage measurement in the timed path.'}, sort_keys=True))


if __name__ == '__main__':
    main()

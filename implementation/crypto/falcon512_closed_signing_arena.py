"""Measure the writable application memory for a restored Falcon-padded-512 signing call.

Run on Linux x86-64. The host supplies a synthetic key and reads the signature after
return. During signing the native code has no dynamic imports. Its only OS service
is getrandom. The caller, loader, code, read-only tables and kernel are outside the
arena. A changed-byte span is an observation. A successful guarded execution is
an empirical capacity result. Neither establishes a worst-case or physical RAM bound.
"""
import ctypes as ct
import hashlib
import json
import mmap
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs


SOURCE = Path('/workspace/sitoshi/tools/liboqs-r625-src/src/sig/falcon/pqclean_falcon-padded-512_clean')
ALG = 'Falcon-padded-512'
PAGE = mmap.PAGESIZE
FLAGS = ['-O2', '-std=c11', '-fPIC', '-fno-lto', '-mgeneral-regs-only', '-mno-80387',
         '-ffreestanding', '-fno-builtin', '-fno-stack-protector', '-fstack-clash-protection',
         '-D__NO_INLINE__=1', '-DNDEBUG']

SHAKE_H = r'''#ifndef ARENA_SHAKE_H
#define ARENA_SHAKE_H
#include <stddef.h>
#include <stdint.h>
#define SHAKE256_RATE 136
typedef struct { uint64_t a[25]; size_t pos; } shake256incctx;
void shake256_inc_init(shake256incctx *);
void shake256_inc_absorb(shake256incctx *, const uint8_t *, size_t);
void shake256_inc_finalize(shake256incctx *);
void shake256_inc_squeeze(uint8_t *, size_t, shake256incctx *);
void shake256_inc_ctx_release(shake256incctx *);
#endif
'''
RNG_H = r'''#ifndef ARENA_RNG_H
#define ARENA_RNG_H
#include <stdint.h>
#include <stddef.h>
#define randombytes arena_randombytes
int arena_randombytes(uint8_t *, size_t);
#endif
'''
NATIVE = r'''#include "fips202.h"
#include "randombytes.h"
#include <asm/unistd.h>
#include <errno.h>
#include <string.h>

/* Supply the compiler's byte operations inside the measured binary. */
void *memcpy(void *d, const void *s, size_t n) {
    uint8_t *out = d; const uint8_t *in = s;
    for (size_t i = 0; i < n; i++) out[i] = in[i];
    return d;
}
void *memmove(void *d, const void *s, size_t n) {
    uint8_t *out = d; const uint8_t *in = s;
    if ((uintptr_t)out <= (uintptr_t)in) {
        for (size_t i = 0; i < n; i++) out[i] = in[i];
    } else {
        while (n) { --n; out[n] = in[n]; }
    }
    return d;
}
void *memset(void *d, int c, size_t n) {
    uint8_t *out = d;
    for (size_t i = 0; i < n; i++) out[i] = (uint8_t)c;
    return d;
}
int memcmp(const void *a, const void *b, size_t n) {
    const uint8_t *x = a, *y = b;
    for (size_t i = 0; i < n; i++) if (x[i] != y[i]) return (int)x[i] - (int)y[i];
    return 0;
}
int arena_randombytes(uint8_t *p, size_t n) {
    while (n) {
        long count;
        __asm__ volatile ("syscall" : "=a"(count) : "0"((long)__NR_getrandom),
                          "D"(p), "S"(n), "d"(0L) : "rcx", "r11", "memory", "cc");
        if (count == -EINTR) continue;
        if (count <= 0 || (size_t)count > n) __builtin_trap();
        p += count; n -= (size_t)count;
    }
    return 0;
}
static uint64_t rol(uint64_t x, unsigned n) { return (x << n) | (x >> (64 - n)); }
static void permute(uint64_t a[25]) {
    static const uint64_t rc[24] = {
        0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
        0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
        0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
        0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
        0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
        0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
    static const uint8_t dest[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
    static const uint8_t rot[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
    uint64_t c[5];
    for (unsigned r = 0; r < 24; r++) {
        for (unsigned x = 0; x < 5; x++) c[x] = a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        for (unsigned x = 0; x < 5; x++) {
            uint64_t d = c[(x+4)%5] ^ rol(c[(x+1)%5], 1);
            for (unsigned y = 0; y < 25; y += 5) a[y+x] ^= d;
        }
        uint64_t t = a[1];
        for (unsigned i = 0; i < 24; i++) {
            uint64_t next = a[dest[i]]; a[dest[i]] = rol(t, rot[i]); t = next;
        }
        for (unsigned y = 0; y < 25; y += 5) {
            for (unsigned x = 0; x < 5; x++) c[x] = a[y+x];
            for (unsigned x = 0; x < 5; x++) a[y+x] = c[x] ^ ((~c[(x+1)%5]) & c[(x+2)%5]);
        }
        a[0] ^= rc[r];
    }
}
void shake256_inc_init(shake256incctx *s) { memset(s, 0, sizeof *s); }
void shake256_inc_absorb(shake256incctx *s, const uint8_t *p, size_t n) {
    uint8_t *state = (uint8_t *)s->a; /* little-endian x86-64 */
    while (n--) {
        state[s->pos++] ^= *p++;
        if (s->pos == SHAKE256_RATE) { permute(s->a); s->pos = 0; }
    }
}
void shake256_inc_finalize(shake256incctx *s) {
    uint8_t *state = (uint8_t *)s->a;
    state[s->pos] ^= 0x1f; state[SHAKE256_RATE-1] ^= 0x80; s->pos = SHAKE256_RATE;
}
void shake256_inc_squeeze(uint8_t *p, size_t n, shake256incctx *s) {
    const uint8_t *state = (const uint8_t *)s->a;
    while (n--) {
        if (s->pos == SHAKE256_RATE) { permute(s->a); s->pos = 0; }
        *p++ = state[s->pos++];
    }
}
void shake256_inc_ctx_release(shake256incctx *s) {
    volatile uint8_t *p = (volatile uint8_t *)s;
    for (size_t i = 0; i < sizeof *s; i++) p[i] = 0;
}
void shake_test(const uint8_t *p, size_t n, uint8_t *out) {
    shake256incctx s;
    shake256_inc_init(&s);
    shake256_inc_absorb(&s, p, n/2); shake256_inc_absorb(&s, p+n/2, n-n/2);
    shake256_inc_finalize(&s);
    shake256_inc_squeeze(out, 135, &s); shake256_inc_squeeze(out+135, 138, &s);
    shake256_inc_ctx_release(&s);
}
struct job { uint8_t sk[1281], msg[32], sig[666]; size_t len; int rc; };
size_t job_size(void) { return sizeof(struct job); }
int PQCLEAN_FALCONPADDED512_CLEAN_crypto_sign_signature(uint8_t *, size_t *, const uint8_t *, size_t, const uint8_t *);
void sign_job(void *v) {
    struct job *j = v;
    j->rc = PQCLEAN_FALCONPADDED512_CLEAN_crypto_sign_signature(j->sig, &j->len, j->msg, sizeof j->msg, j->sk);
}
void empty_job(void *v) { (void)v; }
'''
SWITCH = r'''.text
.globl arena_call
.type arena_call,@function
arena_call:
    pushq %r12
    movq %rsp,%r12
    movq %rdi,%rsp
    movq %rdx,%rdi
    call *%rsi
    movq %r12,%rsp
    popq %r12
    ret
.size arena_call,.-arena_call
.section .note.GNU-stack,"",@progbits
'''


class Job(ct.Structure):
    _fields_ = [('sk', ct.c_ubyte * 1281), ('msg', ct.c_ubyte * 32),
                ('sig', ct.c_ubyte * 666), ('length', ct.c_size_t), ('rc', ct.c_int)]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def build(tmp):
    cc = shutil.which('gcc')
    sources = sorted(SOURCE.glob('*.c'))
    require(cc and (SOURCE / 'pqclean.c') in sources and (SOURCE / 'sign.c') in sources,
            'expected GCC and the PQClean padded-512 clean source tree')
    for name, data in [('fips202.h', SHAKE_H), ('randombytes.h', RNG_H),
                       ('arena.c', NATIVE), ('switch.S', SWITCH)]:
        (tmp / name).write_text(data)
    so = tmp / 'arena.so'
    subprocess.run([cc, *FLAGS, '-I'+str(tmp), '-I'+str(SOURCE), '-nostdlib', '-shared',
                    '-Wl,-z,defs,-Bsymbolic,-z,now', *sources, tmp/'arena.c', tmp/'switch.S',
                    '-o', so], check=True)
    imports = subprocess.check_output(['nm', '-D', '-u', so], text=True).strip()
    require(not imports, 'unexpected dynamic imports: '+imports)
    sections = subprocess.check_output(['size', '-A', so], text=True).splitlines()
    for line in sections:
        parts = line.split()
        if parts and parts[0] in {'.bss', '.data', '.tdata', '.tbss'}:
            require(int(parts[1]) == 0, 'persistent writable application storage: '+line)
    lib = ct.CDLL(str(so))
    lib.job_size.restype = ct.c_size_t
    require(lib.job_size() == ct.sizeof(Job), 'C and Python job layouts disagree')
    lib.shake_test.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p]
    lib.shake_test.restype = None
    lib.arena_call.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_void_p]
    lib.arena_call.restype = None
    files = sorted([*sources, *SOURCE.glob('*.h')])
    manifest = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    return lib, {'gcc': subprocess.check_output([cc, '-dumpfullversion'], text=True).strip(),
                 'flags': FLAGS, 'source_sha256': manifest,
                 'binary_sha256': hashlib.sha256(so.read_bytes()).hexdigest(), 'dynamic_imports': []}


def shake_controls(lib):
    sizes = [0, 1, 135, 136, 137, 271, 272, 273, 1024]
    for n in sizes:
        data = bytes((29*i+7) % 256 for i in range(n))
        out = ct.create_string_buffer(273)
        lib.shake_test(data, n, out)
        require(out.raw == hashlib.shake_256(data).digest(273), f'SHAKE256 failed at {n}')
    return sizes


protect = ct.CDLL(None, use_errno=True).mprotect
protect.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_int]
protect.restype = ct.c_int


def call(lib, budget, paint, secret, digest, empty=False):
    require(budget % PAGE == 0, 'arena must be page aligned')
    with mmap.mmap(-1, budget+2*PAGE, flags=mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS,
                   prot=mmap.PROT_READ | mmap.PROT_WRITE) as region:
        base = ct.addressof(ct.c_char.from_buffer(region))
        lo = base + PAGE
        require(protect(base, PAGE, 0) == 0 and protect(lo+budget, PAGE, 0) == 0, 'guard setup failed')
        top = (lo + budget - ct.sizeof(Job)) & ~15
        ct.memset(lo, paint, budget)
        j = Job.from_address(top)
        j.sk[:] = secret
        j.msg[:] = digest
        j.length, j.rc = 0, -1
        start = time.thread_time_ns()
        lib.arena_call(top, lib.empty_job if empty else lib.sign_job, top)
        elapsed = time.thread_time_ns()-start
        raw = ct.string_at(lo, top-lo)
        untouched = len(raw) - len(raw.lstrip(bytes([paint])))
        span = len(raw)-untouched
        require(bytes(j.sk) == secret and bytes(j.msg) == digest, 'input changed during call')
        require(not empty or 0 < span <= 8, 'empty callback contaminated stack watermark')
        require(empty or (j.rc == 0 and j.length == 666), 'signing failed or length changed')
        signature = bytes(j.sig) if not empty else b''
        ct.memset(lo, 0, budget)
        return signature, {'stack_changed_span_bytes': span, 'io_and_alignment_bytes': budget-len(raw),
                           'call_thread_ns': elapsed, 'paint': paint}


def panel(lib, budget, label):
    rows = []
    for k in range(3):
        with oqs.Signature(ALG) as stock:
            pk = stock.generate_keypair()
            sk = stock.export_secret_key()
            require((len(pk), len(sk)) == (897, 1281), 'unexpected key format')
            for paint in [0x5a, 0xa5]:
                msg = hashlib.sha256(f'arena/{label}/{k}/{paint}'.encode()).digest()
                sig, row = call(lib, budget, paint, sk, msg)
                require(stock.verify(msg, sig, pk), 'stock verifier rejected measured signature')
                changed = bytes([msg[0]^1])+msg[1:]
                require(not stock.verify(changed, sig, pk), 'changed digest accepted')
                rows.append(dict(row, key_index=k))
    return rows


def main():
    require(platform.system() == 'Linux' and platform.machine() == 'x86_64', 'Linux x86-64 required')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as t:
        lib, build_info = build(Path(t))
        kat = shake_controls(lib)
        initial = 24 * PAGE
        controls = [call(lib, initial, p, bytes(1281), bytes(32), True)[1] for p in [0x5a, 0xa5]]
        pilot = panel(lib, initial, 'pilot')
        peak = max(r['stack_changed_span_bytes']+r['io_and_alignment_bytes'] for r in pilot)
        confirmation = ((peak+PAGE-1)//PAGE + 1)*PAGE
        require(confirmation < initial, 'pilot did not identify a smaller guarded capacity')
        confirmed = panel(lib, confirmation, 'fresh')
        require(all(r['stack_changed_span_bytes'] > max(c['stack_changed_span_bytes'] for c in controls)
                    for r in pilot+confirmed), 'signing watermark indistinguishable from control')
        print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'cpu': cpu, 'page_bytes': PAGE,
              'liboqs': oqs.oqs_version(), 'build': build_info, 'shake_input_bytes': kat,
              'pilot_capacity_bytes': initial, 'empty_controls': controls, 'pilot': pilot,
              'pilot_max_observed_span_plus_io_bytes': peak, 'confirmed_capacity_bytes': confirmation,
              'fresh_key_trials': confirmed, 'confirmed_median_call_ns': statistics.median(
                  r['call_thread_ns'] for r in confirmed), 'valid_checks': len(pilot+confirmed),
              'changed_digest_rejections': len(pilot+confirmed),
              'scope': 'Application signing call on one Linux CPU. Guard pages, caller, stock verifier, ELF loader, read-only tables and kernel are outside the arena. Confirmation adds one page to the rounded pilot observation and uses fresh keys. Physical RAM, leakage and worst-case stack remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()

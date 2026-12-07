"""Measure completed padded Falcon signatures under explicit Linux pthread stack limits.

Run with the Sitoshi liboqs Python environment on Linux x86-64. An optional
SITOSHI_PQCLEAN_ARCHIVE points to a cached copy of the pinned upstream tarball.
Only ephemeral test keys enter the worker. The receipt contains no private keys.
"""
import ctypes as C
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import signal
import statistics
import subprocess
import sys
import tarfile
import tempfile
import urllib.request

REV = '2cc64716044832eea747234ddbffc06746ab815d'
ARCHIVE = '0e92076a79082a8d220e27227f37b280fb2ce050af412babd2bc755ab37b871a'
ALG = 'Falcon-padded-512'
BUDGETS = (256, 128, 64)
PREFIX = 'PQCLEAN_FALCONPADDED512_CLEAN_crypto_sign_'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def run(*args):
    return subprocess.check_output([str(arg) for arg in args], text=True)


SHIM = r'''#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
#include "api.h"

#define F(name) PQCLEAN_FALCONPADDED512_CLEAN_crypto_sign_ ## name
_Static_assert(PQCLEAN_FALCONPADDED512_CLEAN_CRYPTO_PUBLICKEYBYTES == 897, "pk");
_Static_assert(PQCLEAN_FALCONPADDED512_CLEAN_CRYPTO_SECRETKEYBYTES == 1281, "sk");
_Static_assert(PQCLEAN_FALCONPADDED512_CLEAN_CRYPTO_BYTES == 666, "sig");

int budget_keypair(unsigned char *pk, unsigned char *sk) { return F(keypair)(pk, sk); }
int budget_verify(const unsigned char *pk, const unsigned char *m, size_t n,
                  const unsigned char *sig, size_t len) { return F(verify)(sig, len, m, n, pk); }

struct heap_entry { void *ptr; size_t size; };
struct meter {
    struct heap_entry entries[64];
    size_t live, peak, requests;
    int incomplete;
};
static _Thread_local struct meter *active;
/* Only references from the compiled Falcon and SHAKE objects are redirected. */
void *budget_malloc(size_t n) {
    void *p = malloc(n);
    if (!active || !p) return p;
    active->requests++;
    for (size_t i = 0; i < 64; ++i) {
        if (active->entries[i].ptr) continue;
        active->entries[i] = (struct heap_entry){p, n};
        active->live += n;
        if (active->live > active->peak) active->peak = active->live;
        return p;
    }
    active->incomplete = 1;
    return p;
}
void budget_free(void *p) {
    if (active && p) {
        size_t i = 0;
        for (; i < 64; ++i) {
            if (active->entries[i].ptr != p) continue;
            active->live -= active->entries[i].size;
            active->entries[i].ptr = NULL;
            break;
        }
        if (i == 64) active->incomplete = 1;
    }
    free(p);
}
struct job {
    unsigned char *base, *out;
    size_t budget, n, len;
    const unsigned char *sk, *msg;
    struct meter heap;
    uint64_t ns;
    int rc;
};
static void *sign_on_stack(void *arg) {
    struct job *j = arg;
    pthread_attr_t a;
    void *base = NULL;
    size_t size = 0;
    volatile unsigned char marker = 0;
    uintptr_t addr = (uintptr_t)&marker;
    j->rc = pthread_getattr_np(pthread_self(), &a);
    if (j->rc) return NULL;
    j->rc = pthread_attr_getstack(&a, &base, &size);
    pthread_attr_destroy(&a);
    if (j->rc) return NULL;
    if (base != j->base || size != j->budget || addr < (uintptr_t)base ||
        addr - (uintptr_t)base >= size) { j->rc = EINVAL; return NULL; }
    struct timespec a0, a1;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &a0)) { j->rc = errno; return NULL; }
    active = &j->heap;
    j->rc = F(signature)(j->out, &j->len, j->msg, j->n, j->sk);
    active = NULL;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &a1)) { j->rc = errno; return NULL; }
    int64_t elapsed = (int64_t)(a1.tv_sec-a0.tv_sec)*1000000000 + a1.tv_nsec-a0.tv_nsec;
    if (elapsed <= 0 || j->len != 666) { j->rc = EIO; return NULL; }
    j->ns = (uint64_t)elapsed;
    return NULL;
}
int budget_sign(const unsigned char *sk, const unsigned char *msg, size_t n,
                size_t budget, unsigned char *out, uint64_t stats[4]) {
    long pg = sysconf(_SC_PAGESIZE);
    if (pg <= 0 || budget % (size_t)pg) return EINVAL;
    size_t total = budget + 2*(size_t)pg;
    unsigned char *map = mmap(NULL, total, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    if (map == MAP_FAILED) return errno;
    int rc = 0;
    struct job j = {.base=map+pg, .budget=budget, .sk=sk, .msg=msg, .n=n, .out=out};
    if (mprotect(j.base, budget, PROT_READ|PROT_WRITE)) { rc = errno; goto done; }
    pthread_attr_t attr;
    rc = pthread_attr_init(&attr);
    if (rc) goto done;
    rc = pthread_attr_setguardsize(&attr, 0);
    if (!rc) rc = pthread_attr_setstack(&attr, j.base, budget);
    pthread_t worker;
    if (!rc) rc = pthread_create(&worker, &attr, sign_on_stack, &j);
    pthread_attr_destroy(&attr);
    if (!rc) {
        if (pthread_join(worker, NULL)) abort();
        rc = j.rc;
        stats[0] = j.ns;
        stats[1] = j.heap.peak;
        stats[2] = j.heap.requests;
        stats[3] = j.heap.incomplete || j.heap.live != 0;
    }
done:
    if (munmap(map, total) && !rc) rc = errno;
    return rc;
}
'''


def build(root):
    cache = os.environ.get('SITOSHI_PQCLEAN_ARCHIVE')
    archive = Path(cache) if cache else root / 'pqclean.tgz'
    if not cache:
        url = f'https://codeload.github.com/PQClean/PQClean/tar.gz/{REV}'
        with urllib.request.urlopen(url, timeout=45) as response:
            archive.write_bytes(response.read())
    require(hashlib.sha256(archive.read_bytes()).hexdigest() == ARCHIVE, 'upstream archive digest mismatch')
    clean, common = root / 'clean', root / 'common'
    clean.mkdir()
    common.mkdir()
    with tarfile.open(archive) as src:
        for member in src:
            parts = Path(member.name).parts[1:]
            if not member.isfile() or not parts:
                continue
            dest = None
            if parts[:-1] == ('crypto_sign', 'falcon-padded-512', 'clean') and Path(parts[-1]).suffix in ('.c', '.h'):
                dest = clean
            if parts[:-1] == ('common',) and (parts[-1].endswith('.h') or parts[-1] in ('fips202.c', 'randombytes.c')):
                dest = common
            if dest is not None:
                (dest / parts[-1]).write_bytes(src.extractfile(member).read())
    flags = ['-std=c11', '-Os', '-fPIC', '-fno-lto', '-mgeneral-regs-only', '-mno-80387', '-fno-tree-vectorize']
    includes = ['-I', clean, '-I', common]
    sources = sorted(clean.glob('*.c')) + [common / 'fips202.c']
    require((clean / 'sign.c') in sources, 'missing clean signing source')
    objs = []
    for i, source in enumerate(sources):
        obj = root / f'part{i}.o'
        run('gcc', *flags, *includes, '-c', source, '-o', obj)
        objs.append(obj)
    core = root / 'core.o'
    run('ld', '-r', *objs, '-o', core)
    dis = run('objdump', '-d', '--no-show-raw-insn', '-M', 'intel', core)
    instructions = re.findall(r'^\s*[0-9a-f]+:\s+(\S[^\n]*)', dis, re.M)
    require(instructions, 'empty disassembly')
    forbidden = re.compile(r'\b(?:[xyz]mm\d+|mm[0-7]|st\([0-7]\)|mxcsr)\b|^(?:f\w+|wait|emms|vzero\w+|ldmxcsr|stmxcsr|xsave\w*|xrstor\w*)\b', re.I)
    hits = [line for line in instructions if forbidden.search(line.split('#')[0])]
    require(not hits, f'unexpected instruction or register: {hits[:3]}')
    externals = sorted(line.split()[-1] for line in run('nm', '-u', core).splitlines() if line.strip())
    core_hash = hashlib.sha256(core.read_bytes()).hexdigest()
    metered = root / 'metered.o'
    run('objcopy', '--redefine-sym', 'malloc=budget_malloc', '--redefine-sym', 'free=budget_free', core, metered)
    shim = root / 'shim.c'
    shim.write_text(SHIM)
    exports = root / 'exports.map'
    exports.write_text('{ global: budget_keypair; budget_verify; budget_sign; local: *; };\n')
    so = root / 'measured.so'
    run('gcc', '-O2', '-fPIC', '-shared', *includes, shim, common / 'randombytes.c', metered, '-pthread', '-Wl,-z,defs,-Bsymbolic', '-Wl,--version-script=' + str(exports), '-o', so)
    return so, {'revision': REV, 'archive_sha256': ARCHIVE, 'integer_core_sha256': core_hash, 'core_sources': [p.name for p in sources], 'flags': flags, 'compiler': run('gcc', '--version').splitlines()[0], 'instructions_scanned': len(instructions), 'core_external_symbols': externals}


def library(path):
    lib = C.CDLL(str(path), mode=os.RTLD_LOCAL | os.RTLD_NOW)
    ptr, size = C.c_void_p, C.c_size_t
    lib.budget_keypair.argtypes = [ptr, ptr]
    lib.budget_verify.argtypes = [ptr, ptr, size, ptr, size]
    lib.budget_sign.argtypes = [ptr, ptr, size, size, ptr, C.POINTER(C.c_uint64)]
    return lib


def worker(path, kib):
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    lib = library(path)
    rows = []
    for case in json.load(sys.stdin):
        sk, msg = bytes.fromhex(case['sk']), bytes.fromhex(case['msg'])
        require(len(sk) == 1281 and len(msg) == 32, 'worker input length')
        sig, stats = C.create_string_buffer(666), (C.c_uint64 * 4)()
        rc = lib.budget_sign(sk, msg, len(msg), kib * 1024, sig, stats)
        require(rc == 0, f'worker status {rc} at {kib} KiB')
        rows.append({'sig': sig.raw.hex(), 'cpu_ns': stats[0], 'direct_malloc_peak_B': stats[1], 'direct_malloc_calls': stats[2], 'heap_incomplete': bool(stats[3])})
    print(json.dumps(rows))


def main():
    import oqs
    require(platform.system() == 'Linux' and platform.machine() == 'x86_64', 'requires Linux x86-64')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as temp:
        so, provenance = build(Path(temp))
        lib = library(so)
        pkbuf, skbuf = C.create_string_buffer(897), C.create_string_buffer(1281)
        require(lib.budget_keypair(pkbuf, skbuf) == 0, 'portable key generation')
        origins = [('portable', pkbuf.raw, skbuf.raw)]
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            origins.append(('stock', pk, signer.export_secret_key()))
        cases, public, checks = [], [], []
        for origin, pk, sk in origins:
            require((len(pk), len(sk)) == (897, 1281), 'unexpected key lengths')
            with oqs.Signature(ALG, secret_key=sk) as signer:
                for i in range(8):
                    msg = hashlib.sha256(f'Sitoshi guarded Falcon / synthetic payment / {origin} / {i}'.encode()).digest()
                    other = bytes([msg[0] ^ 1]) + msg[1:]
                    sig = signer.sign(msg)
                    require(len(sig) == 666 and lib.budget_verify(pk, msg, 32, sig, 666) == 0, 'stock to portable interop')
                    require(lib.budget_verify(pk, other, 32, sig, 666) != 0, 'portable accepted changed digest')
                    cases.append({'sk': sk.hex(), 'msg': msg.hex()})
                    public.append((origin, pk, msg, other))
                    checks.append(hashlib.sha256(pk + msg + sig).hexdigest())
        panels = []
        with oqs.Signature(ALG) as verifier:
            for kib in BUDGETS:
                p = subprocess.run([sys.executable, __file__, '--worker', str(so), str(kib)], input=json.dumps(cases), text=True, capture_output=True, timeout=45)
                if kib < max(BUDGETS) and p.returncode in (-signal.SIGSEGV, -signal.SIGBUS):
                    panels.append({'stack_KiB': kib, 'worker_signal': -p.returncode, 'verified_panel': False})
                    continue
                require(p.returncode == 0, f'{kib} KiB worker exit {p.returncode}: {p.stderr[-1000:]}')
                rows = json.loads(p.stdout)
                require(len(rows) == len(public), 'incomplete signing panel')
                transcript = hashlib.sha256()
                for row, (_, pk, msg, other) in zip(rows, public, strict=True):
                    sig = bytes.fromhex(row.pop('sig'))
                    require(len(sig) == 666 and verifier.verify(msg, sig, pk), 'portable to stock interop')
                    require(not verifier.verify(other, sig, pk), 'stock accepted changed digest')
                    require(row['cpu_ns'] > 0 and not row['heap_incomplete'], 'incomplete resource sample')
                    transcript.update(pk + msg + sig)
                groups = {}
                for origin, _, _ in origins:
                    group = [r for r, (source, *_) in zip(rows, public, strict=True) if source == origin]
                    groups[origin] = {'samples': group, 'median_sign_cpu_ns': statistics.median(r['cpu_ns'] for r in group)}
                panels.append({'stack_KiB': kib, 'verified_panel': True, 'groups': groups, 'transcript_sha256': transcript.hexdigest()})
    print(json.dumps({'algorithm': ALG, 'cpu': cpu, 'host': platform.platform(), 'liboqs_version': oqs.oqs_version(), 'build': provenance, 'stock_to_portable_transcripts': checks, 'panels': panels, 'smallest_passing_tested_stack_KiB': min(p['stack_KiB'] for p in panels if p['verified_panel']), 'scope': 'Guarded host thread stack capacity for signing. Key generation, caller buffers and the heap meter live outside that stack. CPU includes direct allocation instrumentation. Heap tracks simultaneous requested malloc bytes in the listed core objects. Instruction audit covers those objects. RNG, libc, physical-device leakage, FIPS 206 compatibility and block-connection CPU require separate evidence.'}))


if __name__ == '__main__':
    if len(sys.argv) == 4 and sys.argv[1] == '--worker':
        worker(sys.argv[2], int(sys.argv[3]))
    else:
        main()

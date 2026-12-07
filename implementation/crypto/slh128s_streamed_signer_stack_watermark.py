"""Measure the unchanged T2376 worker on Linux. Run this file from the repo checkout."""
import hashlib
import json
import os
from pathlib import Path
import platform
import resource
import shlex
import signal
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
SIGNER = ROOT / 'implementation/crypto/slh128s_streamed_payment_signer.c'
FULL = 32768
PATTERNS = (0x59, 0xA6)

# Wrap only calls linked from the benchmark executable. Leave the worker's entry
# point, arguments, stack top, affinity attributes and signature sink intact.
PROBE = r'''#define _GNU_SOURCE
#include <pthread.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

#define FULL 32768u
extern int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
extern int __real_pthread_join(pthread_t, void **);

/* T2376 launches and joins its measured workers serially from the driver. */
static struct {
    unsigned char *base;
    size_t drop;
    unsigned char fill;
    pthread_t thread;
    int active;
} sample;

static void fail(const char *reason) {
    fprintf(stderr, "stack probe: %s\n", reason);
    exit(90);
}

/* Read the actual VM permissions, including the guard immediately below the
   writable region. An unmapped guard page also denies access. */
static int region(uintptr_t address, size_t length, int want_writable) {
    FILE *maps = fopen("/proc/self/maps", "r");
    if (!maps) fail("cannot read maps");
    char line[512], perms[5];
    uintptr_t lo, hi;
    int ok = !want_writable;
    while (fgets(line, sizeof(line), maps)) {
        if (sscanf(line, "%" SCNxPTR "-%" SCNxPTR " %4s", &lo, &hi, perms) != 3) continue;
        if (hi <= address || lo >= address + length) continue;
        ok = lo <= address && hi >= address + length &&
             (want_writable ? !strncmp(perms, "rw-p", 4) : !strncmp(perms, "---", 3));
        break;
    }
    fclose(maps);
    return ok;
}

int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr,
                          void *(*entry)(void *), void *arg) {
    const char *setting = getenv("SITOSHI_SLH_STACK_CAP");
    size_t cap = setting ? strtoul(setting, NULL, 10) : 0;
    void *base = NULL;
    size_t size = 0;
    if (!cap || !attr || pthread_attr_getstack(attr, &base, &size) || size != FULL)
        return __real_pthread_create(thread, attr, entry, arg);
    if (syscall(SYS_gettid) != getpid() || sample.active) fail("unexpected worker concurrency");
    long page = sysconf(_SC_PAGESIZE);
    uintptr_t start = (uintptr_t)base;
    if (page <= 0 || !base || start < (uintptr_t)page || start > UINTPTR_MAX - FULL ||
        start % page || cap > FULL || cap % page || !region(start, FULL, 1))
        fail("expected a page-aligned, explicit private writable stack");
    sample.base = base;
    sample.drop = FULL - cap;
    const char *pattern = getenv("SITOSHI_SLH_STACK_FILL");
    if (!pattern) fail("missing fill byte");
    sample.fill = (unsigned char)strtoul(pattern, NULL, 10);
    if (sample.drop && mprotect(base, sample.drop, PROT_NONE)) fail("protect lower pages");
    unsigned char *writable = sample.base + sample.drop;
    if (!region((uintptr_t)writable - (size_t)page, page, 0)) fail("lower guard absent");
    memset(writable, sample.fill, cap);
    int rc = __real_pthread_create(thread, attr, entry, arg);
    if (rc) fail("pthread_create failed");
    sample.thread = *thread;
    sample.active = 1;
    return 0;
}

int __wrap_pthread_join(pthread_t thread, void **result) {
    int observed = syscall(SYS_gettid) == getpid() && sample.active && pthread_equal(thread, sample.thread);
    int rc = __real_pthread_join(thread, result);
    if (!observed) return rc;
    if (rc) fail("pthread_join failed");
    size_t cap = FULL - sample.drop;
    const unsigned char *bytes = sample.base + sample.drop;
    size_t prefix = 0;
    while (prefix < cap && bytes[prefix] == sample.fill) ++prefix;
    if (prefix == cap) fail("worker left the entire stack untouched");
    if (sample.drop && mprotect(sample.base, sample.drop, PROT_READ | PROT_WRITE))
        fail("restore caller mapping");
    fprintf(stderr, "SITOSHI_SLH_STACK %zu %zu %u\n", cap, cap - prefix, (unsigned)sample.fill);
    sample.active = 0;
    return rc;
}
'''


def oqs_flags():
    try:
        flags = subprocess.check_output(['pkg-config', '--cflags', '--libs', 'liboqs'], text=True)
    except (FileNotFoundError, subprocess.CalledProcessError):
        return ['-I/usr/local/include', '-L/usr/local/lib', '-L/usr/local/lib64', '-loqs']
    return shlex.split(flags)


def replay(binary, cap, pattern, allow_fault=False):
    env = dict(os.environ, SITOSHI_SLH_STACK_CAP=str(cap), SITOSHI_SLH_STACK_FILL=str(pattern))
    proc = subprocess.run([str(binary)], cwd=ROOT, env=env, capture_output=True, text=True, timeout=60)
    if allow_fault and proc.returncode in (-signal.SIGSEGV, -signal.SIGBUS):
        return {'cap_B': cap, 'fill': pattern, 'signal': -proc.returncode}
    if proc.returncode:
        raise RuntimeError(f'T2376 exited {proc.returncode} at {cap} B\n{proc.stderr[-1500:]}\n{proc.stdout[-1000:]}')
    receipts = [json.loads(s) for s in proc.stdout.splitlines() if s.lstrip().startswith('{')]
    if len(receipts) != 1:
        raise RuntimeError('expected one T2376 JSON receipt')
    receipt = receipts[0]
    expected = {'status': 'PASS', 'exact_matches': 2, 'negative_controls_rejected': 6,
                'signature_B': 7856, 'sink_component_B': 16, 'components_per_signature': 491,
                'worker_stack_budget_B': FULL}
    for key, value in expected.items():
        if receipt.get(key) != value:
            raise RuntimeError(f'T2376 control changed: {key}={receipt.get(key)!r}')
    spans = []
    for line in proc.stderr.splitlines():
        if line.startswith('SITOSHI_SLH_STACK '):
            seen_cap, span, fill = map(int, line.split()[1:])
            if seen_cap != cap or fill != pattern or not 0 < span <= cap:
                raise RuntimeError(f'invalid observation: {line}')
            spans.append(span)
    if bool(cap) != bool(spans):
        raise RuntimeError('instrumentation did not observe the expected explicit stack')
    return {'cap_B': cap, 'fill': pattern, 'spans_B': spans, 'cpu': receipt['cpu'],
            'liboqs': receipt['liboqs'], 'exact_matches': receipt['exact_matches'],
            'negative_controls_rejected': receipt['negative_controls_rejected']}


def main():
    if platform.system() != 'Linux' or platform.machine() not in ('x86_64', 'aarch64'):
        raise RuntimeError('this probe measures downward-growing Linux worker stacks')
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    page = os.sysconf('SC_PAGE_SIZE')
    if FULL % page:
        raise RuntimeError('T2376 stack is not an integral number of host pages')
    cc = shlex.split(os.environ.get('CC', 'cc'))
    with tempfile.TemporaryDirectory(prefix='sitoshi-slh-stack-') as temp:
        directory = Path(temp)
        probe, binary = directory / 'probe.c', directory / 'signer'
        probe.write_text(PROBE, encoding='utf-8')
        flags = ['-O2', '-std=gnu11', '-fno-lto']
        links = ['-Wl,--wrap=pthread_create', '-Wl,--wrap=pthread_join', *oqs_flags(),
                 '-lcrypto', '-lm', '-ldl', '-pthread']
        subprocess.run([*cc, *flags, str(SIGNER), str(probe), *links, '-o', str(binary)], check=True)
        baseline = replay(binary, 0, 0)
        full = [replay(binary, FULL, fill) for fill in PATTERNS]
        workers = len(full[0]['spans_B'])
        if len(full[1]['spans_B']) != workers:
            raise RuntimeError('worker count changed between paint patterns')
        observed = max(max(run['spans_B']) for run in full)
        min_stack = os.sysconf('SC_THREAD_STACK_MIN')
        first_cap = min(FULL, ((max(observed, min_stack) + page - 1) // page) * page)
        trials = []
        verified = None
        for cap in range(first_cap, FULL + 1, page):
            pair = [replay(binary, cap, fill, allow_fault=cap < FULL) for fill in PATTERNS]
            trials.extend(pair)
            if any('signal' in run for run in pair):
                continue
            if any(len(run['spans_B']) != workers for run in pair):
                raise RuntimeError('reduced-budget replay missed a worker')
            verified = cap
            break
        if verified is None:
            raise RuntimeError('no writable budget reproduced T2376')
        report = {'status': 'PASS', 'machine': platform.machine(), 'page_B': page,
                  'compiler': subprocess.check_output([*cc, '--version'], text=True).splitlines()[0],
                  'build_flags': flags + links, 'original_sha256': hashlib.sha256(SIGNER.read_bytes()).hexdigest(),
                  'probe_sha256': hashlib.sha256(PROBE.encode()).hexdigest(),
                  'uninstrumented_control': baseline, 'full_budget_paints': full,
                  'largest_observed_span_B': observed, 'guarded_replays': trials,
                  'smallest_tested_passing_writable_B': verified, 'pages_disabled': (FULL - verified) // page,
                  'scope': 'Span runs from stack top to lowest byte differing from the fill after join and includes pthread startup and teardown. Guarded replays retain the original declared stack size and deny access to its lower pages. A signal identifies a failed replay only. Results cover the named host, build and fixtures. Total device RAM, physical leakage and a worst-case bound over keys remain open.'}
        print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()

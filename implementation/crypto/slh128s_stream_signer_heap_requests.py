"""Measure dynamically linked C allocation requests in the existing SLH signing interval."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

SIGNER = Path(__file__).resolve().with_name('slh128s_element_stream_signer.py')

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

/* Forward these entry points to the native glibc allocator. The experiment runs
   in its own process environment with this library as its sole preload. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);

typedef unsigned long long count_t;
struct interval {
    count_t start, calls[3], total, largest;
    int armed, overflow;
};
static __thread struct interval sample __attribute__((tls_model("initial-exec")));

static void record(unsigned family, size_t bytes, int overflow) {
    if (!sample.armed) return;
    ++sample.calls[family];
    if (overflow || __builtin_add_overflow(sample.total, (count_t)bytes, &sample.total))
        sample.overflow = 1;
    if (bytes > sample.largest) sample.largest = bytes;
}
void *malloc(size_t n) {
    record(0, n, 0);
    return __libc_malloc(n);
}
void *calloc(size_t n, size_t width) {
    size_t bytes;
    int overflow = __builtin_mul_overflow(n, width, &bytes);
    record(1, bytes, overflow);
    return __libc_calloc(n, width);
}
void *realloc(void *p, size_t n) {
    record(2, n, 0);
    return __libc_realloc(p, n);
}

static void finish(count_t end) {
    const char *path = getenv("SITOSHI_SLH_ALLOC_LOG");
    if (!path) return;
    char line[320];
    int len = snprintf(line, sizeof line, "%ld %ld %llu %llu %llu %llu %llu %llu %d\n",
        (long)getpid(), (long)syscall(SYS_gettid), end - sample.start,
        sample.calls[0], sample.calls[1], sample.calls[2], sample.total,
        sample.largest, sample.overflow);
    if (len < 1 || (size_t)len >= sizeof line) _exit(116);
    int fd = open(path, O_WRONLY | O_APPEND | O_CLOEXEC | O_NOFOLLOW);
    if (fd < 0 || write(fd, line, (size_t)len) != len) _exit(117);
    close(fd);
}

int clock_gettime(clockid_t id, struct timespec *ts) {
    int rc = (int)syscall(SYS_clock_gettime, id, ts);
    if (rc || id != CLOCK_THREAD_CPUTIME_ID) return rc;
    int saved = errno;
    count_t now = (count_t)ts->tv_sec * 1000000000ULL + (count_t)ts->tv_nsec;
    if (sample.armed) {
        sample.armed = 0;
        finish(now);
    }
    sample = (struct interval){.start = now, .armed = 1};
    errno = saved;
    return 0;
}
'''

CONTROL = r'''
#define _GNU_SOURCE
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>
static pthread_barrier_t barrier;
static unsigned long long tick(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) abort();
    return (unsigned long long)t.tv_sec * 1000000000ULL + t.tv_nsec;
}
static void allocate(void) {
    void *a = malloc(17), *b = calloc(3, 11);
    if (!a || !b) abort();
    a = realloc(a, 65);
    if (!a) abort();
    free(a);
    free(b);
}
static void *sibling(void *unused) {
    (void)unused;
    pthread_barrier_wait(&barrier);
    allocate();
    pthread_barrier_wait(&barrier);
    return NULL;
}
int main(void) {
    pthread_t t;
    if (pthread_barrier_init(&barrier, NULL, 2) || pthread_create(&t, NULL, sibling, NULL)) return 1;
    unsigned long long a = tick();
    pthread_barrier_wait(&barrier);
    pthread_barrier_wait(&barrier);
    unsigned long long b = tick();
    if (pthread_join(t, NULL)) return 2;
    unsigned long long c = tick();
    allocate();
    unsigned long long d = tick();
    printf("%ld %llu %llu\n", (long)getpid(), b-a, d-c);
    return 0;
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def run(args, env=None):
    result = subprocess.run(args, env=env, capture_output=True, text=True, timeout=240)
    if result.returncode:
        raise RuntimeError(f'{args[0]} exited {result.returncode}\n{result.stdout[-2000:]}\n{result.stderr[-4000:]}')
    return result.stdout


def read_events(path):
    events = []
    for line in path.read_text().splitlines():
        pid, tid, duration, m, c, r, total, largest, overflow = map(int, line.split())
        events.append(dict(pid=pid, tid=tid, duration=duration, malloc=m, calloc=c,
                           realloc=r, requested_bytes=total, largest_request_bytes=largest,
                           overflow=overflow))
    return events


def match(events, duration, pid=None):
    rows = [e for e in events if e['duration'] == duration and (pid is None or e['pid'] == pid)]
    require(len(rows) == 1, f'Expected one interval for {duration} ns, found {len(rows)}')
    require(not rows[0]['overflow'], 'Allocation counter overflow')
    return rows[0]


def tested_signer_report(output):
    decoder = json.JSONDecoder()
    for line_index, line in enumerate(lines := output.splitlines()):
        if not line.lstrip().startswith('{'):
            continue
        try:
            obj, _ = decoder.raw_decode('\n'.join(lines[line_index:]).lstrip())
        except ValueError:
            continue
        if isinstance(obj, dict) and obj.get('status') == 'PASS' and 'rows' in obj:
            return obj
    raise RuntimeError('Signer produced no passing stock-verification report')


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        lib = root / 'probe.so'
        ctrl = root / 'control'
        for name, source in [('probe.c', PROBE), ('control.c', CONTROL)]:
            (root / name).write_text(source)
        run(['cc', '-std=gnu11', '-O2', '-fPIC', '-shared', root / 'probe.c', '-o', lib])
        run(['cc', '-std=gnu11', '-O0', '-fno-builtin', '-pthread', root / 'control.c', '-o', ctrl])
        log = root / 'control.log'
        log.touch()
        env = dict(os.environ, LD_PRELOAD=str(lib), SITOSHI_SLH_ALLOC_LOG=str(log))
        pid, sibling_ns, local_ns = map(int, run([ctrl], env).split())
        controls = read_events(log)
        for duration, expected in [(sibling_ns, (0, 0, 0, 0, 0)), (local_ns, (1, 1, 1, 115, 65))]:
            event = match(controls, duration, pid)
            fields = ('malloc', 'calloc', 'realloc', 'requested_bytes', 'largest_request_bytes')
            require(tuple(event[k] for k in fields) == expected, f'Allocation control failed: {event}')

        log = root / 'signer.log'
        log.touch()
        env['SITOSHI_SLH_ALLOC_LOG'] = str(log)
        report = tested_signer_report(run([sys.executable, str(SIGNER)], env))
        require(report['signature_bytes'] == 7856 and report['emit_bytes'] == 16, 'Wrong signer profile')
        events = read_events(log)
        rows = []
        seen_workers = set()
        for sample in report['rows']:
            require(sample['writes'] == 491, 'Incomplete signature emission')
            event = match(events, sample['cpu_ns'])
            worker = (event['pid'], event['tid'])
            require(worker not in seen_workers, 'Signing samples did not match distinct workers')
            seen_workers.add(worker)
            row = {k: event[k] for k in ('malloc', 'calloc', 'realloc', 'requested_bytes', 'largest_request_bytes')}
            row.update(key_index=sample['key_index'], digest_index=sample['digest_index'], interval_ns=sample['cpu_ns'])
            rows.append(row)
        require(bool(rows), 'No measured signing operations')
        print(json.dumps({'status': 'PASS', 'mechanism': report['mechanism'], 'rows': rows,
              'controls': {'same_thread_requested_bytes': 115, 'sibling_attributed_bytes': 0},
              'max_requested_bytes_per_operation': max(r['requested_bytes'] for r in rows),
              'scope': 'Counts requests through dynamically interposed glibc malloc, calloc and realloc on the signing thread between consecutive thread CPU clock reads. Realloc counts its full requested size. Preallocated state, hidden allocator calls, aligned allocation interfaces, direct mappings and other threads are outside coverage. Totals are cumulative requests. Peak live heap, device RAM and physical leakage remain unmeasured. Instrumented CPU intervals identify samples and are unsuitable for latency comparisons.'}, sort_keys=True))


if __name__ == '__main__':
    main()

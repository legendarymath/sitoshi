import hashlib
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import tempfile


SIGNER = Path(__file__).with_name('slh128s_streamed_payment_signer.c')
SIGNER_SHA = '55fe210ed485db8b803cef33a2c923d338a174709d3008545b109315c25e67bc'
CAPS = range(4096, 32769, 4096)
PAINTS = (89, 166)

# Linux x86-64 SysV. R12 survives the callback and holds the original stack
# pointer. The page-aligned top satisfies the caller alignment requirement.
WRAPPER = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef void *(*callback)(void *);
extern void *invoke_at_top(void *, callback, void *);
__asm__(".text\n.type invoke_at_top,@function\ninvoke_at_top:\n"
        "pushq %r12\nmovq %rsp,%r12\nmovq %rdi,%rsp\nmovq %rdx,%rdi\n"
        "call *%rsi\nmovq %r12,%rsp\npopq %r12\nret\n"
        ".size invoke_at_top,.-invoke_at_top\n");

struct job { callback start; void *arg; size_t cap; unsigned char paint; };
static _Thread_local uintptr_t guard_begin, guard_end;
static pthread_once_t handler_once = PTHREAD_ONCE_INIT;

static void fault(int sig, siginfo_t *info, void *context) {
    (void)context;
    uintptr_t addr = (uintptr_t)info->si_addr;
    if (sig == SIGSEGV && info->si_code == SEGV_ACCERR &&
        addr >= guard_begin && addr < guard_end) {
        static const char marker[] = "CALLBACK_LOWER_GUARD\n";
        (void)write(STDERR_FILENO, marker, sizeof(marker) - 1);
        _exit(86);
    }
    _exit(92);
}

static void install_handler(void) {
    struct sigaction action = {0};
    action.sa_sigaction = fault;
    action.sa_flags = SA_ONSTACK | SA_SIGINFO;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGSEGV, &action, NULL)) _exit(93);
}

static void *measure(void *opaque) {
    struct job job = *(struct job *)opaque;
    free(opaque);
    const size_t guard = 1024 * 1024;
    size_t length = guard * 2 + job.cap;
    unsigned char *mapping = mmap(NULL, length, PROT_NONE,
                                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mapping == MAP_FAILED) _exit(94);
    unsigned char *bottom = mapping + guard;
    if (mprotect(bottom, job.cap, PROT_READ | PROT_WRITE)) _exit(95);
    memset(bottom, job.paint, job.cap);
    stack_t rescue = {0}, previous;
    rescue.ss_size = 64 * 1024;
    rescue.ss_sp = malloc(rescue.ss_size);
    if (!rescue.ss_sp || sigaltstack(&rescue, &previous)) _exit(96);
    guard_begin = (uintptr_t)mapping;
    guard_end = (uintptr_t)bottom;
    void *answer = invoke_at_top(bottom + job.cap, job.start, job.arg);
    guard_end = guard_begin = 0;
    size_t first = 0;
    while (first < job.cap && bottom[first] == job.paint) ++first;
    fprintf(stderr, "CALLBACK_SPAN %zu %u %zu\n", job.cap,
            (unsigned)job.paint, job.cap - first);
    if (sigaltstack(&previous, NULL)) _exit(97);
    free(rescue.ss_sp);
    if (munmap(mapping, length)) _exit(98);
    return answer;
}

extern int __real_pthread_create(pthread_t *, const pthread_attr_t *, callback, void *);
int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr,
                          callback start, void *arg) {
    const char *raw = getenv("SITOSHI_SLH_CALLBACK_CAP");
    if (!raw) return __real_pthread_create(thread, attr, start, arg);
    size_t cap = strtoul(raw, NULL, 10);
    const char *paint = getenv("SITOSHI_SLH_CALLBACK_PAINT");
    if (!paint || !cap || cap > 32768 || cap % 4096) return EINVAL;
    if (pthread_once(&handler_once, install_handler)) return EINVAL;
    struct job *job = malloc(sizeof(*job));
    if (!job) return ENOMEM;
    *job = (struct job){start, arg, cap, (unsigned char)strtoul(paint, NULL, 10)};
    int rc = __real_pthread_create(thread, attr, measure, job);
    if (rc) free(job);
    return rc;
}
'''

# The indirect call stores an 8-byte return address. The calibration
# callback writes a zero exactly depth bytes below its entry stack pointer.
CALIBRATOR = r'''
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
extern void *write_at_depth(void *);
__asm__(".text\n.type write_at_depth,@function\nwrite_at_depth:\n"
        "subq %rdi,%rsp\nmovb $0,(%rsp)\naddq %rdi,%rsp\n"
        "xorl %eax,%eax\nret\n.size write_at_depth,.-write_at_depth\n");
int main(int argc, char **argv) {
    pthread_t worker;
    if (argc != 2) return 1;
    uintptr_t depth = strtoul(argv[1], NULL, 10);
    if (pthread_create(&worker, NULL, write_at_depth, (void *)depth)) return 2;
    return pthread_join(worker, NULL) != 0;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def trial(binary, cap=None, paint=None, args=()):
    env = os.environ.copy()
    for key in ('SITOSHI_SLH_CALLBACK_CAP', 'SITOSHI_SLH_CALLBACK_PAINT'):
        env.pop(key, None)
    if cap is not None:
        env.update(SITOSHI_SLH_CALLBACK_CAP=str(cap), SITOSHI_SLH_CALLBACK_PAINT=str(paint))
    proc = subprocess.run([str(binary), *args], env=env, capture_output=True,
                          text=True, timeout=90)
    lines = proc.stderr.splitlines()
    if proc.returncode == 86 and 'CALLBACK_LOWER_GUARD' in lines:
        return {'outcome': 'lower_guard'}, None
    require(proc.returncode == 0,
            f'{binary.name} cap={cap} paint={paint} rc={proc.returncode}: {proc.stderr[-1500:]}')
    spans = []
    for line in lines:
        if line.startswith('CALLBACK_SPAN '):
            observed_cap, observed_paint, span = map(int, line.split()[1:])
            require((observed_cap, observed_paint) == (cap, paint), line)
            require(0 < span <= cap, line)
            spans.append(span)
    return {'outcome': 'returned', 'spans_B': spans}, proc.stdout


def check_signatures(stdout):
    reports = [json.loads(line) for line in stdout.splitlines() if line.lstrip().startswith('{')]
    require(len(reports) == 1, 'expected one signer receipt')
    report = reports[0]
    expected = {'status': 'PASS', 'exact_matches': 2, 'negative_controls_rejected': 6,
                'signature_B': 7856, 'components_per_signature': 491, 'sink_component_B': 16}
    require(all(report.get(k) == v for k, v in expected.items()), str(report))
    return {k: report[k] for k in (*expected, 'liboqs', 'cpu')}


def main():
    require(platform.system() == 'Linux' and platform.machine() == 'x86_64', 'requires Linux x86-64 SysV')
    require(os.sysconf('SC_PAGE_SIZE') == 4096, 'requires 4 KiB pages for this grid')
    require(hashlib.sha256(SIGNER.read_bytes()).hexdigest() == SIGNER_SHA, 'T2376 source differs')
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    cc = os.environ.get('CC', 'cc')
    flags = ['-O2', '-std=gnu11', '-fno-lto', '-Wl,--wrap=pthread_create', '-pthread']
    libs = ['-I/usr/local/include', '-L/usr/local/lib', '-loqs', '-lcrypto', '-lm', '-ldl']
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        wrapper, calibrator = work / 'wrapper.c', work / 'calibrator.c'
        wrapper.write_text(WRAPPER)
        calibrator.write_text(CALIBRATOR)
        cal, signer = work / 'cal', work / 'signer'
        subprocess.run([cc, *flags, str(calibrator), str(wrapper), '-o', str(cal)], check=True)
        subprocess.run([cc, *flags, str(SIGNER), str(wrapper), *libs, '-o', str(signer)], check=True)
        for paint in PAINTS:
            calibration, _ = trial(cal, 4096, paint, ('2048',))
            require(calibration.get('spans_B') == [2056], f'calibration: {calibration}')
            overflow, _ = trial(cal, 4096, paint, ('4096',))
            require(overflow['outcome'] == 'lower_guard', 'lower guard control failed')
        plain, stdout = trial(signer)
        require(plain.get('spans_B') == [], 'bypass control instrumented')
        baseline = check_signatures(stdout)
        grid, passing = [], []
        for cap in CAPS:
            cells = []
            for paint in PAINTS:
                measured, stdout = trial(signer, cap, paint)
                if measured['outcome'] == 'returned':
                    require(len(measured['spans_B']) == 2, 'expected one callback per signed fixture')
                    measured['signature_receipt'] = check_signatures(stdout)
                cells.append({'paint': paint, **measured})
            grid.append({'writable_B': cap, 'runs': cells})
            if all(cell['outcome'] == 'returned' for cell in cells):
                passing.append(cap)
        require(32768 in passing, f'32 KiB positive control failed: {grid[-1]}')
        print(json.dumps({'status': 'PASS', 'source_sha256': SIGNER_SHA,
                          'harness_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                          'compiler': subprocess.check_output([cc, '--version'], text=True).splitlines()[0],
                          'machine': platform.machine(), 'flags': flags + libs,
                          'calibration_span_B': 2056, 'guard_controls_passed': len(PAINTS),
                          'baseline': baseline, 'grid': grid,
                          'smallest_passing_tested_callback_budget_B': min(passing),
                          'scope': 'Each cell runs the pinned signer fixtures in a fresh process. The guarded region covers the callback and its return address. Spans measure changed paint before pthread teardown. Rescue stack, outer pthread stack, TLS, heap and file sink are outside the reported budget. Physical device RAM, leakage and worst-case use over keys remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()

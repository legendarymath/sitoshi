"""Measure the T2459 restore call on an isolated Linux user-context stack."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import shlex
import shutil
import signal
import subprocess
import tempfile


ARCHIVE = Path(__file__).resolve().with_name('mldsa44_seed_restore_output_only.cpp')
BUDGETS = (4096, 8192, 16384)
FILLS = (0xA5, 0x5A)

# Insert this adapter immediately before the archived test driver. The kernel
# definitions above that point retain their names, bodies and calling convention.
ADAPTER = r'''
#include <array>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>

namespace survey_stack {
static ucontext_t caller, callee;
static unsigned char *base;
static size_t budget, envelope, empty_span, calls;
static int fill_byte;
static std::set<std::array<unsigned char, 32>> seen;
static const B *active_seed;
static B *first_output, *second_output;

static void require(bool ok, const char *label) {
    if (!ok) {
        std::fprintf(stderr, "guarded restore failed at %s (errno=%d)\n", label, errno);
        std::exit(91);
    }
}

static void entry() {
    if (active_seed) restore_output_only(active_seed, first_output, second_output);
}

static size_t run_on_stack() {
    std::memset(base, fill_byte, budget);
    require(getcontext(&callee) == 0, "getcontext");
    callee.uc_stack.ss_sp = base;
    callee.uc_stack.ss_size = budget;
    callee.uc_stack.ss_flags = 0;
    callee.uc_link = &caller;
    makecontext(&callee, entry, 0);
    require(swapcontext(&caller, &callee) == 0, "swapcontext");
    size_t low = 0;
    while (low < budget && base[low] == fill_byte) ++low;
    return budget - low;
}

static void report() {
    std::printf("GUARDED {\"stack_bytes\":%zu,\"fill\":%d,\"guarded_calls\":%zu,"
                "\"distinct_seeds\":%zu,\"empty_context_changed_span\":%zu,"
                "\"maximum_restore_changed_span\":%zu}\n",
                budget, fill_byte, calls, seen.size(), empty_span, envelope);
}

static void configure() {
    const char *bs = std::getenv("SURVEY_STACK_BYTES");
    const char *fs = std::getenv("SURVEY_STACK_FILL");
    require(bs && fs, "environment");
    budget = std::strtoul(bs, nullptr, 10);
    fill_byte = static_cast<int>(std::strtoul(fs, nullptr, 10));
    long page = sysconf(_SC_PAGESIZE);
    require(page > 0 && budget >= static_cast<size_t>(page) && budget % page == 0, "page alignment");
    size_t total = budget + 2 * static_cast<size_t>(page);
    void *mapping = mmap(nullptr, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    require(mapping != MAP_FAILED, "mmap");
    base = static_cast<unsigned char *>(mapping) + page;
    require(mprotect(base, budget, PROT_READ | PROT_WRITE) == 0, "mprotect");
    empty_span = run_on_stack();
    require(empty_span > 0 && empty_span <= budget, "empty control");
    require(std::atexit(report) == 0, "register report");
}

static void checked(const B *seed, B *first, B *second) {
    if (!base) configure();
    std::array<unsigned char, 32> sample{};
    std::memcpy(sample.data(), seed, sample.size());
    seen.insert(sample);
    active_seed = seed;
    first_output = first;
    second_output = second;
    size_t changed = run_on_stack();
    if (changed > envelope) envelope = changed;
    ++calls;
    active_seed = nullptr;
    first_output = second_output = nullptr;
}
}
#define restore_output_only survey_stack::checked
'''


def link_flags():
    if shutil.which('pkg-config'):
        pkg = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if pkg.returncode == 0:
            return shlex.split(pkg.stdout) + ['-pthread']
    return ['-I/usr/local/include', '-L/usr/local/lib', '-loqs', '-lcrypto', '-lm', '-pthread']


def trial(exe, budget, fill):
    env = dict(os.environ, SURVEY_STACK_BYTES=str(budget), SURVEY_STACK_FILL=str(fill))
    run = subprocess.run([str(exe)], env=env, capture_output=True, text=True, timeout=90)
    if run.returncode in (-signal.SIGSEGV, -signal.SIGBUS):
        return {'stack_bytes': budget, 'fill': fill, 'status': 'SIGNAL',
                'signal': signal.Signals(-run.returncode).name}
    if run.returncode:
        raise RuntimeError(f'{budget} bytes, fill {fill}: {run.stderr[-1500:]} {run.stdout[-1000:]}')
    lines = run.stdout.splitlines()
    native = [json.loads(line) for line in lines if line.startswith('{')]
    probes = [json.loads(line.removeprefix('GUARDED ')) for line in lines if line.startswith('GUARDED ')]
    if len(native) != 1 or len(probes) != 1:
        raise ValueError('Expected one archived verification result and one guarded-stack result')
    stock, probe = native[0], probes[0]
    expected = {'status': 'PASS', 'seeds': 24, 'untimed_keypair_matches': 96,
                'stock_signature_checks': 48, 'wrong_message_rejections': 48,
                'output_extra_poly_bytes': 0, 'output_seed_plus_keys_bytes': 3904}
    for key, value in expected.items():
        if stock.get(key) != value:
            raise ValueError(f'Archived fixture check failed for {key}: {stock.get(key)!r}')
    if (probe['stack_bytes'] != budget or probe['fill'] != fill or probe['distinct_seeds'] != 24
            or probe['guarded_calls'] < 24 or not 0 < probe['maximum_restore_changed_span'] <= budget):
        raise ValueError(f'Incomplete guarded replay: {probe}')
    return dict(probe, status='PASS', library=stock['liboqs'], fixture_checks=expected)


def main():
    if platform.system() != 'Linux' or platform.machine() != 'x86_64' or os.sysconf('SC_PAGE_SIZE') != 4096:
        raise RuntimeError('This replay measures the archived Linux x86-64 ABI with 4 KiB pages')
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    original = ARCHIVE.read_bytes()
    source = original.decode()
    drivers = list(re.finditer(r'(?m)^\s*int\s+main\s*\(', source))
    if len(drivers) != 1:
        raise ValueError('Expected one archived C++ main')
    split = drivers[0].start()
    if 'restore_output_only' not in source[split:]:
        raise ValueError('Archived driver no longer calls the measured entry point')
    compiler = shutil.which('g++')
    if not compiler:
        raise RuntimeError('g++ is required')
    flags = ['-std=c++17', '-O2', '-Wall', '-Wextra', '-Werror']
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'guarded.cpp'
        exe = Path(tmp) / 'guarded'
        path.write_text(source[:split] + '\n' + ADAPTER + '\n' + source[split:])
        link = link_flags()
        subprocess.run([compiler, *flags, str(path), '-o', str(exe), *link], check=True)
        rows = [trial(exe, budget, fill) for budget in BUDGETS for fill in FILLS]
    passing = [b for b in BUDGETS if all(r['status'] == 'PASS' for r in rows if r['stack_bytes'] == b)]
    if not passing or passing != [b for b in BUDGETS if b >= passing[0]]:
        raise RuntimeError(f'Missing or inconsistent guarded stack envelope: {rows}')
    print(json.dumps({'status': 'PASS', 'archive_sha256': hashlib.sha256(original).hexdigest(),
                      'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
                      'compiler_flags': flags, 'link_flags': link, 'machine': platform.machine(),
                      'smallest_tested_stack_passing_both_fills': passing[0],
                      'seed_and_key_bytes_plus_that_stack_reservation': 3904 + passing[0],
                      'trials': rows,
                      'scope': 'The guarded stack contains the restore and libc context trampoline. Seed and key buffers reside on the caller side. Fill scans show observed changed spans. Static data, harness memory, device interrupts and persistent storage require separate accounting. Signal exits record a failed trial without diagnosing its cause. Instrumented driver timings are discarded.'}, sort_keys=True))


if __name__ == '__main__':
    main()

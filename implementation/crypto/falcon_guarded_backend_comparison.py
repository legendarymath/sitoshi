"""Measure Falcon-padded-512 backend feasibility and guarded-stack operation costs on Linux x86-64."""
import collections
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import re
import shlex
import shutil
import signal
import statistics
import subprocess
import tempfile

import oqs

METHOD = 'Falcon-padded-512'
CLEAN_DIR = Path('src/sig/falcon/pqclean_falcon-padded-512_clean')
CONTROL = 1024
CAPS = (16, 32, 64, 128, 256, CONTROL)
TRIALS = 4

# The child returns binary key material only to its parent over a private pipe.
# All caller-owned signature and key buffers have static storage duration.
DRIVER = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
#ifdef DIRECT
#include "api.h"
#endif
static uint8_t pk[897], sk[1281], sigbuf[666], msg[32];
static size_t siglen;
static int generate, status;
static uint64_t elapsed;
static OQS_SIG *method;
static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) _Exit(14);
    return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
}
static void *worker(void *unused) {
    (void)unused;
    uint64_t start = now();
#ifdef DIRECT
    if (generate) status = DIRECT_KEY(pk, sk);
    else status = DIRECT_SIGN(sigbuf, &siglen, msg, sizeof msg, sk);
#else
    if (generate) status = OQS_SIG_keypair(method, pk, sk);
    else status = OQS_SIG_sign(method, sigbuf, &siglen, msg, sizeof msg, sk);
#endif
    elapsed = now() - start;
    return NULL;
}
int main(int argc, char **argv) {
    if (argc != 3) return 10;
    generate = strcmp(argv[1], "keygen") == 0;
    if (!generate && strcmp(argv[1], "sign") != 0) return 10;
    size_t bytes = (size_t)strtoul(argv[2], NULL, 10) * 1024;
    long page = sysconf(_SC_PAGESIZE);
    if (page < 1 || bytes < PTHREAD_STACK_MIN || bytes % (size_t)page) return 11;
    OQS_init();
#ifndef DIRECT
    method = OQS_SIG_new("Falcon-padded-512");
    if (!method || method->length_public_key != sizeof pk || method->length_secret_key != sizeof sk || method->length_signature != sizeof sigbuf) return 12;
#endif
    if (!generate && (fread(sk, 1, sizeof sk, stdin) != sizeof sk || fread(msg, 1, sizeof msg, stdin) != sizeof msg)) return 13;
    uint8_t *region = mmap(NULL, bytes + 2 * (size_t)page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED || mprotect(region + page, bytes, PROT_READ | PROT_WRITE)) return 15;
    pthread_attr_t attr;
    pthread_t tid;
    if (pthread_attr_init(&attr) || pthread_attr_setguardsize(&attr, 0) || pthread_attr_setstack(&attr, region + page, bytes)) return 16;
    if (pthread_create(&tid, &attr, worker, NULL) || pthread_join(tid, NULL)) return 17;
    if (status || (!generate && siglen != sizeof sigbuf)) return 18;
    printf("%llu\n", (unsigned long long)elapsed);
    if (generate) {
        if (fwrite(pk, 1, sizeof pk, stdout) != sizeof pk || fwrite(sk, 1, sizeof sk, stdout) != sizeof sk) return 19;
    } else if (fwrite(sigbuf, 1, siglen, stdout) != siglen) return 19;
    return fflush(stdout) != 0;
}
'''


def checked(argv, **kwargs):
    return subprocess.run(list(map(str, argv)), check=True, **kwargs)


def output(argv):
    return checked(argv, capture_output=True, text=True).stdout.strip()


def upstream(tmp):
    paths = [Path(p) for p in ('/workspace/sitoshi/liboqs', '/workspace/sitoshi/tools/liboqs', '/workspace/liboqs', '/opt/liboqs', '/tmp/liboqs')]
    override = os.environ.get('SITOSHI_LIBOQS_SRC')
    if override:
        paths.insert(0, Path(override))
    for path in paths:
        if (path / CLEAN_DIR / 'fft.c').is_file() and (path / 'CMakeLists.txt').is_file():
            return path.resolve(), 'pod checkout'
    path = tmp / 'liboqs'
    checked(['git', 'clone', '--quiet', '--depth', '1', '--branch', '0.14.0', 'https://github.com/open-quantum-safe/liboqs.git', path], timeout=60)
    return path, 'release 0.14.0 fallback; version-specific measurement'


def inspect_objects(objects):
    # Report explicit register mentions and x87 instructions. This is an inventory
    # of Falcon objects, not a claim about callees in libc, liboqs or the kernel.
    registers = re.compile(r'\b(?:[xyz]mm\d+|mm[0-7]|k[0-7]|st(?:\([0-7]\))?)\b')
    counts = collections.Counter()
    for obj in objects:
        listing = output(['objdump', '-d', '--no-show-raw-insn', '-M', 'intel', obj])
        for line in listing.splitlines():
            match = re.match(r'^\s*[0-9a-f]+:\s+([a-z][a-z0-9.]*)\s*(.*)$', line)
            if match:
                mnemonic, operands = match.groups()
                operands = operands.split('#', 1)[0].split('<', 1)[0]
                if registers.search(operands) or mnemonic.startswith('f') or mnemonic in ('vzeroupper', 'vzeroall', 'emms', 'ldmxcsr', 'stmxcsr'):
                    counts[mnemonic] += 1
    return dict(sorted(counts.items()))


def build(tmp):
    src, source_kind = upstream(tmp)
    clean = (src / CLEAN_DIR).resolve()
    builddir = tmp / 'build'
    checked(['cmake', '-S', src, '-B', builddir, '-DCMAKE_C_COMPILER=gcc', '-DCMAKE_BUILD_TYPE=Release', '-DCMAKE_EXPORT_COMPILE_COMMANDS=ON', '-DOQS_MINIMAL_BUILD=SIG_falcon_padded_512', '-DOQS_BUILD_ONLY_LIB=ON', '-DBUILD_SHARED_LIBS=OFF'], stdout=subprocess.DEVNULL)
    checked(['cmake', '--build', builddir, '--target', 'oqs', '--parallel', '8'], stdout=subprocess.DEVNULL)
    archives = list(builddir.rglob('liboqs.a'))
    if len(archives) != 1:
        raise RuntimeError(f'Expected one ordinary support archive, found {archives}')
    entries = json.loads((builddir / 'compile_commands.json').read_text())
    selected = []
    for entry in entries:
        unit = (Path(entry['directory']) / entry['file']).resolve()
        if unit.parent == clean and unit.suffix == '.c':
            selected.append((unit, entry))
    selected.sort(key=lambda pair: str(pair[0]))
    if not selected or len({u for u, _ in selected}) != len(selected) or 'fft.c' not in {u.name for u, _ in selected}:
        raise RuntimeError('Missing or ambiguous portable Falcon compilation units')
    strict_objects, ordinary_objects, failures = [], [], {}
    flags = ['-mgeneral-regs-only', '-fno-tree-vectorize', '-fno-lto']
    for unit, entry in selected:
        args = list(entry['arguments']) if 'arguments' in entry else shlex.split(entry['command'])
        pos = args.index('-o') + 1
        ordinary_objects.append((Path(entry['directory']) / args[pos]).resolve())
        obj = tmp / (unit.name + '.strict.o')
        args[pos] = str(obj)
        result = subprocess.run(args + flags, cwd=entry['directory'], text=True, capture_output=True, env={**os.environ, 'LC_ALL': 'C'})
        if result.returncode:
            lines = result.stderr.splitlines()
            errors = [line for line in lines if 'error:' in line or 'fatal:' in line]
            failures[unit.name] = {'returncode': result.returncode, 'first_diagnostic': (errors or lines or ['no compiler diagnostic'])[0][:700]}
        else:
            strict_objects.append(obj)
    api = (clean / 'api.h').read_text()
    def symbol(suffix):
        found = set(re.findall(r'\b(PQCLEAN_[A-Za-z0-9_]+_crypto_sign_' + suffix + r')\s*\(', api))
        if len(found) != 1:
            raise RuntimeError(f'Unexpected {suffix} declaration in {clean}')
        return found.pop()
    driver = tmp / 'measure.c'
    driver.write_text(DRIVER)
    common = ['gcc', '-O2', '-std=gnu11']
    paths = {'installed_dispatch': tmp / 'installed'}
    checked([*common, driver, '-o', paths['installed_dispatch'], '-loqs', '-lcrypto', '-lm', '-ldl', '-pthread'])
    direct = [*common, '-DDIRECT', '-DDIRECT_KEY=' + symbol('keypair'), '-DDIRECT_SIGN=' + symbol('signature'), '-I' + str(clean), '-I' + str(builddir / 'include'), driver]
    sets = {'portable_ordinary': ordinary_objects}
    if not failures:
        sets['portable_strict'] = strict_objects
    for label, objects in sets.items():
        paths[label] = tmp / label
        checked([*direct, *objects, archives[0], '-lcrypto', '-lm', '-ldl', '-pthread', '-o', paths[label]])
    revision = subprocess.run(['git', '-C', src, 'rev-parse', 'HEAD'], text=True, capture_output=True)
    source_hash = hashlib.sha256()
    for path in sorted([*clean.glob('*.h'), *(u for u, _ in selected)]):
        source_hash.update(path.name.encode() + b'\0' + hashlib.sha256(path.read_bytes()).digest())
    print(json.dumps({'source': source_kind, 'source_revision': revision.stdout.strip() or None, 'falcon_source_digest': source_hash.hexdigest(), 'gcc': output(['gcc', '--version']).splitlines()[0], 'restricted_flags': flags, 'units': [u.name for u, _ in selected], 'strict_compile_failures': failures, 'strict_backend_built': not failures, 'object_instruction_inventory': {name: inspect_objects(objects) for name, objects in sets.items()}}), flush=True)
    return paths, failures


def run_cell(exe, phase, cap, secret, message, public, verifier):
    request = b'' if phase == 'keygen' else secret + message
    result = subprocess.run([exe, phase, str(cap)], input=request, capture_output=True, timeout=20)
    if result.returncode in (-signal.SIGSEGV, -signal.SIGBUS) and cap != CONTROL:
        return None, signal.Signals(-result.returncode).name
    if result.returncode:
        raise RuntimeError(f'{exe.name} {phase} {cap} KiB exited {result.returncode}: {result.stderr[:300]!r}')
    duration, body = result.stdout.split(b'\n', 1)
    ns = int(duration)
    if ns <= 0:
        raise RuntimeError('Invalid CPU timer')
    if phase == 'keygen':
        if len(body) != 897 + 1281:
            raise RuntimeError('Invalid generated key length')
        public, key = body[:897], body[897:]
        with oqs.Signature(METHOD, secret_key=key) as signer:
            signature = signer.sign(message)
    else:
        signature = body
    if len(signature) != 666 or not verifier.verify(message, signature, public):
        raise RuntimeError(f'{exe.name} {phase} failed installed-liboqs interoperability')
    return ns, None


def main():
    if platform.machine().lower() not in ('x86_64', 'amd64'):
        raise RuntimeError('This compiler experiment targets Linux x86-64')
    with tempfile.TemporaryDirectory(prefix='falcon-guarded-') as directory:
        paths, failures = build(Path(directory))
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        with oqs.Signature(METHOD) as verifier:
            fixtures = []
            for trial in range(TRIALS):
                public = verifier.generate_keypair()
                fixtures.append((bytes(verifier.export_secret_key()), hashlib.sha256(f'falcon-stack/{trial}'.encode()).digest(), bytes(public)))
            # Start with a large-stack interoperability check on every path.
            for exe in paths.values():
                for phase in ('keygen', 'sign'):
                    run_cell(exe, phase, CONTROL, *fixtures[0], verifier)
            jobs = [(label, phase, cap, trial) for label in paths for phase in ('keygen', 'sign') for cap in CAPS for trial in range(TRIALS)]
            random.Random(1584).shuffle(jobs)
            cells = collections.defaultdict(lambda: {'cpu_ns': [], 'signals': []})
            for label, phase, cap, trial in jobs:
                ns, failure = run_cell(paths[label], phase, cap, *fixtures[trial], verifier)
                cell = cells[label, phase, cap]
                if failure:
                    cell['signals'].append(failure)
                else:
                    cell['cpu_ns'].append(ns)
            for (label, phase, cap), cell in sorted(cells.items()):
                times = cell['cpu_ns']
                print(json.dumps({'backend': label, 'phase': phase, 'guarded_KiB': cap, 'verified': len(times), 'median_thread_ns_completed': statistics.median(times) if times else None, **cell}))
        print(json.dumps({'baseline_interoperability': 'PASS', 'strict_compiler_gate': 'BLOCKED' if failures else 'PASS', 'cpu': cpu, 'installed_liboqs': oqs.oqs_version(), 'kernel': platform.release(), 'trials_per_cell': TRIALS, 'scope': 'Fresh worker per operation. Caller buffers outside stack. Signals are child outcomes, not diagnosed stack overflows. Capacity is not peak RAM. Compiler flag and object inventory cover only the selected Falcon units. Timing includes any first-use work inside the operation.'}))


if __name__ == '__main__':
    main()

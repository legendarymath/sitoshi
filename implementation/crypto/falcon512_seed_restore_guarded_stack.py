"""Measure padded Falcon key regeneration and payment signing from public test seeds.

Each trial starts a fresh Linux process. Enrollment and restore share only the pinned
key-generation algorithm and the 48 input bytes. The parent acts as a watch-only
verifier. Signing obtains fresh randomness from Linux in every process.
"""

import hashlib
import io
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tarfile
import tempfile
import urllib.request

import oqs


COMMIT = '2cc64716044832eea747234ddbffc06746ab815d'
ARCHIVE_SHA256 = '0e92076a79082a8d220e27227f37b280fb2ce050af412babd2bc755ab37b871a'
URL = f'https://codeload.github.com/PQClean/PQClean/tar.gz/{COMMIT}'
BUDGETS = (32, 64, 128, 256)
REFERENCE_KIB = 512
GUARD_HIT = 86


WORKER = r'''#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/random.h>
#include <time.h>
#include <unistd.h>
#include "api.h"
#include "randombytes.h"

#define F(x) PQCLEAN_FALCONPADDED512_CLEAN_##x
static uint8_t seed[48], message[32];
static uint8_t pk[F(CRYPTO_PUBLICKEYBYTES)], sk[F(CRYPTO_SECRETKEYBYTES)];
static uint8_t signature[F(CRYPTO_BYTES)], signal_stack[65536];
static size_t signature_size, capacity, page_size;
static uint8_t *mapping, *stack_base;
static unsigned seed_requests;
static int regenerating;
static volatile sig_atomic_t phase;
static unsigned long long keygen_ns, sign_ns;

int randombytes(uint8_t *out, size_t len) {
    if (regenerating) {
        if (seed_requests != 0 || len != sizeof seed) _exit(71);
        memcpy(out, seed, sizeof seed);
        ++seed_requests;
        return 0;
    }
    while (len) {
        ssize_t count = getrandom(out, len, 0);
        if (count < 0 && errno == EINTR) continue;
        if (count <= 0) _exit(72);
        out += count;
        len -= (size_t)count;
    }
    return 0;
}

static void fault(int sig, siginfo_t *info, void *unused) {
    (void)sig;
    (void)unused;
    uintptr_t address = (uintptr_t)info->si_addr;
    uintptr_t low = (uintptr_t)mapping, base = (uintptr_t)stack_base;
    uintptr_t top = base + capacity;
    if ((address >= low && address < base) || (address >= top && address < top + page_size)) {
        if (phase == 1) _exit(86);
        if (phase == 2) _exit(87);
    }
    _exit(88);
}

static unsigned long long cpu_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) _exit(73);
    return 1000000000ULL * (unsigned long long)t.tv_sec + (unsigned long long)t.tv_nsec;
}

static void *restore(void *unused) {
    (void)unused;
    stack_t alt = {.ss_sp = signal_stack, .ss_size = sizeof signal_stack};
    if (sigaltstack(&alt, NULL)) _exit(74);
    pthread_attr_t actual;
    void *actual_base;
    size_t actual_size;
    if (pthread_getattr_np(pthread_self(), &actual) ||
        pthread_attr_getstack(&actual, &actual_base, &actual_size) ||
        pthread_attr_destroy(&actual) || actual_base != stack_base || actual_size != capacity) _exit(75);
    volatile uint8_t marker = 0;
    uintptr_t here = (uintptr_t)&marker;
    if (here < (uintptr_t)stack_base || here >= (uintptr_t)stack_base + capacity) _exit(76);
    regenerating = 1;
    phase = 1;
    unsigned long long start = cpu_ns();
    if (F(crypto_sign_keypair)(pk, sk) || seed_requests != 1) _exit(77);
    keygen_ns = cpu_ns() - start;
    regenerating = 0;
    phase = 2;
    start = cpu_ns();
    if (F(crypto_sign_signature)(signature, &signature_size, message, sizeof message, sk)) _exit(78);
    sign_ns = cpu_ns() - start;
    phase = 0;
    if (signature_size != sizeof signature) _exit(79);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc != 2) return 60;
    capacity = (size_t)strtoul(argv[1], NULL, 10) * 1024;
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0) return 61;
    page_size = (size_t)page;
    if (!capacity || capacity % page_size) return 62;
    if (fread(seed, 1, sizeof seed, stdin) != sizeof seed ||
        fread(message, 1, sizeof message, stdin) != sizeof message || fgetc(stdin) != EOF) return 63;
    mapping = mmap(NULL, capacity + 2 * page_size, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mapping == MAP_FAILED) return 64;
    stack_base = mapping + page_size;
    if (mprotect(stack_base, capacity, PROT_READ | PROT_WRITE)) return 65;
    struct sigaction action = {0};
    action.sa_sigaction = fault;
    action.sa_flags = SA_ONSTACK | SA_SIGINFO;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGSEGV, &action, NULL) || sigaction(SIGBUS, &action, NULL)) return 66;
    pthread_attr_t attr;
    pthread_t thread;
    if (pthread_attr_init(&attr) || pthread_attr_setguardsize(&attr, 0) ||
        pthread_attr_setstack(&attr, stack_base, capacity) ||
        pthread_create(&thread, &attr, restore, NULL) || pthread_attr_destroy(&attr) ||
        pthread_join(thread, NULL)) return 67;
    printf("%llu %llu %zu %zu\n", keygen_ns, sign_ns, sizeof pk, signature_size);
    if (fwrite(pk, 1, sizeof pk, stdout) != sizeof pk ||
        fwrite(signature, 1, signature_size, stdout) != signature_size || fflush(stdout)) return 68;
    return 0;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def build(root):
    with urllib.request.urlopen(URL, timeout=45) as response:
        archive = response.read()
    require(hashlib.sha256(archive).hexdigest() == ARCHIVE_SHA256, 'PQClean archive digest mismatch')
    clean = root / 'clean'
    common = root / 'common'
    clean.mkdir()
    common.mkdir()
    prefix = f'PQClean-{COMMIT}/'
    with tarfile.open(fileobj=io.BytesIO(archive), mode='r:gz') as tar:
        for member in tar:
            if not member.isfile() or not member.name.startswith(prefix):
                continue
            path = Path(member.name[len(prefix):])
            if path.parent.as_posix() == 'crypto_sign/falcon-padded-512/clean' and path.suffix in ('.h', '.c'):
                target = clean / path.name
            elif path.parent.as_posix() == 'common' and (path.suffix == '.h' or path.name == 'fips202.c'):
                target = common / path.name
            else:
                continue
            with tar.extractfile(member) as src, target.open('wb') as dst:
                shutil.copyfileobj(src, dst)
    flags = ['-std=c11', '-Os', '-fno-lto', '-mgeneral-regs-only', '-mno-80387', '-fno-tree-vectorize', '-fstack-clash-protection']
    includes = ['-I', str(clean), '-I', str(common)]
    objects = []
    for source in [*sorted(clean.glob('*.c')), common / 'fips202.c']:
        obj = root / f'crypto_{source.stem}.o'
        subprocess.run(['gcc', *flags, *includes, '-c', str(source), '-o', str(obj)], check=True)
        objects.append(str(obj))
    harness = root / 'worker.c'
    harness.write_text(WORKER, encoding='ascii')
    binary = root / 'restore_worker'
    subprocess.run(['gcc', '-std=c11', '-O2', *includes, str(harness), *objects, '-pthread', '-o', str(binary)], check=True)
    return binary, flags


def trial(binary, budget, seed, message):
    p = subprocess.run([str(binary), str(budget)], input=seed + message, capture_output=True, timeout=30)
    if p.returncode in (GUARD_HIT, GUARD_HIT + 1):
        return {'guard_hit': 'keygen' if p.returncode == GUARD_HIT else 'sign'}
    require(p.returncode == 0, f'worker failed at {budget} KiB, exit {p.returncode}, stderr {p.stderr[-500:]!r}')
    header, data = p.stdout.split(b'\n', 1)
    keygen, sign, pk_size, sig_size = map(int, header.split())
    require((pk_size, sig_size) == (897, 666) and len(data) == pk_size + sig_size, 'unexpected worker frame')
    require(min(keygen, sign) > 0, 'invalid thread CPU reading')
    return {'pk': data[:pk_size], 'sig': data[pk_size:], 'keygen_ns': keygen, 'sign_ns': sign}


def verify_payment(verifier, row, message, enrolled_pk):
    require(row['pk'] == enrolled_pk, 'restored public key differs from enrollment')
    require(verifier.verify(message, row['sig'], enrolled_pk), 'stock liboqs rejected payment')
    changed = bytes([message[0] ^ 1]) + message[1:]
    require(not verifier.verify(changed, row['sig'], enrolled_pk), 'changed payment accepted')


def main():
    require(platform.system() == 'Linux' and platform.machine() == 'x86_64', 'requires Linux x86_64')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    seeds = [hashlib.shake_256(b'sitoshi/falcon/restore/public-fixture/' + bytes([i])).digest(48) for i in range(8)]
    panels = {budget: [] for budget in BUDGETS}
    enrollment = []
    with tempfile.TemporaryDirectory() as tmp, oqs.Signature('Falcon-padded-512') as verifier:
        binary, flags = build(Path(tmp))
        for i, seed in enumerate(seeds):
            message = hashlib.sha256(b'enroll' + bytes([i])).digest()
            row = trial(binary, REFERENCE_KIB, seed, message)
            require('pk' in row, f'reference enrollment hit guard at fixture {i}')
            verify_payment(verifier, row, message, row['pk'])
            enrollment.append(row['pk'])
        require(len(set(enrollment)) == len(seeds), 'duplicate enrolled key')
        for i, seed in enumerate(seeds):
            # Rotate trial order across fixtures. Each budget signs the same digest for a given wallet.
            message = hashlib.sha256(b'restored-payment' + bytes([i])).digest()
            shift = i % len(BUDGETS)
            for budget in BUDGETS[shift:] + BUDGETS[:shift]:
                row = trial(binary, budget, seed, message)
                if 'guard_hit' in row:
                    panels[budget].append({'fixture': i, **row})
                    continue
                verify_payment(verifier, row, message, enrollment[i])
                require(not verifier.verify(message, row['sig'], enrollment[(i + 1) % len(seeds)]), 'another enrollment accepted payment')
                panels[budget].append({'fixture': i, 'keygen_ns': row['keygen_ns'], 'sign_ns': row['sign_ns']})
    summaries = {}
    passing = []
    for budget, records in panels.items():
        ok = [r for r in records if 'keygen_ns' in r]
        summaries[budget] = {'verified': len(ok), 'guard_hits': [r for r in records if 'guard_hit' in r]}
        if len(ok) == len(seeds):
            passing.append(budget)
            summaries[budget].update(median_keygen_cpu_ns=statistics.median(r['keygen_ns'] for r in ok),
                                     median_sign_cpu_ns=statistics.median(r['sign_ns'] for r in ok),
                                     median_combined_cpu_ns=statistics.median(r['keygen_ns'] + r['sign_ns'] for r in ok))
    print(json.dumps({'pqclean_commit': COMMIT, 'archive_sha256': ARCHIVE_SHA256, 'core_flags': flags,
                      'gcc': subprocess.check_output(['gcc', '-dumpfullversion'], text=True).strip(),
                      'pinned_cpu': cpu, 'platform': platform.platform(), 'enrollment_stack_KiB': REFERENCE_KIB,
                      'enrollment_pk_sha256': [hashlib.sha256(pk).hexdigest() for pk in enrollment],
                      'backup_B': len(seeds[0]), 'raw_samples': panels, 'budgets_KiB': summaries,
                      'smallest_passing_tested_KiB': min(passing) if passing else None,
                      'scope': 'Fresh processes on one host. CPU covers key generation and signing calls. Stack capacity excludes caller buffers, separate signal stack and heap. Restore compatibility is scoped to this pinned key generator. Physical-device leakage, total RAM and FIPS 206 interoperability remain unmeasured.'}), flush=True)


if __name__ == '__main__':
    main()

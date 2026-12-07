"""Measure the T2414 restricted Falcon signer's writable pthread stack on Linux."""
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

import oqs


REPLAY = Path(__file__).resolve().with_name('falcon_padded512_integer_register_interop_replay.py')
BUDGETS_KIB = (16, 24, 32, 48, 64, 96, 128, 256)
PAINTS = (0x5a, 0xa5)
GUARD_EXIT = 73


NATIVE = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int (*sign_fn)(unsigned char *, size_t *, const unsigned char *, size_t, const unsigned char *);
static sign_fn sign_payment;
static unsigned char sk[1281], msg[32], sig[666];
static size_t siglen;
static int mode, sign_rc = -1;
static unsigned char *mapping, *usable, *end, *mapping_end;
static void *alt_memory;
static size_t alt_size;

static void on_fault(int number, siginfo_t *info, void *context) {
    (void)context;
    uintptr_t address = (uintptr_t)info->si_addr;
    int lower = address >= (uintptr_t)mapping && address < (uintptr_t)usable;
    int upper = address >= (uintptr_t)end && address < (uintptr_t)mapping_end;
    if (number == SIGSEGV && info->si_code == SEGV_ACCERR && (lower || upper))
        _exit(73);
    _exit(74);
}

static void *worker(void *unused) {
    (void)unused;
    stack_t alt = {.ss_sp = alt_memory, .ss_size = alt_size, .ss_flags = 0};
    if (sigaltstack(&alt, NULL) != 0) _exit(75);
    if (mode == 2) *((volatile unsigned char *)usable - 1) = 1;
    if (mode == 1) sign_rc = sign_payment(sig, &siglen, msg, sizeof(msg), sk);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    void *library = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!library) { fprintf(stderr, "%s\n", dlerror()); return 3; }
    sign_payment = (sign_fn)dlsym(library, argv[2]);
    if (!sign_payment) return 4;
    size_t bytes = (size_t)strtoul(argv[3], NULL, 10) * 1024;
    unsigned char paint = (unsigned char)strtoul(argv[4], NULL, 10);
    mode = atoi(argv[5]); /* 0 = empty worker, 1 = sign, 2 = guard control */
    if (mode == 1 && (fread(sk, 1, sizeof(sk), stdin) != sizeof(sk) ||
                      fread(msg, 1, sizeof(msg), stdin) != sizeof(msg))) return 5;
    const size_t guard = 1024 * 1024;
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0 || bytes % (size_t)page || guard % (size_t)page) return 6;
    mapping = mmap(NULL, bytes + 2 * guard, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mapping == MAP_FAILED) return 7;
    usable = mapping + guard;
    end = usable + bytes;
    mapping_end = end + guard;
    if (mprotect(usable, bytes, PROT_READ | PROT_WRITE) != 0) return 8;
    memset(usable, paint, bytes);
    alt_size = (size_t)SIGSTKSZ + 65536;
    alt_memory = malloc(alt_size);
    if (!alt_memory) return 9;
    struct sigaction action = {0};
    action.sa_sigaction = on_fault;
    action.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGSEGV, &action, NULL) != 0) return 10;
    pthread_attr_t attr;
    pthread_t thread;
    if (pthread_attr_init(&attr) || pthread_attr_setguardsize(&attr, 0) ||
        pthread_attr_setstack(&attr, usable, bytes)) return 11;
    int rc = pthread_create(&thread, &attr, worker, NULL);
    if (rc) { fprintf(stderr, "pthread_create: %s\n", strerror(rc)); return 12; }
    if (pthread_join(thread, NULL) || pthread_attr_destroy(&attr)) return 13;
    if (mode == 2 || (mode == 1 && (sign_rc != 0 || siglen != sizeof(sig)))) return 14;
    size_t first = 0;
    while (first < bytes && usable[first] == paint) ++first;
    printf("%zu\n", bytes - first);
    if (mode == 1 && fwrite(sig, 1, siglen, stdout) != siglen) return 15;
    return fflush(stdout) == 0 ? 0 : 16;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def capture_verified_build(work):
    # Retain the exact shared object loaded by the passing replay. Recompiling
    # from a second set of flags would weaken the link to its instruction audit.
    builds = work / 'builds'
    builds.mkdir()
    saved = work / 'restricted.so'
    found = []
    active = True

    def on_load(event, args):
        if not active or event != 'ctypes.dlopen' or not args or not args[0]:
            return
        candidate = Path(os.fsdecode(args[0])).resolve()
        if not candidate.is_relative_to(builds) or not candidate.is_file():
            return
        table = subprocess.check_output(['nm', '-D', '--defined-only', str(candidate)], text=True)
        names = {line.split()[-1] for line in table.splitlines() if line.strip()}
        symbols = [n for n in names if n.endswith('_crypto_sign_signature') and 'FALCON' in n.upper()]
        if not symbols:
            return
        require(len(symbols) == 1, 'ambiguous Falcon signing symbol')
        digest = hashlib.sha256(candidate.read_bytes()).hexdigest()
        record = (symbols[0], digest)
        if found:
            require(found == [record], 'multiple different restricted libraries loaded')
        else:
            shutil.copyfile(candidate, saved)
            found.append(record)

    original_tmp = tempfile.tempdir
    output = io.StringIO()
    sys.addaudithook(on_load)
    try:
        tempfile.tempdir = str(builds)
        with contextlib.redirect_stdout(output):
            try:
                runpy.run_path(str(REPLAY), run_name='__main__')
            except SystemExit as exc:
                if exc.code not in (None, 0):
                    raise
    finally:
        active = False
        tempfile.tempdir = original_tmp
    decoder = json.JSONDecoder()
    receipt = None
    raw = output.getvalue()
    for index, char in enumerate(raw):
        if char != '{':
            continue
        try:
            value, _ = decoder.raw_decode(raw, index)
        except ValueError:
            continue
        if value.get('status') == 'PASS' and value.get('public_secret_signature_bytes') == [897, 1281, 666]:
            receipt = value
            break
    require(receipt is not None and receipt.get('valid_checks') == 64 and receipt.get('negative_checks') == 192,
            'T2414 interoperability replay did not return its complete receipt')
    require(len(found) == 1 and hashlib.sha256(saved.read_bytes()).hexdigest() == found[0][1],
            'could not identify the shared object loaded by T2414')
    return saved, *found[0]


def run_worker(exe, library, symbol, budget, paint, mode, payload=b''):
    result = subprocess.run([str(exe), str(library), symbol, str(budget), str(paint), str(mode)],
                            input=payload, capture_output=True, timeout=30)
    if result.returncode == GUARD_EXIT:
        require(not result.stdout, 'guard hit after output was emitted')
        return None
    require(result.returncode == 0, f'worker failed at {budget} KiB, mode {mode}, '
            f'rc={result.returncode}, stderr={result.stderr[:300]!r}')
    header, separator, signature = result.stdout.partition(b'\n')
    require(separator and header.isdigit(), 'malformed worker output')
    painted_span = int(header)
    require(0 < painted_span <= budget * 1024, 'invalid stack paint span')
    require(len(signature) == (666 if mode == 1 else 0), 'wrong worker payload size')
    return painted_span, signature


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp).resolve()
        library, symbol, lib_digest = capture_verified_build(work)
        source = work / 'stack.c'
        exe = work / 'stack'
        source.write_text(NATIVE, encoding='ascii')
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', str(source),
                        '-pthread', '-ldl', '-o', str(exe)], check=True)
        require(run_worker(exe, library, symbol, 256, PAINTS[0], 2) is None,
                'deliberate guard access was missed')
        fixtures = []
        with oqs.Signature('Falcon-padded-512') as verifier:
            for k in range(2):
                with oqs.Signature('Falcon-padded-512') as signer:
                    pk = signer.generate_keypair()
                    sk = signer.export_secret_key()
                require((len(pk), len(sk)) == (897, 1281), 'unexpected stock key encoding')
                msg = hashlib.sha256(f'Sitoshi/Falcon/guarded-sign/{k}'.encode()).digest()
                fixtures.append((pk, sk, msg))
            rows = []
            for budget in BUDGETS_KIB:
                row = {'writable_kib': budget, 'empty_thread_paint_span_bytes': [], 'sign_trials': []}
                for paint in PAINTS:
                    empty = run_worker(exe, library, symbol, budget, paint, 0)
                    require(empty is not None, f'empty thread exhausted {budget} KiB')
                    row['empty_thread_paint_span_bytes'].append(empty[0])
                    for k, (pk, sk, msg) in enumerate(fixtures):
                        attempt = {'key_index': k, 'paint': paint}
                        result = run_worker(exe, library, symbol, budget, paint, 1, sk + msg)
                        if result is None:
                            attempt['outcome'] = 'guard_hit'
                        else:
                            span, sig = result
                            require(verifier.verify(msg, sig, pk), 'stock verification failed')
                            changed = bytes([msg[0] ^ 1]) + msg[1:]
                            require(not verifier.verify(changed, sig, pk), 'changed digest verified')
                            attempt.update(outcome='verified', paint_span_bytes=span)
                        row['sign_trials'].append(attempt)
                rows.append(row)
        full = [row['writable_kib'] for row in rows
                if all(t['outcome'] == 'verified' for t in row['sign_trials'])]
        require(BUDGETS_KIB[-1] in full, 'largest tested stack did not sign every fixture')
        print(json.dumps({'status': 'PASS', 'cpu': cpu, 'restricted_library_sha256': lib_digest,
                          'symbol': symbol, 'source_replay_sha256': hashlib.sha256(REPLAY.read_bytes()).hexdigest(),
                          'smallest_tested_kib_passing_all_four': min(full), 'rows': rows,
                          'scope': 'Fresh Linux process per trial. Paint span includes pthread setup, signing and teardown. '
                                   'Guarded capacity and paint span describe these trials only. Inputs, output, alternate '
                                   'signal stack and any backend heap are outside the measured stack.'}, sort_keys=True))


if __name__ == '__main__':
    main()

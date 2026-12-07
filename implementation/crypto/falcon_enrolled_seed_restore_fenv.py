"""Test Falcon seed restore against an enrolled payment key on the current liboqs build.

The seed-to-random-tape mapping is an experimental fixture format. All seeds
are public. Synthetic secret keys cross a private child pipe for exact comparison
and are never printed or saved. Run with Python on Linux with liboqs and cc.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile

import oqs


SUITE = 'Falcon-padded-512'
MODES = ('nearest', 'down', 'up', 'toward_zero')
TAPE_BYTES = 65536
SLOTS = range(4)
RAW_KEYGEN_CPU_SECONDS = 1
RAW_KEYGEN_LIMIT_EXIT = 73
WORKER_TIMEOUT_SECONDS = 30

NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <fenv.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#pragma STDC FENV_ACCESS ON

static uint8_t tape[65536];
static size_t used;
static void fixture_rng(uint8_t *out, size_t count) {
    if (count > sizeof(tape) - used) _Exit(71);
    memcpy(out, tape + used, count);
    used += count;
}
static int read_exact(uint8_t *out, size_t count) {
    return fread(out, 1, count, stdin) == count;
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) _Exit(72);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

/* Each worker runs one case. Only this timer may report a bounded observation. */
static void raw_limit_handler(int signo, siginfo_t *info, void *context) {
    (void)context;
    if (signo == SIGUSR2 && info && info->si_code == SI_TIMER) _Exit(RAW_KEYGEN_LIMIT_EXIT);
    _Exit(74);
}
static void start_raw_timer(timer_t *timer, sigset_t *signals) {
    struct sigaction action = {0};
    struct sigevent event = {0};
    struct itimerspec limit = {0};
    action.sa_sigaction = raw_limit_handler;
    action.sa_flags = SA_SIGINFO;
    event.sigev_notify = SIGEV_SIGNAL;
    event.sigev_signo = SIGUSR2;
    limit.it_value.tv_sec = RAW_KEYGEN_CPU_SECONDS;
    if (sigemptyset(&action.sa_mask) || sigaction(SIGUSR2, &action, NULL) ||
        sigemptyset(signals) || sigaddset(signals, SIGUSR2) ||
        sigprocmask(SIG_UNBLOCK, signals, NULL) ||
        timer_create(CLOCK_THREAD_CPUTIME_ID, &event, timer) ||
        timer_settime(*timer, 0, &limit, NULL)) _Exit(72);
}

int main(int argc, char **argv) {
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    if (argc != 4) return 2;
    int m = atoi(argv[1]), guard = atoi(argv[2]), restore = atoi(argv[3]);
    if (m < 0 || m > 3 || (guard != 0 && guard != 1) || (restore != 0 && restore != 1)) return 2;
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("Falcon-padded-512");
    if (!alg) return 3;
    size_t np = alg->length_public_key, nk = alg->length_secret_key;
    uint8_t *pk = malloc(np), *sk = malloc(nk), *expected = malloc(np);
    uint8_t *sig = malloc(alg->length_signature), msg[32];
    if (!pk || !sk || !expected || !sig) return 4;
    if (!read_exact(tape, sizeof(tape)) || !read_exact(msg, sizeof(msg))) return 5;
    if ((restore && !read_exact(expected, np)) || fgetc(stdin) != EOF) return 5;

    OQS_randombytes_custom_algorithm(fixture_rng);
    if (fesetenv(FE_DFL_ENV) || fesetround(modes[m]) || feraiseexcept(FE_INEXACT)) return 6;
    int flags_before = fetestexcept(FE_ALL_EXCEPT);
    if (!(flags_before & FE_INEXACT) || fegetround() != modes[m]) return 6;
    int bounded = restore && !guard && m != 0;
    timer_t timer;
    sigset_t timer_signals;
    fenv_t saved;
    if (bounded) start_raw_timer(&timer, &timer_signals);
    uint64_t start = cpu_ns();
    if (guard && (feholdexcept(&saved) || fesetround(FE_TONEAREST))) return 7;
    OQS_STATUS rc = OQS_SIG_keypair(alg, pk, sk);
    if (guard && fesetenv(&saved)) return 7;
    uint64_t elapsed = cpu_ns() - start;
    if (bounded && (sigprocmask(SIG_BLOCK, &timer_signals, NULL) || timer_delete(timer))) return 72;
    int mode_preserved = fegetround() == modes[m];
    int flags_preserved = fetestexcept(FE_ALL_EXCEPT) == flags_before;
    if (rc != OQS_SUCCESS || !used) return 8;

    /* Payment signing uses the default environment and fresh system randomness. */
    if (fesetenv(FE_DFL_ENV)) return 9;
    if (OQS_randombytes_switch_algorithm("system") != OQS_SUCCESS) return 9;
    int admitted = !restore || memcmp(pk, expected, np) == 0;
    size_t ns = 0;
    if (admitted && OQS_SIG_sign(alg, sig, &ns, msg, sizeof(msg), sk) != OQS_SUCCESS) return 10;
    if (ns > alg->length_signature || (admitted && !ns)) return 10;
    printf("%zu %zu %zu %zu %d %d %d %llu\n", np, nk, ns, used,
           admitted, mode_preserved, flags_preserved, (unsigned long long)elapsed);
    if (fwrite(pk, 1, np, stdout) != np || fwrite(sk, 1, nk, stdout) != nk ||
        fwrite(sig, 1, ns, stdout) != ns || fflush(stdout)) return 11;
    OQS_MEM_secure_free(sk, nk);
    free(pk); free(expected); free(sig);
    OQS_SIG_free(alg);
    OQS_destroy();
    return 0;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def loaded_library():
    libs = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and fields[5].startswith('/'):
            path = Path(fields[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                libs.add(path.resolve())
    require(len(libs) == 1, f'Expected one loaded liboqs, found {libs}')
    return libs.pop()


def compile_worker(directory, library):
    roots = [library.parent.parent, Path('/usr/local'), Path('/usr')]
    if os.environ.get('OQS_INSTALL_PATH'):
        roots.insert(0, Path(os.environ['OQS_INSTALL_PATH']))
    includes = [root / 'include' for root in roots]
    include = next((p for p in includes if (p / 'oqs/oqs.h').is_file()), None)
    require(include is not None, f'liboqs headers missing from {includes}')
    cc = shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
    require(cc is not None, 'C compiler unavailable')
    source = directory / 'restore.c'
    worker = directory / 'restore'
    source.write_text(NATIVE)
    subprocess.run([cc, '-std=c11', '-O2', '-frounding-math', '-I', str(include),
                    f'-DRAW_KEYGEN_CPU_SECONDS={RAW_KEYGEN_CPU_SECONDS}',
                    f'-DRAW_KEYGEN_LIMIT_EXIT={RAW_KEYGEN_LIMIT_EXIT}',
                    str(source), str(library), '-Wl,-rpath,' + str(library.parent),
                    '-Wl,--push-state,--no-as-needed', '-lpthread', '-Wl,--pop-state',
                    '-lrt', '-lm', '-o', str(worker)], check=True)
    return worker


def run_case(worker, env, verifier, slot, mode, guard, label, expected=None):
    seed = hashlib.sha256(b'Sitoshi/FalconRestore/fixture-v1/' + bytes([slot])).digest()
    tape = hashlib.shake_256(b'Sitoshi/FalconRestore/tape-v1/' + seed).digest(TAPE_BYTES)
    msg = hashlib.sha256(f'Sitoshi/test-payment/{slot}/{mode}/{guard}/{label}'.encode()).digest()
    command = [str(worker), str(mode), str(int(guard)), str(int(expected is not None))]
    row = dict(slot=slot, caller_mode=MODES[mode], guarded=guard, case=label)
    case_id = f'slot={slot}, mode={MODES[mode]}, guard={guard}, case={label}'
    try:
        result = subprocess.run(command, input=tape + msg + (expected or b''), env=env,
                                capture_output=True, timeout=WORKER_TIMEOUT_SECONDS)
    except subprocess.TimeoutExpired:
        raise RuntimeError(f'worker wall timeout: {case_id}') from None

    if result.returncode == RAW_KEYGEN_LIMIT_EXIT:
        require(label == 'restore' and expected is not None and mode != 0 and not guard,
                f'unexpected keygen timer exit: {case_id}')
        require(result.stdout == b'', f'unexpected output on keygen timer exit: {case_id}')
        row.update(outcome='keygen_cpu_budget_exhausted', public_key_sha256=None, rng_bytes=None,
                   caller_mode_preserved=None, caller_flags_preserved=None, signed_and_verified=False,
                   changed_payment_rejected=None, keygen_thread_cpu_ns=None)
        return None, None, row
    require(result.returncode == 0, f'worker failed: {case_id}, rc={result.returncode}')
    header, separator, binary = result.stdout.partition(b'\n')
    fields = header.split()
    require(separator and len(fields) == 8 and all(x.isdigit() for x in fields),
            f'invalid worker header: {case_id}')
    np, nk, ns, used, admitted, mode_ok, flags_ok, elapsed = map(int, fields)
    require(np == verifier.details['length_public_key'] and nk == verifier.details['length_secret_key'], 'key framing')
    require(len(binary) == np + nk + ns and 0 < used <= TAPE_BYTES, 'worker framing or RNG consumption')
    pk, sk, sig = binary[:np], binary[np:np + nk], binary[np + nk:]
    should_sign = expected is None or pk == expected
    require(admitted == int(should_sign) and bool(ns) == should_sign, 'enrollment decision')
    require(mode_ok in (0, 1) and flags_ok in (0, 1), 'invalid fenv observations')
    if guard:
        require(mode_ok == flags_ok == 1, 'wrapper changed caller rounding mode or exception flags')
    if should_sign:
        enrolled_key = pk if expected is None else expected
        require(ns == verifier.details['length_signature'], 'unexpected padded signature length')
        require(verifier.verify(msg, sig, enrolled_key), 'enrolled payment failed')
        changed = bytes([msg[0] ^ 1]) + msg[1:]
        require(not verifier.verify(changed, sig, enrolled_key), 'changed payment accepted')
    row.update(outcome='completed', public_key_sha256=hashlib.sha256(pk).hexdigest(), rng_bytes=used,
               caller_mode_preserved=bool(mode_ok), caller_flags_preserved=bool(flags_ok),
               signed_and_verified=should_sign, changed_payment_rejected=True if should_sign else None,
               keygen_thread_cpu_ns=elapsed)
    return pk, sk, row


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with oqs.Signature(SUITE) as verifier, tempfile.TemporaryDirectory() as tmp:
        library = loaded_library()
        worker = compile_worker(Path(tmp), library)
        env = os.environ.copy()
        env['LD_LIBRARY_PATH'] = os.pathsep.join(filter(None, [str(library.parent), env.get('LD_LIBRARY_PATH')]))
        bank = [run_case(worker, env, verifier, i, 0, False, 'enrollment') for i in SLOTS]
        require(len({item[0] for item in bank}) == len(bank), 'duplicate enrolled public keys')
        rows, controls = [], []
        for slot, (reference_pk, reference_sk, enrollment) in enumerate(bank):
            for mode in range(len(MODES)):
                for guard in (False, True):
                    pk, sk, row = run_case(worker, env, verifier, slot, mode, guard, 'restore', reference_pk)
                    row.update(public_exact=None if pk is None else pk == reference_pk,
                               secret_exact=None if sk is None else sk == reference_sk)
                    if guard or mode == 0:
                        require(row['public_exact'] and row['secret_exact'] and row['signed_and_verified'],
                                f'canonical restore diverged: slot={slot} mode={MODES[mode]} guard={guard}')
                        require(row['rng_bytes'] == enrollment['rng_bytes'], 'canonical RNG consumption diverged')
                    rows.append(row)
            other = bank[(slot + 1) % len(bank)][0]
            pk, sk, control = run_case(worker, env, verifier, slot, 1, True, 'other_enrollment', other)
            require(pk == reference_pk and sk == reference_sk and not control['signed_and_verified'],
                    'wrong-enrollment control failed')
            controls.append(control)

        raw = [r for r in rows if not r['guarded']]
        completed_raw = [r for r in raw if r['outcome'] == 'completed']
        bounded_count = sum(r['outcome'] == 'keygen_cpu_budget_exhausted' for r in raw)
        require(len(completed_raw) + bounded_count == len(raw), 'unaccounted raw restore')
        print(json.dumps(dict(status='GUARDED_PASS_RAW_INCOMPLETE' if bounded_count else 'PASS',
              suite=SUITE, cpu=cpu, machine=platform.machine(),
              liboqs_sha256=hashlib.sha256(library.read_bytes()).hexdigest(),
              enrollments=[item[2] for item in bank], restore_rows=rows, wrong_enrollment_controls=controls,
              raw_keygen_cpu_budget_seconds=RAW_KEYGEN_CPU_SECONDS, raw_keygen_budget_exhaustions=bounded_count,
              raw_completed_comparisons=len(completed_raw),
              raw_public_divergences=sum(not r['public_exact'] for r in completed_raw),
              raw_secret_divergences=sum(not r['secret_exact'] for r in completed_raw),
              guarded_exact_restores=sum(r['public_exact'] and r['secret_exact'] for r in rows if r['guarded']),
              scope='Fresh-process replay on one Linux binary with an experimental seed expansion and a synthetic enrolled key. Raw divergence counts cover completed comparisons only.')))


if __name__ == '__main__':
    main()

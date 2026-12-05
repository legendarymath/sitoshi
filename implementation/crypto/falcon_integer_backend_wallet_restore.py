"""Compare stock Falcon-padded-512 enrollment with pinned PQClean integer recovery.

Run on the x86-64 Linux pod. All inputs, including backup keys, are public test
fixtures. The stock and integer workers are separate executables. The register
check covers the Falcon translation units. SHAKE, libc and the harness have
separate compilation settings. Static frame sizes measure individual functions.
"""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import statistics
import subprocess
import tempfile

COMMIT = 'f4b96220e4bd208895172acc4fedb5a191d9f5b1'
URL = 'https://github.com/open-quantum-safe/liboqs.git'
MODES = ('nearest', 'downward', 'upward', 'toward_zero')
PK, SK, SIG, TAPE = 897, 1281, 666, 4096

WORKER = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef INTEGER_WORKER
#include "api.h"
#endif

enum { PK = 897, SK = 1281, SG = 666, TAPE = 4096 };
static unsigned char kg[TAPE], signing[TAPE];
static const unsigned char *tape;
static size_t pos;
#ifndef INTEGER_WORKER
static OQS_SIG *scheme;
#endif
static void fail(const char *s) { fprintf(stderr, "%s\n", s); exit(2); }
static void read_exact(void *dst, size_t n) {
    if (fread(dst, 1, n, stdin) != n) fail("short worker input");
}
static void write_exact(const void *src, size_t n) {
    if (fwrite(src, 1, n, stdout) != n) fail("short worker output");
}
static void fixture_random(uint8_t *out, size_t n) {
    if (!tape || n > TAPE - pos) fail("fixture RNG exhausted");
    memcpy(out, tape + pos, n); pos += n;
}
static void reset_rng(const unsigned char *p) { tape = p; pos = 0; }
static long long cpu_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts)) fail("thread clock failed");
    return 1000000000LL * ts.tv_sec + ts.tv_nsec;
}
static int keypair(unsigned char *pk, unsigned char *sk) {
#ifdef INTEGER_WORKER
    return CLEAN_KEYPAIR(pk, sk);
#else
    return OQS_SIG_keypair(scheme, pk, sk);
#endif
}
static int sign_msg(unsigned char *sig, size_t *n, const unsigned char *msg,
                    const unsigned char *sk) {
#ifdef INTEGER_WORKER
    return CLEAN_SIGN(sig, n, msg, 32, sk);
#else
    return OQS_SIG_sign(scheme, sig, n, msg, 32, sk);
#endif
}
static int valid(const unsigned char *pk, const unsigned char *sig,
                 const unsigned char *msg) {
#ifdef INTEGER_WORKER
    return CLEAN_VERIFY(sig, SG, msg, 32, pk) == 0;
#else
    return OQS_SIG_verify(scheme, msg, 32, sig, SG, pk) == OQS_SUCCESS;
#endif
}
int main(int argc, char **argv) {
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    unsigned char msg[32], pk[PK], sk[SK], sig[SG];
    size_t n = 0;
    if (argc != 2) fail("expected a mode or verify");
    OQS_init();
#ifndef INTEGER_WORKER
    scheme = OQS_SIG_new("Falcon-padded-512");
    if (!scheme || scheme->length_public_key != PK || scheme->length_secret_key != SK ||
        scheme->length_signature != SG) fail("unexpected installed Falcon API");
    if (!strcmp(argv[1], "version")) { puts(OQS_version()); return 0; }
#endif
    read_exact(msg, sizeof msg);
    if (!strcmp(argv[1], "verify")) {
        read_exact(pk, PK); read_exact(sig, SG);
        if (getchar() != EOF) fail("extra verify input");
        int good = valid(pk, sig, msg); msg[0] ^= 1;
        printf("%d %d\n", good, valid(pk, sig, msg)); return 0;
    }
    if (strlen(argv[1]) != 1 || argv[1][0] < '0' || argv[1][0] > '3') fail("bad mode");
    int mode = modes[argv[1][0] - '0'];
    read_exact(kg, TAPE); read_exact(signing, TAPE);
#ifdef INTEGER_WORKER
    unsigned char backup[SK], imported[SG] = {0};
    read_exact(backup, SK);
#endif
    if (getchar() != EOF) fail("extra fixture input");
    OQS_randombytes_custom_algorithm(fixture_random);
    if (fesetround(mode) || fegetround() != mode) fail("rounding mode unavailable");
    reset_rng(kg);
    long long start = cpu_ns();
    if (keypair(pk, sk)) fail("key generation failed");
    long long kg_ns = cpu_ns() - start;
    size_t kg_bytes = pos;
    if (!kg_bytes || fegetround() != mode) fail("keygen RNG or rounding control failed");
    reset_rng(signing); start = cpu_ns();
    if (sign_msg(sig, &n, msg, sk) || n != SG) fail("generated-key signing failed");
    long long sign_ns = cpu_ns() - start;
    size_t sign_bytes = pos;
    if (!sign_bytes || fegetround() != mode) fail("sign RNG or rounding control failed");
    if (!valid(pk, sig, msg)) fail("generated-key positive control failed");
    msg[0] ^= 1;
    if (valid(pk, sig, msg)) fail("generated-key changed-message control failed");
    msg[0] ^= 1;
    long long restore_ns = 0;
    size_t restore_bytes = 0;
    int import_ok = 0;
#ifdef INTEGER_WORKER
    if (fesetround(mode) || fegetround() != mode) fail("import mode unavailable");
    reset_rng(signing); n = 0; start = cpu_ns();
    int rc = sign_msg(imported, &n, msg, backup);
    restore_ns = cpu_ns() - start; restore_bytes = pos;
    if (fegetround() != mode) fail("imported-key signing changed rounding mode");
    import_ok = rc == 0 && n == SG;
    if (import_ok && !restore_bytes) fail("imported-key RNG control failed");
#endif
    printf("%lld %lld %lld %zu %zu %zu %d\n", kg_ns, sign_ns, restore_ns,
           kg_bytes, sign_bytes, restore_bytes, import_ok);
    write_exact(pk, PK); write_exact(sig, SG);
#ifdef INTEGER_WORKER
    write_exact(imported, SG);
#else
    write_exact(sk, SK);
#endif
    return fflush(stdout) != 0;
}
'''


def run(args, data=None, timeout=45):
    args = [str(a) for a in args]
    result = subprocess.run(args, input=data, capture_output=True, timeout=timeout)
    if result.returncode:
        raise RuntimeError(f'{Path(args[0]).name} exited {result.returncode}: ' +
                           result.stderr.decode(errors='replace')[-3500:])
    return result.stdout


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def build(tmp):
    source = tmp / 'upstream'
    local = os.environ.get('SITOSHI_LIBOQS_GIT')
    run(['git', 'init', '-q', source])
    git = ['git', '-C', source]
    run(git + ['fetch', '-q', '--depth=1', local or URL, COMMIT], timeout=45)
    run(git + ['checkout', '-q', '--detach', 'FETCH_HEAD'])
    require(run(git + ['rev-parse', 'HEAD']).decode().strip() == COMMIT, 'source pin mismatch')
    build_dir = tmp / 'build'
    run(['cmake', '-S', source, '-B', build_dir, '-DCMAKE_BUILD_TYPE=Release',
         '-DBUILD_SHARED_LIBS=OFF', '-DOQS_BUILD_ONLY_LIB=ON', '-DOQS_USE_OPENSSL=OFF',
         '-DOQS_MINIMAL_BUILD=SIG_falcon_padded_512'])
    inc = build_dir / 'include'
    for name in ('sha3.h', 'oqs.h'):
        require((inc / 'oqs' / name).is_file(), f'configuration did not generate oqs/{name}')
    run(['cmake', '--build', build_dir, '--target', 'oqs', '--parallel', '8'], timeout=80)
    archives = list(build_dir.rglob('liboqs.a'))
    require(len(archives) == 1, 'expected one historical static archive')
    clean = source / 'src/sig/falcon/pqclean_falcon-padded-512_clean'
    api = (clean / 'api.h').read_text()
    keypair = re.search(r'\b(PQCLEAN_\w+_CLEAN_)crypto_sign_keypair\s*\(', api)
    require(keypair is not None, 'clean keypair API missing')
    prefix = keypair.group(1)
    cflags = ['-std=c99', '-Os', '-fno-inline', '-U_FORTIFY_SOURCE', '-D_FORTIFY_SOURCE=0',
              '-mgeneral-regs-only', '-fstack-usage']
    includes = ['-I', inc, '-I', clean, '-I', source / 'src/common/pqclean_shims']
    objects, audit = [], {}
    for unit in sorted(clean.glob('*.c')):
        obj = tmp / (unit.stem + '.o')
        run(['gcc', *cflags, *includes, '-c', unit, '-o', obj])
        instructions = run(['objdump', '-d', '-M', 'intel', '--no-show-raw-insn', obj]).decode()
        count = 0
        for line in instructions.splitlines():
            op = re.match(r'^\s*[0-9a-f]+:\s+([a-z][\w.]*)\s*(.*)', line)
            if op:
                count += 1
                operands = op[2].split('#')[0].split('<')[0]
                require(not op[1].startswith(('f', 'v')) and not re.search(
                    r'\b(?:[xyz]mm\d+|mm\d+|st\([0-7]\))\b', operands),
                    f'unexpected floating-point or vector instruction in {unit.name}: {line}')
        frames = [line.rsplit('\t', 2) for line in obj.with_suffix('.su').read_text().splitlines()]
        require(count and frames, f'empty code or stack report for {unit.name}')
        largest = max(frames, key=lambda entry: int(entry[1]))
        audit[unit.name] = {'sha256': digest(obj.read_bytes()), 'instructions': count,
                            'largest_reported_frame_bytes': int(largest[1]),
                            'frame_function': largest[0].split(':')[-1], 'frame_kind': largest[2]}
        objects.append(obj)
    require({'keygen.c', 'sign.c', 'fpr.c', 'pqclean.c'} <= set(audit), 'missing Falcon arithmetic or API unit')
    harness = tmp / 'worker.c'
    harness.write_text(WORKER)
    stock, integer = tmp / 'stock', tmp / 'integer'
    try:
        installed = shlex.split(run(['pkg-config', '--cflags', '--libs', 'liboqs']).decode())
    except (FileNotFoundError, RuntimeError):
        installed = ['-I/usr/local/include', '-L/usr/local/lib', '-L/usr/local/lib64', '-loqs']
    run(['gcc', '-std=c99', '-O2', harness, *installed, '-lm', '-pthread', '-o', stock])
    defines = ['-DINTEGER_WORKER', '-DCLEAN_KEYPAIR=' + prefix + 'crypto_sign_keypair',
               '-DCLEAN_SIGN=' + prefix + 'crypto_sign_signature',
               '-DCLEAN_VERIFY=' + prefix + 'crypto_sign_verify']
    run(['gcc', '-std=c99', '-O2', *defines, *includes, harness, *objects, archives[0],
         '-lm', '-ldl', '-pthread', '-o', integer])
    defined = run(['nm', '--defined-only', integer]).decode()
    require(all(prefix + name in defined for name in ('crypto_sign_signature', 'crypto_sign_keypair')),
            'integer entry points missing from linked executable')
    require('liboqs' not in run(['ldd', integer]).decode(), 'integer worker unexpectedly uses shared liboqs')
    return stock, integer, {'objects': audit, 'integer_cflags': cflags,
                            'compiler': run(['gcc', '--version']).decode().splitlines()[0],
                            'stock_version': run([stock, 'version']).decode().strip(),
                            'stock_flags': installed, 'integer_source_commit': COMMIT}


def fixture(seed, label, size):
    domain = b'Sitoshi/FalconIntegerRestore/v1\x00' + bytes([seed]) + label
    return hashlib.shake_256(domain).digest(size)


def split_result(raw, last_len):
    header, body = raw.split(b'\n', 1)
    times = list(map(int, header.split()))
    require(len(times) == 7 and len(body) == PK + SIG + last_len, 'bad worker response')
    return times, body[:PK], body[PK:PK+SIG], body[PK+SIG:]


def stock_checks(stock, msg, pk, sig):
    pair = run([stock, 'verify'], msg + pk + sig, timeout=8).split()
    require(pair in ([b'0', b'0'], [b'1', b'0']), 'independent changed-message or framing control failed')
    return pair[0] == b'1'


def lane(seed, cpu, stock, integer):
    msg = fixture(seed, b'payment', 32)
    payload = msg + fixture(seed, b'keygen', TAPE) + fixture(seed, b'signing', TAPE)
    pin = ['taskset', '-c', cpu]
    enrolled = run(pin + [stock, 0], payload, timeout=10)
    _, funded, stock_sig, backup = split_result(enrolled, SK)
    _, again, replay_sig, replay_backup = split_result(run(pin + [stock, 0], payload, timeout=10), SK)
    require((funded, stock_sig, backup) == (again, replay_sig, replay_backup), 'stock fixture replay diverged')
    require(stock_checks(stock, msg, funded, stock_sig), 'stock enrollment control failed')
    rows = []
    for index, mode in enumerate(MODES):
        raw = run(pin + [integer, index], payload + backup, timeout=10)
        times, restored, native_sig, imported_sig = split_result(raw, SIG)
        require(stock_checks(stock, msg, restored, native_sig), 'stock rejected native generated-key control')
        seed_spend = stock_checks(stock, msg, funded, native_sig)
        imported_spend = bool(times[6]) and stock_checks(stock, msg, funded, imported_sig)
        rows.append({'seed': seed, 'cpu': cpu, 'mode': mode, 'enrolled_pk_sha256': digest(funded),
                     'restored_pk_sha256': digest(restored), 'same_key': restored == funded,
                     'seed_spend': seed_spend, 'import_sign_ok': bool(times[6]),
                     'import_spend': imported_spend, 'keygen_ns': times[0],
                     'generated_sign_ns': times[1], 'import_sign_ns': times[2],
                     'rng_bytes': times[3:6], 'generated_sig_sha256': digest(native_sig),
                     'import_sig_sha256': digest(imported_sig) if times[6] else None})
    return rows


def main():
    require(platform.system() == 'Linux' and platform.machine() == 'x86_64', 'requires x86-64 Linux')
    cpus = sorted(os.sched_getaffinity(0))
    with tempfile.TemporaryDirectory() as work:
        stock, integer, build_info = build(Path(work))
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(8, len(cpus))) as pool:
            futures = [pool.submit(lane, seed, cpus[seed % len(cpus)], stock, integer) for seed in range(8)]
            rows = [row for future in futures for row in future.result()]
    require(len({(r['seed'], r['mode']) for r in rows}) == 32, 'incomplete trial matrix')
    require(len({r['enrolled_pk_sha256'] for r in rows}) == 8, 'duplicate enrollment fixture')
    summary = {}
    for mode in MODES:
        group = [r for r in rows if r['mode'] == mode]
        summary[mode] = {key: sum(r[key] for r in group) for key in ('same_key', 'seed_spend', 'import_spend')}
        summary[mode]['samples'] = len(group)
        for key in ('keygen_ns', 'generated_sign_ns', 'import_sign_ns'):
            samples = [r[key] for r in group if key != 'import_sign_ns' or r['import_sign_ok']]
            summary[mode][key + '_median'] = statistics.median(samples) if samples else None
    print(json.dumps({'experiment_status': 'COMPLETED', 'build': build_info, 'rows': rows,
                      'scope': 'Public RNG tapes and stand-in payment digests on one x86-64 host. CPU timings cover instrumented Falcon calls including fixture RNG. Frame sizes exclude callees. Device RAM, leakage and firmware recovery remain open.',
                      'summary': summary}, sort_keys=False))


if __name__ == '__main__':
    main()

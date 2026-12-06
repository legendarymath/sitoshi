"""Compare two builds of the portable Falcon-padded-512 signer on public fixtures."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import statistics
import subprocess
import tempfile

import oqs


SCHEME = 'Falcon-padded-512'
CLEAN = Path('src/sig/falcon/pqclean_falcon-padded-512_clean')
MODES = ('nearest', 'downward', 'upward', 'towardzero')
DRIVER = r'''
#define _POSIX_C_SOURCE 200809L
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <oqs/oqs.h>
#include "api.h"

#define F(name) PQCLEAN_FALCONPADDED512_CLEAN_##name
/* This executable accepts public test streams only. Never use it for wallet keys. */
static unsigned char streams[2][4096];
static unsigned phase;
static size_t used[2];
static void fixture_bytes(uint8_t *out, size_t n) {
    if (n > sizeof streams[0] - used[phase]) abort();
    memcpy(out, streams[phase] + used[phase], n);
    used[phase] += n;
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) abort();
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
int main(int argc, char **argv) {
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    unsigned char pk[F(CRYPTO_PUBLICKEYBYTES)], sk[F(CRYPTO_SECRETKEYBYTES)];
    unsigned char sig[F(CRYPTO_BYTES)], msg[32];
    size_t siglen = 0;
    if (argc != 2 || strlen(argv[1]) != 1 || argv[1][0] < '0' || argv[1][0] > '3') return 2;
    const int mode = modes[argv[1][0] - '0'];
    if (fread(streams, 1, sizeof streams, stdin) != sizeof streams ||
        fread(msg, 1, sizeof msg, stdin) != sizeof msg || fgetc(stdin) != EOF) return 3;
    OQS_init();
    OQS_randombytes_custom_algorithm(fixture_bytes);
    if (fesetround(mode) || fegetround() != mode) return 4;
    uint64_t start = cpu_ns();
    if (F(crypto_sign_keypair)(pk, sk)) return 5;
    uint64_t key_ns = cpu_ns() - start;
    if (fegetround() != mode) return 6;
    phase = 1;
    start = cpu_ns();
    if (F(crypto_sign_signature)(sig, &siglen, msg, sizeof msg, sk)) return 7;
    uint64_t sign_ns = cpu_ns() - start;
    if (fegetround() != mode || siglen != sizeof sig || !used[0] || !used[1]) return 8;
    printf("%zu %zu %zu %zu %zu %llu %llu\n", sizeof pk, sizeof sk, siglen,
           used[0], used[1], (unsigned long long)key_ns, (unsigned long long)sign_ns);
    if (fwrite(pk, 1, sizeof pk, stdout) != sizeof pk ||
        fwrite(sk, 1, sizeof sk, stdout) != sizeof sk ||
        fwrite(sig, 1, siglen, stdout) != siglen || fflush(stdout)) return 9;
    return 0;
}
'''


def run(args, **kwargs):
    proc = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kwargs)
    if proc.returncode:
        detail = (proc.stdout[-1200:] + proc.stderr[-3500:]).decode(errors='replace')
        raise RuntimeError(f'{shlex.join(list(map(str, args)))} exited {proc.returncode}\n{detail}')
    return proc.stdout


def sources(tmp):
    explicit = os.environ.get('LIBOQS_SOURCE')
    roots = [Path(explicit)] if explicit else [
        Path('/workspace/sitoshi/liboqs'), Path('/workspace/liboqs'),
        Path('/workspace/sitoshi/tools/liboqs'), Path('/workspace/sitoshi/src/liboqs'),
        Path('/opt/liboqs'), Path.home() / 'liboqs', Path('/tmp/liboqs')]
    for root in roots:
        if (root / CLEAN / 'api.h').is_file() and (root / 'CMakeLists.txt').is_file():
            return root.resolve(), 'pod source tree'
    if explicit:
        raise ValueError('LIBOQS_SOURCE must contain the Falcon-padded-512 clean source tree')
    root = tmp / 'liboqs'
    run(['git', 'clone', '--quiet', '--depth', '1', '--branch', '0.14.0',
         'https://github.com/open-quantum-safe/liboqs.git', str(root)], timeout=75)
    return root, 'upstream 0.14.0 fallback'


def clean_digest(source):
    h = hashlib.sha256()
    for path in sorted((source / CLEAN).iterdir()):
        if path.suffix in ('.c', '.h'):
            h.update(path.name.encode() + b'\x00' + hashlib.sha256(path.read_bytes()).digest())
    return h.hexdigest()


def audit_objects(objects):
    listing = run(['objdump', '-d', '-M', 'intel', '--no-show-raw-insn', *objects]).decode()
    register = re.compile(r'\b(?:[xyz]mm\d+|mm[0-7]|st\([0-7]\)|st)\b', re.I)
    examined = 0
    for line in listing.splitlines():
        instruction = re.match(r'^\s*[0-9a-f]+:\s+(\S+)(.*)$', line)
        if instruction:
            examined += 1
            opcode, operands = instruction.groups()
            if register.search(operands.split('#')[0]) or opcode.startswith('f') or opcode in (
                    'ldmxcsr', 'stmxcsr', 'vzeroupper', 'vzeroall', 'emms'):
                raise AssertionError(f'unexpected instruction in restricted Falcon object: {line}')
    if not examined:
        raise AssertionError('empty disassembly')
    symbols = run(['nm', '-u', *objects]).decode()
    imports = sorted(set(re.findall(r'^\s+U (\S+)$', symbols, re.M)))
    soft_float = re.compile(r'^__(?:add|sub|mul|div|neg|extend|trunc|float|fix|eq|ne|lt|le|gt|ge|unord).*?(?:sf|df|xf|tf)')
    if any(soft_float.match(name) for name in imports):
        raise AssertionError(f'compiler floating-point runtime import: {imports}')
    return {'instruction_count': examined, 'object_imports': imports}


def builds(tmp, source):
    build = tmp / 'build'
    cc = shutil.which('gcc')
    if cc is None:
        raise RuntimeError('GCC required for -mgeneral-regs-only')
    # Exercise the exact Turn 1808 header boundary before building the library.
    probe = tmp / 'stdlib_probe.c'
    probe.write_text('#include <stdlib.h>\nint size_probe(void) { return sizeof(size_t); }\n')
    run([cc, '-std=gnu11', '-Os', '-mgeneral-regs-only', '-c', probe, '-o', tmp / 'probe.o'])
    run(['cmake', '-S', source, '-B', build, '-DCMAKE_C_COMPILER=' + cc,
         '-DCMAKE_BUILD_TYPE=Release', '-DCMAKE_EXPORT_COMPILE_COMMANDS=ON',
         '-DOQS_MINIMAL_BUILD=SIG_falcon_padded_512', '-DOQS_BUILD_ONLY_LIB=ON',
         '-DOQS_DIST_BUILD=ON', '-DOQS_USE_OPENSSL=OFF', '-DBUILD_SHARED_LIBS=OFF',
         '-DCMAKE_INTERPROCEDURAL_OPTIMIZATION=OFF'])
    run(['cmake', '--build', build, '--target', 'oqs', '--parallel', '6'])
    archive, = build.rglob('liboqs.a')
    clean = (source / CLEAN).resolve()
    rows = []
    for row in json.loads((build / 'compile_commands.json').read_text()):
        unit = (Path(row['directory']) / row['file']).resolve()
        if unit.parent == clean and unit.suffix == '.c':
            rows.append((unit, row))
    names = sorted(unit.name for unit, _ in rows)
    required = {'codec.c', 'fft.c', 'fpr.c', 'keygen.c', 'sign.c'}
    if not required.issubset(names) or len(set(names)) != len(names):
        raise AssertionError(f'incomplete or duplicate Falcon compile rows: {names}')
    driver = tmp / 'driver.c'
    driver.write_text(DRIVER)
    bins = {}
    audit = None
    for label, extra in [('ordinary', []), ('restricted', ['-mgeneral-regs-only'])]:
        dest = tmp / label
        dest.mkdir()
        objects = []
        for unit, row in rows:
            args = list(row['arguments']) if 'arguments' in row else shlex.split(row['command'])
            obj = dest / (unit.stem + '.o')
            args[args.index('-o') + 1] = str(obj)
            # Last optimization option wins. Both profiles use identical size optimization.
            run([*args, '-Os', '-fno-lto', *extra], cwd=row['directory'])
            objects.append(obj)
        if extra:
            audit = audit_objects(objects)
        exe = dest / 'fixture_signer'
        run([cc, '-std=c11', '-Os', '-I' + str(clean), '-I' + str(build / 'include'),
             driver, *objects, archive, '-pthread', '-lm', '-ldl', '-o', exe])
        bins[label] = exe
    return bins, names, audit, run([cc, '--version']).decode().splitlines()[0]


def fixture(index):
    prefix = f'Sitoshi/Falcon/public-codegen/v1/{index}/'.encode()
    streams = b''.join(hashlib.shake_256(prefix + domain).digest(4096)
                       for domain in (b'keygen', b'sign'))
    message = hashlib.sha256(prefix + b'payment').digest()
    return streams + message, message


def sample(exe, mode, data):
    header, payload = run([exe, str(mode)], input=data, timeout=30).split(b'\n', 1)
    pklen, sklen, siglen, krng, srng, key_ns, sign_ns = map(int, header.split())
    if len(payload) != pklen + sklen + siglen or min(pklen, sklen, siglen, key_ns, sign_ns) <= 0:
        raise AssertionError('bad fixture framing or timer')
    return (payload[:pklen], payload[pklen:pklen + sklen], payload[pklen + sklen:]), (krng, srng), key_ns, sign_ns


def main():
    if platform.machine().lower() not in ('x86_64', 'amd64'):
        raise RuntimeError('this GCC and disassembly gate targets x86-64 Linux')
    with tempfile.TemporaryDirectory(prefix='sitoshi_falcon_gpr_') as folder:
        tmp = Path(folder)
        source, origin = sources(tmp)
        bins, names, audit, compiler = builds(tmp, source)
        revision = subprocess.run(['git', '-C', source, 'rev-parse', 'HEAD'], capture_output=True)
        core = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {core})
        rows = []
        transcript = hashlib.sha256()
        with oqs.Signature(SCHEME) as verifier:
            for i in range(4):
                data, msg = fixture(i)
                changed = bytes([msg[0] ^ 1]) + msg[1:]
                reference = None
                for mode, mode_name in enumerate(MODES):
                    order = ('ordinary', 'restricted') if (i + mode) % 2 == 0 else ('restricted', 'ordinary')
                    for label in order:
                        material, consumption, key_ns, sign_ns = sample(bins[label], mode, data)
                        pk, sk, sig = material
                        if reference is None:
                            reference = material, consumption
                            transcript.update(pk + sig)
                        if reference != (material, consumption):
                            raise AssertionError(f'fixture mismatch: {i} {mode_name} {label}')
                        sizes = (len(pk), len(sk), len(sig))
                        expected = tuple(verifier.details[k] for k in ('length_public_key', 'length_secret_key', 'length_signature'))
                        if sizes != expected or not verifier.verify(msg, sig, pk) or verifier.verify(changed, sig, pk):
                            raise AssertionError(f'stock verification gate failed: {i} {mode_name} {label}')
                        rows.append({'fixture': i, 'rounding': mode_name, 'build': label,
                                     'key_cpu_ns': key_ns, 'sign_cpu_ns': sign_ns, 'rng_bytes': consumption})
        medians = {label: {field: statistics.median(r[field] for r in rows if r['build'] == label)
                            for field in ('key_cpu_ns', 'sign_cpu_ns')} for label in bins}
        print(json.dumps({'rows': rows}))
        print(json.dumps({'status': 'PASS', 'source_origin': origin,
                          'source_revision': revision.stdout.decode().strip() or None,
                          'clean_source_sha256': clean_digest(source), 'clean_units': names,
                          'gcc': compiler, 'profiles': ['-Os', '-Os -mgeneral-regs-only'],
                          'cpu': core, 'stock_liboqs': oqs.oqs_version(), 'checked_rows': len(rows),
                          'fixture_pk_sig_sha256': transcript.hexdigest(), 'restricted_object_audit': audit,
                          'median_thread_cpu_ns': medians,
                          'scope': 'Portable Falcon translation units on x86-64. SHAKE, libc, RNG and the driver are outside the register restriction. Timings cover public deterministic fixtures.'}, sort_keys=True))


if __name__ == '__main__':
    main()

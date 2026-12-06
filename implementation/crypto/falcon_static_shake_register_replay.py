"""Compare two builds of the portable padded Falcon signer on public test vectors.

Each shared object contains its own copy of the same static SHAKE provider. The
installed Python/liboqs verifier is a third consumer of the serialized results.
Deterministic entropy is confined to disposable keys inside this benchmark.
"""
import ctypes as ct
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


ROOT = Path('/workspace/sitoshi/tools/liboqs-r625-src')
CLEAN = ROOT / 'src/sig/falcon/pqclean_falcon-padded-512_clean'
UNITS = {'codec', 'common', 'fft', 'fpr', 'keygen', 'pqclean', 'rng', 'sign', 'vrfy'}
PROVIDER = {'OQS_SHA3_shake256_inc_' + suffix for suffix in
            ('init', 'absorb', 'finalize', 'squeeze', 'ctx_release')}
U8 = ct.c_uint8
PTR = ct.POINTER(U8)
SIZE = ct.c_size_t
TAPE_SIZE = 8192

BRIDGE = r'''#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <oqs/oqs.h>
#include "api.h"
#define F_(x) PQCLEAN_FALCONPADDED512_CLEAN_##x
#define API __attribute__((visibility("default")))
_Static_assert(F_(CRYPTO_PUBLICKEYBYTES) == 897, "public key buffer");
_Static_assert(F_(CRYPTO_SECRETKEYBYTES) == 1281, "secret key buffer");
_Static_assert(F_(CRYPTO_BYTES) == 666, "signature buffer");
static const uint8_t *tape;
static size_t left, used;
static void draw(uint8_t *dst, size_t n) {
    if (n > left) { fputs("Falcon fixture entropy exhausted\n", stderr); abort(); }
    memcpy(dst, tape + used, n);
    used += n;
    left -= n;
}
API void fixture_init(void) {
    OQS_init();
    OQS_randombytes_custom_algorithm(draw);
}
static void begin(const uint8_t *src, size_t n) { tape = src; left = n; used = 0; }
static void end(size_t *consumed) { *consumed = used; tape = NULL; left = 0; }
API int fixture_key(uint8_t *pk, uint8_t *sk, const uint8_t *src, size_t n,
                    size_t *consumed) {
    begin(src, n);
    int rc = F_(crypto_sign_keypair)(pk, sk);
    end(consumed);
    return rc;
}
API int fixture_sign(uint8_t *sig, size_t *siglen, const uint8_t *msg, size_t len,
                     const uint8_t *sk, const uint8_t *src, size_t n,
                     size_t *consumed, uint64_t *elapsed) {
    struct timespec a, b;
    begin(src, n);
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &a)) abort();
    int rc = F_(crypto_sign_signature)(sig, siglen, msg, len, sk);
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &b)) abort();
    end(consumed);
    *elapsed = (uint64_t)((int64_t)(b.tv_sec-a.tv_sec)*1000000000LL + b.tv_nsec-a.tv_nsec);
    return rc;
}
API int fixture_verify(const uint8_t *sig, size_t siglen, const uint8_t *msg,
                       size_t len, const uint8_t *pk) {
    return F_(crypto_sign_verify)(sig, siglen, msg, len, pk);
}
'''


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def output(args):
    return subprocess.check_output(args, text=True)


def check_disassembly(objects):
    # Match decoded instructions only. Exclude relocations, labels and comments.
    reg = re.compile(r'\b(?:[xyz]mm\d+|mm[0-7]|st(?:\([0-7]\))?|k[0-7]|tmm\d+)\b')
    implicit = re.compile(r'^(?:f[a-z0-9]+|wait|vzero(?:all|upper)|v?(?:ld|st)mxcsr|x(?:save|rstor)\w*)$')
    counts = {}
    for obj in objects:
        listing = output(['objdump', '-d', '-M', 'intel', '--no-show-raw-insn', obj])
        count = 0
        for line in listing.splitlines():
            ins = re.match(r'^\s*[0-9a-f]+:\s+([a-z][a-z0-9.]*)\b(.*)', line)
            if ins is None:
                continue
            count += 1
            mnemonic, operands = ins.groups()
            operands = operands.split('#')[0].split('<')[0]
            require(not reg.search(operands) and not implicit.fullmatch(mnemonic),
                    f'register audit: {obj.name}: {line.strip()}')
        require(count > 0, f'no instructions decoded from {obj.name}')
        counts[obj.name] = count
    return counts


def build(tmp):
    cfg = tmp / 'oqs'
    subprocess.run(['cmake', '-S', ROOT, '-B', cfg, '-DCMAKE_BUILD_TYPE=Release',
                    '-DBUILD_SHARED_LIBS=OFF', '-DCMAKE_POSITION_INDEPENDENT_CODE=ON',
                    '-DOQS_BUILD_ONLY_LIB=ON', '-DOQS_USE_OPENSSL=OFF',
                    '-DOQS_MINIMAL_BUILD=SIG_falcon_padded_512',
                    '-DCMAKE_EXPORT_COMPILE_COMMANDS=ON'], check=True)
    entries = {}
    for row in json.loads((cfg / 'compile_commands.json').read_text()):
        source = (Path(row['directory']) / row['file']).resolve()
        if source.parent == CLEAN.resolve() and source.stem in UNITS:
            require(source.stem not in entries, f'ambiguous compile entry: {source}')
            entries[source.stem] = row
    require(entries.keys() == UNITS, f'portable source entries found: {sorted(entries)}')
    subprocess.run(['cmake', '--build', cfg, '--target', 'oqs', '--parallel', '8'], check=True)
    archives = [p for p in cfg.rglob('liboqs.a') if p.is_file()]
    require(len(archives) == 1, f'expected one source-matched archive: {archives}')
    archive = archives[0]
    symbols = {line.split()[-1] for line in output(['nm', '-g', '--defined-only', archive]).splitlines() if line.split()}
    require(PROVIDER <= symbols, f'archive missing SHAKE symbols: {sorted(PROVIDER - symbols)}')
    bridge = tmp / 'bridge.c'
    bridge.write_text(BRIDGE)
    bridge_obj = tmp / 'bridge.o'
    subprocess.run(['cc', '-std=c11', '-Os', '-fPIC', '-I' + str(cfg / 'include'),
                    '-I' + str(CLEAN), '-c', bridge, '-o', bridge_obj], check=True)
    paths = []
    audit = {}
    for name in ('ordinary', 'general_regs'):
        dest = tmp / name
        dest.mkdir()
        objects = []
        for unit, row in sorted(entries.items()):
            args = list(row['arguments']) if 'arguments' in row else shlex.split(row['command'])
            obj = dest / (unit + '.o')
            args[args.index('-o') + 1] = str(obj)
            args += ['-Os', '-fPIC', '-fno-lto']
            if name == 'general_regs':
                args.append('-mgeneral-regs-only')
            subprocess.run(args, cwd=row['directory'], check=True)
            objects.append(obj)
        if name == 'general_regs':
            audit = check_disassembly(objects)
        lib = dest / 'signer.so'
        subprocess.run(['cc', '-shared', '-Wl,-Bsymbolic', '-Wl,-z,defs',
                        '-Wl,--exclude-libs,ALL', '-o', lib, bridge_obj, *objects,
                        archive, '-pthread', '-ldl', '-lm', '-lrt'], check=True)
        require('liboqs.so' not in output(['readelf', '-d', lib]), 'unexpected dynamic liboqs dependency')
        paths.append(lib)
    return paths, audit, hashlib.sha256(archive.read_bytes()).hexdigest()


def load(path):
    lib = ct.CDLL(str(path), mode=os.RTLD_LOCAL | os.RTLD_NOW)
    lib.fixture_init.argtypes = []
    lib.fixture_init.restype = None
    lib.fixture_key.argtypes = [PTR, PTR, PTR, SIZE, ct.POINTER(SIZE)]
    lib.fixture_sign.argtypes = [PTR, ct.POINTER(SIZE), PTR, SIZE, PTR, PTR, SIZE,
                                 ct.POINTER(SIZE), ct.POINTER(ct.c_uint64)]
    lib.fixture_verify.argtypes = [PTR, SIZE, PTR, SIZE, PTR]
    for fn in (lib.fixture_key, lib.fixture_sign, lib.fixture_verify):
        fn.restype = ct.c_int
    lib.fixture_init()
    return lib


def array(data):
    return (U8 * len(data)).from_buffer_copy(data)


def fixture(label, i, j, length):
    return hashlib.shake_256(b'Sitoshi/Falcon/static-replay/v1/' + label + bytes([i, j])).digest(length)


def keypair(lib, tape):
    pk, sk, used = (U8 * 897)(), (U8 * 1281)(), SIZE()
    rc = lib.fixture_key(pk, sk, tape, len(tape), ct.byref(used))
    require(rc == 0 and used.value > 0, 'key generation or RNG routing failed')
    return bytes(pk), bytes(sk), used.value


def sign(lib, sk, message, tape):
    sig, length, used, elapsed = (U8 * 666)(), SIZE(), SIZE(), ct.c_uint64()
    rc = lib.fixture_sign(sig, ct.byref(length), message, len(message), sk, tape,
                          len(tape), ct.byref(used), ct.byref(elapsed))
    require(rc == 0 and length.value == len(sig) and used.value and elapsed.value,
            'detached signature, entropy or timing gate failed')
    return bytes(sig), used.value, elapsed.value


def panel(libs, stock):
    times = [[], []]
    transcript = hashlib.sha256()
    for i in range(16):
        key_tape = array(fixture(b'key', i, 0, TAPE_SIZE))
        pair = [keypair(lib, key_tape) for lib in libs]
        require(pair[0] == pair[1], f'key or entropy mismatch at key {i}')
        public, secret, _ = pair[0]
        pk, sk = array(public), array(secret)
        transcript.update(public)
        for j in range(16):
            data = fixture(b'payment', i, j, 32)
            msg = array(data)
            changed = bytes([data[0] ^ 1]) + data[1:]
            bad = array(changed)
            tape = array(fixture(b'sign', i, j, TAPE_SIZE))
            result = [None, None]
            first = (i + j) % 2
            for k in (first, 1 - first):
                result[k] = sign(libs[k], sk, msg, tape)
            require(result[0][:2] == result[1][:2], f'signature or entropy mismatch at {i}/{j}')
            signature = result[0][0]
            sig = array(signature)
            for lib in libs:
                require(lib.fixture_verify(sig, len(sig), msg, len(msg), pk) == 0, 'portable verify failed')
                require(lib.fixture_verify(sig, len(sig), bad, len(bad), pk) != 0, 'portable accepted changed message')
            require(stock.verify(data, signature, public) and not stock.verify(changed, signature, public),
                    'installed liboqs interoperability gate failed')
            transcript.update(signature)
            for k in (0, 1):
                times[k].append(result[k][2])
    delta = [b - a for a, b in zip(*times)]
    return {'matched_pairs': len(delta), 'padded_signature_B': len(signature),
            'changed_messages_rejected_by_all_three': len(delta),
            'ordinary_median_thread_ns': statistics.median(times[0]),
            'general_regs_median_thread_ns': statistics.median(times[1]),
            'paired_median_general_minus_ordinary_ns': statistics.median(delta),
            'paired_median_time_ratio': statistics.median(b/a for a, b in zip(*times)),
            'public_keys_and_signatures_sha256': transcript.hexdigest()}


def main():
    require(platform.system() == 'Linux' and platform.machine() == 'x86_64', 'requires x86-64 Linux')
    with tempfile.TemporaryDirectory(prefix='falcon-static-replay-') as name:
        paths, audit, archive_hash = build(Path(name))
        core = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {core})
        import oqs
        with oqs.Signature('Falcon-padded-512') as stock:
            result = panel([load(path) for path in paths], stock)
        result.update(status='PASS', pinned_cpu=core, cc=output(['cc', '--version']).splitlines()[0],
                      archive_sha256=archive_hash, restricted_object_instruction_counts=audit,
                      register_audit_scope='nine portable Falcon objects; common provider, bridge and libc excluded')
        print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()

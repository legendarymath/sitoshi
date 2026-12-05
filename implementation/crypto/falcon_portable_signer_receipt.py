"""Reproduce the Turn 354 Falcon clean-backend build and exercise both signing directions.

Run on the Core Linux x86-64 pod with GCC, CMake, binutils, git and liboqs-python.
The instruction audit covers the selected Falcon objects. SHAKE, entropy, libc and
other linked support code are outside that audit. Timing covers the direct signing
call, including any support routines it invokes. All keys are ephemeral test keys.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import secrets
import shlex
import shutil
import statistics
import struct
import subprocess
import tempfile
import re


REMOTE = 'https://github.com/open-quantum-safe/liboqs.git'
TURN354_REV_SUFFIX = '4fedb5a191d9f5b1'
BACKEND = 'pqclean_falcon-padded-512_clean'
ALGORITHM = 'Falcon-padded-512'
KEY_BYTES, SIG_BYTES, MESSAGE_BYTES, TRIALS = 897, 666, 32, 16
# GCC's size optimization disables glibc's optional optimized extern inlines.
# Keep the general-register restriction and verify the actual header configuration.
FLAGS = ['-Os', '-mgeneral-regs-only', '-fno-tree-vectorize', '-fno-lto']


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def output(args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def checkout(directory):
    refs = output(['git', 'ls-remote', REMOTE])
    matches = {row.split()[0] for row in refs.splitlines()
               if row.split()[0].endswith(TURN354_REV_SUFFIX)}
    if len(matches) == 1:
        revision = matches.pop()
        subprocess.run(['git', 'init', '-q', str(directory)], check=True)
        subprocess.run(['git', 'fetch', '-q', '--depth=1', REMOTE, revision], cwd=directory, check=True)
    else:
        # A historical commit may no longer be the tip of an advertised ref.
        subprocess.run(['git', 'clone', '-q', '--filter=blob:none', '--no-checkout', REMOTE, str(directory)], check=True)
        history = output(['git', 'rev-list', '--all'], directory)
        matches = {oid for oid in history.splitlines() if oid.endswith(TURN354_REV_SUFFIX)}
        require(len(matches) == 1, 'cannot uniquely recover the Turn 354 revision')
        revision = matches.pop()
    subprocess.run(['git', 'checkout', '-q', '--detach', revision], cwd=directory, check=True)
    require(output(['git', 'rev-parse', 'HEAD'], directory) == revision, 'source revision mismatch')
    return revision


HEADER_PROBE = '''#include <stdlib.h>
#ifdef __USE_EXTERN_INLINES
#error optimized glibc extern inlines still enabled
#endif
#ifndef __GLIBC__
#error this regression check requires glibc
#endif
int main(void) { return EXIT_SUCCESS; }
'''

DRIVER = r'''#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "api.h"
#define F(name) PQCLEAN_FALCONPADDED512_CLEAN_ ## name
_Static_assert(F(CRYPTO_PUBLICKEYBYTES) == 897, "public key framing");
_Static_assert(F(CRYPTO_BYTES) == 666, "signature framing");
static int read_all(void *p, size_t n) { return fread(p, 1, n, stdin) == n; }
static int emit(const void *p, size_t n) { return fwrite(p, 1, n, stdout) == n; }
static int timestamp(uint64_t *out) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) return 0;
    *out = (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
    return 1;
}
int main(void) {
    uint8_t pk[F(CRYPTO_PUBLICKEYBYTES)], peer[sizeof(pk)], sk[F(CRYPTO_SECRETKEYBYTES)];
    uint8_t message[32], sig[F(CRYPTO_BYTES)];
    if (!read_all(peer, sizeof(peer)) || F(crypto_sign_keypair)(pk, sk) || !emit(pk, sizeof(pk))) return 1;
    for (int i = 0; i < TRIAL_COUNT; ++i) {
        if (!read_all(message, sizeof(message)) || !read_all(sig, sizeof(sig))) return 2;
        if (F(crypto_sign_verify)(sig, sizeof(sig), message, sizeof(message), peer)) return 3;
        message[0] ^= 1;
        if (!F(crypto_sign_verify)(sig, sizeof(sig), message, sizeof(message), peer)) return 4;
        message[0] ^= 1;
        size_t length = 0;
        uint64_t start, end;
        if (!timestamp(&start)) return 5;
        int rc = F(crypto_sign_signature)(sig, &length, message, sizeof(message), sk);
        if (!timestamp(&end) || rc || length != sizeof(sig) || end <= start) return 6;
        uint64_t elapsed = end - start;
        if (!emit(sig, length) || !emit(&elapsed, sizeof(elapsed))) return 7;
    }
    if (fgetc(stdin) != EOF || ferror(stdin) || fflush(stdout)) return 8;
    return 0;
}
'''


def audit_object(path):
    dump = output(['objdump', '-d', '-M', 'intel', '--no-show-raw-insn', str(path)])
    instructions = re.findall(r'^\s*[0-9a-f]+:\s+(\S+)([^\n]*)', dump, re.MULTILINE)
    require(instructions, f'no disassembled instructions in {path.name}')
    registers = re.compile(r'\b(?:[xyz]mm\d+|mm[0-7]|st(?:\([0-7]\))?|k[0-7]|tmm\d+|mxcsr)\b', re.I)
    for mnemonic, rest in instructions:
        operands = rest.split('#', 1)[0].split('<', 1)[0]
        forbidden = (mnemonic.startswith(('f', 'v', 'xsave', 'xrstor')) or
                     mnemonic in {'emms', 'ldmxcsr', 'stmxcsr', 'wait'} or registers.search(operands))
        require(not forbidden, f'{path.name}: unexpected instruction {mnemonic}{rest}')
    return {'instructions': len(instructions), 'object_sha256': hashlib.sha256(path.read_bytes()).hexdigest()}


def build(root):
    gcc = shutil.which('gcc')
    require(gcc, 'missing GCC')
    probe = root / 'header.c'
    probe.write_text(HEADER_PROBE)
    subprocess.run([gcc, '-std=gnu11', *FLAGS, str(probe), '-o', str(root / 'header')], check=True)
    subprocess.run([str(root / 'header')], check=True)
    src, build_dir = root / 'liboqs', root / 'build'
    revision = checkout(src)
    backend = src / 'src' / 'sig' / 'falcon' / BACKEND
    subprocess.run(['cmake', '-S', str(src), '-B', str(build_dir), '-DCMAKE_C_COMPILER=' + gcc,
                    '-DCMAKE_BUILD_TYPE=Release', '-DCMAKE_EXPORT_COMPILE_COMMANDS=ON',
                    '-DBUILD_SHARED_LIBS=OFF', '-DOQS_BUILD_ONLY_LIB=ON', '-DOQS_USE_OPENSSL=OFF',
                    '-DOQS_MINIMAL_BUILD=SIG_falcon_padded_512'], check=True, stdout=subprocess.DEVNULL)
    entries = json.loads((build_dir / 'compile_commands.json').read_text())
    objects, manifest = [], {}
    for entry in entries:
        cwd = Path(entry['directory'])
        source = (cwd / entry['file']).resolve()
        if source.parent != backend or source.suffix != '.c':
            continue
        require(source.name not in manifest, f'duplicate compile entry for {source.name}')
        args = list(entry['arguments']) if 'arguments' in entry else shlex.split(entry['command'])
        obj = root / (source.name + '.o')
        args[args.index('-o') + 1] = str(obj)
        subprocess.run(args + FLAGS, cwd=cwd, check=True)
        manifest[source.name] = audit_object(obj)
        objects.append(str(obj))
    expected = {item.name for item in backend.glob('*.c')}
    require({'sign.c', 'keygen.c', 'fft.c', 'fpr.c'} <= expected, 'incomplete Falcon source tree')
    require(set(manifest) == expected, f'clean backend coverage differs: {set(manifest) ^ expected}')
    # Supply the audited objects explicitly. The archive resolves their common
    # support dependencies. The driver calls the clean entry points directly.
    subprocess.run(['cmake', '--build', str(build_dir), '--target', 'oqs', '--parallel', '8'],
                   check=True, stdout=subprocess.DEVNULL)
    archives = list(build_dir.rglob('liboqs.a'))
    require(len(archives) == 1, 'expected exactly one liboqs static archive')
    driver, exe = root / 'trial.c', root / 'trial'
    driver.write_text(DRIVER)
    subprocess.run([gcc, '-std=c11', '-O2', f'-DTRIAL_COUNT={TRIALS}', '-I', str(backend), str(driver),
                    *objects, str(archives[0]), '-lm', '-lpthread', '-ldl', '-o', str(exe)], check=True)
    return exe, {'liboqs_commit': revision, 'gcc': output([gcc, '--version']).splitlines()[0],
                 'backend_flags_appended': FLAGS, 'glibc_header_probe': 'pass', 'audited_objects': manifest}


def trial(exe):
    import oqs
    messages = [secrets.token_bytes(MESSAGE_BYTES) for _ in range(TRIALS)]
    require(len(set(messages)) == TRIALS, 'duplicate challenge')
    with oqs.Signature(ALGORITHM) as provider:
        key = provider.generate_keypair()
        require(len(key) == KEY_BYTES, 'installed provider public key framing')
        request = bytearray(key)
        for message in messages:
            signature = provider.sign(message)
            require(len(signature) == SIG_BYTES, 'installed provider signature framing')
            request.extend(message + signature)
        response = subprocess.check_output([str(exe)], input=bytes(request))
        stride = SIG_BYTES + 8
        require(len(response) == KEY_BYTES + TRIALS * stride, 'portable response framing')
        portable_key = response[:KEY_BYTES]
        require(portable_key != key, 'expected independently generated keys')
        times_ns = []
        for index, message in enumerate(messages):
            offset = KEY_BYTES + index * stride
            signature = response[offset:offset + SIG_BYTES]
            require(provider.verify(message, signature, portable_key), f'provider rejected portable signature {index}')
            changed = bytes([message[0] ^ 1]) + message[1:]
            require(not provider.verify(changed, signature, portable_key), f'provider accepted changed message {index}')
            times_ns.append(struct.unpack_from('<Q', response, offset + SIG_BYTES)[0])
    return {'installed_provider': ALGORITHM, 'installed_liboqs_version': oqs.oqs_version(),
            'provider_sign_portable_verify': TRIALS, 'portable_sign_provider_verify': TRIALS,
            'changed_message_rejections_each_direction': TRIALS, 'signature_bytes': SIG_BYTES,
            'portable_host_sign_ns': times_ns, 'portable_host_median_us': statistics.median(times_ns) / 1000,
            'physical_wallet_trials': 0}


def main():
    require(platform.system() == 'Linux' and platform.machine() == 'x86_64', 'requires Linux x86-64')
    with tempfile.TemporaryDirectory(prefix='sitoshi-falcon-portable-') as temp:
        exe, build_receipt = build(Path(temp).resolve())
        measurements = trial(exe)
    print(json.dumps({'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'architecture': platform.machine(), 'build': build_receipt, 'trial': measurements,
                      'instruction_scope': 'Falcon clean backend objects only'}, sort_keys=True))


if __name__ == '__main__':
    main()

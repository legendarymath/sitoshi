"""Measure Falcon-padded-512 signing under the host's four C rounding modes.

Every key and random tape in this experiment is public test material. Each
measurement runs in a fresh process. All verification runs at round-to-nearest.
Equal signatures on these fixtures do not establish a sampler distribution,
constant-time execution, FN-DSA interoperability, or physical-device behavior.
"""

import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import subprocess
import tempfile


MODES = ('nearest', 'downward', 'upward', 'toward_zero')
TAPE_BYTES = 8192

WORKER = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <oqs/rand.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FENV_ACCESS ON

static const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static uint8_t tape[2][8192];
static size_t used[2];
static unsigned phase;

static void fixture_random(uint8_t *out, size_t size) {
    if (size > sizeof(tape[phase]) - used[phase]) _Exit(70);
    memcpy(out, tape[phase] + used[phase], size);
    used[phase] += size;
}

static int mode_index(void) {
    int value = fegetround();
    for (int i = 0; i < 4; ++i) if (modes[i] == value) return i;
    return -1;
}

static uint64_t now_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) _Exit(71);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static void hex_line(const uint8_t *bytes, size_t size) {
    for (size_t i = 0; i < size; ++i) printf("%02x", (unsigned)bytes[i]);
    putchar('\n');
}

int main(int argc, char **argv) {
    if (argc != 3) return 64;
    int desired = atoi(argv[1]), guard = atoi(argv[2]);
    if (desired < 0 || desired > 3 || guard < 0 || guard > 1) return 64;
    if (fread(tape, 1, sizeof(tape), stdin) != sizeof(tape)) return 65;
    OQS_init();
    OQS_SIG *s = OQS_SIG_new("Falcon-padded-512");
    if (!s || s->length_public_key != 897 || s->length_signature != 666) return 66;
    uint8_t *pk = malloc(s->length_public_key), *sk = malloc(s->length_secret_key);
    uint8_t *sig = calloc(s->length_signature, 1);
    if (!pk || !sk || !sig) return 67;
    OQS_randombytes_custom_algorithm(fixture_random);
    if (fesetround(FE_TONEAREST) || OQS_SIG_keypair(s, pk, sk) != OQS_SUCCESS || !used[0]) return 68;
    phase = 1;
    if (fesetround(modes[desired]) || mode_index() != desired) return 69;
    fenv_t caller;
    if (guard && (fegetenv(&caller) || fesetround(FE_TONEAREST))) return 69;
    int entry = mode_index();
    uint8_t message[32] = {0x53, 0x49, 0x54};
    size_t sig_len = 0;
    fputs("sign-ready\n", stderr);
    fflush(stderr);
    uint64_t start = now_ns();
    int sign_rc = OQS_SIG_sign(s, sig, &sig_len, message, sizeof(message), sk);
    uint64_t elapsed = now_ns() - start;
    int provider_return = mode_index();
    if (guard && fesetenv(&caller)) return 69;
    int caller_return = mode_index();
    if (fesetround(FE_TONEAREST) || mode_index() != 0) return 69;
    if (sign_rc != OQS_SUCCESS) sig_len = 0;
    if (sig_len > s->length_signature) return 72;
    int verified = 0, changed_rejected = 0;
    if (sign_rc == OQS_SUCCESS && sig_len == 666) {
        verified = OQS_SIG_verify(s, message, sizeof(message), sig, sig_len, pk) == OQS_SUCCESS;
        message[31] ^= 1;
        if (fesetround(FE_TONEAREST)) return 69;
        changed_rejected = OQS_SIG_verify(s, message, sizeof(message), sig, sig_len, pk) != OQS_SUCCESS;
    }
    puts(OQS_version());
    printf("%d %d %d %d %d %d %zu %zu %llu\n", entry, provider_return,
           caller_return, sign_rc, verified, changed_rejected, used[0], used[1],
           (unsigned long long)elapsed);
    hex_line(pk, s->length_public_key);
    hex_line(sig, sig_len);
    OQS_MEM_secure_free(sk, s->length_secret_key);
    free(pk);
    free(sig);
    OQS_SIG_free(s);
    OQS_destroy();
    return 0;
}
'''


def build(directory):
    source = directory / 'worker.c'
    binary = directory / 'worker'
    source.write_text(WORKER, encoding='ascii')
    flags = ['-I/usr/local/include', '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs']
    if shutil.which('pkg-config'):
        result = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if result.returncode == 0:
            flags = shlex.split(result.stdout)
    command = [
        'cc', '-std=c11', '-O2', '-frounding-math', '-fno-fast-math',
        str(source), '-o', str(binary), *flags, '-lm', '-pthread',
    ]
    subprocess.run(command, check=True, timeout=25)
    return binary


def fixture_tapes(index):
    def stream(label):
        domain = f'Sitoshi/public-test/Falcon-rounding/v1/{index}/{label}'.encode('ascii')
        return hashlib.shake_256(domain).digest(TAPE_BYTES)
    return stream('keygen') + stream('sign')


def measure(binary, index, mode, guard):
    row = {'fixture': index, 'requested_mode': MODES[mode], 'path': 'scoped' if guard else 'direct'}
    env = os.environ.copy()
    env['LD_LIBRARY_PATH'] = os.pathsep.join(filter(None, ['/usr/local/lib', env.get('LD_LIBRARY_PATH')]))
    args = [str(binary), str(mode), str(int(guard))]
    try:
        run = subprocess.run(args, input=fixture_tapes(index), capture_output=True, timeout=5, env=env)
    except subprocess.TimeoutExpired as error:
        if b'sign-ready' not in (error.stderr or b''):
            raise RuntimeError(f'Fixture setup timed out: {row}') from error
        return dict(row, outcome='timeout_after_sign_entry', timeout_seconds=5), None, None
    if run.returncode:
        if run.returncode < 0 and b'sign-ready' in run.stderr:
            return dict(row, outcome='worker_signal_after_sign_entry', signal=-run.returncode), None, None
        raise RuntimeError(f'Worker failure {run.returncode} for {row}: {run.stderr.decode(errors="replace")}')
    version, fields, pk_hex, sig_hex = run.stdout.decode('ascii').splitlines()
    entry, provider_return, caller_return, rc, verified, changed_rejected, key_rng, sig_rng, sign_ns = map(int, fields.split())
    pk, signature = bytes.fromhex(pk_hex), bytes.fromhex(sig_hex)
    if len(pk) != 897 or key_rng <= 0 or entry != (0 if guard else mode):
        raise ValueError(f'Invalid experimental setup: {row}')
    row.update(outcome='completed', liboqs=version, provider_entry_mode=entry,
               provider_return_mode=provider_return, caller_return_mode=caller_return,
               caller_mode_preserved=caller_return == mode, sign_rc=rc,
               verifies_at_nearest=bool(verified), changed_message_rejected=bool(changed_rejected),
               keygen_rng_bytes=key_rng, sign_rng_bytes=sig_rng, sign_ns=sign_ns,
               public_key_sha256=hashlib.sha256(pk).hexdigest(), signature_bytes=len(signature),
               signature_sha256=hashlib.sha256(signature).hexdigest() if signature else None)
    return row, pk, signature


def main():
    rows = []
    with tempfile.TemporaryDirectory(prefix='sitoshi-falcon-rounding-') as location:
        binary = build(Path(location))
        for index in range(2):
            baseline_pk = baseline_signature = None
            for mode in range(len(MODES)):
                for guard in (False, True):
                    row, pk, signature = measure(binary, index, mode, guard)
                    if mode == 0 and not guard:
                        if not (row.get('verifies_at_nearest') and row['changed_message_rejected'] and row['sign_rng_bytes'] > 0):
                            raise RuntimeError(f'Nearest-mode control failed: {row}')
                        baseline_pk, baseline_signature = pk, signature
                    if pk is not None:
                        if pk != baseline_pk:
                            raise RuntimeError('Public test key changed across paired runs')
                        row['identical_to_nearest_signature'] = signature == baseline_signature
                    rows.append(row)
    print(json.dumps({'host_arch': platform.machine(), 'provider': 'Falcon-padded-512',
                      'round_mode_indices': list(MODES), 'rows': rows}, sort_keys=True))


if __name__ == '__main__':
    main()

"""Check whether identical keygen entropy restores an enrolled Falcon payment key across backends.

All inputs are deterministic public test fixtures. Run from the repository root on the Core pod.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile


SOURCE = Path('/workspace/sitoshi/tools/liboqs-r625-src')
BACKENDS = ('clean', 'avx2')
SLOTS = 8
TAPE_BYTES = 4096
PK_BYTES, SK_BYTES, SIG_BYTES = 897, 1281, 666

DRIVER = r'''
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <oqs/oqs.h>
#include "pqclean_falcon-padded-512_clean/api.h"
#include "pqclean_falcon-padded-512_avx2/api.h"

#define CLEAN(s) PQCLEAN_FALCONPADDED512_CLEAN_ ## s
#define AVX(s) PQCLEAN_FALCONPADDED512_AVX2_ ## s
#define CAP 4096
_Static_assert(CLEAN(CRYPTO_PUBLICKEYBYTES) == 897 && AVX(CRYPTO_PUBLICKEYBYTES) == 897, "pk framing");
_Static_assert(CLEAN(CRYPTO_SECRETKEYBYTES) == 1281 && AVX(CRYPTO_SECRETKEYBYTES) == 1281, "sk framing");
_Static_assert(CLEAN(CRYPTO_BYTES) == 666 && AVX(CRYPTO_BYTES) == 666, "sig framing");

static uint8_t tape[CAP];
static size_t used;

static void read_exact(uint8_t *out, size_t len) {
    if (fread(out, 1, len, stdin) != len) exit(20);
}
static void end_input(void) {
    if (fgetc(stdin) != EOF || ferror(stdin)) exit(21);
}
static void test_random(uint8_t *out, size_t len) {
    if (len > CAP - used) exit(22);
    memcpy(out, tape + used, len);
    used += len;
}
static void load_tape(void) {
    read_exact(tape, CAP);
    used = 0;
}
static int emit_key_and_payment(int avx) {
    uint8_t pk[897], sk[1281], sig[666], msg[32];
    size_t sig_len = 0;
    OQS_randombytes_custom_algorithm(test_random);
    load_tape();
    int rc = avx ? AVX(crypto_sign_keypair)(pk, sk) : CLEAN(crypto_sign_keypair)(pk, sk);
    if (rc || !used || fegetround() != FE_TONEAREST) return 23;
    size_t key_entropy_bytes = used;
    load_tape();
    read_exact(msg, sizeof msg);
    end_input();
    rc = avx ? AVX(crypto_sign_signature)(sig, &sig_len, msg, sizeof msg, sk)
             : CLEAN(crypto_sign_signature)(sig, &sig_len, msg, sizeof msg, sk);
    if (rc || sig_len != sizeof sig || !used || fegetround() != FE_TONEAREST) return 24;
    printf("%zu %zu\n", key_entropy_bytes, used);
    if (fwrite(pk, 1, sizeof pk, stdout) != sizeof pk ||
        fwrite(sk, 1, sizeof sk, stdout) != sizeof sk ||
        fwrite(sig, 1, sizeof sig, stdout) != sizeof sig) return 25;
    return fflush(stdout) ? 26 : 0;
}
static int verify_pair(void) {
    uint8_t pk[897], msg[32], sig[666];
    read_exact(pk, sizeof pk);
    read_exact(msg, sizeof msg);
    read_exact(sig, sizeof sig);
    end_input();
    int clean = CLEAN(crypto_sign_verify)(sig, sizeof sig, msg, sizeof msg, pk);
    int avx = AVX(crypto_sign_verify)(sig, sizeof sig, msg, sizeof msg, pk);
    printf("%d %d\n", clean == 0, avx == 0);
    return 0;
}
int main(int argc, char **argv) {
    if (!__builtin_cpu_supports("avx2") || !__builtin_cpu_supports("fma")) return 27;
    if (fesetround(FE_TONEAREST) || fegetround() != FE_TONEAREST) return 28;
    OQS_init();
    if (argc == 2 && !strcmp(argv[1], "verify")) return verify_pair();
    if (argc == 2 && !strcmp(argv[1], "clean")) return emit_key_and_payment(0);
    if (argc == 2 && !strcmp(argv[1], "avx2")) return emit_key_and_payment(1);
    return 29;
}
'''


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def build(tmp):
    build_dir = tmp / 'build'
    subprocess.run(['cmake', '-S', str(SOURCE), '-B', str(build_dir),
                    '-DCMAKE_BUILD_TYPE=Release', '-DOQS_BUILD_ONLY_LIB=ON',
                    '-DOQS_DIST_BUILD=ON', '-DBUILD_SHARED_LIBS=OFF',
                    '-DOQS_USE_OPENSSL=OFF', '-DOQS_MINIMAL_BUILD=SIG_falcon_padded_512'], check=True)
    subprocess.run(['cmake', '--build', str(build_dir), '--target', 'oqs', '--parallel', '6'], check=True)
    libs = list(build_dir.rglob('liboqs.a'))
    require(len(libs) == 1, f'Expected one fresh static archive, found {libs}')
    source_file = tmp / 'driver.c'
    source_file.write_text(DRIVER, encoding='utf-8')
    exe = tmp / 'driver'
    subprocess.run(['cc', '-std=gnu11', '-O2', str(source_file), '-o', str(exe),
                    '-I', str(build_dir / 'include'), '-I', str(SOURCE / 'src/sig/falcon'),
                    str(libs[0]), '-lm', '-pthread', '-ldl'], check=True)
    return exe, libs[0]


def fixture(label, slot, length):
    domain = b'Sitoshi/Falcon/backend-restore/v1\x00' + label.encode('ascii') + b'\x00'
    return hashlib.shake_256(domain + slot.to_bytes(4, 'big')).digest(length)


def emit(exe, backend, slot, phase):
    msg = fixture('payment/' + phase, slot, 32)
    data = fixture('keygen', slot, TAPE_BYTES) + fixture('sign/' + phase, slot, TAPE_BYTES) + msg
    raw = subprocess.run([str(exe), backend], input=data, stdout=subprocess.PIPE,
                         check=True, timeout=30).stdout
    header, sep, payload = raw.partition(b'\n')
    require(sep and len(payload) == PK_BYTES + SK_BYTES + SIG_BYTES, 'Unexpected native fixture framing')
    key_rng, sign_rng = map(int, header.split())
    return {'pk': payload[:PK_BYTES], 'sk': payload[PK_BYTES:PK_BYTES + SK_BYTES],
            'sig': payload[-SIG_BYTES:], 'msg': msg, 'key_rng': key_rng, 'sign_rng': sign_rng}


def acceptance(exe, pk, msg, sig):
    raw = subprocess.run([str(exe), 'verify'], input=pk + msg + sig, stdout=subprocess.PIPE,
                         check=True, timeout=10).stdout.split()
    require(len(raw) == 2 and all(x in (b'0', b'1') for x in raw), 'Invalid verifier response')
    return tuple(x == b'1' for x in raw)


def measure(exe):
    enroll = {(slot, b): emit(exe, b, slot, 'enroll') for slot in range(SLOTS) for b in BACKENDS}
    for b in BACKENDS:
        require(len({enroll[s, b]['pk'] for s in range(SLOTS)}) == SLOTS, f'{b} enrollment collision')
    rows = []
    for slot in range(SLOTS):
        row = {'slot': slot, 'restore': {}}
        for backend, other in (('clean', 'avx2'), ('avx2', 'clean')):
            original = enroll[slot, backend]
            peer = enroll[slot, other]
            restored = emit(exe, backend, slot, 'restore')
            require(all(original[k] == restored[k] for k in ('pk', 'sk', 'key_rng')),
                    f'{backend} same-backend key replay failed at slot {slot}')
            require(original['msg'] != restored['msg'], 'Enrollment and restore digests collide')
            for sample in (original, restored):
                require(acceptance(exe, original['pk'], sample['msg'], sample['sig']) == (True, True),
                        f'{backend} payment failed verification at slot {slot}')
            msg, sig = restored['msg'], restored['sig']
            changed = bytes([msg[0] ^ 1]) + msg[1:]
            require(acceptance(exe, original['pk'], changed, sig) == (False, False), 'Changed payment accepted')
            unrelated = enroll[(slot + 1) % SLOTS, backend]['pk']
            require(acceptance(exe, unrelated, msg, sig) == (False, False), 'Unrelated enrollment accepted')
            pk_exact = restored['pk'] == peer['pk']
            cross = acceptance(exe, peer['pk'], msg, sig)
            require(cross == (pk_exact, pk_exact), f'Cross-enrollment payment disagrees with key comparison at {slot}')
            row['restore'][backend] = {'same_backend_exact': True, 'enrollment_backend_compared': other,
                'cross_pk_exact': pk_exact, 'cross_sk_exact': restored['sk'] == peer['sk'],
                'cross_payment_accepted_by_both': all(cross), 'key_rng_bytes': restored['key_rng'],
                'sign_rng_bytes': restored['sign_rng'], 'public_key_sha256': hashlib.sha256(restored['pk']).hexdigest()}
        rows.append(row)
    return rows


def main():
    require(platform.machine().lower() in ('x86_64', 'amd64'), 'This comparison requires physical x86 AVX2 execution')
    if hasattr(os, 'sched_getaffinity'):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    with tempfile.TemporaryDirectory(prefix='falcon-enrolled-backends-') as work:
        exe, lib = build(Path(work))
        rows = measure(exe)
        visits = [r for row in rows for r in row['restore'].values()]
        public = sum(r['cross_pk_exact'] for r in visits)
        exact = sum(r['cross_pk_exact'] and r['cross_sk_exact'] for r in visits)
        payable = sum(r['cross_payment_accepted_by_both'] for r in visits)
        print(json.dumps({'status': 'MEASURED', 'slots': SLOTS, 'directed_cross_restores': len(visits),
            'public_key_matches': public, 'both_key_strings_match': exact, 'cross_enrollment_payments': payable,
            'keygen_replay': 'identical public test tapes, FE_TONEAREST, fresh process per invocation',
            'archive_sha256': hashlib.sha256(lib.read_bytes()).hexdigest(),
            'driver_sha256': hashlib.sha256(exe.read_bytes()).hexdigest(),
            'cc': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
            'scope': 'Direct PQClean clean and AVX2 symbols from one liboqs source tree on one host. This measures raw entropy replay. Firmware seed derivation, device leakage and physical-wallet behavior require separate evidence.',
            'rows': rows}, sort_keys=True))


if __name__ == '__main__':
    main()

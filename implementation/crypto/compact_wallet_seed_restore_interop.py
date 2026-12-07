"""Replay compact wallet backups using stock liboqs in separate processes.

All roots, keys and messages in this experiment are PUBLIC TEST FIXTURES.
Recipe v1 identifies a SHAKE256 byte stream, not a standardized MAYO or
SQIsign seed API. A provider may consume the stream differently after an
upgrade. Public-key fingerprints are part of the interoperability result.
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


SUITES = ('MAYO-1', 'SQIsign-p324-3', 'ML-DSA-44')
RECIPE = b'Sitoshi/test-only/wallet-keygen/v1\x00'
TAPE_LIMIT = 1 << 20
ROOTS = tuple(hashlib.sha256(f'Sitoshi public restore fixture {i}'.encode()).digest() for i in range(2))
INDICES = (0, 0x01020304)


WORKER = r'''#include <oqs/oqs.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static size_t entropy_bytes;
static size_t entropy_calls;

static void fail(const char *message) {
    fprintf(stderr, "%s\n", message);
    exit(2);
}

static void read_exact(uint8_t *dst, size_t count) {
    if (count && fread(dst, 1, count, stdin) != count) fail("short worker input");
}

/* Installed only in a dedicated, single-purpose test keygen process. */
static void tape_random(uint8_t *dst, size_t count) {
    read_exact(dst, count);
    entropy_bytes += count;
    ++entropy_calls;
}

static uint8_t *buffer(size_t count) {
    uint8_t *ptr = calloc(count ? count : 1, 1);
    if (!ptr) fail("allocation failed");
    return ptr;
}

static void hex_line(const uint8_t *ptr, size_t count) {
    for (size_t i = 0; i < count; ++i) printf("%02x", (unsigned)ptr[i]);
    putchar('\n');
}

int main(int argc, char **argv) {
    if (argc != 3) fail("usage: worker operation suite");
    OQS_init();
    OQS_SIG *scheme = OQS_SIG_new(argv[2]);
    if (!scheme) fail("required signature method unavailable");
    const char *op = argv[1];
    const size_t p = scheme->length_public_key;
    const size_t s = scheme->length_secret_key;
    const size_t z = scheme->length_signature;
    uint8_t *pk = buffer(p), *sk = buffer(s), *sig = buffer(z);
    uint8_t message[32];
    size_t siglen = 0;
    read_exact(message, sizeof message);
    if (!strcmp(op, "info")) {
        printf("%s\n%s\n%zu %zu %zu\n", OQS_version(), scheme->alg_version, p, s, z);
    } else if (!strcmp(op, "verify")) {
        read_exact(pk, p);
        siglen = fread(sig, 1, z, stdin);
        if (!siglen || ferror(stdin) || fgetc(stdin) != EOF) fail("invalid signature framing");
        puts(OQS_SIG_verify(scheme, message, sizeof message, sig, siglen, pk) == OQS_SUCCESS ? "valid" : "invalid");
    } else {
        int enrollment = !strcmp(op, "enroll");
        int derive = enrollment || !strcmp(op, "derive");
        if (derive) {
            OQS_randombytes_custom_algorithm(tape_random);
            if (OQS_SIG_keypair(scheme, pk, sk) != OQS_SUCCESS) fail("keypair failed");
            if (!entropy_bytes) fail("provider did not use the supplied entropy stream");
            if (OQS_randombytes_switch_algorithm("system") != OQS_SUCCESS) fail("failed to restore system randomness");
        } else if (!strcmp(op, "import")) {
            read_exact(sk, s);
            if (fgetc(stdin) != EOF) fail("trailing secret-key input");
        } else fail("unknown operation");
        size_t before = entropy_calls;
        if (OQS_SIG_sign(scheme, sig, &siglen, message, sizeof message, sk) != OQS_SUCCESS) fail("sign failed");
        if (!siglen || siglen > z || before != entropy_calls) fail("signature length or RNG isolation failure");
        printf("%zu %zu\n", entropy_bytes, entropy_calls);
        hex_line(pk, derive ? p : 0);
        hex_line(sk, enrollment ? s : 0);
        hex_line(sig, siglen);
    }
    OQS_MEM_secure_free(sk, s);
    free(pk);
    free(sig);
    OQS_SIG_free(scheme);
    OQS_destroy();
    return 0;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def tape(suite, root, index):
    label = suite.encode('ascii')
    header = RECIPE + bytes([len(label)]) + label + root + index.to_bytes(4, 'big')
    return hashlib.shake_256(header).digest(TAPE_LIMIT)


def payment(label):
    return hashlib.sha256(b'Sitoshi/public-test-payment/' + label.encode()).digest()


def run_worker(binary, op, suite, message, payload=b''):
    result = subprocess.run([str(binary), op, suite], input=message + payload,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180)
    require(result.returncode == 0, f'{suite}/{op} exited {result.returncode}: ' + result.stderr.decode(errors='replace')[-400:])
    return result.stdout.decode('ascii').splitlines()


def sign(binary, op, suite, message, payload):
    lines = run_worker(binary, op, suite, message, payload)
    require(len(lines) == 4, f'{suite}/{op}: invalid output framing')
    used, calls = map(int, lines[0].split())
    return used, calls, *(bytes.fromhex(line) for line in lines[1:])


def verify(binary, suite, public_key, message, signature):
    reply = run_worker(binary, 'verify', suite, message, public_key + signature)
    require(reply in (['valid'], ['invalid']), 'unknown verification result')
    return reply == ['valid']


def audit_suite(binary, suite):
    version, algorithm_version, sizes = run_worker(binary, 'info', suite, bytes(32))
    pk_size, sk_size, max_sig_size = map(int, sizes.split())
    rows = []
    enrolled = {}
    for root_id, root in enumerate(ROOTS):
        for index in INDICES:
            fixture = f'{root_id}/{index}'
            first = payment('enroll/' + fixture)
            second = payment('after-restore/' + fixture)
            stream = tape(suite, root, index)
            used, calls, pk, sk, first_sig = sign(binary, 'enroll', suite, first, stream)
            require(len(pk) == pk_size and len(sk) == sk_size, 'invalid enrollment sizes')
            require(verify(binary, suite, pk, first, first_sig), 'invalid enrollment signature')
            require(not verify(binary, suite, pk, second, first_sig), 'enrollment signature accepted a changed digest')
            imported = sign(binary, 'import', suite, second, sk)
            require(imported[:4] == (0, 0, b'', b''), 'import path unexpectedly generated key material')
            require(verify(binary, suite, pk, second, imported[4]), 'serialized backup failed to authorize the new digest')
            require(not verify(binary, suite, pk, first, imported[4]), 'import signature accepted a changed digest')
            other_used, other_calls, rebuilt, unused_sk, restored_sig = sign(binary, 'derive', suite, second, stream)
            require(not unused_sk, 'restore worker exported secret material')
            require(verify(binary, suite, rebuilt, second, restored_sig), 'restore worker produced an invalid signature')
            matches = rebuilt == pk
            authorized = verify(binary, suite, pk, second, restored_sig)
            require(authorized == matches, 'descriptor comparison and independent authorization disagree')
            require(not verify(binary, suite, pk, first, restored_sig), 'restored signature accepted a changed digest')
            enrolled[(root_id, index)] = (pk, second, imported[4])
            rows.append({'root_fixture': root_id, 'account_index': index,
                         'public_key_sha256': hashlib.sha256(pk).hexdigest(),
                         'restored_public_key_sha256': hashlib.sha256(rebuilt).hexdigest(),
                         'enroll_and_restore_entropy_bytes': [used, other_used],
                         'enroll_and_restore_rng_calls': [calls, other_calls],
                         'actual_signature_bytes_enroll_import_derive': [len(first_sig), len(imported[4]), len(restored_sig)],
                         'native_backup_authorized': True, 'root_backup_authorized': authorized})
    for (root_id, index), (pk, message, signature) in enrolled.items():
        others = (enrolled[(1 - root_id, index)][0], enrolled[(root_id, INDICES[1] if index == INDICES[0] else INDICES[0])][0])
        for wrong_pk in others:
            require(pk != wrong_pk and not verify(binary, suite, wrong_pk, message, signature), 'wallet namespace control failed')
    return {'suite': suite, 'liboqs': version, 'algorithm_version': algorithm_version,
            'public_key_bytes': pk_size, 'native_secret_backup_bytes': sk_size,
            'signature_capacity_bytes': max_sig_size, 'rows': rows,
            'same_build_root_recovery': all(row['root_backup_authorized'] for row in rows)}


def main():
    compiler = shlex.split(os.environ.get('CC', 'cc'))
    flags = ['-I/usr/local/include', '-L/usr/local/lib', '-loqs', '-lcrypto', '-pthread']
    if shutil.which('pkg-config'):
        pkg = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if pkg.returncode == 0:
            flags = shlex.split(pkg.stdout) + ['-pthread']
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / 'restore.c'
        binary = Path(directory) / 'restore'
        source.write_text(WORKER, encoding='ascii')
        subprocess.run(compiler + ['-std=c11', '-O2', str(source), '-o', str(binary)] + flags, check=True)
        results = [audit_suite(binary, suite) for suite in SUITES]
    print(json.dumps({'status': 'PASS', 'machine': platform.machine(), 'system': platform.system(),
                      'compiler': subprocess.check_output(compiler + ['--version'], text=True).splitlines()[0],
                      'recipe': RECIPE[:-1].decode(), 'root_bytes': 32, 'test_stream_limit_bytes': TAPE_LIMIT,
                      'results': results,
                      'scope': 'PASS means the audit and controls completed. The root-backup verdict is per suite. The byte counts exclude public recipe metadata, backup framing and encryption. Public fixtures only. Cross-build and physical-device recovery require matching enrollment fingerprints from independent runs.'}, sort_keys=True))


if __name__ == '__main__':
    main()

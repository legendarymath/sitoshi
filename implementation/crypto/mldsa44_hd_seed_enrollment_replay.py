"""Replay public wallet fixtures across independent ML-DSA enrollment and restore processes.

The SLIP-21 labels below are a versioned experiment. Reproduction requires the
wallet seed, the label profile and the path. This does not implement address
scanning, a Bitcoin sighash, BIP-32 xpub discovery or a device memory test.
The native executable is a single-threaded test oracle for public fixtures.
"""
import hashlib
import hmac
import itertools
import json
import os
from pathlib import Path
import shlex
import shutil
import statistics
import struct
import subprocess
import tempfile


PROFILE = 'Sitoshi ML-DSA-44 restore fixture v1'
NETWORKS = ('mainnet', 'signet')
PK_BYTES = 1312
SIG_BYTES = 2420
PUBLIC_BIP39_SEED = bytes.fromhex(
    'c55257c360c07c72029aebc1b53c05ed0362ada38ead3e3e9efa3708e5349553'
    '1f09a6987599d18264c1e1c92f2cf141630c7a3c4ab7c81b2f001698e7463b04'
)


NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <oqs/oqs.h>
#include <openssl/hmac.h>

static void fail(const char *s) { fprintf(stderr, "%s\n", s); exit(2); }
static void take(void *p, size_t n) { if (fread(p, 1, n, stdin) != n) fail("short record"); }
static void put(const void *p, size_t n) { if (fwrite(p, 1, n, stdout) != n) fail("write"); }
static uint64_t cpu_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) fail("clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
static uint32_t be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | p[3];
}
static void mac(const void *k, int kn, const void *m, size_t mn, uint8_t out[64]) {
    unsigned int n = 0;
    if (!HMAC(EVP_sha512(), k, kn, m, mn, out, &n) || n != 64) fail("HMAC-SHA512");
}
static void descend(uint8_t node[64], const char *label) {
    uint8_t msg[96] = {0}, next[64];
    size_t n = strlen(label);
    if (n >= sizeof msg) fail("label length");
    memcpy(msg + 1, label, n);
    mac(node, 32, msg, n + 1, next);
    memcpy(node, next, 64);
    OQS_MEM_cleanse(next, sizeof next);
}
static void number(uint8_t node[64], const char *name, uint32_t i) {
    char label[40];
    int n = snprintf(label, sizeof label, "%s/%" PRIu32, name, i);
    if (n < 0 || (size_t)n >= sizeof label) fail("coordinate");
    descend(node, label);
}
static void derive(const uint8_t root[64], const uint8_t path[10], uint8_t seed[32]) {
    static const char salt[] = "Symmetric key seed";
    uint8_t node[64];
    if (path[0] > 1 || path[5] > 1) fail("network or branch");
    mac(salt, sizeof salt - 1, root, 64, node);
    descend(node, "Sitoshi ML-DSA-44 restore fixture v1");
    descend(node, path[0] ? "signet" : "mainnet");
    number(node, "account", be32(path + 1));
    descend(node, path[5] ? "change" : "receive");
    number(node, "index", be32(path + 6));
    memcpy(seed, node + 32, 32);
    OQS_MEM_cleanse(node, sizeof node);
}

/* Supply the FIPS 204 KeyGen seed to the native oracle. Abort on a changed
   RNG contract. The system RNG is restored before any signing operation. */
static uint8_t fixture_seed[32];
static unsigned draws;
static void keygen_draw(uint8_t *out, size_t n) {
    if (n != sizeof fixture_seed || draws != 0) fail("unexpected ML-DSA keygen RNG request");
    ++draws;
    memcpy(out, fixture_seed, n);
}
static void keygen(OQS_SIG *alg, uint8_t seed[32], uint8_t *pk, uint8_t *sk) {
    memcpy(fixture_seed, seed, 32);
    draws = 0;
    OQS_randombytes_custom_algorithm(keygen_draw);
    OQS_STATUS rc = OQS_SIG_keypair(alg, pk, sk);
    if (OQS_randombytes_switch_algorithm("system") != OQS_SUCCESS) fail("system RNG");
    OQS_MEM_cleanse(fixture_seed, sizeof fixture_seed);
    OQS_MEM_cleanse(seed, 32);
    if (rc != OQS_SUCCESS || draws != 1) fail("seeded keygen");
}
static void sign_checked(OQS_SIG *alg, const uint8_t *sk, const uint8_t *pk,
                         const uint8_t msg[32], uint8_t sig[2420]) {
    size_t n = 0;
    if (OQS_SIG_sign(alg, sig, &n, msg, 32, sk) != OQS_SUCCESS || n != 2420 ||
        OQS_SIG_verify(alg, msg, 32, sig, n, pk) != OQS_SUCCESS) fail("authorization");
}
int main(int argc, char **argv) {
    if (argc != 2) fail("mode");
    int restore = strcmp(argv[1], "restore") == 0;
    if (!restore && strcmp(argv[1], "enroll")) fail("unknown mode");
    OQS_SIG *alg = OQS_SIG_new("ML-DSA-44");
    if (!alg || alg->length_public_key != 1312 || alg->length_secret_key != 2560 ||
        alg->length_signature != 2420) fail("unexpected liboqs profile");
    int marker;
    while ((marker = fgetc(stdin)) != EOF) {
        uint8_t root[64], path[10], seed[32], msg[32], pk[1312], sk[2560], sig[2420];
        uint8_t enrolled[1312], previous[2420], other_pk[1312];
        uint64_t kdf_time = 0;
        if (marker != 1) fail("record version");
        if (restore) {
            take(root, sizeof root); take(path, sizeof path);
            uint64_t start = cpu_ns();
            derive(root, path, seed);
            kdf_time = cpu_ns() - start;
            OQS_MEM_cleanse(root, sizeof root);
        } else { take(seed, sizeof seed); }
        take(msg, sizeof msg);
        uint64_t start = cpu_ns();
        keygen(alg, seed, pk, sk);
        uint64_t gen_time = cpu_ns() - start;
        if (restore) {
            take(enrolled, sizeof enrolled); take(previous, sizeof previous); take(other_pk, sizeof other_pk);
            if (memcmp(pk, enrolled, sizeof pk)) {
                OQS_MEM_cleanse(sk, sizeof sk);
                OQS_SIG_free(alg);
                return 23;
            }
            if (OQS_SIG_verify(alg, msg, 32, previous, sizeof previous, pk) != OQS_SUCCESS ||
                OQS_SIG_verify(alg, msg, 32, previous, sizeof previous, other_pk) == OQS_SUCCESS)
                fail("enrollment signature or unrelated key control");
            msg[0] ^= 1;
            if (OQS_SIG_verify(alg, msg, 32, previous, sizeof previous, pk) == OQS_SUCCESS)
                fail("changed digest control");
            sign_checked(alg, sk, enrolled, msg, sig);
            printf("%" PRIu64 " %" PRIu64 "\n", kdf_time, gen_time);
        } else {
            sign_checked(alg, sk, pk, msg, sig);
            put(pk, sizeof pk); put(sig, sizeof sig);
        }
        OQS_MEM_cleanse(sk, sizeof sk);
    }
    if (ferror(stdin) || fflush(stdout)) fail("stream error");
    fprintf(stderr, "liboqs=%s\n", OQS_version());
    OQS_SIG_free(alg);
    return 0;
}
'''


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def child_seed(root, network, account, branch, index):
    node = hmac.digest(b'Symmetric key seed', root, 'sha512')
    labels = (PROFILE, NETWORKS[network], f'account/{account}',
              ('receive', 'change')[branch], f'index/{index}')
    for label in labels:
        node = hmac.digest(node[:32], b'\x00' + label.encode('ascii'), 'sha512')
    return node[32:]


def compile_native(directory):
    source = directory / 'restore.c'
    binary = directory / 'restore'
    source.write_text(NATIVE, encoding='ascii')
    flags = ['-loqs', '-lcrypto', '-pthread', '-lm']
    if shutil.which('pkg-config'):
        p = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'],
                           capture_output=True, text=True)
        if p.returncode == 0:
            flags = shlex.split(p.stdout) + flags
    subprocess.run([*shlex.split(os.environ.get('CC', 'cc')), '-std=c11', '-O2',
                    str(source), '-o', str(binary), *flags], check=True)
    return binary


def main():
    mnemonic = ' '.join(['abandon'] * 11 + ['about']).encode('ascii')
    root = hashlib.pbkdf2_hmac('sha512', mnemonic, b'mnemonicTREZOR', 2048)
    require(root == PUBLIC_BIP39_SEED, 'public BIP39 seed vector')
    roots = (root, bytes(range(64)))
    coordinates = list(itertools.product(roots, range(2), (0, 257), range(2), (0, 65537)))
    locators, seeds, digests = [], [], []
    for wallet, network, account, branch, index in coordinates:
        path = struct.pack('>BIBI', network, account, branch, index)
        locators.append(wallet + path)
        seeds.append(child_seed(wallet, network, account, branch, index))
        digests.append(hashlib.sha256(b'Sitoshi public enrollment challenge\x00' + wallet + path).digest())
    count = len(seeds)
    require(count == 32 and len(set(seeds)) == count, 'fixture cardinality')
    with tempfile.TemporaryDirectory() as temp:
        binary = compile_native(Path(temp))
        def run(mode, data, check=True):
            result = subprocess.run([str(binary), mode], input=data, capture_output=True, timeout=45)
            if check and result.returncode:
                raise RuntimeError(f'{mode} exited {result.returncode}: {result.stderr.decode(errors="replace")}')
            return result
        enrollment = run('enroll', b''.join(b'\x01' + s + m for s, m in zip(seeds, digests)))
        width = PK_BYTES + SIG_BYTES
        require(len(enrollment.stdout) == count * width, 'incomplete enrollment')
        signed = [enrollment.stdout[i:i + width] for i in range(0, count * width, width)]
        keys = [record[:PK_BYTES] for record in signed]
        require(len(set(keys)) == count, 'keys collide across coordinates')
        def record(i, locator):
            return b'\x01' + locator + digests[i] + signed[i] + keys[(i + 1) % count]
        restored = run('restore', b''.join(record(i, locators[i]) for i in reversed(range(count))))
        times = [tuple(map(int, line.split())) for line in restored.stdout.splitlines()]
        require(len(times) == count and all(len(t) == 2 and min(t) > 0 for t in times), 'timing receipt')
        controls = []
        for axis, name in enumerate(('seed', 'network', 'account', 'branch', 'index')):
            j = next(j for j, coords in enumerate(coordinates)
                     if [k for k in range(5) if coords[k] != coordinates[0][k]] == [axis])
            result = run('restore', record(0, locators[j]), check=False)
            require(result.returncode == 23 and not result.stdout, f'wrong {name} passed enrollment guard')
            controls.append(name)
    print(json.dumps({'status': 'PASS', 'suite': 'ML-DSA-44', 'profile': PROFILE,
                      'library': restored.stderr.decode().strip().splitlines()[-1],
                      'paths': count, 'exact_pk_comparisons': count,
                      'previous_authorizations': count, 'fresh_authorizations': count,
                      'wrong_digest_rejections': count, 'unrelated_key_rejections': count,
                      'wrong_coordinate_rejections_before_signing': controls,
                      'public_key_bytes': PK_BYTES, 'signature_bytes': SIG_BYTES,
                      'enrolled_public_keys_sha256': hashlib.sha256(b''.join(keys)).hexdigest(),
                      'median_native_child_kdf_cpu_ns': statistics.median(t[0] for t in times),
                      'median_native_seeded_keygen_cpu_ns': statistics.median(t[1] for t in times),
                      'scope': 'Public test seeds, known paths, synthetic authorization digests, unguarded Linux host. Enrollment key records are supplied to restore. No device, discovery or leakage measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()

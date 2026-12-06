"""Measure the logical AES row payload of R9.16 alongside stock ML-DSA-44.

Run on Linux with a C compiler, OpenSSL development headers and liboqs-python.
Writes the dataset only after all KATs, signatures and backend checks pass.
"""
import argparse
import hashlib
import json
import os
import platform
import shutil
import statistics
import subprocess
import tempfile
from pathlib import Path

import oqs


WIDTH = 225601
TREES = 16
ROW_BYTES = (WIDTH + 7) // 8
PANEL = 128
ROUNDS = 4
RECOVERY_WU = 480000
ML_REFERENCE_WU = 3256
DATASET = 'benchmarks/sr1h_aes_row_cost_vs_mldsa44.json'
SOURCE = r'''
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <openssl/evp.h>
#include <openssl/crypto.h>
#include <oqs/oqs.h>

/* ROW_BYTES, LEAVES, PANEL and ROUNDS are supplied by the driver. */
#define PK_BYTES 1312
#define SIG_BYTES 2420
struct payment { unsigned char digest[32], pk[PK_BYTES], sig[SIG_BYTES]; };
static struct payment payments[PANEL];
static unsigned char keys[LEAVES][16], zeros[ROW_BYTES], out[ROW_BYTES + EVP_MAX_BLOCK_LENGTH];
static EVP_CIPHER_CTX *ctx;
static const EVP_CIPHER *cipher;
static OQS_SIG *scheme;

static void need(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "failed: %s\n", what); exit(1); }
}
static void load_exact(const char *path, void *dest, size_t size) {
    FILE *f = fopen(path, "rb");
    need(f != NULL, path);
    need(fread(dest, 1, size, f) == size, "short fixture");
    need(fgetc(f) == EOF && !ferror(f), "fixture length");
    need(fclose(f) == 0, "close fixture");
}
static uint64_t cpu_ns(void) {
    struct timespec ts;
    need(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0, "thread clock");
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}
static void expand(const unsigned char key[16], int size) {
    static const unsigned char iv[16] = {0};
    int written = 0, tail = 0;
    need(EVP_EncryptInit_ex(ctx, NULL, NULL, key, iv) == 1, "CTR rekey");
    need(EVP_EncryptUpdate(ctx, out, &written, zeros, size) == 1, "CTR update");
    need(written == size, "CTR update length");
    need(EVP_EncryptFinal_ex(ctx, out + written, &tail) == 1 && tail == 0, "CTR final");
}
static void expand_panel(EVP_MD_CTX *digest) {
    for (size_t i = 0; i < LEAVES; ++i) {
        expand(keys[i], ROW_BYTES);
        if (digest) need(EVP_DigestUpdate(digest, out, ROW_BYTES) == 1, "stream digest");
    }
}
static OQS_STATUS verify(const struct payment *p) {
    return OQS_SIG_verify(scheme, p->digest, sizeof p->digest, p->sig, sizeof p->sig, p->pk);
}
static void verify_panel(void) {
    for (size_t i = 0; i < PANEL; ++i) need(verify(&payments[i]) == OQS_SUCCESS, "ML-DSA payment");
}
static uint64_t time_aes(void) {
    uint64_t start = cpu_ns();
    expand_panel(NULL);
    return cpu_ns() - start;
}
static uint64_t time_ml(void) {
    uint64_t start = cpu_ns();
    verify_panel();
    return cpu_ns() - start;
}
int main(int argc, char **argv) {
    static const unsigned char expected[32] = {
        0x66,0xe9,0x4b,0xd4,0xef,0x8a,0x2c,0x3b,0x88,0x4c,0xfa,0x59,0xca,0x34,0x2b,0x2e,
        0x58,0xe2,0xfc,0xce,0xfa,0x7e,0x30,0x61,0x36,0x7f,0x1d,0x57,0xa4,0xe7,0x45,0x5a };
    unsigned char key[16] = {0}, hash[EVP_MAX_MD_SIZE];
    unsigned int hash_len = 0;
    need(argc == 4, "expected keys, payments and order");
    need(sizeof(struct payment) == 32 + PK_BYTES + SIG_BYTES, "payment layout");
    load_exact(argv[1], keys, sizeof keys);
    load_exact(argv[2], payments, sizeof payments);
    OQS_init();
    scheme = OQS_SIG_new("ML-DSA-44");
    need(scheme && scheme->length_public_key == PK_BYTES && scheme->length_signature == SIG_BYTES, "ML-DSA-44 ABI");
    ctx = EVP_CIPHER_CTX_new();
    cipher = EVP_aes_128_ctr();
    need(ctx && cipher && EVP_EncryptInit_ex(ctx, cipher, NULL, NULL, NULL) == 1, "AES-128-CTR setup");
    expand(key, sizeof expected);
    need(memcmp(expected, out, sizeof expected) == 0, "AES zero-key counters 0 and 1");
    EVP_MD_CTX *md = EVP_MD_CTX_new();
    need(md && EVP_DigestInit_ex(md, EVP_sha256(), NULL) == 1, "digest setup");
    expand_panel(md);
    need(EVP_DigestFinal_ex(md, hash, &hash_len) == 1 && hash_len == 32, "digest final");
    EVP_MD_CTX_free(md);
    verify_panel();
    payments[0].digest[0] ^= 1;
    need(verify(&payments[0]) != OQS_SUCCESS, "changed payment digest");
    payments[0].digest[0] ^= 1;
    printf("{\"openssl\":\"%s\",\"liboqs\":\"%s\",\"stream_sha256\":\"", OpenSSL_version(OPENSSL_VERSION), OQS_version());
    for (unsigned i = 0; i < hash_len; ++i) printf("%02x", hash[i]);
    printf("\",\"trials\":[");
    for (int r = 0; r < ROUNDS; ++r) {
        uint64_t aes, ml;
        int ml_first = (r + atoi(argv[3])) % 2;
        if (ml_first) { ml = time_ml(); aes = time_aes(); }
        else { aes = time_aes(); ml = time_ml(); }
        need(aes && ml, "positive CPU samples");
        printf("%s{\"ml_first\":%d,\"aes_ns\":%" PRIu64 ",\"ml_panel_ns\":%" PRIu64 "}", r ? "," : "", ml_first, aes, ml);
    }
    puts("]}");
    EVP_CIPHER_CTX_free(ctx);
    OQS_SIG_free(scheme);
    OQS_destroy();
    return 0;
}
'''


def write_fixtures(directory):
    keys = bytearray()
    for tree in range(TREES):
        omitted = (17 * tree + 3) % 256
        for leaf in range(256):
            if leaf != omitted:
                keys.extend(hashlib.shake_256(b'Sitoshi/R916/AES-row/v1' + bytes([tree, leaf])).digest(16))
    payments = bytearray()
    for index in range(PANEL):
        digest = hashlib.sha256(b'Sitoshi/ML44/payment-fixture/v1' + index.to_bytes(4, 'big')).digest()
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(digest)
        if (len(pk), len(sig)) != (1312, 2420):
            raise ValueError('unexpected ML-DSA-44 wire lengths')
        payments.extend(digest + pk + sig)
    (directory / 'keys').write_bytes(keys)
    (directory / 'payments').write_bytes(payments)
    return hashlib.sha256(keys).hexdigest(), hashlib.sha256(payments).hexdigest()


def compile_helper(directory):
    # Link the exact liboqs which produced the Python fixtures.
    mapped = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6:
            path = Path(fields[5])
            if path.name.startswith('liboqs.so') and path.is_file():
                mapped.add(path.resolve())
    if len(mapped) != 1:
        raise RuntimeError(f'expected one loaded liboqs shared library, found {sorted(mapped)}')
    lib = mapped.pop()
    flags = []
    if shutil.which('pkg-config'):
        import shlex
        for package in ('liboqs', 'openssl'):
            result = subprocess.run(['pkg-config', '--cflags', package], capture_output=True, text=True)
            if result.returncode == 0:
                flags.extend(shlex.split(result.stdout))
    for parent in lib.parents:
        if (parent / 'include/oqs/oqs.h').is_file():
            flags.append('-I' + str(parent / 'include'))
            break
    (directory / 'bench.c').write_text(SOURCE)
    cc = os.environ.get('CC', 'cc')
    cmd = [cc, '-std=c11', '-O3', *flags, f'-DROW_BYTES={ROW_BYTES}', f'-DLEAVES={TREES * 255}',
           f'-DPANEL={PANEL}', f'-DROUNDS={ROUNDS}', 'bench.c', str(lib), '-Wl,-rpath,' + str(lib.parent),
           '-lcrypto', '-o', 'bench']
    subprocess.run(cmd, cwd=directory, check=True)
    return subprocess.check_output([cc, '--version'], text=True).splitlines()[0]


def run_trials(directory, arch):
    modes = {'native': {}}
    if arch in ('x86_64', 'amd64'):
        modes['x86_openssl_mask_requested'] = {'OPENSSL_ia32cap': '~0x200000200000000:~0x60000000000'}
    order = list(modes) + list(reversed(modes))
    rows = {}
    hashes = set()
    for index, mode in enumerate(order):
        env = os.environ.copy()
        for var in ('OPENSSL_ia32cap', 'OPENSSL_armcap'):
            env.pop(var, None)
        env.update(modes[mode])
        output = subprocess.check_output([str(directory / 'bench'), 'keys', 'payments', str(index % 2)],
                                         cwd=directory, env=env, text=True, timeout=120)
        panel = json.loads(output)
        hashes.add(panel['stream_sha256'])
        entry = rows.setdefault(mode, {'environment_override': modes[mode], 'openssl': panel['openssl'],
                                      'liboqs': panel['liboqs'], 'trials': []})
        for trial in panel['trials']:
            trial['process_index'] = index
            trial['row_stage_over_ml_cpu_per_charged_wu'] = (trial['aes_ns'] * PANEL * ML_REFERENCE_WU
                                                              / (trial['ml_panel_ns'] * RECOVERY_WU))
            entry['trials'].append(trial)
    if len(hashes) != 1:
        raise ValueError('full AES row digest changed across processes or backends')
    for entry in rows.values():
        trials = entry['trials']
        if len(trials) != 2 * ROUNDS:
            raise ValueError('incomplete paired timing panel')
        entry['median_aes_row_stage_ms'] = statistics.median(t['aes_ns'] for t in trials) / 1e6
        entry['median_ml_verify_us'] = statistics.median(t['ml_panel_ns'] for t in trials) / PANEL / 1e3
        entry['median_row_stage_over_ml_cpu_per_charged_wu'] = statistics.median(
            t['row_stage_over_ml_cpu_per_charged_wu'] for t in trials)
    return hashes.pop(), order, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path(DATASET))
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    arch = platform.machine().lower()
    cpu_record = {}
    for block in Path('/proc/cpuinfo').read_text().strip().split('\n\n'):
        info = dict(tuple(s.strip() for s in line.split(':', 1)) for line in block.splitlines() if ':' in line)
        if info.get('processor') == str(cpu):
            cpu_record = {k: info[k] for k in ('model name', 'CPU implementer', 'CPU part', 'flags', 'Features', 'microcode') if k in info}
            break
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        keys_hash, payment_hash = write_fixtures(directory)
        compiler = compile_helper(directory)
        stream_hash, order, rows = run_trials(directory, arch)
    report = {'status': 'PASS', 'benchmark': 'sr1h_aes_row_cost_vs_mldsa44/v1',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'arch': arch, 'kernel': platform.release(), 'pinned_cpu': cpu, 'cpu': cpu_record, 'compiler': compiler,
              'witness_bits': WIDTH, 'trees': TREES, 'expanded_leaves_per_tree': 255, 'logical_row_bytes': ROW_BYTES,
              'aes_bytes_per_trial': TREES * 255 * ROW_BYTES, 'ml_signatures_per_trial': PANEL,
              'provisional_recovery_wu': RECOVERY_WU, 'reference_ml_spend_wu': ML_REFERENCE_WU,
              'leaf_keys_sha256': keys_hash, 'payment_panel_sha256': payment_hash, 'stream_sha256': stream_hash,
              'process_order': order, 'modes': rows,
              'scope': 'Synthetic disclosed keys, zero IV per key, exact logical payload, one reused EVP context and one warm output row. Each ML verification uses a distinct fresh public key and a synthetic payment digest. Timers cover native library calls. Tree opening, row folding, transcript, HMAC gates and Bitcoin transaction processing are outside the timers. The ML reference spend supplies a separate comparison from the R9.13 honest-block baseline. An x86 capability override identifies the requested OpenSSL configuration only.'}
    destination = args.output.resolve()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=destination.parent, delete=False) as handle:
        temp_path = Path(handle.name)
        json.dump(report, handle, indent=2, allow_nan=False)
        handle.write('\n')
    os.replace(temp_path, destination)
    print(json.dumps({'status': 'PASS', 'dataset': str(args.output), 'stream_sha256': stream_hash,
                      'results': {mode: {k: v for k, v in row.items() if k.startswith('median_')} for mode, row in rows.items()}}))


if __name__ == '__main__':
    main()

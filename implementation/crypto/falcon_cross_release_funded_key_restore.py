"""Test Falcon-padded-512 wallet restoration across two native liboqs releases.

The historical worker statically links a fresh build. The pod worker uses the
installed headers and library. Set SITOSHI_LIBOQS_GIT to an accessible local
upstream mirror for offline execution. Set SITOSHI_EXPECT_OLD_COMMIT to the
old_commit from a receipt to enforce the exact source revision on replay.
Fixture entropy is public. Never use these keys for funds.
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


TAG = '0.12.0'
SEEDS = 8
WORKER = r'''
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void read_exact(uint8_t *buf, size_t len) {
    if (len && fread(buf, 1, len, stdin) != len) {
        fputs("short fixture input\n", stderr);
        exit(10);
    }
}

static void write_exact(const uint8_t *buf, size_t len) {
    if (fwrite(buf, 1, len, stdout) != len) exit(11);
}

int main(int argc, char **argv) {
    if (argc != 2) return 12;
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("Falcon-padded-512");
    if (!alg) return 13;
    uint8_t *pk = calloc(1, alg->length_public_key);
    uint8_t *sk = calloc(1, alg->length_secret_key);
    uint8_t *signature = calloc(1, alg->length_signature);
    uint8_t message[32];
    size_t used = 0;
    int rc = 0;
    if (!pk || !sk || !signature) return 14;
    if (!strcmp(argv[1], "info")) {
        printf("%s %zu %zu %zu\n", OQS_version(), alg->length_public_key,
               alg->length_secret_key, alg->length_signature);
    } else if (!strcmp(argv[1], "gen")) {
        OQS_randombytes_custom_algorithm(read_exact);
        if (OQS_SIG_keypair(alg, pk, sk) != OQS_SUCCESS) return 15;
        write_exact(pk, alg->length_public_key);
        write_exact(sk, alg->length_secret_key);
    } else if (!strcmp(argv[1], "sign")) {
        read_exact(sk, alg->length_secret_key);
        read_exact(message, sizeof message);
        if (getchar() != EOF) return 16;
        /* This fresh process signs with its ordinary system entropy. */
        if (OQS_SIG_sign(alg, signature, &used, message, sizeof message, sk) != OQS_SUCCESS) return 17;
        if (used != alg->length_signature) return 18;
        write_exact(signature, used);
    } else if (!strcmp(argv[1], "verify")) {
        read_exact(pk, alg->length_public_key);
        read_exact(message, sizeof message);
        read_exact(signature, alg->length_signature);
        if (getchar() != EOF) return 19;
        rc = OQS_SIG_verify(alg, message, sizeof message, signature,
                            alg->length_signature, pk) == OQS_SUCCESS ? 0 : 3;
    } else {
        rc = 20;
    }
    free(pk);
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    free(signature);
    OQS_SIG_free(alg);
    OQS_destroy();
    return rc;
}
'''


def check(condition, text):
    if not condition:
        raise RuntimeError(text)


def build_command(argv, timeout=90):
    result = subprocess.run(argv, capture_output=True, timeout=timeout)
    if result.returncode:
        detail = (result.stdout + result.stderr)[-3000:].decode(errors='replace')
        raise RuntimeError(f'{argv[0]} failed ({result.returncode})\n{detail}')
    return result.stdout.decode().strip()


def build_workers(tmp):
    cc = os.environ.get('CC', 'cc')
    source = tmp / 'worker.c'
    source.write_text(WORKER)
    pod = tmp / 'pod-worker'
    pkg = shutil.which('pkg-config')
    cfg = subprocess.run([pkg, '--cflags', '--libs', 'liboqs'], capture_output=True, text=True) if pkg else None
    if cfg and cfg.returncode == 0:
        flags = shlex.split(cfg.stdout)
    else:
        prefix = Path(os.environ.get('OQS_INSTALL_PATH', '/usr/local'))
        flags = ['-I' + str(prefix / 'include'), '-L' + str(prefix / 'lib'), '-L' + str(prefix / 'lib64'), '-loqs']
    build_command([cc, '-std=c11', '-O2', str(source), '-o', str(pod), *flags, '-pthread'])
    repo = tmp / 'historical'
    upstream = os.environ.get('SITOSHI_LIBOQS_GIT', 'https://github.com/open-quantum-safe/liboqs.git')
    build_command(['git', 'clone', '--quiet', '--depth', '1', '--single-branch', '--branch', TAG, upstream, str(repo)], 40)
    commit = build_command(['git', '-C', str(repo), 'rev-parse', 'HEAD'])
    expected = os.environ.get('SITOSHI_EXPECT_OLD_COMMIT')
    check(not expected or commit == expected, 'historical checkout differs from the requested receipt')
    build = tmp / 'build'
    prefix = tmp / 'install'
    build_command(['cmake', '-S', str(repo), '-B', str(build), '-DCMAKE_BUILD_TYPE=Release',
                   '-DBUILD_SHARED_LIBS=OFF', '-DOQS_BUILD_ONLY_LIB=ON', '-DOQS_USE_OPENSSL=OFF',
                   '-DOQS_MINIMAL_BUILD=SIG_falcon_padded_512', '-DCMAKE_INSTALL_LIBDIR=lib',
                   '-DCMAKE_INSTALL_PREFIX=' + str(prefix)])
    build_command(['cmake', '--build', str(build), '--parallel', '8', '--target', 'install'])
    archives = list(prefix.rglob('liboqs.a'))
    check(len(archives) == 1, 'expected one historical static archive')
    old = tmp / 'historical-worker'
    build_command([cc, '-std=c11', '-O2', '-I' + str(prefix / 'include'), str(source),
                   str(archives[0]), '-lm', '-pthread', '-o', str(old)])
    return {'historical': old, 'pod': pod}, commit


def invoke(worker, operation, data=b''):
    result = subprocess.run([str(worker), operation], input=data, capture_output=True, timeout=10)
    if operation == 'verify' and result.returncode in (0, 3):
        return result.returncode == 0
    check(result.returncode == 0, f'{worker.name} {operation} failed with code {result.returncode}')
    return result.stdout


def tape(index):
    label = b'Sitoshi/Falcon/cross-release/keygen/v1\x00' + index.to_bytes(4, 'big')
    return hashlib.shake_256(label).digest(65536)


def digest(index):
    return hashlib.sha256(b'Sitoshi/Falcon/cross-release/payment/v1\x00' + index.to_bytes(4, 'big')).digest()


def keypairs(worker, pk_size, sk_size):
    keys = []
    for i in range(SEEDS):
        entropy = tape(i)
        first = invoke(worker, 'gen', entropy)
        second = invoke(worker, 'gen', entropy)
        check(len(first) == pk_size + sk_size, 'wrong keypair frame')
        check(first == second, f'{worker.name} failed its same-build keygen replay at seed {i}')
        keys.append((first[:pk_size], first[pk_size:]))
    check(len({pk for pk, _ in keys}) == SEEDS, 'duplicate funded fixture key')
    return keys


def run_direction(funding, restoring, workers, keys, sig_size):
    rows = []
    verify = workers[funding]
    sign = workers[restoring]
    for i, (funded_pk, funded_sk) in enumerate(keys[funding]):
        recovered_pk, recovered_sk = keys[restoring][i]
        msg = digest(i)
        changed = bytes([msg[0] ^ 1]) + msg[1:]
        other_pk = keys[funding][(i + 1) % SEEDS][0]
        row = {'seed': i, 'same_enrolled_key': recovered_pk == funded_pk,
               'funded_pk_sha256': hashlib.sha256(funded_pk).hexdigest()}
        for mode, sk in [('seed_replay', recovered_sk), ('exported_secret', funded_sk)]:
            signature = invoke(sign, 'sign', sk + msg)
            check(len(signature) == sig_size, 'unexpected padded signature length')
            if mode == 'seed_replay':
                check(invoke(sign, 'verify', recovered_pk + msg + signature), 'same-release signature control failed')
            accepted = invoke(verify, 'verify', funded_pk + msg + signature)
            check(not invoke(verify, 'verify', funded_pk + changed + signature), 'changed message accepted')
            check(not invoke(verify, 'verify', other_pk + msg + signature), 'different funded key accepted')
            row[mode + '_spends'] = accepted
        rows.append(row)
    return {'enrolling_release': funding, 'restoring_release': restoring, 'seeds': len(rows),
            'matching_public_keys': sum(r['same_enrolled_key'] for r in rows),
            'seed_replay_spends': sum(r['seed_replay_spends'] for r in rows),
            'exported_secret_spends': sum(r['exported_secret_spends'] for r in rows), 'rows': rows}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-falcon-release-') as directory:
        workers, commit = build_workers(Path(directory))
        info = {k: invoke(w, 'info').decode().split() for k, w in workers.items()}
        check(info['historical'][0] == TAG, 'historical worker loaded the wrong library')
        check(info['pod'][0] != TAG, 'test needs two distinct releases')
        sizes = tuple(map(int, info['historical'][1:]))
        check(sizes == tuple(map(int, info['pod'][1:])), 'release key or signature frame lengths differ')
        pk, sk, sig = sizes
        keys = {k: keypairs(w, pk, sk) for k, w in workers.items()}
        directions = [run_direction(a, b, workers, keys, sig) for a, b in [('historical', 'pod'), ('pod', 'historical')]]
        print(json.dumps({'experiment_status': 'COMPLETED', 'scheme': 'Falcon-padded-512',
                          'arch': platform.machine(), 'old_commit': commit, 'worker_source_sha256': hashlib.sha256(WORKER.encode()).hexdigest(),
                          'versions': {k: v[0] for k, v in info.items()}, 'public_key_bytes': pk,
                          'exported_secret_bytes': sk, 'signature_bytes': sig, 'directions': directions,
                          'scope': 'One host, two native library builds, public fixture byte streams and stand-in payment digests. Seed replay uses the specified RNG transcript. Hardware firmware, wallet seed derivation and Bitcoin script execution are outside this test.'}, sort_keys=True))


if __name__ == '__main__':
    main()

"""Measure Falcon-padded-512 restoration on the installed RunPod liboqs backend.

All seeds, messages and keys in this fixture are public test material. Each native
operation runs in a fresh process. An operation timeout is an incomplete observation.
"""
import collections
import hashlib
import json
import os
import platform
import shlex
import shutil
import subprocess
import tempfile
from pathlib import Path


NATIVE = r'''
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <openssl/sha.h>
#include <oqs/oqs.h>

/* The callback supplies a continuous stream independent of request boundaries. */
static uint8_t seed_id, domain_id, block[SHA256_DIGEST_LENGTH];
static uint64_t counter, bytes_used;
static size_t pos = SHA256_DIGEST_LENGTH;

static void fixture_random(uint8_t *out, size_t len) {
    while (len) {
        if (pos == sizeof block) {
            uint8_t input[32] = "Sitoshi/Falcon/restore";
            input[22] = seed_id;
            input[23] = domain_id;
            for (unsigned i = 0; i < 8; ++i)
                input[24+i] = (uint8_t)(counter >> (8*i));
            if (!SHA256(input, sizeof input, block)) abort();
            ++counter;
            pos = 0;
        }
        size_t take = sizeof block - pos;
        if (take > len) take = len;
        memcpy(out, block + pos, take);
        out += take;
        pos += take;
        bytes_used += take;
        len -= take;
    }
}

static const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};

static int mode_index(void) {
    int value = fegetround();
    for (int i = 0; i < 4; ++i) if (modes[i] == value) return i;
    return -1;
}

static int read_exact(uint8_t *buf, size_t n) {
    return fread(buf, 1, n, stdin) == n;
}

static int write_exact(const uint8_t *buf, size_t n) {
    return fwrite(buf, 1, n, stdout) == n;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    const char *op = argv[1];
    int mode = atoi(argv[2]);
    if (mode < 0 || mode >= 4) return 2;
    seed_id = (uint8_t)atoi(argv[3]);
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("Falcon-padded-512");
    if (!alg) { fputs("Falcon-padded-512 unavailable\n", stderr); return 2; }
    size_t p = alg->length_public_key, k = alg->length_secret_key;
    size_t s = alg->length_signature, used = s;
    if (!strcmp(op, "info")) {
        printf("{\"liboqs\":\"%s\",\"algorithm\":\"%s\",\"pk\":%zu,\"sk\":%zu,\"sig\":%zu}\n",
               OQS_version(), alg->method_name, p, k, s);
        OQS_SIG_free(alg);
        return 0;
    }
    uint8_t *pk = malloc(p), *sk = malloc(k), *sig = malloc(s);
    uint8_t message[32] = "Sitoshi fixture payment";
    message[31] = seed_id;
    if (!pk || !sk || !sig) return 2;
    int keygen = !strcmp(op, "keygen"), sign = !strcmp(op, "sign");
    int verify = !strcmp(op, "verify");
    if (!(keygen || sign || verify)) return 2;
    if (sign && !read_exact(sk, k)) return 2;
    if (verify && (!read_exact(pk, p) || !read_exact(sig, s))) return 2;
    if (fgetc(stdin) != EOF || ferror(stdin)) return 2;
    domain_id = keygen ? 1 : 2;
    OQS_randombytes_custom_algorithm(fixture_random);
    if (fesetround(modes[mode]) || mode_index() != mode) return 2;
    fprintf(stderr, "READY\n");
    fflush(stderr);
    OQS_STATUS rc = OQS_SUCCESS;
    int after = -1;
    if (keygen) {
        rc = OQS_SIG_keypair(alg, pk, sk);
        after = mode_index();
        if (rc == OQS_SUCCESS && (!write_exact(pk, p) || !write_exact(sk, k))) return 2;
    } else if (sign) {
        rc = OQS_SIG_sign(alg, sig, &used, message, sizeof message, sk);
        after = mode_index();
        if (rc == OQS_SUCCESS && (used != s || !write_exact(sig, used))) return 2;
    } else {
        int good = OQS_SIG_verify(alg, message, sizeof message, sig, s, pk) == OQS_SUCCESS;
        after = mode_index();
        message[0] ^= 1;
        if (fesetround(modes[mode])) return 2;
        int changed = OQS_SIG_verify(alg, message, sizeof message, sig, s, pk) == OQS_SUCCESS;
        if (putchar(good) == EOF || putchar(changed) == EOF) return 2;
    }
    fprintf(stderr, "{\"rc\":%d,\"exit_mode\":%d,\"rng_bytes\":%llu}\n",
            (int)rc, after, (unsigned long long)bytes_used);
    if (fflush(stdout)) return 2;
    OQS_MEM_cleanse(sk, k);
    free(sk); free(pk); free(sig);
    OQS_SIG_free(alg);
    return 0;
}
'''

MODES = ('nearest', 'downward', 'upward', 'toward_zero')
TIMEOUT = 4


def build(folder):
    src = folder / 'worker.c'
    exe = folder / 'worker'
    src.write_text(NATIVE, encoding='ascii')
    flags = ['-loqs']
    if shutil.which('pkg-config'):
        result = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if result.returncode == 0:
            flags = shlex.split(result.stdout)
    subprocess.run(['cc', '-O2', '-std=c11', '-frounding-math', str(src), '-o', str(exe), *flags, '-lcrypto', '-lm'], check=True)
    return exe


def run_op(exe, op, mode, seed, payload=b''):
    args = [str(exe), op, str(mode), str(seed)]
    try:
        proc = subprocess.run(args, input=payload, capture_output=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired as exc:
        if b'READY\n' not in (exc.stderr or b''):
            raise RuntimeError('timeout before native operation') from exc
        return None, {'outcome': 'timeout'}
    lines = proc.stderr.splitlines()
    if proc.returncode < 0 and b'READY' in lines:
        return None, {'outcome': 'signal', 'signal': -proc.returncode}
    if proc.returncode or b'READY' not in lines:
        raise RuntimeError(f'{op} worker setup or framing failed: {proc.returncode}, {proc.stderr!r}')
    meta = json.loads(lines[-1])
    if meta['rc']:
        return None, dict(meta, outcome='library_error')
    return proc.stdout, dict(meta, outcome='completed')


def verify(exe, seed, pk, sig):
    answer, meta = run_op(exe, 'verify', 0, seed, pk + sig)
    if meta['outcome'] != 'completed' or answer not in (b'\x00\x00', b'\x01\x00'):
        raise RuntimeError(f'reference verifier or changed-payment control failed: {meta}')
    return answer == b'\x01\x00'


def key_parts(data, info):
    if len(data) != info['pk'] + info['sk']:
        raise RuntimeError('incorrect key framing')
    return data[:info['pk']], data[info['pk']:]


def panel(exe, info, seed):
    base, km = run_op(exe, 'keygen', 0, seed)
    if base is None or not km['rng_bytes']:
        raise RuntimeError(f'default key generation failed: {km}')
    pk, sk = key_parts(base, info)
    base_sig, sm = run_op(exe, 'sign', 0, seed, sk)
    if base_sig is None or not sm['rng_bytes'] or not verify(exe, seed, pk, base_sig):
        raise RuntimeError(f'default signing control failed: {sm}')
    rows = []
    for mode, name in enumerate(MODES):
        rebuilt, key_meta = run_op(exe, 'keygen', mode, seed)
        row = {'seed': seed, 'mode': name, 'keygen': key_meta,
               'funding_pk_sha256': hashlib.sha256(pk).hexdigest()}
        paths = [('archive', pk, sk)]
        if rebuilt is not None:
            new_pk, new_sk = key_parts(rebuilt, info)
            row.update(funding_key_match=(new_pk == pk), encoded_sk_match=(new_sk == sk))
            paths.append(('regenerated', new_pk, new_sk))
        for label, own_pk, key in paths:
            sig, meta = run_op(exe, 'sign', mode, seed, key)
            row[label] = meta
            if sig is not None:
                if len(sig) != info['sig']:
                    raise RuntimeError('incorrect signature framing')
                valid = verify(exe, seed, pk, sig)
                own_valid = valid if own_pk == pk else verify(exe, seed, own_pk, sig)
                meta.update(original_key_accepts=valid, own_key_accepts=own_valid,
                            signature_matches_default=(sig == base_sig))
        if mode == 0:
            if rebuilt != base or any(not row[path].get('signature_matches_default') for path in ('archive', 'regenerated')):
                raise RuntimeError('default deterministic replay failed')
        rows.append(row)
    return rows


def main():
    with tempfile.TemporaryDirectory() as tmp:
        exe = build(Path(tmp))
        info = json.loads(subprocess.check_output([str(exe), 'info', '0', '0']))
        if (info['pk'], info['sig']) != (897, 666):
            raise RuntimeError(f'unexpected padded Falcon profile: {info}')
        rows = [row for seed in range(4) for row in panel(exe, info, seed)]
    if len({r['funding_pk_sha256'] for r in rows}) != 4:
        raise RuntimeError('fixture seeds did not generate four distinct funding keys')
    totals = {}
    for path in ('regenerated', 'archive'):
        outcomes = collections.Counter()
        for row in rows:
            op = row.get(path)
            if op is None:
                outcomes['keygen_' + row['keygen']['outcome']] += 1
            elif op['outcome'] != 'completed':
                outcomes['sign_' + op['outcome']] += 1
            else:
                outcomes['funding_key_accepted' if op['original_key_accepts'] else 'funding_key_rejected'] += 1
        totals[path] = dict(outcomes)
    print(json.dumps({'status': 'EXPERIMENT_COMPLETED', 'profile': info,
                      'arch': platform.machine(), 'system': os.uname().release,
                      'per_operation_timeout_seconds': TIMEOUT, 'panels': rows,
                      'recovery_outcomes': totals,
                      'scope': 'One linked liboqs build and host. Native rounding mode checked at library entry and return. Internal arithmetic, physical-device behavior, leakage and cross-version restoration remain unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()

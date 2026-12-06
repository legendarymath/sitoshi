"""Replay with python3 implementation/consensus/sweep_schnorr_affine_inversions.py.

Compare final affine conversion strategies for the deposit checks in SIT-BIP-0103.
Requires Linux, git, cc, the RunPod oqs Python package, and liboqs headers.
"""
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_schnorr_affine_inversions.json'
SECP_TAG = 'v0.6.0'
METHODS = ['stock', 'individual', 'shared']
C = r'''
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <oqs/oqs.h>
#include "src/secp256k1.c"

enum { N = 64, OWNERS = 7, PANELS = 6 };
typedef struct { unsigned char pk[32], sig[64], msg[32]; } Deposit;
typedef struct { unsigned char *pk, *sig; size_t len; unsigned char msg[32]; } Owner;
typedef struct { Deposit deposits[N]; Owner owners[OWNERS]; } Sweep;
static Sweep sweeps[PANELS];
static secp256k1_context *ctx;
static OQS_SIG *pq;

static void require(int ok, const char *message) {
    if (!ok) { fprintf(stderr, "%s\n", message); exit(1); }
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
static uint64_t stock(const Deposit *d, size_t n) {
    uint64_t mask = 0;
    for (size_t i = 0; i < n; ++i) {
        secp256k1_xonly_pubkey key;
        int ok = secp256k1_xonly_pubkey_parse(ctx, &key, d[i].pk) &&
            secp256k1_schnorrsig_verify(ctx, d[i].sig, d[i].msg, 32, &key);
        mask |= (uint64_t)ok << i;
    }
    return mask;
}
/* Public verification inputs only. Each output point is sG - eP for one deposit. */
static int equation(const Deposit *d, secp256k1_fe *rx, secp256k1_gej *point) {
    secp256k1_scalar s, e;
    secp256k1_fe x;
    secp256k1_ge p;
    secp256k1_gej pj;
    int overflow;
    if (!secp256k1_fe_set_b32_limit(rx, d->sig) ||
        !secp256k1_fe_set_b32_limit(&x, d->pk) ||
        !secp256k1_ge_set_xo_var(&p, &x, 0)) return 0;
    secp256k1_scalar_set_b32(&s, d->sig + 32, &overflow);
    if (overflow) return 0;
    secp256k1_schnorrsig_challenge(&e, d->sig, d->msg, 32, d->pk);
    secp256k1_scalar_negate(&e, &e);
    secp256k1_gej_set_ge(&pj, &p);
    secp256k1_ecmult(point, &pj, &e, &s);
    return 1;
}
static uint64_t staged(const Deposit *d, size_t n, int shared) {
    secp256k1_gej points[N];
    secp256k1_ge affine[N];
    secp256k1_fe rx[N];
    uint64_t mask = 0;
    for (size_t i = 0; i < n; ++i) {
        if (!equation(&d[i], &rx[i], &points[i])) secp256k1_gej_set_infinity(&points[i]);
    }
    if (shared) secp256k1_ge_set_all_gej_var(affine, points, n);
    else for (size_t i = 0; i < n; ++i) secp256k1_ge_set_gej_var(&affine[i], &points[i]);
    for (size_t i = 0; i < n; ++i) {
        if (secp256k1_ge_is_infinity(&affine[i])) continue;
        secp256k1_fe_normalize_var(&affine[i].y);
        int ok = !secp256k1_fe_is_odd(&affine[i].y) && secp256k1_fe_equal(&affine[i].x, &rx[i]);
        mask |= (uint64_t)ok << i;
    }
    return mask;
}
static void check_masks(const Deposit *d, size_t n, uint64_t expected) {
    require(stock(d, n) == expected, "stock verdict differs from fixture");
    require(staged(d, n, 0) == expected, "individual affine verdict mismatch");
    require(staged(d, n, 1) == expected, "shared affine verdict mismatch");
}
static void exercise(const Sweep *sweep) {
    Deposit tmp[N];
    memcpy(tmp, sweep->deposits, sizeof(tmp));
    for (size_t n = 1; n <= N; ++n) check_masks(tmp, n, UINT64_MAX >> (N - n));
    for (size_t i = 0; i < N; ++i) {
        uint64_t expected = UINT64_MAX ^ (UINT64_C(1) << i);
        tmp[i].msg[0] ^= 1;
        check_masks(tmp, N, expected);
        tmp[i] = sweep->deposits[i];
        memset(tmp[i].sig + 32, 0xff, 32);
        check_masks(tmp, N, expected);
        tmp[i] = sweep->deposits[i];
    }
    uint64_t expected = UINT64_MAX;
    for (size_t i = 0; i < N; i += 2) {
        memset(tmp[i].pk, 0xff, 32);
        expected ^= UINT64_C(1) << i;
    }
    check_masks(tmp, N, expected);
    for (size_t i = 1; i < N; i += 2) memset(tmp[i].sig, 0xff, 32);
    check_masks(tmp, N, 0);
}
static void fixture(Sweep *w) {
    static const size_t counts[OWNERS] = {32, 16, 8, 4, 2, 1, 1};
    size_t offset = 0;
    for (size_t j = 0; j < OWNERS; ++j) {
        secp256k1_sha256 hash;
        secp256k1_sha256_initialize(&hash);
        for (size_t k = 0; k < counts[j]; ++k) {
            Deposit *d = &w->deposits[offset++];
            unsigned char secret[32];
            secp256k1_keypair pair;
            secp256k1_xonly_pubkey key;
            do { OQS_randombytes(secret, 32); } while (!secp256k1_ec_seckey_verify(ctx, secret));
            OQS_randombytes(d->msg, 32);
            require(secp256k1_keypair_create(ctx, &pair, secret), "deposit keygen");
            require(secp256k1_keypair_xonly_pub(ctx, &key, NULL, &pair), "deposit xonly key");
            require(secp256k1_xonly_pubkey_serialize(ctx, d->pk, &key), "deposit serialize");
            require(secp256k1_schnorrsig_sign32(ctx, d->sig, d->msg, &pair, NULL), "deposit sign");
            secp256k1_sha256_write(&hash, d->pk, 32);
            secp256k1_sha256_write(&hash, d->msg, 32);
            OQS_MEM_cleanse(secret, sizeof(secret));
            OQS_MEM_cleanse(&pair, sizeof(pair));
        }
        Owner *o = &w->owners[j];
        secp256k1_sha256_finalize(&hash, o->msg);
        unsigned char *secret = malloc(pq->length_secret_key);
        o->pk = malloc(pq->length_public_key);
        o->sig = malloc(pq->length_signature);
        require(secret && o->pk && o->sig, "PQ allocation");
        require(OQS_SIG_keypair(pq, o->pk, secret) == OQS_SUCCESS, "owner keygen");
        require(OQS_SIG_sign(pq, o->sig, &o->len, o->msg, 32, secret) == OQS_SUCCESS, "owner sign");
        OQS_MEM_secure_free(secret, pq->length_secret_key);
        o->msg[0] ^= 1;
        require(OQS_SIG_verify(pq, o->msg, 32, o->sig, o->len, o->pk) != OQS_SUCCESS, "changed owner digest accepted");
        o->msg[0] ^= 1;
    }
    require(offset == N, "owner layout");
}
static void verify(const Sweep *w, int method, int with_owners) {
    uint64_t mask = method == 0 ? stock(w->deposits, N) : staged(w->deposits, N, method == 2);
    require(mask == UINT64_MAX, "timed deposit verdict");
    if (with_owners) for (size_t j = 0; j < OWNERS; ++j) {
        const Owner *o = &w->owners[j];
        require(OQS_SIG_verify(pq, o->msg, 32, o->sig, o->len, o->pk) == OQS_SUCCESS, "timed owner verdict");
    }
}
int main(void) {
    static const int orders[6][3] = {{0,1,2},{1,2,0},{2,0,1},{2,1,0},{0,2,1},{1,0,2}};
    ctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    pq = OQS_SIG_new("ML-DSA-44");
    require(ctx && pq, "native contexts");
    for (int i = 0; i < PANELS; ++i) {
        fixture(&sweeps[i]);
        if (!i) exercise(&sweeps[i]);
        for (int m = 0; m < 3; ++m) verify(&sweeps[i], m, 1);
    }
    for (int trial = 0; trial < 18; ++trial) {
        int panel = trial % PANELS;
        for (int phase = 0; phase < 2; ++phase) {
            int owners = (trial + phase) % 2;
            int order = (panel + trial / PANELS + 3 * owners) % 6;
            for (int pos = 0; pos < 3; ++pos) {
                int m = orders[order][pos];
                uint64_t start = cpu_ns();
                verify(&sweeps[panel], m, owners);
                uint64_t elapsed = cpu_ns() - start;
                printf("%d %d %d %d %d %" PRIu64 "\n", trial, panel, owners, pos, m, elapsed);
            }
        }
    }
    for (int i = 0; i < PANELS; ++i) for (int j = 0; j < OWNERS; ++j) {
        free(sweeps[i].owners[j].pk); free(sweeps[i].owners[j].sig);
    }
    OQS_SIG_free(pq);
    secp256k1_context_destroy(ctx);
    return 0;
}
'''


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def oqs_paths():
    with oqs.Signature('ML-DSA-44'):
        libs = {Path(line.split()[-1]).resolve() for line in Path('/proc/self/maps').read_text().splitlines() if '/liboqs.so' in line and line.split()[-1].startswith('/')}
    if len(libs) != 1:
        raise RuntimeError(f'Expected one loaded liboqs, found {libs}')
    lib = libs.pop()
    roots = [lib.parent.parent, lib.parent.parent.parent, Path('/usr/local'), Path('/usr'), Path('/workspace/sitoshi/liboqs/build')]
    if os.environ.get('OQS_INSTALL_PATH'):
        roots.insert(0, Path(os.environ['OQS_INSTALL_PATH']))
    include = next((r / 'include' for r in roots if (r / 'include/oqs/oqs.h').is_file()), None)
    if include is None:
        raise RuntimeError(f'Could not locate oqs/oqs.h for {lib}')
    return include, lib


def main():
    include, lib = oqs_paths()
    with tempfile.TemporaryDirectory(prefix='sweep-affine-') as td:
        build = Path(td)
        secp = build / 'secp256k1'
        subprocess.run(['git', 'clone', '--quiet', '--depth', '1', '--branch', SECP_TAG, 'https://github.com/bitcoin-core/secp256k1.git', str(secp)], check=True)
        revision = output('git', '-C', secp, 'rev-parse', 'HEAD')
        source = build / 'replay.c'
        source.write_text(C)
        flags = ['-std=c99', '-O2', '-D_GNU_SOURCE', '-DENABLE_MODULE_EXTRAKEYS=1', '-DENABLE_MODULE_SCHNORRSIG=1', '-DECMULT_WINDOW_SIZE=15', '-DCOMB_BLOCKS=43', '-DCOMB_TEETH=6']
        ldflags = ['-pthread', '-Wl,-rpath,' + str(lib.parent)]
        binary = build / 'replay'
        subprocess.run([
            'cc', *flags, '-I', str(secp), '-I', str(secp / 'include'), '-I', str(include),
            str(source), str(secp / 'src/precomputed_ecmult.c'), str(secp / 'src/precomputed_ecmult_gen.c'),
            str(lib), *ldflags, '-o', str(binary),
        ], check=True)
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        lines = output(binary).splitlines()
    samples = []
    panels = {}
    for line in lines:
        trial, panel, owners, pos, method, ns = map(int, line.split())
        if not (0 <= trial < 18 and panel == trial % 6 and owners in (0, 1) and 0 <= pos < 3 and 0 <= method < 3 and ns > 0):
            raise ValueError(line)
        key = (trial, owners)
        group = panels.setdefault(key, {})
        if method in group:
            raise ValueError('Duplicate timing method')
        group[method] = (pos, ns)
        samples.append(dict(trial=trial, fixture=panel, owner_checks=7*owners, position=pos, method=METHODS[method], thread_cpu_ns=ns))
    ratios = {}
    for owners in (0, 1):
        groups = [panels[t, owners] for t in range(18)]
        orders = [tuple(sorted(g, key=lambda m: g[m][0])) for g in groups]
        if any(set(g) != {0, 1, 2} or {v[0] for v in g.values()} != {0, 1, 2} for g in groups) or any(orders.count(p) != 3 for p in itertools.permutations(range(3))):
            raise ValueError('Unbalanced timing panel')
        ratios[str(7*owners)] = {f'shared_over_{METHODS[m]}': statistics.median(g[2][1] / g[m][1] for g in groups) for m in (0, 1)}
    cpu_model = next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine())
    report = dict(status='PASS', proposal='sit-bip-0103-distinct-schnorr-shared-mldsa', secp_tag=SECP_TAG, secp_commit=revision, liboqs_version=oqs.oqs_version(), liboqs_sha256=hashlib.sha256(lib.read_bytes()).hexdigest(), compiler=output('cc', '--version').splitlines()[0], cflags=flags, ldflags=ldflags, cpu=cpu, cpu_model=cpu_model, owner_layout=[32,16,8,4,2,1,1], median_paired_cpu_ratios_by_owner_checks=ratios, samples=samples, scope='Warm native verification on one Linux core. Six fresh sweeps with synthetic digests. Includes parsing each x-only deposit key. Excludes transaction decoding, sighash construction, signing and block validation. Differential checks cover prefix lengths, changed digests, scalar overflow, mixed invalid coordinates and an all-invalid panel. No consensus charge inferred.')
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, prefix='.sweep-affine-', delete=False) as stream:
        tmp = Path(stream.name)
        try:
            json.dump(report, stream, indent=2, allow_nan=False)
            stream.write('\n')
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        if len(json.loads(tmp.read_text())['samples']) != 108:
            raise ValueError('Incomplete dataset')
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'median_paired_cpu_ratios_by_owner_checks': ratios}, sort_keys=True))


if __name__ == '__main__':
    main()

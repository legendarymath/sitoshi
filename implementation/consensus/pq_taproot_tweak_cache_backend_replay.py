"""Measure one-entry BIP341 tweak-check reuse on prepared synthetic payment digests.

The timed loop checks every key commitment, four-sibling opening and PQ signature.
The leaf script is opaque fixture data. This does not execute Bitcoin Script or
measure a full Bitcoin Core transaction, and timings do not set consensus prices.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
import platform
import shlex
import shutil
import statistics
import subprocess
import tempfile
import time
from functools import lru_cache
from pathlib import Path

import oqs


SCHEMA = 'sitoshi/taproot-tweak-cache/1'
RECEIPT = Path('benchmarks/pq_taproot_tweak_cache_backend_replay.json')
SCHEMES = {'Falcon-padded-512': (897, 666), 'ML-DSA-44': (1312, 2420)}
LAYOUTS = ('shared', 'distinct')
COUNT = 64
ROUNDS = 12
FIELD = 2**256 - 2**32 - 977
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(name, data):
    tag = sha(name.encode('ascii'))
    return sha(tag + tag + data)


def add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u and (y + v) % FIELD == 0:
        return None
    if x == u:
        slope = 3 * x * x * pow(2 * y, -1, FIELD)
    else:
        slope = (v - y) * pow((u - x) % FIELD, -1, FIELD)
    z = (slope * slope - x - u) % FIELD
    return z, (slope * (x - z) - y) % FIELD


def multiple(scalar):
    acc, point = None, G
    while scalar:
        if scalar & 1:
            acc = add(acc, point)
        point = add(point, point)
        scalar >>= 1
    return acc


@lru_cache(maxsize=512)
def output_tuple(slot, root):
    x, y = multiple(slot + 1)
    internal = x.to_bytes(32, 'big')
    tweak = int.from_bytes(tagged('TapTweak', internal + root), 'big')
    require(tweak < ORDER, 'out-of-range fixture tweak')
    q = add((x, FIELD - y if y & 1 else y), multiple(tweak))
    require(q is not None, 'point at infinity in fixture')
    return internal + q[0].to_bytes(32, 'big') + bytes([q[1] & 1])


def message(scheme, index):
    return tagged('Sitoshi/TweakCacheFixture', scheme.encode() + index.to_bytes(4, 'little'))


def levels_for(keys):
    level = [tagged('TapLeaf', bytes([192, 34, 32]) + sha(key) + bytes([172])) for key in keys]
    levels = [level]
    while len(level) > 1:
        level = [tagged('TapBranch', b''.join(sorted(level[i:i + 2]))) for i in range(0, len(level), 2)]
        levels.append(level)
    return levels


def enroll(scheme):
    rows = []
    for i in range(COUNT):
        with oqs.Signature(scheme) as signer:
            key = signer.generate_keypair()
            sig = signer.sign(message(scheme, i))
        rows.append([key.hex(), sig.hex()])
    return rows


def build_layouts(scheme, records):
    sizes = SCHEMES[scheme]
    require(len(records) == COUNT, 'fixture count')
    pairs = [(bytes.fromhex(k), bytes.fromhex(s)) for k, s in records]
    require(len({k for k, _ in pairs}) == COUNT, 'reused key')
    require(len({s for _, s in pairs}) == COUNT, 'reused signature')
    layouts = {name: [] for name in LAYOUTS}
    with oqs.Signature(scheme) as verifier:
        for base in range(0, COUNT, 16):
            group = pairs[base:base + 16]
            levels = levels_for([k for k, _ in group])
            for j, (key, sig) in enumerate(group):
                i = base + j
                digest = message(scheme, i)
                require((len(key), len(sig)) == sizes, 'unexpected stock key or signature length')
                require(verifier.verify(digest, sig, key), 'stock fixture verification')
                path = b''.join(levels[d][(j >> d) ^ 1] for d in range(4))
                for layout in LAYOUTS:
                    slot = base if layout == 'shared' else i
                    opening = output_tuple(slot, levels[-1][0])
                    layouts[layout].append(digest + opening + path + key + sig)
    for name, rows in layouts.items():
        expected = 4 if name == 'shared' else COUNT
        require(len({r[64:96] for r in rows}) == expected, 'unexpected output-key population')
    return layouts


NATIVE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>
#ifdef USE_SECP
#include <secp256k1.h>
#include <secp256k1_extrakeys.h>
static secp256k1_context *ctx;
#else
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
static EC_GROUP *group;
static EC_POINT *base, *sum;
static BN_CTX *ctx;
static BIGNUM *scalar;
#endif

typedef unsigned char byte;
typedef int (*sig_verify)(const void *, const byte *, size_t, const byte *, size_t, const byte *);
static SHA256_CTX tags[3];

int start(void) {
    const char *names[] = {"TapLeaf", "TapBranch", "TapTweak"};
    for (int i = 0; i < 3; ++i) {
        byte digest[32];
        SHA256((const byte *)names[i], strlen(names[i]), digest);
        SHA256_Init(tags + i);
        SHA256_Update(tags + i, digest, 32);
        SHA256_Update(tags + i, digest, 32);
    }
#ifdef USE_SECP
    ctx = secp256k1_context_create(SECP256K1_CONTEXT_VERIFY);
    return ctx != NULL;
#else
    group = EC_GROUP_new_by_curve_name(NID_secp256k1);
    if (!group) return 0;
    base = EC_POINT_new(group);
    sum = EC_POINT_new(group);
    ctx = BN_CTX_new();
    scalar = BN_new();
    return base && sum && ctx && scalar;
#endif
}

void finish(void) {
#ifdef USE_SECP
    secp256k1_context_destroy(ctx);
#else
    BN_free(scalar);
    BN_CTX_free(ctx);
    EC_POINT_free(base);
    EC_POINT_free(sum);
    EC_GROUP_free(group);
#endif
}

const char *crypto_version(void) { return OpenSSL_version(OPENSSL_VERSION); }

static void tagged(int tag, const byte *a, size_t na, const byte *b, size_t nb, byte *out) {
    SHA256_CTX h = tags[tag];
    SHA256_Update(&h, a, na);
    if (nb) SHA256_Update(&h, b, nb);
    SHA256_Final(out, &h);
}

static int check_tweak(const byte *internal, const byte *output, int parity, const byte *tweak) {
#ifdef USE_SECP
    secp256k1_xonly_pubkey key;
    return secp256k1_xonly_pubkey_parse(ctx, &key, internal) &&
           secp256k1_xonly_pubkey_tweak_add_check(ctx, output, parity, &key, tweak);
#else
    byte encoded[33];
    encoded[0] = 2;
    memcpy(encoded + 1, internal, 32);
    if (!BN_bin2bn(tweak, 32, scalar) || BN_cmp(scalar, EC_GROUP_get0_order(group)) >= 0 ||
        !EC_POINT_oct2point(group, base, encoded, 33, ctx) ||
        !EC_POINT_mul(group, sum, scalar, NULL, NULL, ctx) ||
        !EC_POINT_add(group, sum, sum, base, ctx) ||
        EC_POINT_point2oct(group, sum, POINT_CONVERSION_COMPRESSED, encoded, 33, ctx) != 33)
        return 0;
    return encoded[0] == 2 + parity && !memcmp(encoded + 1, output, 32);
#endif
}

/* Each record contains digest, internal key, output x, parity, siblings, key, signature. */
int panel(const byte *rows, size_t n, size_t pklen, size_t siglen, int reuse,
          const void *scheme, sig_verify verify, unsigned *counts) {
    byte last[97];
    int have_last = 0;
    counts[0] = counts[1] = 0;
    for (size_t i = 0; i < n; ++i) {
        const byte *r = rows + i * (225 + pklen + siglen);
        const byte *pk = r + 225;
        byte leaf[36] = {192, 34, 32};
        byte root[32], tweak[32], tuple[97];
        leaf[35] = 172;
        SHA256(pk, pklen, leaf + 3);
        tagged(0, leaf, sizeof(leaf), NULL, 0, root);
        for (int d = 0; d < 4; ++d) {
            const byte *s = r + 97 + 32 * d;
            int root_first = memcmp(root, s, 32) <= 0;
            tagged(1, root_first ? root : s, 32, root_first ? s : root, 32, root);
        }
        if (r[96] > 1) return 0;
        tagged(2, r + 32, 32, root, 32, tweak);
        if (reuse) {
            memcpy(tuple, r + 32, 65);
            memcpy(tuple + 65, root, 32);
        }
        if (!reuse || !have_last || memcmp(tuple, last, sizeof(last))) {
            ++counts[0];
            if (!check_tweak(r + 32, r + 64, r[96], tweak)) return 0;
            if (reuse) {
                memcpy(last, tuple, sizeof(last));
                have_last = 1;
            }
        }
        ++counts[1];
        if (verify(scheme, r, 32, pk + pklen, siglen, pk) != 0) return 0;
    }
    return 1;
}
'''


def build_native(folder):
    src = folder / 'panel.c'
    src.write_text(NATIVE)
    compiler = shutil.which('cc') or shutil.which('gcc')
    require(compiler, 'C compiler unavailable')
    common = [compiler, '-std=c11', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    flags = ['-lsecp256k1']
    if shutil.which('pkg-config'):
        config = subprocess.run(['pkg-config', '--cflags', '--libs', 'libsecp256k1'], capture_output=True, text=True)
        if config.returncode == 0:
            flags = shlex.split(config.stdout)
    failures = []
    for name, options in [('libsecp256k1', ['-DUSE_SECP', *flags]), ('OpenSSL-EC', [])]:
        binary = folder / (name + '.so')
        cmd = common + [str(src), *options, '-lcrypto', '-Wl,-z,defs', '-o', str(binary)]
        build = subprocess.run(cmd, capture_output=True, text=True)
        if build.returncode:
            failures.append(name + ': ' + build.stderr[-1200:])
            continue
        try:
            lib = ct.CDLL(str(binary))
        except OSError as exc:
            failures.append(name + ': ' + str(exc))
            continue
        require(lib.start() == 1, 'curve initialization failed on ' + name)
        lib.crypto_version.restype = ct.c_char_p
        lib.finish.restype = None
        lib.panel.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_size_t, ct.c_size_t, ct.c_int,
                              ct.c_void_p, ct.c_void_p, ct.POINTER(ct.c_uint)]
        info = {'curve_backend': name, 'openssl': lib.crypto_version().decode(),
                'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
                'backend_probe_errors': failures, 'native_source_sha256': sha(NATIVE.encode()).hex()}
        return lib, info
    raise RuntimeError('\n'.join(failures))


def stock_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve())
    require(len(paths) == 1, 'expected one mapped liboqs from the Python signer')
    path = paths.pop()
    lib = ct.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.restype = ct.c_char_p
    with path.open('rb') as stream:
        fingerprint = hashlib.file_digest(stream, 'sha256').hexdigest()
    return lib, {'path': str(path), 'sha256': fingerprint, 'version': lib.OQS_version().decode()}


def run_layout(native, stock, handle, scheme, name, rows, measure):
    pklen, siglen = SCHEMES[scheme]
    fn = ct.cast(stock.OQS_SIG_verify, ct.c_void_p)
    stride = 225 + pklen + siglen
    require(all(len(row) == stride for row in rows), 'native record length')
    data = b''.join(rows)
    expected_checks = 4 if name == 'shared' else COUNT
    counts = (ct.c_uint * 2)()

    def call(buf, n, cached):
        return native.panel(buf, n, pklen, siglen, cached, handle, fn, counts)

    def valid(cached):
        start = time.perf_counter_ns()
        ok = call(data, COUNT, cached)
        elapsed = time.perf_counter_ns() - start
        require(ok == 1 and tuple(counts) == (expected_checks if cached else COUNT, COUNT),
                f'{scheme}/{name} verification or operation-count mismatch')
        return elapsed

    for cached in (0, 1):
        valid(cached)
    # Prime the cache with the first valid record. Independently change each
    # component of the next opening, its payment digest, and its signature.
    tests = {'digest': 0, 'internal_x': 32, 'output_x': 64, 'parity': 96,
             'sibling': 97, 'public_key': 225, 'signature': stride - 1}
    for label, offset in tests.items():
        second = bytearray(rows[1])
        second[offset] ^= 1
        buf = rows[0] + bytes(second)
        for cached in (0, 1):
            require(call(buf, 2, cached) == 0, f'{scheme}/{name} accepted changed {label}')
    audit = {'packed_sha256': sha(data).hex(), 'checks_per_arm': [COUNT, expected_checks],
             'signature_checks_per_arm': [COUNT, COUNT], 'rejected_in_both_arms': list(tests)}
    timings = []
    if measure:
        for i in range(ROUNDS):
            order = ('full', 'cached') if i % 2 == 0 else ('cached', 'full')
            timings.append({arm: valid(int(arm == 'cached')) for arm in order})
    return audit, timings


def summary(timings):
    require(len(timings) == ROUNDS, 'timing round count')
    for i, row in enumerate(timings):
        order = ['full', 'cached'] if i % 2 == 0 else ['cached', 'full']
        require(list(row) == order and all(type(t) is int and t > 0 for t in row.values()), 'timing record')
    med = statistics.median
    return {'full_ns_per_opening': med(r['full'] / COUNT for r in timings),
            'cached_ns_per_opening': med(r['cached'] / COUNT for r in timings),
            'paired_saved_ns_per_opening': med((r['full'] - r['cached']) / COUNT for r in timings),
            'paired_cached_over_full': med(r['cached'] / r['full'] for r in timings),
            'cached_faster_rounds': sum(r['cached'] < r['full'] for r in timings)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--receipt', type=Path, default=RECEIPT)
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    if args.replay:
        doc = json.loads(args.receipt.read_text())
        require(doc['schema'] == SCHEMA and set(doc['fixtures']) == set(SCHEMES), 'receipt schema')
        require(set(doc['cells']) == {s + '/' + n for s in SCHEMES for n in LAYOUTS}, 'receipt coverage')
    else:
        doc = {'schema': SCHEMA, 'fixtures': {s: enroll(s) for s in SCHEMES}, 'cells': {}}
    stock, provenance = stock_library()
    with tempfile.TemporaryDirectory() as temp:
        native, backend = build_native(Path(temp))
        try:
            if args.replay:
                require(doc['host']['native_source_sha256'] == backend['native_source_sha256'], 'native source changed')
            else:
                model = next((s.partition(':')[2].strip() for s in Path('/proc/cpuinfo').read_text().splitlines()
                              if s.startswith('model name')), platform.machine())
                doc['host'] = {**backend, 'liboqs': provenance, 'logical_cpu': cpu,
                               'model': model, 'platform': platform.platform(), 'clock': 'perf_counter_ns'}
            for scheme in SCHEMES:
                layouts = build_layouts(scheme, doc['fixtures'][scheme])
                handle = stock.OQS_SIG_new(scheme.encode())
                require(handle, 'stock verifier unavailable for ' + scheme)
                try:
                    for name, rows in layouts.items():
                        cell = scheme + '/' + name
                        audit, timings = run_layout(native, stock, handle, scheme, name, rows, not args.replay)
                        if args.replay:
                            saved = doc['cells'][cell]
                            require(saved['audit'] == audit, 'fixture or check-count mismatch for ' + cell)
                            require(saved['summary'] == summary(saved['paired_ns']), 'summary mismatch for ' + cell)
                        else:
                            doc['cells'][cell] = {'audit': audit, 'paired_ns': timings, 'summary': summary(timings)}
                finally:
                    stock.OQS_SIG_free(handle)
        finally:
            native.finish()
    if not args.replay:
        args.receipt.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=args.receipt.parent, delete=False) as out:
            json.dump(doc, out, separators=(',', ':'))
            out.write('\n')
        os.replace(out.name, args.receipt)
    print(json.dumps({'status': 'REPLAY_PASSED' if args.replay else 'MEASURED', 'receipt': str(args.receipt),
                      'timed_backend': doc['host']['curve_backend'], 'current_backend': backend['curve_backend'],
                      'summary': {k: v['summary'] for k, v in doc['cells'].items()}}))


if __name__ == '__main__':
    main()

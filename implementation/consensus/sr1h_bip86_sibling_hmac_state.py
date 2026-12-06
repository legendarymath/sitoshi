"""Measure SHA-512 state reuse for public BIP-86 sibling derivations on Linux."""
import ctypes as ct
import hashlib
import hmac
import itertools
import json
import os
import platform
import shutil
import ssl
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sr1h_bip86_sibling_hmac_state.json'
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
ACCOUNTS = 8
WIDTH = 255
STOCK = 1024
TAG = hashlib.sha256(b'TapTweak').digest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def generator_mul(k):
    """Private fixture oracle. Jacobian doubling and mixed addition of G."""
    require(0 < k < N, 'invalid fixture scalar')
    x, y, z = G[0], G[1], 1
    for bit in bin(k)[3:]:
        yy = y * y % P
        s = 4 * x * yy % P
        m = 3 * x * x % P
        nx = (m * m - 2 * s) % P
        x, y, z = nx, (m * (s - nx) - 8 * yy * yy) % P, 2 * y * z % P
        if bit == '1':
            zz = z * z % P
            h = (G[0] * zz - x) % P
            r = (G[1] * zz * z - y) % P
            require(h != 0, 'unexpected exceptional point in fixed fixture')
            hh = h * h % P
            hhh = h * hh % P
            v = x * hh % P
            nx = (r * r - hhh - 2 * v) % P
            x, y, z = nx, (r * (v - nx) - y * hhh) % P, z * h % P
    iz = pow(z, -1, P)
    return x * iz**2 % P, y * iz**3 % P


def ser32(i):
    return i.to_bytes(4, 'big')


def ser256(i):
    return i.to_bytes(32, 'big')


def compressed(k):
    x, y = generator_mul(k)
    return bytes([2 + (y & 1)]) + ser256(x)


def child_private(k, digest):
    delta = int.from_bytes(digest[:32], 'big')
    child = (k + delta) % N
    require(delta < N and child != 0, 'invalid BIP-32 child in fixture')
    return child


def fixtures():
    branches, digests, scripts = [], [], []
    parities = [0, 0]
    for account in range(ACCOUNTS):
        seed = hashlib.sha512(b'Sitoshi / sibling-hmac / public test seed / ' + ser32(account)).digest()
        master = hmac.digest(b'Bitcoin seed', seed, 'sha512')
        key, chain = int.from_bytes(master[:32], 'big'), master[32:]
        require(0 < key < N, 'invalid master')
        for child in (0x80000056, 0x80000000, 0x80000000 + account, 0):
            prefix = b'\0' + ser256(key) if child >> 31 else compressed(key)
            digest = hmac.digest(chain, prefix + ser32(child), 'sha512')
            key, chain = child_private(key, digest), digest[32:]
        parent = compressed(key)
        branches.append(chain + parent)
        digests.append([])
        scripts.append([])
        for index in range(WIDTH):
            digest = hmac.digest(chain, parent + ser32(index), 'sha512')
            child = child_private(key, digest)
            x, y = generator_mul(child)
            parity = y & 1
            parities[parity] += 1
            internal = N - child if parity else child
            tweak = int.from_bytes(hashlib.sha256(TAG + TAG + ser256(x)).digest(), 'big')
            require(tweak < N, 'invalid TapTweak in fixture')
            output_x, _ = generator_mul((internal + tweak) % N)
            digests[-1].append(digest)
            scripts[-1].append(b'\x51\x20' + ser256(output_x))
    require(min(parities) > 0, 'fixture misses an internal-key parity')
    return b''.join(branches), digests, scripts, parities


CPP = r'''
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>

using Byte = unsigned char;
struct Pads { SHA512_CTX inner, outer; };

// Both paths use the same SHA-512 implementation and byte layout.
static void prepare(Pads& pads, const Byte* chain, const Byte* parent) {
    Byte block[128];
    std::memset(block, 0x36, sizeof(block));
    for (int i = 0; i < 32; ++i) block[i] ^= chain[i];
    SHA512_Init(&pads.inner);
    SHA512_Update(&pads.inner, block, sizeof(block));
    SHA512_Update(&pads.inner, parent, 33);
    for (Byte& b : block) b ^= 0x36 ^ 0x5c;
    SHA512_Init(&pads.outer);
    SHA512_Update(&pads.outer, block, sizeof(block));
}

static void finish(Pads pads, unsigned index, Byte* digest) {
    Byte suffix[4] = {Byte(index >> 24), Byte(index >> 16), Byte(index >> 8), Byte(index)};
    Byte intermediate[64];
    SHA512_Update(&pads.inner, suffix, sizeof(suffix));
    SHA512_Final(intermediate, &pads.inner);
    SHA512_Update(&pads.outer, intermediate, sizeof(intermediate));
    SHA512_Final(digest, &pads.outer);
}

struct Curve {
    EC_GROUP* group = EC_GROUP_new_by_curve_name(NID_secp256k1);
    BN_CTX* ctx = BN_CTX_new();
    BIGNUM* scalar = BN_new();
    BIGNUM* order = BN_new();
    EC_POINT* parent = group ? EC_POINT_new(group) : nullptr;
    EC_POINT* child = group ? EC_POINT_new(group) : nullptr;
    EC_POINT* delta = group ? EC_POINT_new(group) : nullptr;
    SHA256_CTX tagged;
    bool ready;
    Curve() {
        Byte tag[32];
        SHA256(reinterpret_cast<const Byte*>("TapTweak"), 8, tag);
        SHA256_Init(&tagged);
        SHA256_Update(&tagged, tag, 32);
        SHA256_Update(&tagged, tag, 32);
        ready = group && ctx && scalar && order && parent && child && delta && EC_GROUP_get_order(group, order, ctx);
    }
    ~Curve() {
        EC_POINT_free(delta); EC_POINT_free(child); EC_POINT_free(parent);
        BN_free(order); BN_free(scalar); BN_CTX_free(ctx); EC_GROUP_free(group);
    }
    bool times_g(const Byte* bytes) {
        return BN_bin2bn(bytes, 32, scalar) && BN_cmp(scalar, order) < 0 &&
               EC_POINT_mul(group, delta, scalar, nullptr, nullptr, ctx) == 1;
    }
    bool script(const Byte* digest, Byte* out) {
        Byte encoded[33], tweak[32];
        if (!times_g(digest) || !EC_POINT_add(group, child, parent, delta, ctx)) return false;
        if (EC_POINT_point2oct(group, child, POINT_CONVERSION_COMPRESSED, encoded, 33, ctx) != 33) return false;
        if (encoded[0] == 3 && !EC_POINT_invert(group, child, ctx)) return false;
        SHA256_CTX hash = tagged;
        SHA256_Update(&hash, encoded + 1, 32);
        SHA256_Final(tweak, &hash);
        if (!times_g(tweak) || !EC_POINT_add(group, child, child, delta, ctx)) return false;
        if (EC_POINT_point2oct(group, child, POINT_CONVERSION_COMPRESSED, encoded, 33, ctx) != 33) return false;
        out[0] = 0x51; out[1] = 0x20;
        std::memcpy(out + 2, encoded + 1, 32);
        return true;
    }
};

extern "C" const char* ec_version() { return OpenSSL_version(OPENSSL_VERSION); }

extern "C" int siblings(const Byte* branches, int accounts, int count, int cached, int full,
                         int repeats, const Byte* expected, Byte* output) {
    static thread_local Curve curve;
    if (!curve.ready || accounts <= 0 || count <= 0 || repeats <= 0) return -1;
    const size_t stride = full ? 34 : 64;
    for (int rep = 0; rep < repeats; ++rep) {
        for (int a = 0; a < accounts; ++a) {
            const Byte* chain = branches + a * 65;
            const Byte* parent = chain + 32;
            if (full && !EC_POINT_oct2point(curve.group, curve.parent, parent, 33, curve.ctx)) return -2;
            Pads pads;
            if (cached) prepare(pads, chain, parent);
            for (int i = 0; i < count; ++i) {
                const size_t pos = stride * (size_t(a) * count + i);
                Byte digest[64];
                if (!cached) prepare(pads, chain, parent);
                finish(pads, unsigned(i), digest);
                if (full) {
                    if (!curve.script(digest, output + pos)) return -3;
                    if (std::memcmp(output + pos, expected + pos, stride)) return 0;
                } else {
                    std::memcpy(output + pos, digest, stride);
                }
            }
        }
    }
    return 1;
}

// Generic liboqs C verification ABI. The caller supplies the live library symbol.
using Verify = int (*)(const void*, const Byte*, size_t, const Byte*, size_t, const Byte*);
extern "C" int stock_block(Verify verify, const void* alg, const Byte* keys, const Byte* sigs,
                            const Byte* messages, int count) {
    for (int i = 0; i < count; ++i) {
        if (verify(alg, messages + 32*i, 32, sigs + 2420*i, 2420, keys + 1312*i) != 0) return 0;
    }
    return 1;
}
'''


def stock_fixtures():
    keys, sigs, messages = [], [], []
    with oqs.Signature('ML-DSA-44') as verifier:
        for i in range(STOCK):
            with oqs.Signature('ML-DSA-44') as signer:
                key = bytes(signer.generate_keypair())
                message = hashlib.sha256(b'Sitoshi / stock control / ' + ser32(i)).digest()
                signature = bytes(signer.sign(message))
            require(len(key) == 1312 and len(signature) == 2420, 'unexpected ML-DSA-44 width')
            require(verifier.verify(message, signature, key), 'stock fixture failed verification')
            keys.append(key)
            messages.append(message)
            sigs.append(signature)
    require(len(set(keys)) == STOCK, 'duplicate stock key')
    return b''.join(keys), b''.join(sigs), b''.join(messages)


def open_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6:
            path = Path(fields[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve())
    require(len(paths) == 1, f'expected one mapped liboqs, found {paths}')
    lib = ct.CDLL(str(paths.pop()))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.restype = ct.c_char_p
    return lib


def build(folder):
    compiler = shutil.which('g++')
    require(compiler, 'missing g++')
    source, binary = folder / 'siblings.cpp', folder / 'siblings.so'
    source.write_text(CPP)
    flags = ['-std=c++17', '-O2', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    subprocess.run([compiler, *flags, str(source), '-lcrypto', '-o', str(binary)], check=True)
    native = ct.CDLL(str(binary))
    native.siblings.argtypes = [ct.c_char_p, ct.c_int, ct.c_int, ct.c_int, ct.c_int,
                                ct.c_int, ct.c_char_p, ct.POINTER(ct.c_char)]
    native.siblings.restype = ct.c_int
    native.stock_block.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_char_p, ct.c_char_p, ct.c_char_p, ct.c_int]
    native.stock_block.restype = ct.c_int
    native.ec_version.restype = ct.c_char_p
    version = subprocess.check_output([compiler, '--version'], text=True).splitlines()[0]
    return native, version, flags


def timed(function):
    start = time.thread_time_ns()
    result = function()
    elapsed = time.thread_time_ns() - start
    require(result == 1 and elapsed > 0, 'timed native operation failed')
    return elapsed


def measure(native, oqs_lib, alg, branches, digests, scripts, stock_inputs):
    verify = ct.cast(oqs_lib.OQS_SIG_verify, ct.c_void_p)
    keys, signatures, messages = stock_inputs

    def stock():
        return native.stock_block(verify, alg, keys, signatures, messages, STOCK)

    require(stock() == 1, 'native stock positive control failed')
    mutated = messages[:-1] + bytes([messages[-1] ^ 1])
    require(native.stock_block(verify, alg, keys, signatures, mutated, STOCK) == 0,
            'native stock verifier accepted a changed final payment digest')
    rows = []
    summary = {}
    for count in (1, 23, 255):
        expected = {True: b''.join(b''.join(row[:count]) for row in scripts),
                    False: b''.join(b''.join(row[:count]) for row in digests)}
        output = {full: ct.create_string_buffer(len(data)) for full, data in expected.items()}
        hmac_repeats = max(1, 256 // count)

        def run(cached, full, reps=1):
            return native.siblings(branches, ACCOUNTS, count, cached, full, reps, expected[full], output[full])

        wrong = expected[True][:-1] + bytes([expected[True][-1] ^ 1])
        for cached in (False, True):
            for full in (False, True):
                require(run(cached, full) == 1 and output[full].raw == expected[full],
                        f'oracle mismatch for count={count}, cached={cached}, full={full}')
            require(native.siblings(branches, ACCOUNTS, count, cached, True, 1, wrong, output[True]) == 0,
                    'changed last script accepted')
        panel = []
        for trial, order in enumerate(itertools.permutations(('fresh', 'cached', 'stock'))):
            ns = {}
            for name in order:
                ns[name] = timed(stock) if name == 'stock' else timed(lambda: run(name == 'cached', True))
            h_order = ('fresh', 'cached') if trial % 2 == 0 else ('cached', 'fresh')
            h_ns = {}
            for name in h_order:
                h_ns[name] = timed(lambda: run(name == 'cached', False, hmac_repeats))
                require(output[False].raw == expected[False], 'timed HMAC output mismatch')
            row = dict(claims=count, trial=trial, full_order=order, hmac_order=h_order,
                       full_and_stock_thread_ns=ns, hmac_thread_ns=h_ns, hmac_repeats=hmac_repeats)
            rows.append(row)
            panel.append(row)
        full_ns = [r['full_and_stock_thread_ns'] for r in panel]
        h_ns = [r['hmac_thread_ns'] for r in panel]
        med = statistics.median
        summary[str(count)] = {
            'median_full_us_per_branch': {k: med(r[k] / (1000 * ACCOUNTS) for r in full_ns) for k in ('fresh', 'cached')},
            'median_hmac_ns_per_child_including_setup': {k: med(r[k] / (ACCOUNTS * count * hmac_repeats) for r in h_ns) for k in ('fresh', 'cached')},
            'median_paired_full_fresh_over_cached': med(r['fresh'] / r['cached'] for r in full_ns),
            'median_paired_hmac_fresh_over_cached': med(r['fresh'] / r['cached'] for r in h_ns),
            'full_cached_faster_pairs': sum(r['cached'] < r['fresh'] for r in full_ns),
            'median_stock_block_ms': med(r['stock'] / 1e6 for r in full_ns),
            'median_paired_stock_checks_per_branch': {k: med((r[k] / ACCOUNTS) / (r['stock'] / STOCK) for r in full_ns) for k in ('fresh', 'cached')},
        }
    return rows, summary


def main():
    allowed = os.sched_getaffinity(0)
    cpu = min(allowed)
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU pin failed')
    branches, digests, scripts, parities = fixtures()
    stock_inputs = stock_fixtures()
    lib = open_oqs()
    with tempfile.TemporaryDirectory() as temp:
        native, compiler, flags = build(Path(temp))
        alg = lib.OQS_SIG_new(b'ML-DSA-44')
        require(alg, 'liboqs ML-DSA-44 unavailable')
        try:
            rows, summary = measure(native, lib, alg, branches, digests, scripts, stock_inputs)
        finally:
            lib.OQS_SIG_free(alg)
        openssl_native = native.ec_version().decode()
    require(len(rows) == 18 and os.sched_getaffinity(0) == {cpu}, 'incomplete pinned panel')
    record = dict(schema=1, status='PASS', cpu=cpu, machine=platform.machine(), kernel=platform.release(),
                  cpu_model=next((s.split(':', 1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')), platform.machine()),
                  python=platform.python_version(), compiler=compiler, compiler_flags=flags,
                  native_openssl=openssl_native, python_openssl=ssl.OPENSSL_VERSION,
                  liboqs=lib.OQS_version().decode(), accounts=ACCOUNTS, width=WIDTH, stock_block_checks=STOCK,
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  expected_scripts_sha256=hashlib.sha256(b''.join(b''.join(r) for r in scripts)).hexdigest(),
                  internal_key_parities=parities, stock_corpus_sha256=hashlib.sha256(b''.join(stock_inputs)).hexdigest(),
                  timing='CLOCK_THREAD_CPUTIME_ID via Python thread_time_ns around one native batch per interval',
                  scope='Warm OpenSSL secp256k1 public branch-to-script checks, including branch parse, HMAC setup, child derivation, TapTweak and comparison with every expected script. Inputs start at the external branch. Stock ML-DSA-44 is a same-core comparator. Account-to-branch derivation, proof reception, Bitcoin Core libsecp256k1 performance and host qualification are outside this measurement.',
                  rows=rows, summary=summary)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, prefix=DATASET.stem + '.', suffix='.tmp', delete=False) as out:
        pending = Path(out.name)
        try:
            json.dump(record, out, indent=2, allow_nan=False)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            pending.unlink(missing_ok=True)
            raise
    try:
        require(len(json.loads(pending.read_text())['rows']) == len(rows), 'dataset readback failed')
        os.replace(pending, DATASET)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'summary': summary}))


if __name__ == '__main__':
    main()

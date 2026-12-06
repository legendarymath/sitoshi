"""Measure transaction-scoped Falcon public-key expansion on valid payment fixtures."""
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import os
import platform
import random
import shlex
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/falcon512_sweep_key_expansion.json'
SCHEME = 'Falcon-padded-512'
KEY_COUNTS = (1, 4, 6, 7, 16, 32)
PATHS = ('stock', 'expand_each_input', 'expand_on_first_use')
NINPUT = 32
ORDERS = tuple(itertools.permutations(range(len(PATHS))))


NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <openssl/evp.h>

enum { N = 512, Q = 12289, INPUTS = 32, PK = 897, SIG = 666 };
typedef uint16_t poly[N];
extern int OQS_SIG_verify(const void *, const uint8_t *, size_t,
                          const uint8_t *, size_t, const uint8_t *);
static poly twist, untwist, rev;
static uint16_t roots[2][N];

static unsigned mul(unsigned a, unsigned b) { return a * b % Q; }
static unsigned power(unsigned a, unsigned e) {
    unsigned out = 1;
    while (e) {
        if (e & 1) out = mul(out, a);
        a = mul(a, a);
        e >>= 1;
    }
    return out;
}

int prepare(void) {
    unsigned psi = 0;
    for (unsigned a = 2; a < Q; ++a) {
        psi = power(a, (Q - 1) / (2 * N));
        if (power(psi, N) == Q - 1) break;
    }
    if (power(psi, N) != Q - 1) return 0;
    unsigned inv = power(psi, Q - 2);
    twist[0] = 1;
    untwist[0] = power(N, Q - 2);
    for (unsigned i = 1; i < N; ++i) {
        twist[i] = mul(twist[i - 1], psi);
        untwist[i] = mul(untwist[i - 1], inv);
        rev[i] = (rev[i >> 1] >> 1) | ((i & 1) * (N / 2));
    }
    for (unsigned dir = 0; dir < 2; ++dir) {
        unsigned base = dir ? inv : psi;
        for (unsigned half = 1; half < N; half <<= 1) {
            unsigned step = power(base, N / half);
            roots[dir][half] = 1;
            for (unsigned j = 1; j < half; ++j)
                roots[dir][half + j] = mul(roots[dir][half + j - 1], step);
        }
    }
    return 1;
}

static void transform(poly a, unsigned inverse) {
    for (unsigned i = 0; i < N; ++i) {
        if (i < rev[i]) {
            uint16_t t = a[i]; a[i] = a[rev[i]]; a[rev[i]] = t;
        }
    }
    for (unsigned half = 1; half < N; half <<= 1) {
        for (unsigned start = 0; start < N; start += 2 * half) {
            for (unsigned j = 0; j < half; ++j) {
                unsigned i = start + j;
                unsigned u = a[i], v = mul(a[i + half], roots[inverse][half + j]);
                unsigned sum = u + v;
                a[i] = sum >= Q ? sum - Q : sum;
                a[i + half] = u >= v ? u - v : u + Q - v;
            }
        }
    }
}

static int expand(const uint8_t *pk, poly h) {
    if (pk[0] != 9) return 0;
    uint32_t acc = 0;
    unsigned have = 0, pos = 1;
    for (unsigned i = 0; i < N; ++i) {
        while (have < 14) { acc = (acc << 8) | pk[pos++]; have += 8; }
        have -= 14;
        unsigned x = (acc >> have) & 16383;
        if (x >= Q) return 0;
        h[i] = mul(x, twist[i]);
    }
    transform(h, 0);
    return pos == PK && have == 0;
}

struct reader { const uint8_t *p, *end; uint32_t acc; unsigned have; };
static int bits(struct reader *r, unsigned width) {
    while (r->have < width) {
        if (r->p == r->end) return -1;
        r->acc = (r->acc << 8) | *r->p++;
        r->have += 8;
    }
    r->have -= width;
    return (int)((r->acc >> r->have) & ((1u << width) - 1));
}

static int challenge(const uint8_t *nonce, const uint8_t *msg, poly c) {
    uint8_t first[1224];
    uint8_t *buf = first;
    size_t len = sizeof(first);
    int success = 0;
    for (;;) {
        EVP_MD_CTX *ctx = EVP_MD_CTX_new();
        int ok = ctx && EVP_DigestInit_ex(ctx, EVP_shake256(), NULL) == 1
            && EVP_DigestUpdate(ctx, nonce, 40) == 1
            && EVP_DigestUpdate(ctx, msg, 32) == 1
            && EVP_DigestFinalXOF(ctx, buf, len) == 1;
        EVP_MD_CTX_free(ctx);
        if (!ok) break;
        unsigned count = 0;
        for (size_t j = 0; j < len && count < N; j += 2) {
            unsigned w = ((unsigned)buf[j] << 8) | buf[j + 1];
            if (w < 5 * Q) c[count++] = w % Q;
        }
        if (count == N) { success = 1; break; }
        if (len > SIZE_MAX / 2) break;
        len *= 2;
        if (buf != first) free(buf);
        buf = malloc(len);
        if (!buf) break;
    }
    if (buf != first) free(buf);
    return success;
}

static int verify_expanded(const poly h, const uint8_t *sig, const uint8_t *msg) {
    if (sig[0] != 0x39) return 0;
    struct reader r = { sig + 41, sig + SIG, 0, 0 };
    poly product, c;
    uint64_t norm = 0;
    for (unsigned i = 0; i < N; ++i) {
        int head = bits(&r, 8);
        if (head < 0) return 0;
        int mag = head & 127;
        for (;;) {
            int bit = bits(&r, 1);
            if (bit < 0) return 0;
            if (bit) break;
            mag += 128;
            if (mag > 2047) return 0;
        }
        if ((head & 128) && mag == 0) return 0;
        norm += (unsigned)(mag * mag);
        product[i] = mul((head & 128) ? Q - mag : mag, twist[i]);
    }
    if (r.acc & ((1u << r.have) - 1)) return 0;
    while (r.p < r.end) if (*r.p++) return 0;
    if (!challenge(sig + 1, msg, c)) return -1;
    transform(product, 0);
    for (unsigned i = 0; i < N; ++i) product[i] = mul(product[i], h[i]);
    transform(product, 1);
    for (unsigned i = 0; i < N; ++i) {
        int x = (int)c[i] - (int)mul(product[i], untwist[i]);
        if (x > Q / 2) x -= Q;
        if (x < -Q / 2) x += Q;
        norm += (unsigned)(x * x);
    }
    return norm <= 34034726u;
}

int sweep(void *scheme, unsigned mode, unsigned keys, const uint8_t *pk,
          const uint8_t *index, const uint8_t *msg, const uint8_t *sig,
          unsigned *expansions) {
    poly cache[INPUTS], scratch;
    uint8_t seen[INPUTS] = {0};
    *expansions = 0;
    if (mode > 2 || !keys || keys > INPUTS) return -1;
    for (unsigned i = 0; i < INPUTS; ++i) {
        unsigned k = index[i];
        if (k >= keys) return -1;
        const uint8_t *key = pk + k * PK, *s = sig + i * SIG, *m = msg + i * 32;
        if (mode == 0) {
            if (OQS_SIG_verify(scheme, m, 32, s, SIG, key) != 0) return 0;
            continue;
        }
        uint16_t *h = mode == 1 ? scratch : cache[k];
        if (mode == 1 || !seen[k]) {
            if (!expand(key, h)) return 0;
            ++*expansions;
            seen[k] = 1;
        }
        int result = verify_expanded(h, s, m);
        if (result != 1) return result;
    }
    return 1;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(k, i):
    return hashlib.sha256(b'Sitoshi/Falcon/sweep/fixture/v1\x00' + bytes([k, i])).digest()


def make_fixtures(oqs):
    from contextlib import ExitStack
    rows = []
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(SCHEME)) for _ in range(NINPUT)]
        keys = [s.generate_keypair() for s in signers]
        require(len(set(keys)) == NINPUT, 'duplicate generated public key')
        for k in KEY_COUNTS:
            inputs = []
            for i in range(NINPUT):
                slot = i % k
                msg = digest(k, i)
                sig = signers[slot].sign(msg)
                require(signers[slot].verify(msg, sig, keys[slot]), 'stock fixture verification')
                inputs.append({'key': slot, 'message': msg.hex(), 'signature': sig.hex()})
            rows.append({'keys': [key.hex() for key in keys[:k]], 'inputs': inputs})
    return rows


def native_library(tmp):
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(None, 5)
        if len(parts) == 6 and parts[5].startswith('/'):
            path = Path(parts[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve())
    require(len(paths) == 1, f'expected one loaded liboqs shared object, found {paths}')
    oqs_path = paths.pop()
    source = tmp / 'sweep.c'
    output = tmp / 'sweep.so'
    source.write_text(NATIVE)
    cc = shlex.split(os.environ.get('CC') or 'cc')
    flags = ['-std=c99', '-O3', '-fPIC', '-shared', '-Wall', '-Wextra']
    subprocess.run([*cc, *flags, str(source), str(oqs_path), '-lcrypto', '-o', str(output)], check=True)
    lib = ct.CDLL(str(output))
    lib.prepare.argtypes = []
    lib.prepare.restype = ct.c_int
    require(lib.prepare() == 1, 'ring initialization')
    lib.sweep.argtypes = [ct.c_void_p, ct.c_uint, ct.c_uint, *([ct.c_char_p] * 4), ct.POINTER(ct.c_uint)]
    lib.sweep.restype = ct.c_int
    stock = ct.CDLL(str(oqs_path))
    stock.OQS_SIG_new.argtypes = [ct.c_char_p]
    stock.OQS_SIG_new.restype = ct.c_void_p
    stock.OQS_SIG_free.argtypes = [ct.c_void_p]
    stock.OQS_SIG_free.restype = None
    compiler = subprocess.check_output([*cc, '--version'], text=True).splitlines()[0]
    meta = {'compiler': compiler, 'flags': flags, 'liboqs': str(oqs_path),
            'liboqs_sha256': hashlib.sha256(oqs_path.read_bytes()).hexdigest()}
    return lib, stock, meta


def buffers(row, k):
    keys = [bytes.fromhex(x) for x in row['keys']]
    require(len(keys) == len(set(keys)) == k and all(len(x) == 897 for x in keys), 'key bank')
    inputs = row['inputs']
    require(len(inputs) == NINPUT, 'input count')
    ids = bytes(x['key'] for x in inputs)
    messages = [bytes.fromhex(x['message']) for x in inputs]
    sigs = [bytes.fromhex(x['signature']) for x in inputs]
    require(ids == bytes(i % k for i in range(NINPUT)), 'reference layout')
    require(messages == [digest(k, i) for i in range(NINPUT)], 'payment digests')
    require(all(len(s) == 666 for s in sigs), 'signature framing')
    return (b''.join(keys), ids, b''.join(messages), b''.join(sigs))


def flip(data, offset):
    return data[:offset] + bytes([data[offset] ^ 1]) + data[offset + 1:]


def check_paths(lib, scheme, k, args):
    keys, ids, msgs, sigs = args
    cases = [(args, 1), ((keys, ids, flip(msgs, 31 * 32), sigs), 0),
             ((keys, ids, msgs, flip(sigs, 31 * 666 + 1)), 0)]
    if k > 1:
        changed = ids[:-1] + bytes([(ids[-1] + 1) % k])
        cases.append(((keys, changed, msgs, sigs), 0))
    for mode in range(len(PATHS)):
        for payload, expected in cases:
            expansions = ct.c_uint()
            result = lib.sweep(scheme, mode, k, *payload, ct.byref(expansions))
            require(result == expected, f'fixture check k={k} path={PATHS[mode]} expected={expected}')
            if expected:
                require(expansions.value == (0, NINPUT, k)[mode], 'expansion count')


def measure(lib, scheme, k, args):
    rng = random.Random(1919 + k)
    samples = []
    for _ in range(3):
        orders = list(ORDERS)
        rng.shuffle(orders)
        for order in orders:
            times = {}
            for mode in order:
                expansions = ct.c_uint()
                ptr = ct.byref(expansions)
                begin = time.thread_time_ns()
                result = lib.sweep(scheme, mode, k, *args, ptr)
                elapsed = time.thread_time_ns() - begin
                require(result == 1 and expansions.value == (0, NINPUT, k)[mode], 'timed sweep')
                times[PATHS[mode]] = elapsed
            samples.append({'order': [PATHS[i] for i in order], 'cpu_ns': times})
    return samples


def summarize(samples):
    expected = sorted(tuple(PATHS[i] for i in order) for order in ORDERS)
    require(len(samples) == 18, 'round count')
    for start in range(0, 18, 6):
        require(sorted(tuple(r['order']) for r in samples[start:start + 6]) == expected, 'timing order')
    times = [r['cpu_ns'] for r in samples]
    for row in times:
        require(set(row) == set(PATHS) and all(type(x) is int and x > 0 for x in row.values()), 'CPU samples')
    paired = [r[PATHS[2]] / r[PATHS[1]] for r in times]
    return {'median_sweep_cpu_ns': {p: statistics.median(r[p] for r in times) for p in PATHS},
            'median_paired_first_use_over_each_input': statistics.median(paired),
            'rounds_first_use_faster_than_each_input': sum(x < 1 for x in paired)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='replay the saved public dataset')
    opt = parser.parse_args()
    import oqs
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'single-core affinity')
    source_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    if opt.check:
        report = json.loads(DATA.read_text())
        require(report['schema'] == 1 and report['scheme'] == SCHEME and report['source_sha256'] == source_hash, 'dataset provenance')
        rows = report['panels']
    else:
        rows = make_fixtures(oqs)
    require(len(rows) == len(KEY_COUNTS), 'panel count')
    with tempfile.TemporaryDirectory() as work:
        lib, stock, build = native_library(Path(work))
        scheme = stock.OQS_SIG_new(SCHEME.encode('ascii'))
        require(scheme, 'stock Falcon initialization')
        try:
            for k, row in zip(KEY_COUNTS, rows):
                args = buffers(row, k)
                check_paths(lib, scheme, k, args)
                if opt.check:
                    require(row['summary'] == summarize(row['samples']), 'stored timing summary')
                else:
                    row['samples'] = measure(lib, scheme, k, args)
                    row['summary'] = summarize(row['samples'])
        finally:
            stock.OQS_SIG_free(scheme)
    if not opt.check:
        model = next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine())
        report = {'schema': 1, 'scheme': SCHEME, 'source_sha256': source_hash, 'cpu': cpu,
                  'cpu_model': model, 'platform': platform.platform(), 'build': build,
                  'scope': 'Warm valid 32-input sweeps with pre-resolved key indices and fixture digests. Thread CPU includes one Python/native call per sweep. The two scalar paths share arithmetic. Stock liboqs is an independent baseline. Cache lifetime is one sweep. Consensus parsing, sighash construction and commitment lookup are outside the timer.',
                  'panels': rows}
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=DATA.parent) as staging:
            staged = Path(staging) / DATA.name
            staged.write_text(json.dumps(report, sort_keys=True, indent=2) + '\n')
            require(json.loads(staged.read_text()) == report, 'dataset serialization')
            staged.replace(DATA)
    print(json.dumps({'status': 'PASS', 'action': 'replay' if opt.check else 'measure',
                      'dataset': str(DATA.relative_to(ROOT)), 'sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(),
                      'panels': [{'keys': k, **row['summary']} for k, row in zip(KEY_COUNTS, rows)]}, sort_keys=True))


if __name__ == '__main__':
    main()

"""Measure Falcon public-key materialization after an FE-1 slot is resolved.

Run from any directory with python3. Uses the host liboqs and a C99 compiler.
The evaluation table uses natural order at the odd powers of a primitive
1024th root. It is a private verifier representation, not a wire encoding.
The benchmark starts with authenticated evaluations. Admission, slot lookup,
cold-cache behavior and disclosure validation are outside the timed paths.
"""
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import shlex
import statistics
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'fe1_r5_reference_key_materialization.json'
PATHS = ('stock', 'stored', 'rebuild')
BATCH = 256
PASSES = 18

NATIVE = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define N 512u
#define Q 12289u
#define BATCH 256u
#define PK 897u
#define SIG 666u
#define MSG 32u

typedef uint16_t poly[N];
static poly forward, backward, twist, unscale, reversal;
static poly evaluation[BATCH];
static uint8_t original[BATCH][PK], stored[BATCH][PK];
static uint8_t messages[BATCH][MSG], signatures[BATCH][SIG];
static OQS_SIG *algorithm;

static void need(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "FAIL %s\n", what); exit(1); }
}
static uint64_t now_ns(void) {
    struct timespec t;
    need(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * 1000000000ull + (uint64_t)t.tv_nsec;
}
static unsigned mul(unsigned a, unsigned b) { return a * b % Q; }
static unsigned power(unsigned a, unsigned e) {
    unsigned result = 1;
    while (e) {
        if (e & 1u) result = mul(result, a);
        a = mul(a, a);
        e >>= 1;
    }
    return result;
}
static unsigned init_tables(void) {
    unsigned psi = 2;
    while (psi < Q && power(psi, N) != Q - 1) ++psi;
    need(psi < Q, "primitive root");
    unsigned inverse_psi = power(psi, Q - 2), inverse_n = power(N, Q - 2);
    for (unsigned i = 0; i < N; ++i) {
        unsigned x = i, rev = 0;
        for (unsigned span = N; span > 1; span >>= 1) {
            rev = (rev << 1) | (x & 1u);
            x >>= 1;
        }
        reversal[i] = rev;
        twist[i] = power(psi, i);
        unscale[i] = mul(inverse_n, power(inverse_psi, i));
    }
    for (unsigned half = 1; half < N; half <<= 1) {
        unsigned step = power(psi, N / half), inv = power(step, Q - 2);
        forward[half] = backward[half] = 1;
        for (unsigned j = 1; j < half; ++j) {
            forward[half+j] = mul(forward[half+j-1], step);
            backward[half+j] = mul(backward[half+j-1], inv);
        }
    }
    return psi;
}
static void transform(poly a, const poly table) {
    for (unsigned i = 0; i < N; ++i) {
        unsigned j = reversal[i];
        if (i < j) { uint16_t v = a[i]; a[i] = a[j]; a[j] = v; }
    }
    for (unsigned h = 1; h < N; h <<= 1) {
        for (unsigned base = 0; base < N; base += 2*h) {
            for (unsigned j = 0; j < h; ++j) {
                unsigned u = a[base+j], v = mul(a[base+h+j], table[h+j]);
                a[base+j] = u + v >= Q ? u + v - Q : u + v;
                a[base+h+j] = u >= v ? u - v : u + Q - v;
            }
        }
    }
}
static void evaluate(poly a) {
    for (unsigned i = 0; i < N; ++i) a[i] = mul(a[i], twist[i]);
    transform(a, forward);
}
static void unpack_evaluations(const uint8_t key[PK], poly out) {
    unsigned pos = 1, bits = 0;
    uint32_t acc = 0;
    need(key[0] == 9, "Falcon-512 header");
    for (unsigned i = 0; i < N; ++i) {
        while (bits < 14) { acc = (acc << 8) | key[pos++]; bits += 8; }
        bits -= 14;
        out[i] = (acc >> bits) & 16383u;
        need(out[i] < Q, "canonical public coefficient");
    }
    need(pos == PK && bits == 0, "public key length");
    evaluate(out);
}
static void materialize(const poly values, uint8_t key[PK]) {
    poly a;
    memcpy(a, values, sizeof(a));
    transform(a, backward);
    key[0] = 9;
    unsigned pos = 1, bits = 0;
    uint32_t acc = 0;
    for (unsigned i = 0; i < N; ++i) {
        acc = (acc << 14) | mul(a[i], unscale[i]);
        bits += 14;
        while (bits >= 8) { bits -= 8; key[pos++] = (uint8_t)(acc >> bits); }
    }
    need(pos == PK && bits == 0, "packed key length");
}
static int verifies(unsigned i, const uint8_t *key) {
    return OQS_SIG_verify(algorithm, messages[i], MSG, signatures[i], SIG, key) == OQS_SUCCESS;
}
static void fixture(unsigned keys) {
    uint8_t *secret = malloc(algorithm->length_secret_key);
    need(secret != NULL, "secret allocation");
    for (unsigned i = 0; i < BATCH; ++i) {
        for (unsigned j = 0; j < MSG; ++j) messages[i][j] = (uint8_t)(i + 17*j);
    }
    for (unsigned k = 0; k < keys; ++k) {
        need(OQS_SIG_keypair(algorithm, original[k], secret) == OQS_SUCCESS, "keypair");
        for (unsigned prev = 0; prev < k; ++prev)
            need(memcmp(original[prev], original[k], PK) != 0, "distinct fixture keys");
        unpack_evaluations(original[k], evaluation[k]);
        for (unsigned i = k; i < BATCH; i += keys) {
            size_t size = 0;
            need(OQS_SIG_sign(algorithm, signatures[i], &size, messages[i], MSG, secret) == OQS_SUCCESS && size == SIG, "sign");
        }
    }
    OQS_MEM_secure_free(secret, algorithm->length_secret_key);
    uint64_t begin = now_ns();
    for (unsigned k = 0; k < keys; ++k) materialize(evaluation[k], stored[k]);
    uint64_t elapsed = now_ns() - begin;
    for (unsigned k = 0; k < keys; ++k)
        need(memcmp(original[k], stored[k], PK) == 0, "byte-exact reconstructed key");
    messages[0][0] ^= 1;
    need(!verifies(0, stored[0]), "changed message accepted");
    messages[0][0] ^= 1;
    poly changed;
    uint8_t other[PK];
    memcpy(changed, evaluation[0], sizeof(changed));
    changed[0] = (changed[0] + 1u) % Q;
    materialize(changed, other);
    need(memcmp(other, stored[0], PK) != 0 && !verifies(0, other), "changed evaluation accepted");
    printf("insert %u %llu\n", keys, (unsigned long long)elapsed);
}
static uint64_t batch(unsigned keys, unsigned path) {
    uint8_t scratch[PK];
    unsigned accepted = 0;
    uint64_t begin = now_ns();
    for (unsigned i = 0; i < BATCH; ++i) {
        unsigned k = keys == 1 ? 0 : i;
        const uint8_t *key = original[k];
        if (path == 1) key = stored[k];
        if (path == 2) { materialize(evaluation[k], scratch); key = scratch; }
        accepted += verifies(i, key);
    }
    uint64_t elapsed = now_ns() - begin;
    need(accepted == BATCH && elapsed > 0, "reference batch");
    return elapsed;
}
int main(void) {
    cpu_set_t allowed, one;
    need(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read affinity");
    int core = 0;
    while (core < CPU_SETSIZE && !CPU_ISSET(core, &allowed)) ++core;
    need(core < CPU_SETSIZE, "allowed core");
    CPU_ZERO(&one); CPU_SET(core, &one);
    need(sched_setaffinity(0, sizeof(one), &one) == 0, "pin core");
    unsigned psi = init_tables();
    poly x = {0}; x[1] = 1; evaluate(x);
    for (unsigned i = 0; i < N; ++i) need(x[i] == power(psi, 2*i+1), "odd-power ordering");
    algorithm = OQS_SIG_new("Falcon-padded-512");
    need(algorithm && algorithm->length_public_key == PK && algorithm->length_signature == SIG, "liboqs Falcon profile");
    printf("host %d %s\n", core, OQS_version());
    const unsigned orders[6][3] = {{0,1,2},{1,2,0},{2,0,1},{2,1,0},{0,2,1},{1,0,2}};
    for (unsigned keys = 1; keys <= BATCH; keys *= BATCH) {
        fixture(keys);
        for (unsigned p = 0; p < 3; ++p) batch(keys, p);
        for (unsigned r = 0; r < 18; ++r) {
            const unsigned *order = orders[(r + r/6) % 6];
            uint64_t samples[3];
            for (unsigned j = 0; j < 3; ++j) samples[order[j]] = batch(keys, order[j]);
            printf("sample %u %u %u%u%u %llu %llu %llu\n", keys, r, order[0], order[1], order[2], (unsigned long long)samples[0], (unsigned long long)samples[1], (unsigned long long)samples[2]);
        }
    }
    OQS_SIG_free(algorithm);
    return 0;
}
'''


def run_native():
    cc = shlex.split(os.environ.get('CC') or 'cc')
    flags = ['-O3', '-std=c99', '-I/usr/local/include']
    libs = ['-L/usr/local/lib', '-L/usr/local/lib64', '-Wl,-rpath,/usr/local/lib', '-Wl,-rpath,/usr/local/lib64', '-loqs', '-lcrypto', '-pthread', '-lm']
    with tempfile.TemporaryDirectory() as tmp:
        source, exe = Path(tmp) / 'reference.c', Path(tmp) / 'reference'
        source.write_text(NATIVE, encoding='utf-8')
        subprocess.run([*cc, *flags, str(source), '-o', str(exe), *libs], check=True, timeout=60)
        lines = subprocess.check_output([str(exe)], text=True, timeout=150).splitlines()
    compiler = subprocess.check_output([*cc, '--version'], text=True).splitlines()[0]
    return lines, compiler, flags + libs


def measure():
    lines, compiler, flags = run_native()
    host, core, version = lines[0].split(maxsplit=2)
    if host != 'host':
        raise ValueError('missing native host record')
    rows, insertions = {1: [], BATCH: []}, {}
    for line in lines[1:]:
        kind, raw_keys, *values = line.split()
        keys = int(raw_keys)
        if kind == 'insert' and keys in rows and keys not in insertions and len(values) == 1:
            insertions[keys] = int(values[0])
            continue
        if kind != 'sample' or keys not in rows or len(values) != 5:
            raise ValueError(f'unexpected record {line!r}')
        index, order, *times = values
        times = list(map(int, times))
        if int(index) != len(rows[keys]) or sorted(order) != list('012') or min(times) <= 0:
            raise ValueError(f'invalid sample {line!r}')
        rows[keys].append({'pass': int(index), 'order': [PATHS[int(p)] for p in order], 'batch_thread_ns': dict(zip(PATHS, times))})
    profiles = []
    for keys, samples in rows.items():
        orders = [tuple(s['order']) for s in samples]
        if len(samples) != PASSES or any(orders.count(p) != 3 for p in itertools.permutations(PATHS)) or insertions.get(keys, 0) <= 0:
            raise ValueError('incomplete or unbalanced workload')
        timings = [s['batch_thread_ns'] for s in samples]
        comparison = {}
        for path in PATHS[1:]:
            paired = [t[path] / t['stock'] for t in timings]
            comparison[path] = {'median_paired_ratio': statistics.median(paired), 'max_paired_ratio': max(paired), 'batches_above_1p10': sum(10*t[path] > 11*t['stock'] for t in timings)}
        profiles.append({'distinct_keys': keys, 'payments': BATCH, 'insertion_materialize_thread_ns_total': insertions[keys], 'median_thread_ns_per_payment': {p: statistics.median(t[p] for t in timings) / BATCH for p in PATHS}, 'comparison_to_stock': comparison, 'samples': samples})
    return {'instrument_status': 'PASS', 'proposal': 'SIT-BIP-0304 R5.1', 'scope': 'Warm resolved slots, local odd-power evaluation representation, stock liboqs verification in all paths. Insertion timing covers only converting evaluations to standard public keys. Each CPU ratio describes this host and implementation.', 'architecture': platform.machine(), 'kernel': platform.release(), 'pinned_cpu': int(core), 'clock': 'CLOCK_THREAD_CPUTIME_ID', 'liboqs': version, 'compiler': compiler, 'flags': flags, 'instrument_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'profiles': profiles}


def main():
    report = measure()
    encoded = (json.dumps(report, indent=2, allow_nan=False) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as f:
        tmp = Path(f.name)
    try:
        tmp.write_bytes(encoded)
        if json.loads(tmp.read_bytes()) != report:
            raise ValueError('dataset round trip failed')
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'instrument_status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(encoded).hexdigest(), 'profiles': [{k: v for k, v in profile.items() if k != 'samples'} for profile in report['profiles']]}))


if __name__ == '__main__':
    main()

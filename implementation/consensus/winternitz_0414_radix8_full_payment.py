"""Measure two radix-8 fixed-sum payment profiles against native ML-DSA-44.

The leading digit is one bit, followed by 85 three-bit digits in MSB order.
Profile targets, counters and hash domains are part of this fixture format.
All one-time keys are public research fixtures. Each signs one digest only.
"""
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import os
import platform
import shlex
import shutil
import statistics
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'winternitz_0414_radix8_full_payment.json'
TARGETS = (298, 377)
MODES = ('sum298', 'sum377', 'ml_dsa_44')
N = 32
REPEATS = 12
CAPS = (1,) + (7,) * 85
SIGNATURE_BYTES = 4 + 32 * len(CAPS)
H = lambda data: hashlib.sha256(data).digest()

NATIVE = r'''
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/sha.h>
#include <openssl/crypto.h>
#include <oqs/oqs.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

typedef unsigned char byte;
enum { DIGITS = 86, OTS_BYTES = 2756 };
static void domain(byte tag[3], byte kind, unsigned target) {
    tag[0] = kind;
    tag[1] = (byte) target;
    tag[2] = (byte)(target >> 8);
}
static SHA256_CTX challenge_prefix(unsigned target, const byte *pk, const byte *msg) {
    SHA256_CTX state;
    byte tag[3];
    domain(tag, 3, target);
    SHA256_Init(&state);
    SHA256_Update(&state, tag, sizeof tag);
    SHA256_Update(&state, pk, 32);
    SHA256_Update(&state, msg, 32);
    return state;
}
static unsigned digits(const SHA256_CTX *prefix, const byte counter[4], byte out[DIGITS]) {
    SHA256_CTX ctx = *prefix;
    byte h[32];
    SHA256_Update(&ctx, counter, 4);
    SHA256_Final(h, &ctx);
    unsigned sum = out[0] = h[0] >> 7;
    unsigned bit = 1;
    for (unsigned i = 1; i < DIGITS; ++i) {
        unsigned value = 0;
        for (unsigned j = 0; j < 3; ++j, ++bit)
            value = 2 * value + ((h[bit / 8] >> (7 - bit % 8)) & 1u);
        out[i] = (byte)value;
        sum += value;
    }
    return sum;
}
uint64_t first_counter(unsigned target, const byte *pk, const byte *msg) {
    const SHA256_CTX prefix = challenge_prefix(target, pk, msg);
    byte d[DIGITS];
    for (uint64_t k = 0; k <= UINT32_MAX; ++k) {
        byte le[4] = {(byte)k, (byte)(k >> 8), (byte)(k >> 16), (byte)(k >> 24)};
        if (digits(&prefix, le, d) == target) return k;
    }
    return UINT64_MAX;
}
static int ots_verify(unsigned target, const byte *pk, const byte *msg, const byte *sig) {
    byte d[DIGITS], root[32], tag[3], step[37];
    const SHA256_CTX prefix = challenge_prefix(target, pk, msg);
    if (digits(&prefix, sig, d) != target) return 0;
    SHA256_CTX commit;
    domain(tag, 2, target);
    SHA256_Init(&commit);
    SHA256_Update(&commit, tag, sizeof tag);
    domain(step, 1, target);
    for (unsigned i = 0; i < DIGITS; ++i) {
        const unsigned end = i == 0 ? 1 : 7;
        step[3] = (byte)i;
        memcpy(step + 5, sig + 4 + 32 * i, 32);
        for (unsigned j = d[i]; j < end; ++j) {
            SHA256_CTX ctx;
            step[4] = (byte)j;
            SHA256_Init(&ctx);
            SHA256_Update(&ctx, step, sizeof step);
            SHA256_Final(step + 5, &ctx);
        }
        SHA256_Update(&commit, step + 5, 32);
    }
    SHA256_Final(root, &commit);
    return memcmp(root, pk, 32) == 0;
}
OQS_SIG *new_ml(void) { return OQS_SIG_new("ML-DSA-44"); }
void free_ml(OQS_SIG *ctx) { OQS_SIG_free(ctx); }
const char *oqs_version(void) { return OQS_version(); }
const char *crypto_version(void) { return OpenSSL_version(OPENSSL_VERSION); }
int panel(unsigned target, unsigned n, unsigned reps, const byte *messages,
          const byte *keys, const byte *signatures, OQS_SIG *ml) {
    if (target != 0 && target != 298 && target != 377) return 0;
    if (target == 0 && (!ml || ml->length_public_key != 1312 || ml->length_signature != 2420)) return 0;
    for (unsigned r = 0; r < reps; ++r) {
        for (unsigned i = 0; i < n; ++i) {
            const byte *msg = messages + 32 * i;
            if (target == 0) {
                if (OQS_SIG_verify(ml, msg, 32, signatures + 2420 * i, 2420, keys + 1312 * i) != OQS_SUCCESS) return 0;
            } else if (!ots_verify(target, keys + 32 * i, msg, signatures + OTS_BYTES * i)) return 0;
        }
    }
    return 1;
}
'''

def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def build(directory):
    source = Path(directory) / 'verify.c'
    binary = Path(directory) / 'verify.so'
    source.write_text(NATIVE, encoding='utf-8')
    flags = []
    if shutil.which('pkg-config'):
        found = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], text=True, capture_output=True)
        if found.returncode == 0:
            flags = shlex.split(found.stdout)
    if not flags:
        # The Python binding already loaded the exact installation used for signing.
        mapped = [Path(line.split()[-1]) for line in Path('/proc/self/maps').read_text().splitlines() if '/liboqs.so' in line]
        require(mapped, 'liboqs installation path unavailable')
        libdir = mapped[0].parent
        flags = ['-I' + str(libdir.parent / 'include'), str(mapped[0]), '-Wl,-rpath,' + str(libdir)]
    cc = os.environ.get('CC', 'cc')
    compiler = shlex.split(cc)
    subprocess.run(compiler + ['-O3', '-std=c17', '-shared', '-fPIC', str(source), '-o', str(binary)] + flags + ['-lcrypto'], check=True)
    lib = ct.CDLL(str(binary))
    ptr = ct.c_char_p
    lib.first_counter.argtypes = [ct.c_uint, ptr, ptr]
    lib.first_counter.restype = ct.c_uint64
    lib.panel.argtypes = [ct.c_uint, ct.c_uint, ct.c_uint, ptr, ptr, ptr, ct.c_void_p]
    lib.panel.restype = ct.c_int
    lib.new_ml.restype = ct.c_void_p
    lib.free_ml.argtypes = [ct.c_void_p]
    lib.free_ml.restype = None
    lib.oqs_version.restype = ptr
    lib.crypto_version.restype = ptr
    version = subprocess.check_output(compiler + ['--version'], text=True).splitlines()[0]
    return lib, version


def tag(kind, target):
    return bytes([kind]) + target.to_bytes(2, 'little')


def decode(target, key, message, counter):
    value = int.from_bytes(H(tag(3, target) + key + message + counter), 'big')
    return [value >> 255] + [(value >> shift) & 7 for shift in range(252, -1, -3)]


def walk(target, index, value, start, end):
    prefix = tag(1, target) + bytes([index])
    for step in range(start, end):
        value = H(prefix + bytes([step]) + value)
    return value


def commitment(target, endpoints):
    return H(tag(2, target) + b''.join(endpoints))


def oracle(target, key, message, sig):
    if len(sig) != SIGNATURE_BYTES or len(key) != 32 or len(message) != 32:
        return False
    digits = decode(target, key, message, sig[:4])
    if sum(digits) != target:
        return False
    ends = [walk(target, i, sig[4 + 32*i:36 + 32*i], d, cap) for i, (d, cap) in enumerate(zip(digits, CAPS))]
    return commitment(target, ends) == key


def make_ots(lib, target, index, message):
    seed = b'Sitoshi public radix8 fixture v1' + tag(0, target) + index.to_bytes(4, 'little')
    starts = [H(seed + bytes([i])) for i in range(len(CAPS))]
    key = commitment(target, [walk(target, i, x, 0, CAPS[i]) for i, x in enumerate(starts)])
    begin = time.thread_time_ns()
    counter = lib.first_counter(target, key, message)
    search_ns = time.thread_time_ns() - begin
    require(counter < 2**32, 'entire counter space exhausted')
    raw = counter.to_bytes(4, 'little')
    digits = decode(target, key, message, raw)
    require(sum(digits) == target, 'counter or digit convention mismatch')
    sig = raw + b''.join(walk(target, i, x, 0, digits[i]) for i, x in enumerate(starts))
    return {'pk': key.hex(), 'sig': sig.hex(), 'attempts': counter + 1, 'search_cpu_ns': search_ns}


def make_fixtures(lib):
    fixtures = []
    for i in range(N):
        message = H(b'Sitoshi synthetic payment digest v1' + i.to_bytes(4, 'little'))
        row = {'message': message.hex()}
        for target in TARGETS:
            row[f'sum{target}'] = make_ots(lib, target, i, message)
        with oqs.Signature('ML-DSA-44') as signer:
            key = signer.generate_keypair()
            row['ml_dsa_44'] = {'pk': key.hex(), 'sig': signer.sign(message).hex()}
        fixtures.append(row)
    return fixtures


def flip(data):
    return data[:-1] + bytes([data[-1] ^ 1])


def prepare(lib, ml, fixtures):
    require(len(fixtures) == N, 'fixture count')
    panels = {}
    for mode, target in zip(MODES, (*TARGETS, 0)):
        keys, messages, signatures = [], [], []
        for i, row in enumerate(fixtures):
            msg = bytes.fromhex(row['message'])
            key = bytes.fromhex(row[mode]['pk'])
            sig = bytes.fromhex(row[mode]['sig'])
            require(msg == H(b'Sitoshi synthetic payment digest v1' + i.to_bytes(4, 'little')), 'digest corpus changed')
            require((len(key), len(sig)) == ((32, SIGNATURE_BYTES) if target else (1312, 2420)), 'operand length')
            if target:
                require(oracle(target, key, msg, sig), 'hashlib replay failed')
                require(row[mode]['attempts'] == 1 + int.from_bytes(sig[:4], 'little'), 'wrong search count')
                require(row[mode]['search_cpu_ns'] > 0, 'missing signer timing')
                require(not oracle(target, key, msg, sig[:-1]), 'oracle accepted truncation')
                other = TARGETS[0] if target == TARGETS[1] else TARGETS[1]
                require(not lib.panel(other, 1, 1, msg, key, sig, ml), 'cross-profile acceptance')
            require(lib.panel(target, 1, 1, msg, key, sig, ml) == 1, 'native positive control')
            require(not lib.panel(target, 1, 1, flip(msg), key, sig, ml), 'changed digest accepted')
            require(not lib.panel(target, 1, 1, msg, key, flip(sig), ml), 'changed signature accepted')
            messages.append(msg)
            keys.append(key)
            signatures.append(sig)
        require(len(set(keys)) == N, 'key reuse')
        panels[mode] = (target, N, REPEATS, b''.join(messages), b''.join(keys), b''.join(signatures), ml)
    return panels


def measure(lib, panels):
    samples = []
    for order in itertools.permutations(MODES):
        elapsed = {}
        for mode in order:
            args = panels[mode]
            begin = time.thread_time_ns()
            ok = lib.panel(*args)
            elapsed[mode] = time.thread_time_ns() - begin
            require(ok == 1, 'measured verification failed')
        samples.append({'order': list(order), 'cpu_ns': elapsed})
    return samples


def acceptance_counts():
    counts = [1]
    for cap in CAPS:
        new = [0] * (len(counts) + cap)
        for digit in range(cap + 1):
            for i, ways in enumerate(counts):
                new[i + digit] += ways
        counts = new
    require(sum(counts) == 2**256 and sum(CAPS) == 596, 'digit population')
    return counts


def summarize(fixtures, samples):
    require([s['order'] for s in samples] == [list(p) for p in itertools.permutations(MODES)], 'timing orders')
    counts = acceptance_counts()
    summary = {}
    for mode, target in zip(MODES, (*TARGETS, 0)):
        times = [s['cpu_ns'][mode] for s in samples]
        require(min(times) > 0, 'nonpositive batch time')
        ratios = [Fraction(s['cpu_ns'][mode], s['cpu_ns']['ml_dsa_44']) for s in samples]
        summary[mode] = {'raw_signature_B': SIGNATURE_BYTES if target else 2420, 'raw_pubkey_B': 32 if target else 1312, 'median_native_verify_us_per_payment': statistics.median(times) / (1000 * N * REPEATS), 'median_paired_verify_over_ml': float(statistics.median(ratios))}
        if target:
            attempts = [f[mode]['attempts'] for f in fixtures]
            summary[mode].update({'verify_chain_hashes': sum(CAPS) - target, 'sign_chain_hashes_after_search': target, 'eligible_challenges_of_2pow256': str(counts[target]), 'observed_attempts_min_median_max': [min(attempts), statistics.median(attempts), max(attempts)], 'median_native_counter_search_ms': statistics.median(f[mode]['search_cpu_ns'] for f in fixtures) / 1e6})
    summary['median_paired_sum377_over_sum298_verify'] = statistics.median(s['cpu_ns']['sum377'] / s['cpu_ns']['sum298'] for s in samples)
    return summary


def fixture_hash(fixtures):
    return hashlib.sha256(json.dumps(fixtures, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as directory:
        lib, compiler = build(directory)
        ml = lib.new_ml()
        require(ml, 'native ML-DSA-44 unavailable')
        try:
            if args.replay:
                data = json.loads(DATA.read_text())
                require(data['schema'] == 1 and data['repeats'] == REPEATS, 'unexpected dataset schema')
                fixtures = data['fixtures']
                require(fixture_hash(fixtures) == data['fixture_sha256'], 'fixture hash mismatch')
                prepare(lib, ml, fixtures)
                require(summarize(fixtures, data['samples']) == data['summary'], 'stored summary mismatch')
            else:
                fixtures = make_fixtures(lib)
                panels = prepare(lib, ml, fixtures)
                samples = measure(lib, panels)
                data = {'schema': 1, 'scope': 'Synthetic 32-byte digests supplied to all three native verifiers. Warm per-item verification includes challenge hashing, digit checks, chain walks and reconstruction of the 86-endpoint public commitment for OTS. Keys are supplied. Excludes transaction parsing, sighash generation, key provisioning, Merkle paths and fees. Counter-search timing excludes signing chain walks. Host timings establish neither a consensus charge nor safe one-time-key restoration.', 'host': platform.platform(), 'cpu_model': next((s.partition(':')[2].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')), platform.machine()), 'logical_cpu': cpu, 'compiler': compiler, 'liboqs': lib.oqs_version().decode(), 'openssl': lib.crypto_version().decode(), 'native_source_sha256': hashlib.sha256(NATIVE.encode()).hexdigest(), 'clock': 'thread_time_ns', 'repeats': REPEATS, 'fixtures': fixtures, 'fixture_sha256': fixture_hash(fixtures), 'samples': samples, 'summary': summarize(fixtures, samples)}
                DATA.parent.mkdir(parents=True, exist_ok=True)
                with tempfile.NamedTemporaryFile('w', dir=DATA.parent, delete=False, encoding='utf-8') as f:
                    json.dump(data, f, sort_keys=True, indent=2)
                    f.write('\n')
                    temp = f.name
                os.replace(temp, DATA)
        finally:
            lib.free_ml(ml)
    print(json.dumps({'status': 'PASS', 'replay': args.replay, 'dataset': str(DATA.relative_to(ROOT)), 'dataset_sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(), 'summary': data['summary']}, sort_keys=True))


if __name__ == '__main__':
    main()

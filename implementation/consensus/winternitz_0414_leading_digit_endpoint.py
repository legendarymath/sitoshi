"""Measure the leading-chain endpoint change for the 0414 fixed-sum rule.

This standalone fixture specifies its own hash domains, counter endian and key
commitment. It compares endpoint schedules and does not define a Bitcoin spend.
Run from any directory on the Linux benchmark pod with cc, OpenSSL and oqs.
"""
import ctypes
import hashlib
import hmac
import itertools
import json
import os
import platform
import ssl
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'winternitz_0414_leading_digit_endpoint.json'
CHAINS = 22
WIDTH = 32
TARGET = 43005
PAYMENTS = 64
FULL = 0
SHORT = 1
PROFILES = {FULL: 'uniform_endpoints', SHORT: 'short_leading_endpoint'}
WORDS = ctypes.c_uint16 * CHAINS
SOURCE = r'''
#include <stdint.h>
#include <string.h>
#include <openssl/sha.h>

/* mode 0 signs from the chain start. Mode 1 recovers the endpoint. */
int walk(unsigned profile, unsigned mode, const uint16_t *digits,
         const unsigned char *src, unsigned char *dst) {
    if (profile > 1 || mode > 1) return -1;
    int count = 0;
    for (unsigned i = 0; i < 22; ++i) {
        unsigned cap = profile == 1 && i == 0 ? 15 : 4095;
        if (digits[i] > cap) return -1;
        unsigned begin = mode == 0 ? 0 : digits[i];
        unsigned end = mode == 0 ? digits[i] : cap;
        unsigned char msg[37] = {0x57, (unsigned char)profile, (unsigned char)i};
        memcpy(msg + 5, src + 32*i, 32);
        for (unsigned step = begin; step < end; ++step) {
            SHA256_CTX ctx;
            msg[3] = (unsigned char)(step >> 8);
            msg[4] = (unsigned char)step;
            if (!SHA256_Init(&ctx) || !SHA256_Update(&ctx, msg, sizeof(msg)) ||
                !SHA256_Final(msg + 5, &ctx)) return -1;
            ++count;
        }
        memcpy(dst + 32*i, msg + 5, 32);
    }
    return count;
}
'''


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def build(directory):
    src = Path(directory) / 'walk.c'
    lib = Path(directory) / 'walk.so'
    src.write_text(SOURCE, encoding='ascii')
    subprocess.run(['cc', '-O3', '-std=c11', '-shared', '-fPIC',
                    '-Wno-deprecated-declarations', str(src), '-lcrypto', '-o', str(lib)], check=True)
    module = ctypes.CDLL(str(lib))
    module.walk.argtypes = [ctypes.c_uint, ctypes.c_uint, ctypes.POINTER(ctypes.c_uint16),
                            ctypes.c_char_p, ctypes.c_void_p]
    module.walk.restype = ctypes.c_int
    return module


def walk(module, profile, signing, digits, values):
    check(len(values) == CHAINS * WIDTH and len(digits) == CHAINS, 'chain vector length')
    out = ctypes.create_string_buffer(CHAINS * WIDTH)
    steps = module.walk(profile, 0 if signing else 1, WORDS(*digits), values, out)
    check(steps >= 0, 'native chain walk failed')
    return out.raw, steps


def digits_for(message, counter_bytes):
    number = int.from_bytes(sha(b'0414-fixture/msg/' + message + counter_bytes), 'big')
    return tuple((number >> shift) & 4095 for shift in range(252, -1, -12))


def find_counter(message):
    for counter in range(1 << 32):
        wire = counter.to_bytes(4, 'big')
        digits = digits_for(message, wire)
        if sum(digits) == TARGET:
            return wire, digits, counter + 1
    raise ValueError('counter exhausted')


def commitment(profile, endpoints):
    return sha(b'0414-fixture/pk/' + bytes([profile]) + endpoints)


def recover(module, profile, message, signature, public_key):
    if len(message) != WIDTH or len(signature) != 708 or len(public_key) != WIDTH:
        return False, 0
    digits = digits_for(message, signature[:4])
    if sum(digits) != TARGET:
        return False, 0
    ends, steps = walk(module, profile, False, digits, signature[4:])
    return hmac.compare_digest(commitment(profile, ends), public_key), steps


def independent_recover(profile, message, signature):
    # Repartition the padded bit string without the native path's shift loop.
    raw = hashlib.sha256(b'0414-fixture/msg/' + message + signature[:4]).digest()
    bits = '00000000' + ''.join(format(byte, '08b') for byte in raw)
    ds = [int(bits[j:j + 12], 2) for j in range(0, len(bits), 12)]
    check(len(ds) == 22 and ds[0] < 16 and sum(ds) == TARGET, 'reference digest')
    root = hashlib.sha256(b'0414-fixture/pk/' + bytes([profile]))
    count = 0
    for i, digit in enumerate(ds):
        limit = 15 if profile == SHORT and i == 0 else 4095
        val = signature[4 + 32*i:4 + 32*(i + 1)]
        domain = bytes([0x57, profile, i])
        for step in range(digit, limit):
            val = hashlib.sha256(domain + step.to_bytes(2, 'big') + val).digest()
            count += 1
        root.update(val)
    return root.digest(), count


def make_case(module, profile, index, message, nonce, digits):
    # Public test-vector derivation only. Each key signs exactly one digest.
    key_id = bytes([profile]) + index.to_bytes(4, 'big')
    starts = b''.join(sha(b'0414-fixture/start/' + key_id + bytes([j])) for j in range(CHAINS))
    ends, setup_steps = walk(module, profile, False, (0,) * CHAINS, starts)
    pk = commitment(profile, ends)
    opening, sign_steps = walk(module, profile, True, digits, starts)
    sig = nonce + opening
    expected = 47085 if profile == FULL else 43005
    check(len(sig) == 708 and sign_steps == TARGET, 'signature size or signer work')
    check(recover(module, profile, message, sig, pk) == (True, expected), 'native verification')
    check(independent_recover(profile, message, sig) == (pk, expected), 'independent verification')
    check(setup_steps == sign_steps + expected, 'chain accounting')
    return message, sig, pk, expected


def negative_controls(module, profile, cases):
    for i, (message, sig, pk, _) in enumerate(cases):
        other = cases[(i + 1) % len(cases)]
        changed = sig[:4] + bytes([sig[4] ^ 1]) + sig[5:]
        changed_counter = bytes([sig[0] ^ 1]) + sig[1:]
        tests = [(message, changed, pk), (message, changed_counter, pk),
                 (other[0], sig, pk), (message, sig, other[2]),
                 (message, sig[:-1], pk), (message, sig + b'\0', pk)]
        for msg, wire, key in tests:
            check(not recover(module, profile, msg, wire, key)[0], 'invalid signature accepted')
        check(not recover(module, 1 - profile, message, sig, pk)[0], 'cross-profile acceptance')


def time_batch(run):
    start = time.thread_time_ns()
    count = run()
    elapsed = time.thread_time_ns() - start
    check(count == PAYMENTS and elapsed > 0, 'incomplete timing batch')
    return elapsed


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    messages = [sha(b'0414-fixture/payment/' + i.to_bytes(4, 'big')) for i in range(PAYMENTS)]
    cases = {p: [] for p in PROFILES}
    trials = []
    with tempfile.TemporaryDirectory() as directory, oqs.Signature('ML-DSA-44') as ml_verifier:
        module = build(directory)
        ml_cases = []
        for i, msg in enumerate(messages):
            nonce, digits, attempts = find_counter(msg)
            trials.append(attempts)
            for p in PROFILES:
                cases[p].append(make_case(module, p, i, msg, nonce, digits))
            with oqs.Signature('ML-DSA-44') as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(msg)
            check(ml_verifier.verify(msg, sig, pk), 'ML-DSA positive control')
            check(not ml_verifier.verify(messages[(i + 1) % PAYMENTS], sig, pk), 'ML-DSA binding')
            ml_cases.append((msg, sig, pk))
        for p in PROFILES:
            negative_controls(module, p, cases[p])

        def run_profile(p):
            return sum(recover(module, p, msg, sig, pk) == (True, steps)
                       for msg, sig, pk, steps in cases[p])

        runs = {PROFILES[FULL]: lambda: run_profile(FULL),
                PROFILES[SHORT]: lambda: run_profile(SHORT),
                'ml_dsa_44': lambda: sum(bool(ml_verifier.verify(*row)) for row in ml_cases)}
        for run in runs.values():
            check(run() == PAYMENTS, 'warmup verification')
        samples = []
        for order in itertools.permutations(runs):
            samples.append({'order': list(order), 'thread_cpu_ns':
                            {name: time_batch(runs[name]) for name in order}})
    ratios = [s['thread_cpu_ns'][PROFILES[SHORT]] / s['thread_cpu_ns'][PROFILES[FULL]] for s in samples]
    rows = {}
    for p, name in PROFILES.items():
        rows[name] = {'signature_B': len(cases[p][0][1]), 'public_key_B': len(cases[p][0][2]),
                      'verification_steps_per_payment': cases[p][0][3],
                      'verification_steps_per_batch': sum(x[3] for x in cases[p]),
                      'fixture_sha256': sha(b''.join(m + s + k for m, s, k, _ in cases[p])).hex()}
    rows['ml_dsa_44'] = {'signature_B': len(ml_cases[0][1]), 'public_key_B': len(ml_cases[0][2]),
                         'fixture_sha256': sha(b''.join(m + s + k for m, s, k in ml_cases)).hex()}
    for name in rows:
        rows[name]['median_verify_batch_ms'] = statistics.median(s['thread_cpu_ns'][name] for s in samples) / 1e6
    result = {'status': 'PASS', 'proposal': 'sit-bip-0414-fixed-sum-winternitz-charge',
              'payments': PAYMENTS, 'cpu': cpu, 'platform': platform.platform(),
              'python': platform.python_version(), 'python_openssl': ssl.OPENSSL_VERSION,
              'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
              'script_sha256': sha(Path(__file__).read_bytes()).hex(),
              'source_c_sha256': sha(SOURCE.encode('ascii')).hex(), 'rows': rows,
              'samples': samples, 'paired_short_over_uniform': ratios,
              'median_paired_short_over_uniform': statistics.median(ratios),
              'counter_trials_by_payment': trials, 'negative_controls_per_profile': 7 * PAYMENTS,
              'independent_signature_checks': sum(map(len, cases.values())),
              'scope': 'Profile-specific commitments and synthetic payment digests. The first zero-padded digit has four significant bits. Verify timing includes digest decoding, chain walks, root hashing and Python dispatch. Key generation, counter search, transaction parsing and sighash construction are outside timing. Archived key compatibility, Core pricing, recovery from one-time-key reuse and a cryptographic security reduction remain open.'}
    DATA.parent.mkdir(exist_ok=True)
    encoded = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DATA.parent, delete=False) as tmp:
        temp_path = Path(tmp.name)
    try:
        temp_path.write_bytes(encoded)
        check(json.loads(temp_path.read_bytes()) == result, 'dataset round trip')
        os.replace(temp_path, DATA)
    finally:
        temp_path.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)),
                      'dataset_sha256': sha(encoded).hex(), 'rows': rows,
                      'median_paired_short_over_uniform': statistics.median(ratios)}))


if __name__ == '__main__':
    main()

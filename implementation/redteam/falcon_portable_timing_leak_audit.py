"""Red-Team timing audit of the integer-only Falcon-padded-512 signer (dudect style).

Turn 357 built the PQClean clean Falcon backend with general-purpose registers only and
measured 16 signatures (4.013 ms median). A hardware wallet would run this code path, so
its signing time must not depend on the secret key. This file reuses the Surveyor's
audited build (implementation/crypto/falcon_portable_signer_receipt.py) unchanged except
for the driver, and signs NCLASS * PER_CLASS times on one pinned core. Classes are
interleaved by a random schedule:
  classes 0-3  four independent secret keys, random messages
  class 4      key 0, one fixed message (the signing nonce still randomizes the hashed point)
  class 5      key 0, random messages (negative control: same population as class 0)
  class 6      key 0 plus a 50 us busy wait inside the timed window (positive control)
Welch t-tests use the dudect threshold |t| > 4.5, on all samples and on samples below the
pooled 90th percentile. Restart-like events (time > 1.4x pooled key median) are compared
across the four keys with a 4x2 chi-square (df = 3, critical 16.266 at p = 0.001).
A run is valid only if the negative control stays below 4.5 and the positive control
exceeds it. A valid run exits 0 whichever verdict it reaches; an invalid run exits 1.
Every timed signature is verified in C, and one signature per key is verified by the
installed liboqs provider. Host timing on x86-64 does not cover Cortex-M or other device
cores. On non-x86 hosts the x86 instruction audit is replaced by object hashing.
"""
import hashlib
import importlib.util
import json
import math
import os
import platform
import secrets
import statistics
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BUILDER = ROOT / 'implementation' / 'crypto' / 'falcon_portable_signer_receipt.py'
ALGORITHM = 'Falcon-padded-512'
PK_BYTES, SIG_BYTES, MSG_BYTES = 897, 666, 32
NKEYS, NCLASS, PER_CLASS = 4, 7, 500
SPIN_NS = 50000
T_LIMIT = 4.5
CHI2_DF3_P001 = 16.266
RESTART_FACTOR = 1.4
CLASSES = ['key0', 'key1', 'key2', 'key3', 'key0_fixed_message',
           'key0_negative_control', 'key0_plus_50us_positive_control']

DRIVER_TEMPLATE = r'''#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "api.h"
#define F(name) PQCLEAN_FALCONPADDED512_CLEAN_ ## name
#define NKEYS @NKEYS@
#define NCLASS @NCLASS@
#define SPIN_NS @SPIN_NS@ULL
_Static_assert(F(CRYPTO_PUBLICKEYBYTES) == 897, "public key framing");
_Static_assert(F(CRYPTO_BYTES) == 666, "signature framing");
static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}
static uint64_t state;
static uint64_t step(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state; }
static uint8_t pk[NKEYS][F(CRYPTO_PUBLICKEYBYTES)], sk[NKEYS][F(CRYPTO_SECRETKEYBYTES)];
int main(void) {
    uint8_t msg[32], fixed[32], sig[F(CRYPTO_BYTES)];
    size_t len = 0;
    if (fread(&state, 1, sizeof(state), stdin) != sizeof(state)) return 1;
    state |= 1;
    for (int k = 0; k < NKEYS; ++k) if (F(crypto_sign_keypair)(pk[k], sk[k])) return 2;
    if (fwrite(pk, 1, sizeof(pk), stdout) != sizeof(pk)) return 3;
    memset(fixed, 0x5a, sizeof(fixed));
    for (int i = 0; i < 32; ++i) if (F(crypto_sign_signature)(sig, &len, fixed, 32, sk[i % NKEYS])) return 4;
    int left[NCLASS], total = NCLASS * TRIAL_COUNT;
    for (int c = 0; c < NCLASS; ++c) left[c] = TRIAL_COUNT;
    while (total > 0) {
        int c;
        do { c = (int)(step() % NCLASS); } while (!left[c]);
        --left[c]; --total;
        int key = c < NKEYS ? c : 0;
        if (c == 4) memcpy(msg, fixed, 32);
        else for (int j = 0; j < 32; j += 8) { uint64_t r = step(); memcpy(msg + j, &r, 8); }
        len = 0;
        uint64_t t0 = now_ns();
        int rc = F(crypto_sign_signature)(sig, &len, msg, 32, sk[key]);
        if (c == 6) { uint64_t s = now_ns(); while (now_ns() - s < SPIN_NS) { } }
        uint64_t t1 = now_ns();
        if (rc || len != sizeof(sig)) return 5;
        if (F(crypto_sign_verify)(sig, len, msg, 32, pk[key])) return 6;
        uint8_t cb = (uint8_t)c;
        uint64_t elapsed = t1 - t0;
        if (fwrite(&cb, 1, 1, stdout) != 1 || fwrite(&elapsed, 8, 1, stdout) != 1) return 7;
    }
    for (int k = 0; k < NKEYS; ++k) {
        for (int j = 0; j < 32; ++j) msg[j] = (uint8_t)(k * 32 + j);
        if (F(crypto_sign_signature)(sig, &len, msg, 32, sk[k]) || len != sizeof(sig)) return 8;
        if (fwrite(msg, 1, 32, stdout) != 32 || fwrite(sig, 1, sizeof(sig), stdout) != sizeof(sig)) return 9;
    }
    return fflush(stdout) ? 10 : 0;
}
'''
DRIVER = (DRIVER_TEMPLATE.replace('@NKEYS@', str(NKEYS)).replace('@NCLASS@', str(NCLASS))
          .replace('@SPIN_NS@', str(SPIN_NS)))


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def load_builder():
    require(BUILDER.is_file(), 'missing Surveyor Falcon build script')
    spec = importlib.util.spec_from_file_location('sitoshi_falcon_builder', BUILDER)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.DRIVER = DRIVER
    mod.TRIALS = PER_CLASS
    if platform.machine() != 'x86_64':
        mod.audit_object = lambda p: {'instructions': None,
                                      'object_sha256': hashlib.sha256(Path(p).read_bytes()).hexdigest()}
    return mod


def pin_core():
    cpus = sorted(os.sched_getaffinity(0))
    core = cpus[-1]
    os.sched_setaffinity(0, {core})
    return core, len(cpus)


def run(exe):
    seed = secrets.token_bytes(8)
    out = subprocess.run([str(exe)], input=seed, capture_output=True, check=True, timeout=150).stdout
    expect = NKEYS * PK_BYTES + NCLASS * PER_CLASS * 9 + NKEYS * (MSG_BYTES + SIG_BYTES)
    require(len(out) == expect, f'driver output {len(out)} B, expected {expect} B')
    pks = [out[i * PK_BYTES:(i + 1) * PK_BYTES] for i in range(NKEYS)]
    require(len(set(pks)) == NKEYS, 'keys are not distinct')
    off = NKEYS * PK_BYTES
    samples = {c: [] for c in range(NCLASS)}
    for _ in range(NCLASS * PER_CLASS):
        c = out[off]
        require(c < NCLASS, 'bad class byte')
        samples[c].append(struct.unpack_from('<Q', out, off + 1)[0])
        off += 9
    require(all(len(v) == PER_CLASS for v in samples.values()), 'class counts differ')
    cross = []
    for k in range(NKEYS):
        msg = out[off:off + MSG_BYTES]
        sig = out[off + MSG_BYTES:off + MSG_BYTES + SIG_BYTES]
        off += MSG_BYTES + SIG_BYTES
        cross.append((pks[k], msg, sig))
    return seed, samples, cross


def cross_check(cross):
    import oqs
    with oqs.Signature(ALGORITHM) as verifier:
        for index, (pk, msg, sig) in enumerate(cross):
            require(verifier.verify(msg, sig, pk), f'provider rejected portable signature for key {index}')
            changed = bytes([msg[0] ^ 1]) + msg[1:]
            require(not verifier.verify(changed, sig, pk), f'provider accepted changed message for key {index}')
        return {'provider': ALGORITHM, 'liboqs_version': oqs.oqs_version(), 'keys_cross_verified': len(cross)}


def welch(a, b):
    se = math.sqrt(statistics.variance(a) / len(a) + statistics.variance(b) / len(b))
    return (statistics.fmean(a) - statistics.fmean(b)) / se, se


def percentile(values, q):
    ordered = sorted(values)
    return ordered[min(len(ordered) - 1, int(q * (len(ordered) - 1) + 0.5))]


def compare(a, b):
    cut = percentile(a + b, 0.90)
    ca = [x for x in a if x <= cut]
    cb = [x for x in b if x <= cut]
    t_full, _ = welch(a, b)
    t_crop, se = welch(ca, cb)
    return {'t_full': round(t_full, 3), 't_cropped': round(t_crop, 3), 'cropped_n': [len(ca), len(cb)],
            'median_delta_us': round((statistics.median(a) - statistics.median(b)) / 1000, 3),
            'min_detectable_shift_us': round(T_LIMIT * se / 1000, 3)}


def restart_test(samples):
    pooled = [x for k in range(NKEYS) for x in samples[k]]
    cut = RESTART_FACTOR * statistics.median(pooled)
    counts = [sum(1 for x in samples[k] if x > cut) for k in range(NKEYS)]
    n, total = PER_CLASS, sum(counts)
    p = total / (NKEYS * n)
    chi2 = 0.0
    if 0 < total < NKEYS * n:
        chi2 = sum((c - n * p) ** 2 / (n * p) + ((n - c) - n * (1 - p)) ** 2 / (n * (1 - p)) for c in counts)
    return {'cut_us': round(cut / 1000, 3), 'counts_per_key': counts, 'chi2': round(chi2, 3),
            'critical_df3_p001': CHI2_DF3_P001}


def main():
    require(platform.system() == 'Linux', 'requires Linux')
    mod = load_builder()
    with tempfile.TemporaryDirectory(prefix='sitoshi-falcon-timing-') as temp:
        exe, build = mod.build(Path(temp).resolve())
        core, ncpu = pin_core()
        seed, samples, cross = run(exe)
    provider = cross_check(cross)
    per_class = {CLASSES[c]: {'n': len(v), 'median_us': round(statistics.median(v) / 1000, 3),
                              'p10_us': round(percentile(v, 0.10) / 1000, 3),
                              'p90_us': round(percentile(v, 0.90) / 1000, 3),
                              'max_us': round(max(v) / 1000, 3)} for c, v in samples.items()}
    key_pairs = {f'key{a}_vs_key{b}': compare(samples[a], samples[b])
                 for a in range(NKEYS) for b in range(a + 1, NKEYS)}
    fixed = compare(samples[4], samples[0])
    negative = compare(samples[5], samples[0])
    positive = compare(samples[6], samples[0])
    restart = restart_test(samples)
    negative_ok = abs(negative['t_full']) < T_LIMIT and abs(negative['t_cropped']) < T_LIMIT
    positive_ok = abs(positive['t_cropped']) > T_LIMIT
    worst_key_t = max(max(abs(v['t_full']), abs(v['t_cropped'])) for v in key_pairs.values())
    key_signal = worst_key_t > T_LIMIT or restart['chi2'] > CHI2_DF3_P001
    fixed_signal = max(abs(fixed['t_full']), abs(fixed['t_cropped'])) > T_LIMIT
    valid = negative_ok and positive_ok
    if not valid:
        verdict = 'INVALID_MEASUREMENT'
    elif key_signal:
        verdict = 'KEY_DEPENDENT_TIMING_DETECTED'
    else:
        verdict = 'NO_KEY_DEPENDENT_TIMING_AT_THIS_RESOLUTION'
    report = {
        'schema': 'sitoshi-redteam-falcon-portable-timing/1',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'builder_sha256': hashlib.sha256(BUILDER.read_bytes()).hexdigest(),
        'architecture': platform.machine(),
        'build': {'liboqs_commit': build.get('liboqs_commit'), 'gcc': build.get('gcc'),
                  'backend_flags_appended': build.get('backend_flags_appended'),
                  'audited_objects': len(build.get('audited_objects', {})),
                  'instruction_audit': 'x86 general-register audit' if platform.machine() == 'x86_64' else 'skipped_non_x86'},
        'pinned_core': core, 'visible_cpus': ncpu, 'schedule_seed': seed.hex(),
        'per_class_samples': PER_CLASS, 'timed_signatures': NCLASS * PER_CLASS,
        'all_timed_signatures_verified_in_c': True, 'provider_cross_check': provider,
        'per_class': per_class, 'key_pairs': key_pairs, 'worst_key_pair_abs_t': round(worst_key_t, 3),
        'restart_rate_test': restart, 'fixed_vs_random_message': fixed,
        'negative_control': negative, 'positive_control_50us': positive,
        'controls_valid': valid, 'key_signal': key_signal, 'fixed_message_signal': fixed_signal,
        'verdict': verdict, 'physical_wallet_trials': 0,
        'scope': 'host x86-64 timing of the PQClean clean backend; device cores need their own run',
    }
    body = json.dumps(report, indent=1, sort_keys=True)
    print(body)
    digest = hashlib.sha256(body.encode()).hexdigest()
    if not valid:
        print(f'FAIL falcon portable timing: controls invalid (negative {negative}, positive {positive})')
        sys.exit(1)
    print(f'PASS falcon portable timing audit: {NCLASS * PER_CLASS} signatures on core {core}; '
          f'verdict={verdict}; worst key-pair |t|={worst_key_t:.2f}; restart chi2={restart["chi2"]}; '
          f'negative |t|={abs(negative["t_cropped"]):.2f}; positive t={positive["t_cropped"]:.2f}; '
          f'min detectable shift {positive["min_detectable_shift_us"]} us; report_sha256={digest}')


if __name__ == '__main__':
    main()

"""Time the disclosed-key hash and signature components of T2299-shaped batches.

The signatures authorize synthetic payment digests. All fixtures are generated on
this host. Only public material enters the timed native loop. Archived block
weights identify the comparison panels and are never used to derive CPU times.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import random
import shlex
import shutil
import statistics
import subprocess
import tempfile
from contextlib import ExitStack
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/pq_independent_first_spend_commitment_cpu.json'
Q31 = 'QRUOV-1q31L3-aes'
Q127 = 'QRUOV-1q127L3-aes'
MAYO = 'MAYO-2'
FALCON = 'Falcon-padded-512'
ML = 'ML-DSA-44'
COUNTS = {Q31: 149, Q127: 149, MAYO: 107, FALCON: 256, ML: 256}
ARCHIVED_PAYMENT_WU = {'q31_mayo': 3971555, 'q127_mayo': 4069597, 'falcon': 487424, 'ml_dsa': 1042688}
ROUNDS = 11
ORDER_SEED = 230403

NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <time.h>
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <openssl/crypto.h>

typedef struct {
    const OQS_SIG *suite;
    const unsigned char *pk;
    const unsigned char *signature;
    size_t signature_len;
    const unsigned char *digest;
    const unsigned char *commitment;
} Payment;

void sizes(const OQS_SIG *s, size_t *out) {
    out[0] = s->length_public_key;
    out[1] = s->length_secret_key;
    out[2] = s->length_signature;
}

int check_payment(const Payment *p, int include_commitment) {
    unsigned char hash[SHA256_DIGEST_LENGTH];
    if (include_commitment) {
        if (!SHA256(p->pk, p->suite->length_public_key, hash)) return -3;
        if (CRYPTO_memcmp(hash, p->commitment, sizeof(hash)) != 0) return -1;
    }
    return OQS_SIG_verify(p->suite, p->digest, 32, p->signature,
                          p->signature_len, p->pk) == OQS_SUCCESS ? 1 : -2;
}

int timed_batch(const Payment *rows, size_t count, int include_commitment, uint64_t *ns) {
    struct timespec begin, end;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &begin)) return -4;
    for (size_t i = 0; i < count; ++i) {
        int result = check_payment(&rows[i], include_commitment);
        if (result != 1) return result;
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &end)) return -4;
    int64_t elapsed = (int64_t)(end.tv_sec - begin.tv_sec) * INT64_C(1000000000)
                    + (end.tv_nsec - begin.tv_nsec);
    if (elapsed <= 0) return -5;
    *ns = (uint64_t)elapsed;
    return 1;
}
'''

class Payment(ct.Structure):
    _fields_ = [('suite', ct.c_void_p), ('pk', ct.c_void_p),
                ('signature', ct.c_void_p), ('signature_len', ct.c_size_t),
                ('digest', ct.c_void_p), ('commitment', ct.c_void_p)]


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def build(work):
    src, shared = work / 'first_spend.c', work / 'first_spend.so'
    src.write_text(NATIVE, encoding='utf-8')
    flags = ['-loqs', '-lcrypto']
    if shutil.which('pkg-config'):
        pkg = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs', 'libcrypto'],
                             capture_output=True, text=True)
        if pkg.returncode == 0:
            flags = shlex.split(pkg.stdout)
    prefix = os.environ.get('OQS_INSTALL_PATH')
    if prefix:
        flags = [f'-I{prefix}/include', f'-L{prefix}/lib', f'-L{prefix}/lib64',
                 f'-Wl,-rpath,{prefix}/lib', f'-Wl,-rpath,{prefix}/lib64', *flags]
    compiler = shlex.split(os.environ.get('CC') or 'cc')
    command = [*compiler, '-std=c11', '-O2', '-fPIC', '-shared', str(src),
               '-o', str(shared), *flags, '-pthread']
    subprocess.run(command, check=True)
    lib = ct.CDLL(str(shared))
    ptr, size, sizeptr = ct.c_void_p, ct.c_size_t, ct.POINTER(ct.c_size_t)
    signatures = {
        'OQS_init': (None, []), 'OQS_destroy': (None, []),
        'OQS_version': (ct.c_char_p, []), 'OpenSSL_version': (ct.c_char_p, [ct.c_int]),
        'OQS_SIG_new': (ptr, [ct.c_char_p]), 'OQS_SIG_free': (None, [ptr]),
        'sizes': (None, [ptr, sizeptr]), 'OQS_SIG_keypair': (ct.c_int, [ptr, ptr, ptr]),
        'OQS_SIG_sign': (ct.c_int, [ptr, ptr, sizeptr, ptr, size, ptr]),
        'check_payment': (ct.c_int, [ct.POINTER(Payment), ct.c_int]),
        'timed_batch': (ct.c_int, [ct.POINTER(Payment), size, ct.c_int, ct.POINTER(ct.c_uint64)])}
    for name, (result, args) in signatures.items():
        fn = getattr(lib, name)
        fn.restype, fn.argtypes = result, args
    version = subprocess.check_output([*compiler, '--version'], text=True).splitlines()[0]
    return lib, version


def make_rows(lib, handle, suite, count, keepalive, fingerprints):
    lengths = (ct.c_size_t * 3)()
    lib.sizes(handle, lengths)
    pk_len, sk_len, sig_max = lengths
    require(min(lengths) > 0, f'invalid suite lengths for {suite}')
    rows = []
    sig_lengths = set()
    for i in range(count):
        pk, sk = ct.create_string_buffer(pk_len), ct.create_string_buffer(sk_len)
        signature = ct.create_string_buffer(sig_max)
        used = ct.c_size_t()
        try:
            require(lib.OQS_SIG_keypair(handle, pk, sk) == 0, f'{suite} key generation')
            key_hash = hashlib.sha256(pk.raw).digest()
            require(key_hash not in fingerprints, 'duplicate key in independent fixture pool')
            fingerprints.add(key_hash)
            # Synthetic authorization binds a suite, key, input index and payment amount.
            message = (b'Sitoshi first-spend CPU fixture v1\0' + suite.encode('ascii')
                       + b'\0' + key_hash + i.to_bytes(4, 'little') + (10000 + i).to_bytes(8, 'little'))
            digest = ct.create_string_buffer(hashlib.sha256(message).digest(), 32)
            commitment = ct.create_string_buffer(key_hash, 32)
            require(lib.OQS_SIG_sign(handle, signature, ct.byref(used), digest, 32, sk) == 0,
                    f'{suite} signing failure')
        finally:
            ct.memset(sk, 0, sk_len)
        require(0 < used.value <= sig_max, f'{suite} signature length')
        sig_lengths.add(used.value)
        keepalive.append((pk, signature, digest, commitment))
        rows.append(Payment(handle, ct.addressof(pk), ct.addressof(signature), used.value,
                            ct.addressof(digest), ct.addressof(commitment)))
    return rows, {'distinct_keys': count, 'public_key_B': pk_len,
                  'observed_signature_B': sorted(sig_lengths)}


def negative_controls(lib, row):
    original = Payment.from_buffer_copy(row)
    require(lib.check_payment(ct.byref(original), 1) == 1, 'valid control failed')
    for field, expected in [('commitment', -1), ('digest', -2)]:
        changed = Payment.from_buffer_copy(row)
        data = bytearray(ct.string_at(getattr(changed, field), 32))
        data[0] ^= 1
        wrong = ct.create_string_buffer(bytes(data), 32)
        setattr(changed, field, ct.addressof(wrong))
        require(lib.check_payment(ct.byref(changed), 1) == expected, f'wrong {field} control failed')


def measure(lib, panels):
    rng = random.Random(ORDER_SEED)
    records = []
    # One untimed warm-up per mode and panel precedes the recorded crossover rounds.
    for rnd in range(-1, ROUNDS):
        positions = list(range(256))
        rng.shuffle(positions)
        panel_order = list(panels)
        rng.shuffle(panel_order)
        for name in panel_order:
            src = panels[name]
            require(len(src) == 256, 'panel size')
            ordered = (Payment * len(src))(*(src[i] for i in positions))
            modes = [0, 1] if rnd % 2 == 0 else [1, 0]
            record = {'panel': name, 'round': rnd, 'commitment_first': bool(modes[0])}
            for mode in modes:
                elapsed = ct.c_uint64()
                rc = lib.timed_batch(ordered, len(src), mode, ct.byref(elapsed))
                require(rc == 1 and elapsed.value > 0, f'{name} timed batch failed ({rc})')
                record['hash_and_verify_ns' if mode else 'verify_ns'] = elapsed.value
            if rnd >= 0:
                records.append(record)
    return records


def run(work):
    lib, compiler = build(work)
    keepalive, fingerprints, keys, meta = [], set(), {}, {}
    permitted = sorted(os.sched_getaffinity(0))
    require(bool(permitted), 'empty CPU affinity')
    cpu = permitted[0]
    os.sched_setaffinity(0, {cpu})
    with ExitStack() as cleanup:
        cleanup.callback(os.sched_setaffinity, 0, permitted)
        lib.OQS_init()
        cleanup.callback(lib.OQS_destroy)
        for suite, count in COUNTS.items():
            handle = lib.OQS_SIG_new(suite.encode('ascii'))
            require(handle, f'missing exact liboqs profile {suite}')
            cleanup.callback(lib.OQS_SIG_free, handle)
            keys[suite], meta[suite] = make_rows(lib, handle, suite, count, keepalive, fingerprints)
            negative_controls(lib, keys[suite][0])
        require(len(fingerprints) == sum(COUNTS.values()), 'independent key count')
        panels = {'q31_mayo': keys[Q31] + keys[MAYO], 'q127_mayo': keys[Q127] + keys[MAYO],
                  'falcon': keys[FALCON], 'ml_dsa': keys[ML]}
        members = {'q31_mayo': [Q31, MAYO], 'q127_mayo': [Q127, MAYO],
                   'falcon': [FALCON], 'ml_dsa': [ML]}
        archived_sig_payload = {'q31_mayo': 48966, 'q127_mayo': 55373}
        summaries = {}
        for name, rows in panels.items():
            sig_bytes = sum(row.signature_len for row in rows)
            if name in archived_sig_payload:
                require(sig_bytes == archived_sig_payload[name], f'{name} differs from T2301 signature bytes')
            summaries[name] = {'signature_payload_B': sig_bytes,
                               'disclosed_key_B': sum(COUNTS[s] * meta[s]['public_key_B'] for s in members[name]),
                               'historical_T2299_payment_WU': ARCHIVED_PAYMENT_WU[name]}
        records = measure(lib, panels)
        require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity changed')
        for name, summary in summaries.items():
            sample = [r for r in records if r['panel'] == name]
            require(len(sample) == ROUNDS, 'incomplete timings')
            summary.update(median_verify_ns=statistics.median(r['verify_ns'] for r in sample),
                           median_hash_and_verify_ns=statistics.median(r['hash_and_verify_ns'] for r in sample),
                           median_paired_delta_ns=statistics.median(r['hash_and_verify_ns'] - r['verify_ns'] for r in sample),
                           median_paired_ratio=statistics.median(r['hash_and_verify_ns'] / r['verify_ns'] for r in sample))
        by_panel_round = {(r['panel'], r['round']): r['hash_and_verify_ns'] for r in records}
        relative = {name: statistics.median(by_panel_round[name, i] / by_panel_round['q31_mayo', i]
                                             for i in range(ROUNDS)) for name in panels if name != 'q31_mayo'}
        cpu_model = next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
                          if line.startswith('model name') and ':' in line), platform.machine())
        return {'status': 'PASS', 'cpu': cpu, 'cpu_model': cpu_model, 'platform': platform.platform(),
                'compiler': compiler, 'liboqs': lib.OQS_version().decode(), 'openssl': lib.OpenSSL_version(0).decode(),
                'clock': 'CLOCK_THREAD_CPUTIME_ID', 'order_seed': ORDER_SEED, 'recorded_rounds': ROUNDS,
                'independent_keys': len(fingerprints), 'suites': meta, 'panels': summaries, 'samples': records,
                'median_paired_hash_and_verify_ratio_to_q31_mix': relative,
                'controls': 'Each exact suite accepted a valid fixture and rejected a changed digest and a changed key commitment.',
                'scope': 'Honest signed synthetic digests, previously accessed keys, one pinned host thread. Commitment operation is SHA256(raw public key) plus a 32-byte comparison. Hashing and signature verification run together in one mode. Paired differences include cache and measurement effects and may be negative. No Core script execution, disk I/O, full-block CPU bound or candidate price was measured. T2299 weights are historical.'}


def main():
    with tempfile.TemporaryDirectory(prefix='pq-first-spend-') as temp:
        report = run(Path(temp))
    encoded = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + '\n'
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent,
                                     prefix='.' + DATASET.name, delete=False) as out:
        staged = Path(out.name)
    try:
        staged.write_text(encoded, encoding='utf-8')
        require(json.loads(staged.read_text(encoding='utf-8')) == report, 'dataset round trip')
        os.replace(staged, DATASET)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'status': report['status'], 'dataset': str(DATASET.relative_to(ROOT)),
                      'panels': report['panels'], 'paired_ratios_to_q31_mix':
                      report['median_paired_hash_and_verify_ratio_to_q31_mix']}, sort_keys=True))


if __name__ == '__main__':
    main()

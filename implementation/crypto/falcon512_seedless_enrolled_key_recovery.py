"""Recover a stock Falcon-padded-512 secret from its enrolled public key and f,F.

Only synthetic, freshly generated keys enter this host experiment. The enrollment
fingerprint is independently protected wallet metadata. It detects substitutions
under that assumption. Store it with the same care as other wallet metadata.
"""

import ctypes
import hashlib
import hmac
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
from time import perf_counter_ns

import oqs


ALGORITHM = 'Falcon-padded-512'
N = 512
PACK6 = N * 6 // 8
PK_SIZE = 1 + N * 14 // 8
SK_SIZE = 1 + 2 * PACK6 + N
BACKUP_SIZE = 1 + PACK6 + N
TAG_DOMAIN = b'Sitoshi/Falcon-padded-512/enrolled-secret/v1\x00'

C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>

enum { N = 512, Q = 12289, PACK6 = 384, PK = 897, SK = 1281, BACKUP = 897 };

static unsigned field(const uint8_t *src, unsigned index, unsigned width) {
    unsigned value = 0;
    for (unsigned bit = index * width; bit < (index + 1) * width; ++bit) {
        value = (value << 1) | ((src[bit / 8] >> (7 - bit % 8)) & 1u);
    }
    return value;
}

/* out is caller-owned scratch. Only a successful, fingerprint-checked result
   may leave the Python restore wrapper. Input and output buffers are disjoint. */
int recover(const uint8_t *pk, size_t pk_len, const uint8_t *backup,
            size_t backup_len, uint8_t *out, size_t out_len) {
    if (pk_len != PK || backup_len != BACKUP || out_len != SK) return 1;
    if (pk[0] != 0x09 || backup[0] != 0x59) return 2;
    uint16_t h[N];
    int8_t f[N];
    for (unsigned i = 0; i < N; ++i) {
        unsigned u = field(pk + 1, i, 14);
        int v = (int)field(backup + 1, i, 6);
        if (u >= Q || v == 32 || backup[1 + PACK6 + i] == 128) return 3;
        h[i] = (uint16_t)u;
        f[i] = (int8_t)(v < 32 ? v : v - 64);
    }
    memcpy(out, backup, 1 + PACK6);
    uint8_t *g = out + 1 + PACK6;
    memset(g, 0, PACK6);
    memcpy(g + PACK6, backup + 1 + PACK6, N);
    for (unsigned k = 0; k < N; ++k) {
        /* x^N = -1; |sum| <= 512 * 31 * 12288 fits int32_t. */
        int32_t sum = 0;
        for (unsigned i = 0; i <= k; ++i) sum += (int32_t)f[i] * h[k-i];
        for (unsigned i = k + 1; i < N; ++i) sum -= (int32_t)f[i] * h[N+k-i];
        int32_t v = sum % Q;
        if (v < 0) v += Q;
        if (v > Q / 2) v -= Q;
        if (v < -31 || v > 31) return 4;
        unsigned enc = (unsigned)v & 63u;
        for (unsigned b = 0; b < 6; ++b) {
            unsigned bit = 6 * k + b;
            g[bit / 8] |= (uint8_t)(((enc >> (5-b)) & 1u) << (7-bit%8));
        }
    }
    return 0;
}
'''


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def fingerprint(secret):
    return hashlib.sha256(TAG_DOMAIN + secret).digest()


def compile_helper(directory):
    (directory / 'restore.c').write_text(C_SOURCE, encoding='ascii')
    cc = os.environ.get('CC', 'cc')
    flags = ['-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC',
             '-fno-inline', '-fstack-usage']
    subprocess.run([cc, *flags, '-c', 'restore.c', '-o', 'restore.o'],
                   cwd=directory, check=True)
    subprocess.run([cc, '-shared', 'restore.o', '-o', 'restore.so'],
                   cwd=directory, check=True)
    frames = (directory / 'restore.su').read_text().splitlines()
    require(any('recover' in row for row in frames), 'missing compiler frame report')
    lib = ctypes.CDLL(str(directory / 'restore.so'))
    lib.recover.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p,
                            ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t]
    lib.recover.restype = ctypes.c_int
    compiler = subprocess.check_output([cc, '--version'], text=True).splitlines()[0]
    return lib, frames, compiler, flags


def reconstruct(lib, pk, backup):
    out = ctypes.create_string_buffer(SK_SIZE)
    try:
        rc = lib.recover(pk, len(pk), backup, len(backup), out, len(out))
        if rc:
            raise ValueError(f'Falcon recovery encoding or polynomial check {rc}')
        return out.raw
    finally:
        ctypes.memset(out, 0, len(out))


def restore(lib, pk, backup, enrolled_digest):
    candidate = reconstruct(lib, pk, backup)
    if not hmac.compare_digest(fingerprint(candidate), enrolled_digest):
        raise ValueError('enrollment digest mismatch')
    return candidate


def check_rejection(label, operation):
    try:
        operation()
    except ValueError:
        return
    raise RuntimeError(f'accepted {label}')


def packed(values, width):
    word = 0
    for v in values:
        word = (word << width) | (v % (1 << width))
    return word.to_bytes(len(values) * width // 8, 'big')


def check_ring_vector(lib):
    # An independent arithmetic vector, f=x and h=x^511, must yield g=-1.
    f = packed([0, 1] + [0] * (N - 2), 6)
    h = packed([0] * (N - 1) + [1], 14)
    backup = b'\x59' + f + bytes(N)
    want = b'\x59' + f + packed([-1] + [0] * (N - 1), 6) + bytes(N)
    require(reconstruct(lib, b'\x09' + h, backup) == want, 'negacyclic sign vector')


def enroll():
    with oqs.Signature(ALGORITHM) as signer:
        pk = bytes(signer.generate_keypair())
        sk = bytes(signer.export_secret_key())
    require(len(pk) == PK_SIZE and len(sk) == SK_SIZE, 'stock key dimensions')
    backup = sk[:1 + PACK6] + sk[1 + 2 * PACK6:]
    require(len(backup) == BACKUP_SIZE, 'backup dimensions')
    return pk, sk, backup, fingerprint(sk)


def storage_receipt(pk, sk, backup, tag):
    # Both formats receive the same independently protected enrollment digest.
    # A shared public key is a pre-existing wallet backup, not just a hash or address.
    result = {}
    for name, extra_public in [('public_key_already_backed_up', 0),
                               ('public_key_copy_needed', len(pk))]:
        full = len(sk) + len(tag)
        reduced = len(backup) + extra_public + len(tag)
        result[name] = {'full_key_plus_digest_B': full,
                        'split_backup_plus_digest_and_extra_public_B': reduced,
                        'bytes_saved_per_key': full - reduced}
    return result


def run(lib):
    check_ring_vector(lib)
    fixtures = [enroll() for _ in range(8)]
    require(len({row[0] for row in fixtures}) == len(fixtures), 'duplicate enrollment')
    samples = []
    counts = {}
    for index, (pk, sk, backup, tag) in enumerate(fixtures):
        other = fixtures[(index + 1) % len(fixtures)]
        restored = restore(lib, pk, backup, tag)
        require(hmac.compare_digest(restored, sk), 'exact stock signing key mismatch')
        digest = hashlib.sha256(b'Sitoshi/Falcon/synthetic-payment/' + index.to_bytes(4, 'big')).digest()
        altered = bytes([digest[0] ^ 1]) + digest[1:]
        with oqs.Signature(ALGORITHM, secret_key=restored) as signer:
            signature = signer.sign(digest)
        with oqs.Signature(ALGORITHM) as verifier:
            require(len(signature) == 666 and verifier.verify(digest, signature, pk),
                    'restored payment signature failed')
            require(not verifier.verify(altered, signature, pk), 'accepted changed payment')
            require(not verifier.verify(digest, signature, other[0]), 'accepted unrelated key')

        # F is outside h*f=g. Force a different, representable coefficient so
        # the algebra still succeeds and the independently stored digest must reject.
        damaged = backup[:-1] + bytes([int(backup[-1] == 0)])
        require(reconstruct(lib, pk, damaged) == sk[:-1] + damaged[-1:],
                'damage control failed to reach enrollment check')
        invalid_f = backup[:1] + bytes([(32 << 2) | (backup[1] & 3)]) + backup[2:]
        invalid_h = pk[:1] + b'\xff\xff' + pk[3:]
        cases = {
            'damaged_F': (pk, damaged, tag), 'unrelated_public_key': (other[0], backup, tag),
            'swapped_enrollment_digest': (pk, backup, other[3]),
            'truncated_backup': (pk, backup[:-1], tag), 'extended_backup': (pk, backup + b'\x00', tag),
            'forbidden_f': (pk, invalid_f, tag), 'noncanonical_h': (invalid_h, backup, tag),
            'secret_header': (pk, b'\x00' + backup[1:], tag),
            'public_header': (b'\x00' + pk[1:], backup, tag),
        }
        for label, args in cases.items():
            check_rejection(label, lambda: restore(lib, *args))
            counts[label] = counts.get(label, 0) + 1
    # Interleave keys. Record warm full restores through the Python boundary and
    # the trusted digest comparison. Signatures are outside the timed region.
    for round_index in range(9):
        visit = []
        for offset in range(len(fixtures)):
            pk, sk, backup, tag = fixtures[(offset + round_index) % len(fixtures)]
            start = perf_counter_ns()
            restored = restore(lib, pk, backup, tag)
            visit.append(perf_counter_ns() - start)
            require(hmac.compare_digest(restored, sk), 'timed restore mismatch')
        samples.append(visit)
    pk, sk, backup, tag = fixtures[0]
    return {'algorithm': ALGORITHM, 'exact_key_restores': len(fixtures),
            'verified_payments': len(fixtures), 'changed_payments_rejected': len(fixtures),
            'unrelated_payment_keys_rejected': len(fixtures), 'rejected_backups': counts,
            'stock_secret_B': len(sk), 'split_secret_B': len(backup),
            'public_key_B': len(pk), 'enrollment_digest_B': len(tag),
            'storage': storage_receipt(pk, sk, backup, tag),
            'warm_full_restore_ns_by_visit': samples,
            'warm_full_restore_median_us': statistics.median(v for row in samples for v in row) / 1000}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        lib, frames, compiler, flags = compile_helper(Path(tmp))
        result = run(lib)
    result.update(status='PASS', architecture=platform.machine(), logical_cpu=cpu,
                  compiler=compiler, compile_flags=flags, compiler_frame_report=frames,
                  scope='Fresh stock keys on one host. Frame sizes cover compiled helper functions. Hardware-wallet peak RAM, leakage, encrypted backup framing and consensus pricing require separate measurements.')
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()

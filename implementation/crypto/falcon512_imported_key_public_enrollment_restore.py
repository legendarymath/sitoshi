"""Experimental backup codec for imported Falcon-padded-512 keys.

Falcon enrollment publishes h = g/f in Z_q[X]/(X^512+1). Retain f and F
privately. Recover g by multiplying h by f and center-lifting each residue.
The enrollment must survive independently when omitted from private storage.
The checksum detects storage errors. It provides neither encryption nor an
independent authentication anchor. This host experiment uses disposable keys.
"""
import ctypes
import hashlib
import hmac
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

import oqs


ALG = 'Falcon-padded-512'
Q = 12289
N = 512
PK_HEADER = b'\x09'
SK_HEADER = b'\x59'
COMPACT = b'\x01'
FULL = b'\x02'
DOMAIN = b'Sitoshi/Falcon-padded-512/import-backup/v1\x00'


C_SOURCE = r'''
#include <stdint.h>

static unsigned field(const uint8_t *src, unsigned index, unsigned width) {
    unsigned v = 0;
    for (unsigned b = index * width; b < (index + 1) * width; ++b) {
        v = (v << 1) | ((src[b / 8] >> (7 - b % 8)) & 1u);
    }
    return v;
}

/* The caller supplies 384 packed f bytes, 896 packed h bytes, and a
   384-byte destination. Discard the destination on any nonzero return. */
int recover_g(const uint8_t *packed_f, const uint8_t *packed_h, uint8_t *out) {
    int8_t f[512];
    uint16_t h[512];
    for (unsigned i = 0; i < 512; ++i) {
        int a = (int)field(packed_f, i, 6);
        unsigned b = field(packed_h, i, 14);
        if (a == 32 || b >= 12289) return 1;
        f[i] = (int8_t)(a < 32 ? a : a - 64);
        h[i] = (uint16_t)b;
    }
    unsigned bad = 0, bits = 0, pos = 0;
    uint32_t buffer = 0;
    for (unsigned i = 0; i < 512; ++i) {
        /* Absolute accumulator bound: 512 * 31 * 12288 < INT32_MAX. */
        int32_t acc = 0;
        for (unsigned j = 0; j <= i; ++j) acc += (int32_t)f[j] * h[i-j];
        for (unsigned j = i + 1; j < 512; ++j) acc -= (int32_t)f[j] * h[512+i-j];
        int32_t g = acc % 12289;
        g -= (g > 6144) * 12289;
        g += (g < -6144) * 12289;
        bad |= (unsigned)(g < -31 || g > 31);
        buffer = (buffer << 6) | ((uint32_t)g & 63u);
        bits += 6;
        if (bits >= 8) {
            bits -= 8;
            out[pos++] = (uint8_t)(buffer >> bits);
        }
    }
    return bad ? 2 : 0;
}
'''


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def checksum(record_body, enrollment=b''):
    return hashlib.sha256(DOMAIN + record_body + enrollment).digest()


def seal(body, enrollment=b''):
    return body + checksum(body, enrollment)


def compact_export(sk, pk):
    if len(sk) != 1281 or sk[:1] != SK_HEADER or len(pk) != 897 or pk[:1] != PK_HEADER:
        raise ValueError('unexpected Falcon key encoding')
    # Secret key wire order is header, f (384), g (384), F (512).
    return seal(COMPACT + sk[1:385] + sk[769:], pk)


def full_restore(record):
    body, tag = record[:-32], record[-32:]
    if len(body) != 1281 or body[:1] != FULL or not hmac.compare_digest(tag, checksum(body)):
        raise ValueError('invalid full record')
    return SK_HEADER + body[1:]


def native_g(multiply, packed_f, packed_h):
    if len(packed_f) != 384 or len(packed_h) != 896:
        raise ValueError('wrong polynomial length')
    out = (ctypes.c_ubyte * 384)()
    if multiply(packed_f, packed_h, out):
        raise ValueError('invalid polynomial or out-of-range product')
    return bytes(out)


def restore(multiply, record, pk):
    if len(pk) != 897 or pk[:1] != PK_HEADER or len(record) != 929 or record[:1] != COMPACT:
        raise ValueError('wrong enrollment or compact record format')
    body, tag = record[:-32], record[-32:]
    if not hmac.compare_digest(tag, checksum(body, pk)):
        raise ValueError('record and enrollment checksum mismatch')
    f, big_f = body[1:385], body[385:]
    if 128 in big_f:
        raise ValueError('invalid F coefficient')
    g = native_g(multiply, f, pk[1:])
    return SK_HEADER + f + g + big_f


def pack(values, width):
    acc = 0
    for value in values:
        acc = (acc << width) | (value % (1 << width))
    return acc.to_bytes(len(values) * width // 8, 'big')


def must_reject(call, *args):
    try:
        call(*args)
    except ValueError:
        return
    raise RuntimeError('invalid input accepted')


def arithmetic_controls(multiply):
    unit = [1] + [0] * (N - 1)
    x = [0, 1] + [0] * (N - 2)
    top = [0] * (N - 1) + [1]
    minus_one = [-1] + [0] * (N - 1)
    require(native_g(multiply, pack(top, 6), pack(x, 14)) == pack(minus_one, 6), 'X^512 wrap')
    signed = [31, -31, 0, 1] * (N // 4)
    lifted = [v % Q for v in signed]
    require(native_g(multiply, pack(unit, 6), pack(lifted, 14)) == pack(signed, 6), 'center lift')
    for invalid_h in (32, Q - 32, Q):
        must_reject(native_g, multiply, pack(unit, 6), pack([invalid_h] + top[1:], 14))
    must_reject(native_g, multiply, pack([-32] + unit[1:], 6), pack(x, 14))


def flip(data, index):
    return data[:index] + bytes([data[index] ^ 1]) + data[index+1:]


def panel(multiply):
    timings = []
    storage = None
    fixtures = 16
    previous_pk = None
    enrollment_swaps_rejected = 0
    with oqs.Signature(ALG) as verifier:
        for i in range(fixtures):
            with oqs.Signature(ALG) as importer:
                pk = importer.generate_keypair()
                sk = importer.export_secret_key()
            record = compact_export(sk, pk)
            full = seal(FULL + sk[1:])
            require(full_restore(full) == sk, 'full backup round trip')
            # Time checksum, Python/native boundary, multiplication and SK packing.
            start = time.thread_time_ns()
            restored = restore(multiply, record, pk)
            elapsed = time.thread_time_ns() - start
            require(restored == sk, 'restored secret differs from original import')
            msg = hashlib.sha256(b'Sitoshi/imported-key/payment-fixture/' + i.to_bytes(4, 'big') + pk).digest()
            with oqs.Signature(ALG, secret_key=restored) as signer:
                sig = signer.sign(msg)
            require(len(sig) == 666 and verifier.verify(msg, sig, pk), 'restored signature failed')
            require(not verifier.verify(flip(msg, 0), sig, pk), 'changed payment accepted')
            for invalid in (record[:-1], record + b'\x00', flip(record, 0), flip(record, 1), flip(record, 385), flip(record, len(record)-1)):
                must_reject(restore, multiply, invalid, pk)
            must_reject(restore, multiply, record, b'')
            must_reject(restore, multiply, record, flip(pk, 1))
            if previous_pk is not None:
                must_reject(restore, multiply, record, previous_pk)
                enrollment_swaps_rejected += 1
            previous_pk = pk
            timings.append(elapsed)
            storage = {'stock_secret_key_B': len(sk), 'full_checksummed_record_B': len(full),
                       'compact_private_record_B': len(record), 'required_public_enrollment_B': len(pk),
                       'compact_plus_dedicated_enrollment_B': len(record) + len(pk),
                       'saving_if_enrollment_already_retained_B': len(full) - len(record),
                       'extra_if_enrollment_needs_own_copy_B': len(record) + len(pk) - len(full)}
    return {'algorithm': ALG, 'fixtures': fixtures, 'exact_secret_matches': len(timings),
            'restored_signatures_stock_verified': len(timings), 'other_valid_enrollments_rejected': enrollment_swaps_rejected,
            'storage': storage, 'restore_thread_cpu_ns': timings,
            'median_restore_thread_cpu_ns': statistics.median(timings),
            'scope': 'Imported keys in the tested padded Falcon encoding. Public enrollment must be independently retrievable to use the compact format. A Bitcoin key hash alone is insufficient. Timing covers host restore. Device RAM, physical leakage, FIPS 206 interoperability and block CPU remain unmeasured.'}


def main():
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        source = directory / 'recover.c'
        library = directory / 'recover.so'
        source.write_text(C_SOURCE, encoding='ascii')
        subprocess.run(['cc', '-std=c11', '-Wall', '-Wextra', '-Werror', '-O2', '-fPIC', '-shared', str(source), '-o', str(library)], check=True)
        lib = ctypes.CDLL(str(library))
        multiply = lib.recover_g
        multiply.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_ubyte)]
        multiply.restype = ctypes.c_int
        arithmetic_controls(multiply)
        print(json.dumps(panel(multiply), sort_keys=True))


if __name__ == '__main__':
    main()

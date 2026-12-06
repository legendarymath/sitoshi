"""Replay the public verification calls of the scoped Falcon fixture wallet on Linux."""
import collections
import ctypes as ct
import ctypes.util
import functools
import hashlib
import importlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile


WALLET = Path(__file__).resolve().with_name('falcon_padded_scoped_wallet.c')
N = 512
Q = 12289
NORM_LIMIT = 34034726
ALGORITHM = b'Falcon-padded-512'


def check(condition, message):
    if not condition:
        raise ValueError(message)


class Bits:
    def __init__(self, data):
        self.remaining = 8 * len(data)
        self.value = int.from_bytes(data, 'big')

    def take(self, width):
        check(self.remaining >= width, 'truncated encoding')
        self.remaining -= width
        return (self.value >> self.remaining) & ((1 << width) - 1)


@functools.lru_cache(maxsize=32)
def decode_key(key):
    check(len(key) == 897 and key[0] == 9, 'public key framing')
    stream = Bits(key[1:])
    coefficients = tuple(stream.take(14) for _ in range(N))
    check(stream.remaining == 0 and max(coefficients) < Q, 'noncanonical public key')
    return coefficients


def decode_response(signature):
    check(len(signature) == 666 and signature[0] == 0x39, 'padded signature framing')
    stream = Bits(signature[41:])
    response = []
    for _ in range(N):
        prefix = stream.take(8)
        magnitude = prefix & 127
        while stream.take(1) == 0:
            magnitude += 128
            check(magnitude <= 2047, 'response coefficient overflow')
        negative = bool(prefix & 128)
        check(magnitude != 0 or not negative, 'negative zero')
        response.append(-magnitude if negative else magnitude)
    check(stream.value & ((1 << stream.remaining) - 1) == 0, 'nonzero padding')
    return response


def hash_to_point(nonce, message):
    shake = hashlib.shake_256(nonce + message)
    length = 2 * N
    point = []
    offset = 0
    while len(point) < N:
        block = shake.digest(length)
        for (word,) in struct.iter_unpack('>H', block[offset:]):
            if word < 5 * Q:
                point.append(word % Q)
                if len(point) == N:
                    return point
        offset = length
        length *= 2


def negacyclic_product(left, right):
    product = [0] * (2 * N)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[i + j] += a * b
    return [product[i] - product[i + N] for i in range(N)]


def integer_verify(key, message, signature):
    try:
        public = decode_key(key)
        response = decode_response(signature)
    except ValueError:
        return False
    target = hash_to_point(signature[1:41], message)
    product = negacyclic_product(public, response)
    norm = sum(x * x for x in response)
    for c, value in zip(target, product):
        residue = (c - value) % Q
        centered = residue if residue <= Q // 2 else residue - Q
        norm += centered * centered
    return norm <= NORM_LIMIT


class DlInfo(ct.Structure):
    _fields_ = [('filename', ct.c_char_p), ('base', ct.c_void_p),
                ('symbol', ct.c_char_p), ('address', ct.c_void_p)]


def loaded_oqs():
    binding = importlib.import_module('oqs.oqs')
    candidates = [value for value in vars(binding).values() if isinstance(value, ct.CDLL)]
    native = getattr(binding, 'native', None)
    if callable(native):
        candidates.insert(0, native())
    loader = ct.CDLL(ct.util.find_library('dl') or None)
    loader.dladdr.argtypes = [ct.c_void_p, ct.POINTER(DlInfo)]
    loader.dladdr.restype = ct.c_int
    for lib in candidates:
        if not isinstance(lib, ct.CDLL) or not hasattr(lib, 'OQS_version'):
            continue
        info = DlInfo()
        if loader.dladdr(ct.cast(lib.OQS_version, ct.c_void_p), ct.byref(info)) and info.filename:
            path = Path(os.fsdecode(info.filename)).resolve()
            if path.is_file():
                return lib, path
    raise RuntimeError('dladdr did not identify the shared object providing OQS_version')


# GNU ld wraps references from the wallet object. The real verifier runs first.
# The capture contains only the verdict, public key, message and signature.
CAPTURE_C = r'''
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void puthex(FILE *f, const uint8_t *p, size_t n) {
    static const char hex[] = "0123456789abcdef";
    for (size_t i = 0; i < n; ++i) {
        fputc(hex[p[i] >> 4], f);
        fputc(hex[p[i] & 15], f);
    }
}
static OQS_STATUS record(OQS_STATUS status, const uint8_t *m, size_t ml,
                         const uint8_t *s, size_t sl, const uint8_t *pk) {
    if (!pk || (!m && ml) || (!s && sl) || ml > 65536 || sl > 4096) abort();
    FILE *f = fopen(getenv("FALCON_PUBLIC_CAPTURE"), "a");
    if (!f) abort();
    fprintf(f, "%d\t", status == OQS_SUCCESS);
    puthex(f, pk, 897); fputc('\t', f);
    puthex(f, m, ml); fputc('\t', f);
    puthex(f, s, sl); fputc('\n', f);
    if (ferror(f) || fclose(f)) abort();
    return status;
}
OQS_STATUS __real_OQS_SIG_verify(const OQS_SIG *, const uint8_t *, size_t,
                                 const uint8_t *, size_t, const uint8_t *);
OQS_STATUS __wrap_OQS_SIG_verify(const OQS_SIG *alg, const uint8_t *m, size_t ml,
                                 const uint8_t *s, size_t sl, const uint8_t *pk) {
    OQS_STATUS status = __real_OQS_SIG_verify(alg, m, ml, s, sl, pk);
    if (strcmp(alg->method_name, "Falcon-padded-512") != 0) return status;
    if (alg->length_public_key != 897) abort();
    return record(status, m, ml, s, sl, pk);
}
OQS_STATUS __real_OQS_SIG_falcon_padded_512_verify(const uint8_t *, size_t,
                              const uint8_t *, size_t, const uint8_t *);
OQS_STATUS __wrap_OQS_SIG_falcon_padded_512_verify(const uint8_t *m, size_t ml,
                              const uint8_t *s, size_t sl, const uint8_t *pk) {
    return record(__real_OQS_SIG_falcon_padded_512_verify(m, ml, s, sl, pk), m, ml, s, sl, pk);
}
'''


def build_and_capture(directory, library):
    wrapper = directory / 'capture.c'
    binary = directory / 'wallet'
    capture = directory / 'public.tsv'
    wrapper.write_text(CAPTURE_C, encoding='ascii')
    includes = []
    for parent in library.parents:
        include = parent / 'include'
        if (include / 'oqs' / 'oqs.h').is_file():
            includes.append('-I' + str(include))
            break
    command = ['cc', '-std=gnu11', '-O2', '-frounding-math', '-fno-fast-math', *includes,
               str(WALLET), str(wrapper), '-Wl,--wrap=OQS_SIG_verify',
               '-Wl,--wrap=OQS_SIG_falcon_padded_512_verify', str(library),
               '-lcrypto', '-lm', '-ldl', '-pthread', '-o', str(binary)]
    subprocess.run(command, check=True, timeout=60)
    env = os.environ.copy()
    env['FALCON_PUBLIC_CAPTURE'] = str(capture)
    env['LD_LIBRARY_PATH'] = str(library.parent) + (':' + env['LD_LIBRARY_PATH'] if env.get('LD_LIBRARY_PATH') else '')
    run = subprocess.run([str(binary)], env=env, check=True, stdout=subprocess.PIPE,
                         text=True, timeout=90)
    decoder = json.JSONDecoder()
    reports = []
    for i, char in enumerate(run.stdout):
        if char == '{':
            try:
                obj, _ = decoder.raw_decode(run.stdout[i:])
            except ValueError:
                continue
            if isinstance(obj, dict) and {'seed', 'caller_mode', 'funding_pk_sha256'} <= obj.keys():
                reports.append(obj)
    check(capture.is_file(), 'wallet produced no captured Falcon verification calls')
    return reports, capture.read_bytes()


def check_panels(reports):
    modes = {'nearest', 'downward', 'upward', 'toward_zero'}
    panels = {(row['seed'], row['caller_mode']) for row in reports}
    expected = {(seed, mode) for seed in range(4) for mode in modes}
    check(len(reports) == len(expected) and panels == expected, 'wallet panel coverage')
    fingerprints = {}
    for row in reports:
        fp = row['funding_pk_sha256']
        check(fingerprints.setdefault(row['seed'], fp) == fp, 'funding key changed across modes')
    check(len(set(fingerprints.values())) == 4, 'funding key coverage')
    return fingerprints


def check_controls(lib, fixtures):
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    verify = lib.OQS_SIG_verify
    verify.argtypes = [ct.c_void_p, ct.c_char_p, ct.c_size_t, ct.c_char_p, ct.c_size_t, ct.c_char_p]
    verify.restype = ct.c_int
    alg = lib.OQS_SIG_new(ALGORITHM)
    check(alg, 'Falcon-padded-512 unavailable for controls')
    total = 0
    try:
        for i, (key, message, signature) in enumerate(fixtures):
            wrong_key = fixtures[(i + 1) % len(fixtures)][0]
            wrong_header = bytes([signature[0] ^ 1]) + signature[1:]
            for pk, msg, sig in [(key, message + b'\x01', signature),
                                 (wrong_key, message, signature), (key, message, wrong_header)]:
                stock = verify(alg, msg, len(msg), sig, len(sig), pk) == 0
                independent = integer_verify(pk, msg, sig)
                check(not stock and not independent, 'negative control accepted')
                total += 1
    finally:
        lib.OQS_SIG_free(alg)
    return total


def main():
    lib, library = loaded_oqs()
    with tempfile.TemporaryDirectory(prefix='falcon-public-replay-') as tmp:
        reports, capture = build_and_capture(Path(tmp), library)
    fingerprints = check_panels(reports)
    positives = collections.Counter()
    examples = {}
    rejected = 0
    records = capture.decode('ascii').splitlines()
    for index, line in enumerate(records):
        verdict, pk_hex, msg_hex, sig_hex = line.split('\t')
        check(verdict in ('0', '1'), 'invalid capture verdict')
        key, msg, sig = map(bytes.fromhex, (pk_hex, msg_hex, sig_hex))
        valid = integer_verify(key, msg, sig)
        check(valid == (verdict == '1'), f'independent disagreement at capture {index}')
        if valid:
            fp = hashlib.sha256(key).hexdigest()
            positives[fp] += 1
            examples.setdefault(fp, (key, msg, sig))
        else:
            rejected += 1
    check(set(positives) == set(fingerprints.values()), 'captured positive funding key coverage')
    check(min(positives.values()) >= 8, 'fewer than eight positive check calls for a funding key')
    controls = check_controls(lib, [examples[fingerprints[seed]] for seed in range(4)])
    with library.open('rb') as f:
        library_hash = hashlib.file_digest(f, 'sha256').hexdigest()
    print(json.dumps({'status': 'PASS', 'wallet_panels': len(reports), 'captured_calls': len(records),
                      'positive_calls_by_funding_key': dict(positives), 'captured_rejections': rejected,
                      'additional_negative_controls': controls, 'liboqs_path': str(library),
                      'liboqs_sha256': library_hash, 'wallet_source_sha256': hashlib.sha256(WALLET.read_bytes()).hexdigest(),
                      'public_capture_sha256': hashlib.sha256(capture).hexdigest(),
                      'scope': 'Same-build host fixture. Panel identity comes from the wallet report. Captured calls are counted by funding key. This instrumented build supplies no timing or physical-device measurements.'}, sort_keys=True))


if __name__ == '__main__':
    main()

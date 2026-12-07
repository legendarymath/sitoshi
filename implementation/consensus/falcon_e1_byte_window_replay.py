"""Compare two explicit E1 guards around the same stock Falcon-padded-512 verifier.

Run with 'measure' to produce the public receipt, or 'replay' to validate it.
The measured unit starts with an already prepared 32-byte payment digest.
"""
import argparse
import base64
import ctypes as ct
import hashlib
import itertools
import json
import os
import platform
import random
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


SCHEME = 'Falcon-padded-512'
ROOT = Path(__file__).resolve().parents[2]
RECEIPT = ROOT / 'benchmarks/falcon_e1_byte_window_replay.json'
ARMS = ('stock', 'bit_guard', 'window_guard')
NKEYS, USES = 64, 4
FLAGS = ['-std=c11', '-O3', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC']

# The helper has its own C function pointers. Python's oqs CDLL and its ctypes
# signatures are never modified. All three arms call the same OQS_SIG_verify.
C_SOURCE = r'''
#include <dlfcn.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>

_Static_assert(UINT_MAX == 0xffffffffU, "32-bit unsigned required for clz");
enum { SIG = 666, PK = 897, MSG = 32, PREFIX = 41, RECORD = PK + MSG + SIG };
typedef struct OQS_SIG OQS_SIG;
static void *library;
static OQS_SIG *scheme;
static int (*verify)(const OQS_SIG *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *);
static void (*release_scheme)(OQS_SIG *);

int open_verifier(const char *path) {
    library = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!library) return 0;
    OQS_SIG *(*make_scheme)(const char *) = dlsym(library, "OQS_SIG_new");
    verify = dlsym(library, "OQS_SIG_verify");
    release_scheme = dlsym(library, "OQS_SIG_free");
    if (!make_scheme || !verify || !release_scheme) return 0;
    scheme = make_scheme("Falcon-padded-512");
    return scheme != NULL;
}
void close_verifier(void) {
    if (scheme) release_scheme(scheme);
    scheme = NULL;
    if (library) dlclose(library);
    library = NULL;
}

static unsigned bit_at(const uint8_t *p, size_t bit) {
    return (p[bit / 8] >> (7 - bit % 8)) & 1U;
}
static int scalar_guard(const uint8_t *p, size_t n) {
    if (n != SIG || p[0] != 0x39) return 0;
    size_t bit = PREFIX * 8;
    for (unsigned i = 0; i < 512; ++i) {
        if (bit + 9 > n * 8) return 0;
        unsigned negative = bit_at(p, bit++);
        unsigned low = 0;
        for (unsigned j = 0; j < 7; ++j) low = 2 * low + bit_at(p, bit++);
        unsigned high = 0;
        while (bit < n * 8 && !bit_at(p, bit)) {
            ++bit;
            if (++high > 15) return 0;
        }
        if (bit == n * 8 || (negative && !high && !low)) return 0;
        ++bit;
    }
    while (bit < n * 8) if (bit_at(p, bit++)) return 0;
    return 1;
}

/* Up to 24 meaningful bits comprise one coefficient: sign and low bits,
   up to 15 zeroes, then a one. Missing lookahead bytes read as zeroes. */
static uint32_t lookahead(const uint8_t *p, size_t n, size_t bit) {
    size_t at = bit / 8;
    uint32_t word = 0;
    if (n - at >= 4) {
        word = ((uint32_t)p[at] << 24) | ((uint32_t)p[at+1] << 16)
             | ((uint32_t)p[at+2] << 8) | (uint32_t)p[at+3];
    } else {
        for (size_t j = 0; at+j < n; ++j)
            word |= (uint32_t)p[at+j] << (24 - 8*j);
    }
    return word << (bit % 8);
}
static int window_guard(const uint8_t *p, size_t n) {
    if (n != SIG || p[0] != 0x39) return 0;
    size_t bit = PREFIX * 8;
    for (unsigned i = 0; i < 512; ++i) {
        if (bit + 9 > n * 8) return 0;
        uint32_t w = lookahead(p, n, bit);
        uint32_t unary = w << 8;
        if (!unary) return 0;
        unsigned high = (unsigned)__builtin_clz(unary);
        if (high > 15 || ((w >> 24) == 0x80 && high == 0)) return 0;
        bit += 9 + high;
    }
    size_t at = bit / 8;
    if (bit % 8) {
        unsigned unused = 8 - bit % 8;
        if (p[at++] & ((1U << unused) - 1)) return 0;
    }
    while (at < n) if (p[at++]) return 0;
    return 1;
}
int guard(int mode, const uint8_t *p, size_t n) {
    return mode == 1 ? scalar_guard(p, n) : window_guard(p, n);
}
int batch(int mode, const uint8_t *bank, size_t bytes) {
    if (!scheme || mode < 0 || mode > 2 || bytes % RECORD) return -1;
    int accepted = 0;
    for (size_t pos = 0; pos < bytes; pos += RECORD) {
        const uint8_t *pk = bank + pos, *msg = pk + PK, *sig = msg + MSG;
        if (mode && !guard(mode, sig, SIG)) continue;
        accepted += verify(scheme, msg, MSG, sig, SIG, pk) == 0;
    }
    return accepted;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def library_path():
    # Select the exact ELF object the fixture signer loaded. Multiple distinct
    # mapped copies are ambiguous, so fail before collecting any timings.
    found = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6:
            path = Path(fields[5])
            if path.is_absolute() and (path.name == 'liboqs.so' or path.name.startswith('liboqs.so.')):
                found.add(path.resolve(strict=True))
    require(len(found) == 1, f'Expected one mapped liboqs ELF object, found {found}')
    return found.pop()


def build(folder, libpath):
    src, so = folder / 'guards.c', folder / 'guards.so'
    src.write_text(C_SOURCE)
    subprocess.run(['cc', *FLAGS, str(src), '-ldl', '-o', str(so)], check=True)
    native = ct.CDLL(str(so))
    native.open_verifier.argtypes = [ct.c_char_p]
    native.open_verifier.restype = ct.c_int
    native.close_verifier.argtypes = []
    native.close_verifier.restype = None
    for entry in (native.guard, native.batch):
        entry.argtypes = [ct.c_int, ct.c_char_p, ct.c_size_t]
        entry.restype = ct.c_int
    require(native.open_verifier(os.fsencode(libpath)) == 1, 'Native stock verifier unavailable')
    return native


def encode_field(first, high):
    return format(first, '08b') + '0' * high + '1'


def synthetic(bits):
    bits += '0' * (-len(bits) % 8)
    payload = int(bits, 2).to_bytes(len(bits) // 8, 'big')
    return (b'\x39' + bytes(40) + payload).ljust(666, b'\x00')


def boundary_checks(native):
    zero = encode_field(0, 0)
    base = synthetic(zero * 512)
    cases = [('zero', base, True), ('short', base[:-1], False), ('long', base + bytes(1), False),
             ('header', bytes(1) + base[1:], False), ('nonzero_tail', base[:-1] + b'\x01', False)]
    for high in range(16):
        for first in (0, 1, 127, 128, 129, 255):
            cases.append((f'prefix-{first}-{high}', synthetic(encode_field(first, high) + zero * 511),
                          first != 128 or high != 0))
    cases.append(('out_of_range', synthetic(encode_field(1, 16) + zero * 511), False))
    # 512 base codewords cost 4,608 bits. Add 392 unary zeroes so the
    # terminator of coefficient 512 is the last available wire bit.
    exact = encode_field(1, 15) * 25 + encode_field(1, 2) + zero * 485 + encode_field(255, 15)
    require(len(exact) == 5000 and exact.endswith('1'), 'Bad full-length control')
    last = synthetic(exact)
    cases.extend([('exact_end', last, True), ('missing_terminator', last[:-1] + bytes([last[-1] & 254]), False)])
    for extra in range(1, 8):
        bits = zero * 511 + encode_field(1, extra)
        sample = bytearray(synthetic(bits))
        cases.append((f'partial-{extra}', bytes(sample), True))
        sample[41 + len(bits) // 8] |= 1
        cases.append((f'partial-padding-{extra}', bytes(sample), False))
    for label, sample, expected in cases:
        for mode in (1, 2):
            require(native.guard(mode, sample, len(sample)) == int(expected), f'guard {mode}: {label}')
    return len(cases)


def b64(data):
    return base64.b64encode(data).decode('ascii')


def unb64(value, length):
    data = base64.b64decode(value, validate=True)
    require(len(data) == length, 'Unexpected fixture length')
    return data


def payment_digest(pk, use):
    return hashlib.sha256(b'Sitoshi/E1/guard-bench/v1\x00' + pk + bytes([use])).digest()


def sign_fixtures():
    fixtures = []
    for _ in range(NKEYS):
        with oqs.Signature(SCHEME) as signer:
            pk = signer.generate_keypair()
            signatures = [b64(signer.sign(payment_digest(pk, use))) for use in range(USES)]
        fixtures.append({'pk': b64(pk), 'signatures': signatures})
    return fixtures


def records(fixtures):
    require(len(fixtures) == NKEYS, 'Wrong key count')
    out, keys, messages, signatures = [], set(), set(), set()
    for fixture in fixtures:
        pk = unb64(fixture['pk'], 897)
        keys.add(pk)
        require(len(fixture['signatures']) == USES, 'Wrong signatures per key')
        for use, encoded in enumerate(fixture['signatures']):
            msg, sig = payment_digest(pk, use), unb64(encoded, 666)
            messages.add(msg)
            signatures.add(sig)
            out.append(pk + msg + sig)
    require(len(keys) == NKEYS and len(messages) == len(signatures) == len(out), 'Duplicate fixture')
    return out


def validate_bank(native, rows):
    data = b''.join(rows)
    changed = b''.join(row[:897] + bytes([row[897] ^ 1]) + row[898:] for row in rows)
    for mode in range(3):
        require(native.batch(mode, data, len(data)) == len(rows), f'Valid payment failed in {ARMS[mode]}')
        require(native.batch(mode, changed, len(changed)) == 0, f'Changed digest accepted in {ARMS[mode]}')


def schedule():
    orders = list(itertools.permutations(range(3))) * 2
    random.Random(2541).shuffle(orders)
    return orders


def measure(native, rows):
    samples = []
    for index, order in enumerate(schedule()):
        perm = list(rows)
        random.Random(9000 + index).shuffle(perm)
        data = b''.join(perm)
        raw = {}
        for mode in order:
            start = time.thread_time_ns()
            count = native.batch(mode, data, len(data))
            elapsed = time.thread_time_ns() - start
            require(count == len(rows), 'Timed batch missed a signature')
            raw[ARMS[mode]] = elapsed
        samples.append({'order': [ARMS[m] for m in order], 'thread_cpu_ns': raw})
    return samples


def summarize(samples, count):
    require(len(samples) == len(schedule()), 'Incomplete timing panel')
    for sample, expected in zip(samples, schedule()):
        require(sample['order'] == [ARMS[m] for m in expected], 'Unbalanced timing order')
        raw = sample['thread_cpu_ns']
        require(set(raw) == set(ARMS) and all(type(v) is int and v > 0 for v in raw.values()), 'Invalid CPU times')
    series = [s['thread_cpu_ns'] for s in samples]
    median = statistics.median
    result = {'median_ns_per_signature': {a: median(s[a] for s in series) / count for a in ARMS}}
    for a, b in [('bit_guard', 'stock'), ('window_guard', 'stock'), ('bit_guard', 'window_guard')]:
        delta = [s[a] - s[b] for s in series]
        result[a + '_minus_' + b] = {'median_paired_ns_per_signature': median(delta) / count,
                                      'rounds_first_slower': sum(x > 0 for x in delta)}
    return result


def replay(receipt, native):
    require(receipt['schema'] == 'sitoshi.falcon-e1-window/1', 'Wrong receipt schema')
    require(receipt['source_sha256'] == sha(Path(__file__).read_bytes()), 'Harness changed')
    rows = records(receipt['public_fixtures'])
    require(receipt['bank_sha256'] == sha(b''.join(rows)), 'Fixture digest mismatch')
    require(receipt['encoding_controls'] == boundary_checks(native), 'Control count mismatch')
    validate_bank(native, rows)
    require(receipt['summary'] == summarize(receipt['samples'], len(rows)), 'Timing summary mismatch')


def save_verified(receipt, native):
    RECEIPT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=RECEIPT.parent, delete=False) as f:
        tmp = Path(f.name)
    try:
        tmp.write_text(json.dumps(receipt, separators=(',', ':'), allow_nan=False) + '\n')
        replay(json.loads(tmp.read_text()), native)
        os.replace(tmp, RECEIPT)
    finally:
        tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('measure', 'replay'))
    action = parser.parse_args().action
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU pin failed')
    libpath = library_path()
    libhash = sha(libpath.read_bytes())
    with tempfile.TemporaryDirectory() as temp:
        native = build(Path(temp), libpath)
        try:
            if action == 'measure':
                controls = boundary_checks(native)
                fixtures = sign_fixtures()
                rows = records(fixtures)
                validate_bank(native, rows)
                samples = measure(native, rows)
                cpu_info = Path('/proc/cpuinfo').read_text().splitlines()
                model = next((line.split(':', 1)[1].strip() for line in cpu_info if line.startswith('model name')), platform.machine())
                receipt = {'schema': 'sitoshi.falcon-e1-window/1', 'scheme': SCHEME,
                           'scope': 'Warm stock verification of prepared digests with optional standalone E1 precheck',
                           'source_sha256': sha(Path(__file__).read_bytes()), 'liboqs_sha256': libhash,
                           'liboqs_path': str(libpath), 'cpu': cpu, 'cpu_model': model, 'platform': platform.platform(),
                           'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                           'compiler_flags': FLAGS, 'clock': 'thread_time_ns', 'encoding_controls': controls,
                           'public_fixtures': fixtures, 'bank_sha256': sha(b''.join(rows)), 'samples': samples,
                           'summary': summarize(samples, len(rows))}
                save_verified(receipt, native)
            else:
                receipt = json.loads(RECEIPT.read_text())
                replay(receipt, native)
        finally:
            native.close_verifier()
    print(json.dumps({'status': action + '_passed', 'receipt': str(RECEIPT.relative_to(ROOT)),
                      'measurement_liboqs_sha256': receipt['liboqs_sha256'], 'current_liboqs_sha256': libhash,
                      'encoding_controls': receipt['encoding_controls'], 'summary': receipt['summary']}))


if __name__ == '__main__':
    main()

"""Measure a counter-filtered, fixed-sum one-time signature on public test keys.

Each eligible SHA-256 output starts with a zero bit. Its remaining 255 bits
encode 17 big-endian digits of 15 bits each, whose sum must equal TARGET.
This mapping retains all digest bits. The public key is seed || endpoint root.
The signature is a big-endian uint32 counter followed by the 17 chain values.
The caller supplies an enrolled public key and a 32-byte transaction digest.
"""
import ctypes as ct
import hashlib
import hmac
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from itertools import product
from math import comb
from pathlib import Path

N = 17
RADIX = 1 << 15
LAST = RADIX - 1
TARGET = N * LAST // 2
SEARCH_LIMIT = 1 << 24
ZERO = (0,) * N
ENDS = (LAST,) * N
SIG_BYTES = 4 + 32 * N
SIG_LEN = b'\xfd' + SIG_BYTES.to_bytes(2, 'little')
BASELINE = {'turn': 974, 'two_item_bytes': 645, 'verify_chain_steps': 328293}

C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <openssl/sha.h>
#include <openssl/crypto.h>

const char *crypto_version(void) { return OpenSSL_version(OPENSSL_VERSION); }

static int eligible(const unsigned char h[32]) {
    if (h[0] & 128u) return 0;
    unsigned bits = 7, acc = h[0], sum = 0;
    for (unsigned i = 1; i < 32; ++i) {
        acc = (acc << 8) | h[i];
        bits += 8;
        if (bits >= 15) {
            bits -= 15;
            sum += acc >> bits;
            acc &= (1u << bits) - 1u;
        }
    }
    return sum == (17u * 32767u) / 2u;
}

int64_t first_nonce(const unsigned char *prefix, size_t size,
                    uint64_t begin, uint64_t stop) {
    SHA256_CTX base;
    SHA256_Init(&base);
    SHA256_Update(&base, prefix, size);
    for (uint64_t i = begin; i < stop; ++i) {
        unsigned char n[4] = {(unsigned char)(i >> 24), (unsigned char)(i >> 16),
                              (unsigned char)(i >> 8), (unsigned char)i};
        unsigned char h[32];
        SHA256_CTX ctx = base;
        SHA256_Update(&ctx, n, sizeof n);
        SHA256_Final(h, &ctx);
        if (eligible(h)) return (int64_t)i;
    }
    return -1;
}

void chains(const unsigned char seed[32], const unsigned char *src,
            const uint16_t *start, const uint16_t *stop, unsigned char *out) {
    for (unsigned lane = 0; lane < 17; ++lane) {
        unsigned char addr = (unsigned char)lane, value[32];
        SHA256_CTX base;
        SHA256_Init(&base);
        SHA256_Update(&base, "SC17/step", 9);
        SHA256_Update(&base, seed, 32);
        SHA256_Update(&base, &addr, 1);
        memcpy(value, src + 32 * lane, 32);
        for (unsigned s = start[lane]; s < stop[lane]; ++s) {
            unsigned char pos[2] = {(unsigned char)(s >> 8), (unsigned char)s};
            SHA256_CTX ctx = base;
            SHA256_Update(&ctx, pos, 2);
            SHA256_Update(&ctx, value, 32);
            SHA256_Final(value, &ctx);
        }
        memcpy(out + 32 * lane, value, 32);
    }
}
'''


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def H(data):
    return hashlib.sha256(data).digest()


def positions(prefix, counter):
    h = H(prefix + counter)
    if h[0] >= 128:
        return None
    x = int.from_bytes(h, 'big')
    digits = tuple((x >> (15 * i)) & LAST for i in reversed(range(N)))
    return digits if sum(digits) == TARGET else None


def load_native(directory):
    src = Path(directory) / 'filter.c'
    lib = Path(directory) / 'filter.so'
    src.write_text(C_SOURCE, encoding='ascii')
    subprocess.run(['cc', '-O3', '-std=c99', '-Wno-deprecated-declarations', '-fPIC', '-shared', str(src), '-o', str(lib), '-lcrypto'], check=True)
    native = ct.CDLL(str(lib))
    native.first_nonce.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_uint64, ct.c_uint64]
    native.first_nonce.restype = ct.c_int64
    native.chains.argtypes = [ct.c_char_p, ct.c_char_p, ct.POINTER(ct.c_uint16), ct.POINTER(ct.c_uint16), ct.c_void_p]
    native.chains.restype = None
    native.crypto_version.restype = ct.c_char_p
    return native


def chain_values(native, seed, values, start, stop):
    require(len(seed) == 32 and len(values) == 32 * N, 'chain input size')
    require(len(start) == len(stop) == N and all(0 <= a <= b <= LAST for a, b in zip(start, stop)), 'chain bounds')
    indices = ct.c_uint16 * N
    result = ct.create_string_buffer(32 * N)
    native.chains(seed, values, indices(*start), indices(*stop), result)
    return result.raw


def root(seed, endpoints):
    return H(b'SC17/root' + seed + endpoints)


def secrets_for(master, seed):
    return b''.join(hmac.digest(master, b'SC17/start' + seed + bytes([i]), 'sha256') for i in range(N))


def verify(native, enrolled, digest, wire, independent=False):
    if len(digest) != 32 or len(wire) != 2 + 64 + len(SIG_LEN) + SIG_BYTES:
        return False
    if wire[:2] != b'\x02\x40' or wire[2:66] != enrolled or wire[66:69] != SIG_LEN:
        return False
    seed = enrolled[:32]
    digits = positions(b'SC17/digest' + enrolled + digest, wire[69:73])
    if digits is None:
        return False
    values = wire[73:]
    if independent:
        ends = bytearray()
        for i, digit in enumerate(digits):
            value = values[32*i:32*(i+1)]
            address = b'SC17/step' + seed + bytes([i])
            for step in range(digit, LAST):
                value = H(address + step.to_bytes(2, 'big') + value)
            ends.extend(value)
        endpoints = bytes(ends)
    else:
        endpoints = chain_values(native, seed, values, digits, ENDS)
    return hmac.compare_digest(root(seed, endpoints), enrolled[32:])


def coefficient(n, radix, total):
    return sum((-1)**j * comb(n, j) * comb(total - radix*j + n - 1, n - 1)
               for j in range(min(n, total // radix) + 1))


def fixture(native, index):
    clock = time.thread_time_ns
    label = index.to_bytes(4, 'big')
    master = H(b'SC17/test/master' + label)
    seed = H(b'SC17/test/seed' + label)
    digest = H(b'SC17/test/payment' + label)
    t = clock()
    endpoints = chain_values(native, seed, secrets_for(master, seed), ZERO, ENDS)
    pk = seed + root(seed, endpoints)
    keygen_ns = clock() - t
    t = clock()
    prefix = b'SC17/digest' + pk + digest
    counter = native.first_nonce(prefix, len(prefix), 0, SEARCH_LIMIT)
    search_ns = clock() - t
    if counter < 0:
        return {'fixture': index, 'signed': False, 'trials': SEARCH_LIMIT, 'search_ns': search_ns, 'keygen_ns': keygen_ns}
    nonce = counter.to_bytes(4, 'big')
    digits = positions(prefix, nonce)
    require(digits is not None, 'C/Python digest filter disagreement')
    signed = chain_values(native, seed, secrets_for(master, seed), ZERO, digits)
    wire = b'\x02\x40' + pk + SIG_LEN + nonce + signed
    sign_ns = clock() - t
    require(verify(native, pk, digest, wire, independent=True), 'independent root mismatch')
    timings = []
    for _ in range(5):
        t = clock()
        accepted = verify(native, pk, digest, wire)
        timings.append(clock() - t)
        require(accepted, 'native root mismatch')
    bad_root = pk[:32] + bytes([pk[32] ^ 1]) + pk[33:]
    controls = [(pk, digest, wire[:-1]), (pk, digest, wire + b'\x00'),
                (pk, digest, wire[:66] + b'\xfe' + SIG_BYTES.to_bytes(4, 'little') + wire[69:]),
                (pk, digest, wire[:-1] + bytes([wire[-1] ^ 1])),
                (bad_root, digest, wire), (pk, H(digest), wire)]
    other = native.first_nonce(prefix, len(prefix), counter + 1, counter + 1 + SEARCH_LIMIT)
    require(other >= 0, 'second admissible counter control exhausted')
    alt = other.to_bytes(4, 'big')
    alternate = positions(prefix, alt)
    require(alternate is not None and alternate != digits, 'alternate eligible vector')
    controls.append((pk, digest, wire[:69] + alt + wire[73:]))
    require(all(not verify(native, k, d, w) for k, d, w in controls), 'negative control accepted')
    require(native.first_nonce(prefix, len(prefix), counter, counter + 1) == counter, 'singleton positive search')
    bad = next(i for i in range(256) if positions(prefix, i.to_bytes(4, 'big')) is None)
    require(native.first_nonce(prefix, len(prefix), bad, bad + 1) == -1, 'bounded search failure')
    steps = sum(LAST - d for d in digits)
    return {'fixture': index, 'signed': True, 'trials': counter + 1, 'keygen_ns': keygen_ns,
            'search_ns': search_ns, 'full_sign_ns': sign_ns, 'verify_ns': timings,
            'median_verify_ns': statistics.median(timings), 'sign_chain_steps': sum(digits),
            'verify_chain_steps': steps, 'signature_bytes': len(nonce + signed),
            'key_bytes': len(pk), 'two_item_bytes': len(wire), 'wire_sha256': H(wire).hex(),
            'bytes_saved_vs_turn974': BASELINE['two_item_bytes'] - len(wire),
            'verify_steps_saved_vs_turn974': BASELINE['verify_chain_steps'] - steps,
            'negative_controls': len(controls)}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    small = [v for v in product(range(4), repeat=3) if sum(v) == 4]
    require(len(small) == coefficient(3, 4, 4), 'small codebook count')
    require(all(a == b or any(x > y for x, y in zip(a, b)) for a in small for b in small), 'small antichain')
    with tempfile.TemporaryDirectory() as tmp:
        native = load_native(tmp)
        rows = [fixture(native, i) for i in range(4)]
        version = native.crypto_version().decode()
    successful = [r for r in rows if r['signed']]
    require(successful, 'all fixture searches exhausted')
    width = coefficient(N, RADIX, TARGET)
    print(json.dumps({'status': 'PASS', 'turn974_receipt_baseline': BASELINE, 'cpu': cpu,
        'machine': platform.machine(), 'libcrypto': version, 'signer_trial_cap': SEARCH_LIMIT,
        'eligible_digest_count': str(width), 'full_digest_space': str(1 << 256),
        'signed': len(successful), 'exhausted': len(rows) - len(successful), 'fixtures': rows,
        'scope': 'Public deterministic keys, one signed digest per key. Timings are host thread CPU nanoseconds. Baseline comparisons use framed bytes and chain counts only. The frame excludes script, control block and funding. Hardware leakage, rollback safety and a quantum security reduction remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()

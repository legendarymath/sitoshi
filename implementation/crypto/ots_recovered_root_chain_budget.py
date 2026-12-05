"""Compare root disclosure and recovery at equal witness size. Research fixtures only."""
import ctypes
import ctypes.util
import hashlib
import hmac
import itertools
import json
import math
import os
import platform
import statistics
import subprocess
import tempfile
import time
from functools import lru_cache
from pathlib import Path


DOMAIN = b'Sitoshi/Survey/OTSRootBudget/v1\x00'
DIGEST_SPACE = 1 << 256
FIXTURES = 5
REPEATS = 7


C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>
extern unsigned char *SHA256(const unsigned char *, size_t, unsigned char *);

int advance(unsigned char *nodes, const unsigned char *seed, unsigned n,
            const uint32_t *start, const uint32_t *end) {
    unsigned char input[69];
    memcpy(input, seed, 32);
    for (unsigned i = 0; i < n; ++i) {
        unsigned char *node = nodes + 32 * i;
        input[32] = (unsigned char)i;
        if (end[i] < start[i]) return 0;
        for (uint32_t j = start[i]; j < end[i]; ++j) {
            input[33] = (unsigned char)(j >> 24);
            input[34] = (unsigned char)(j >> 16);
            input[35] = (unsigned char)(j >> 8);
            input[36] = (unsigned char)j;
            memcpy(input + 37, node, 32);
            if (!SHA256(input, sizeof(input), node)) return 0;
        }
    }
    return 1;
}
'''


def check(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def hash256(data):
    return hashlib.sha256(data).digest()


def tagged(label, data):
    return hash256(DOMAIN + label + b'\x00' + data)


def build_kernel(directory):
    source = Path(directory) / 'chains.c'
    library = Path(directory) / 'chains.so'
    source.write_text(C_SOURCE, encoding='ascii')
    soname = ctypes.util.find_library('crypto')
    check(bool(soname), 'libcrypto not found')
    crypto = ctypes.CDLL(soname, mode=ctypes.RTLD_GLOBAL)
    subprocess.run(['cc', '-O3', '-std=c11', '-fPIC', '-shared', str(source), '-o', str(library)], check=True)
    native = ctypes.CDLL(str(library))
    run = native.advance
    index_array = ctypes.POINTER(ctypes.c_uint32)
    run.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_uint, index_array, index_array]
    run.restype = ctypes.c_int

    def advance(nodes, seed, starts, ends):
        n = len(starts)
        check(len(ends) == n and len(nodes) == 32 * n and len(seed) == 32, 'chain dimensions')
        output = ctypes.create_string_buffer(nodes, len(nodes))
        indices = ctypes.c_uint32 * n
        check(run(output, seed, n, indices(*starts), indices(*ends)) == 1, 'native hash error')
        return output.raw

    crypto.OpenSSL_version.argtypes = [ctypes.c_int]
    crypto.OpenSSL_version.restype = ctypes.c_char_p
    return advance, crypto.OpenSSL_version(0).decode()


@lru_cache(maxsize=64)
def radix(n):
    lo, hi = 2, 65536
    check(width(n, hi) >= DIGEST_SPACE, 'radix upper bound')
    while lo < hi:
        mid = (lo + hi) // 2
        if width(n, mid) >= DIGEST_SPACE:
            hi = mid
        else:
            lo = mid + 1
    check(width(n, lo - 1) < DIGEST_SPACE <= width(n, lo), 'radix boundary')
    return lo


def cumulative(n, total, w):
    """Number of n-digit base-w strings with digit sum at most total."""
    if total < 0:
        return 0
    if total >= n * (w - 1):
        return w ** n
    return sum((-1) ** j * math.comb(n, j) * math.comb(total - j * w + n, n)
               for j in range(min(n, total // w) + 1))


def width(n, w):
    total = n * (w - 1) // 2
    return cumulative(n, total, w) - cumulative(n, total - 1, w)


def unrank(n, w, rank):
    total = n * (w - 1) // 2
    positions = []
    for remaining in reversed(range(n)):
        base = cumulative(remaining, total, w)
        lo, hi = 0, min(w - 1, total)
        while lo < hi:
            mid = (lo + hi) // 2
            through_mid = base - cumulative(remaining, total - mid - 1, w)
            if rank < through_mid:
                hi = mid
            else:
                lo = mid + 1
        rank -= base - cumulative(remaining, total - lo, w)
        positions.append(lo)
        total -= lo
    check(total == 0 and rank == 0, 'invalid layer rank')
    return positions


def check_codebook():
    for n, w in [(3, 4), (4, 5), (5, 3)]:
        expected = [list(v) for v in itertools.product(range(w), repeat=n) if sum(v) == n * (w - 1) // 2]
        check(len(expected) == width(n, w), 'layer count')
        check(all(unrank(n, w, i) == v for i, v in enumerate(expected)), 'lexicographic decoding')
    for n in (18, 19):
        w = radix(n)
        for rank in (0, DIGEST_SPACE - 1, width(n, w) - 1):
            pos = unrank(n, w, rank)
            check(len(pos) == n and sum(pos) == n * (w - 1) // 2, 'large layer boundary')


def profile(n):
    return bytes([n]) + radix(n).to_bytes(4, 'big')


def public_chain_seed(n, seed):
    return tagged(b'chains', profile(n) + seed)


def root_hash(n, seed, endpoints):
    return tagged(b'root', profile(n) + seed + endpoints)


def enrollment(n, seed, root):
    return tagged(b'enroll', profile(n) + seed + root)


def positions(n, commitment, payment_digest):
    rank = int.from_bytes(tagged(b'payment', profile(n) + commitment + payment_digest), 'big')
    return unrank(n, radix(n), rank)


def make_frame(key_item, signature):
    check(len(key_item) in (32, 64) and 253 <= len(signature) <= 65535, 'fixture frame dimensions')
    return bytes([2, len(key_item)]) + key_item + b'\xfd' + len(signature).to_bytes(2, 'little') + signature


def verify(advance, n, recover, commitment, digest, frame):
    key_size = 32 if recover else 64
    header_end = 2 + key_size
    if len(commitment) != 32 or len(digest) != 32 or len(frame) != header_end + 3 + 32 * n:
        return False
    if frame[:2] != bytes([2, key_size]) or frame[header_end:header_end + 3] != b'\xfd' + (32 * n).to_bytes(2, 'little'):
        return False
    seed = frame[2:34]
    digits = positions(n, commitment, digest)
    endpoints = advance(frame[header_end + 3:], public_chain_seed(n, seed), digits, [radix(n) - 1] * n)
    root = root_hash(n, seed, endpoints)
    if not recover and not hmac.compare_digest(root, frame[34:66]):
        return False
    return hmac.compare_digest(enrollment(n, seed, root), commitment)


def independent_root(n, seed, signature, digits):
    chain_seed = public_chain_seed(n, seed)
    endpoints = bytearray()
    for i, first in enumerate(digits):
        node = signature[32 * i:32 * (i + 1)]
        prefix = chain_seed + bytes([i])
        for step in range(first, radix(n) - 1):
            node = hash256(prefix + step.to_bytes(4, 'big') + node)
        endpoints.extend(node)
    return root_hash(n, seed, endpoints)


def flip(data, index):
    changed = bytearray(data)
    changed[index] ^= 1
    return bytes(changed)


def fixture(advance, n, index):
    fixture_id = index.to_bytes(4, 'big')
    payment = tagged(b'fixture-payment', fixture_id)
    secret = tagged(b'fixture-secret', profile(n) + fixture_id)
    seed = tagged(b'fixture-public-seed', profile(n) + fixture_id)
    nodes = b''.join(hmac.digest(secret, bytes([i]), 'sha256') for i in range(n))
    zeros = [0] * n
    ends = [radix(n) - 1] * n
    chain_seed = public_chain_seed(n, seed)
    root = root_hash(n, seed, advance(nodes, chain_seed, zeros, ends))
    commitment = enrollment(n, seed, root)
    digits = positions(n, commitment, payment)
    signature = advance(nodes, chain_seed, zeros, digits)
    if index == 0:
        check(independent_root(n, seed, signature, digits) == root, 'Python endpoint replay')
    frames = {'disclose': make_frame(seed + root, signature), 'recover': make_frame(seed, signature)}
    for mode, frame in frames.items():
        recover = mode == 'recover'
        check(verify(advance, n, recover, commitment, payment, frame), 'round trip')
        if index == 0:
            for bad in (frame[:-1], frame + b'\x00', flip(frame, 0), flip(frame, 1), flip(frame, 2), flip(frame, -1)):
                check(not verify(advance, n, recover, commitment, payment, bad), 'invalid frame accepted')
            check(not verify(advance, n, recover, flip(commitment, 0), payment, frame), 'wrong enrollment')
            check(not verify(advance, n, recover, commitment, flip(payment, 0), frame), 'wrong digest')
            check(not verify(advance, n, not recover, commitment, payment, frame), 'wrong format')
    if index == 0:
        check(not verify(advance, n, False, commitment, payment, flip(frames['disclose'], 34)), 'false claimed root')
    return commitment, payment, frames


def main():
    check_codebook()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = []
    paired = []
    with tempfile.TemporaryDirectory() as directory:
        advance, openssl = build_kernel(directory)
        for index in range(FIXTURES):
            cases = []
            for n in (18, 19):
                commitment, digest, frames = fixture(advance, n, index)
                for mode, frame in frames.items():
                    cases.append((n, mode, frame, commitment, digest))
            samples = {(n, mode): [] for n, mode, *_ in cases}
            for rep in range(REPEATS):
                offset = (index + rep) % len(cases)
                order = cases[offset:] + cases[:offset]
                for n, mode, frame, commitment, digest in order:
                    start = time.thread_time_ns()
                    valid = verify(advance, n, mode == 'recover', commitment, digest, frame)
                    elapsed = time.thread_time_ns() - start
                    check(valid, 'timed verification')
                    samples[n, mode].append(elapsed)
            for n, mode, frame, *_ in cases:
                steps = n * (radix(n) - 1)
                rows.append({'fixture': index, 'chains': n, 'radix': radix(n), 'mode': mode,
                             'signature_bytes': 32 * n, 'frame_bytes': len(frame), 'verify_steps': steps - steps // 2,
                             'thread_ns': samples[n, mode], 'frame_sha256': hash256(frame).hex()})
            check(len(cases[0][2]) == len(cases[3][2]) == 645, 'equal-budget comparison')
            paired.append(statistics.median(samples[18, 'disclose']) - statistics.median(samples[19, 'recover']))
    check(radix(18) == 36478 and rows[0]['verify_steps'] == 328293, 'Turn 974 structural baseline')
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'machine': platform.machine(), 'libcrypto': openssl,
                      'rows': rows, 'paired_median_verify_ns_saved': paired,
                      'median_of_paired_savings_ns': statistics.median(paired),
                      'scope': 'Fresh deterministic test key for each profile and payment. Enrollment is a separately supplied 32-byte commitment. The two-item frame excludes transaction, script and control block. The 18-chain fixture reproduces the prior byte and step counts using the domain separation in this file. Timing is host CPU time. Wallet rollback, physical signer behavior and quantum security remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()

"""Compare two one-time hash-chain encodings at equal wire size.

Research fixtures only. This is an addressed SHA-256 chain experiment, not an
implementation of RFC WOTS+ or a proposed Bitcoin consensus verifier. The
caller supplies a 32-byte transaction digest and an enrolled key commitment.
Every fixture key signs exactly one digest. The constant-sum construction is
an application of a known one-time-signature encoding idea.
"""
import ctypes as ct
import ctypes.util
import hashlib
import hmac
import itertools
import json
import math
import os
import platform
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path


N = 18
SPACE = 1 << 256
LABEL = b'Sitoshi/ots-chain-profile/v1/'
NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
typedef unsigned char *(*sha_fn)(const unsigned char *, size_t, unsigned char *);
int chains(sha_fn sha, unsigned char profile, const unsigned char *seed,
           unsigned char *nodes, const uint32_t *start, const uint32_t *end) {
    unsigned char msg[71];
    msg[0] = 0x43;
    msg[1] = profile;
    memcpy(msg + 2, seed, 32);
    for (unsigned i = 0; i < 18; ++i) {
        unsigned char *node = nodes + 32 * i;
        msg[34] = (unsigned char)i;
        if (start[i] > end[i] || end[i] > 65535) return 1;
        for (uint32_t j = start[i]; j < end[i]; ++j) {
            msg[35] = (unsigned char)(j >> 24);
            msg[36] = (unsigned char)(j >> 16);
            msg[37] = (unsigned char)(j >> 8);
            msg[38] = (unsigned char)j;
            memcpy(msg + 39, node, 32);
            if (!sha(msg, sizeof msg, node)) return 2;
        }
    }
    return 0;
}
'''


def check(condition, message):
    if not condition:
        raise ValueError(message)


def H(data):
    return hashlib.sha256(data).digest()


def cumulative(n, total, q):
    """Count bounded n-tuples whose sum is at most total, by inclusion-exclusion."""
    if total < 0:
        return 0
    if total >= n * (q - 1):
        return q ** n
    return sum((-1) ** j * math.comb(n, j) * math.comb(total - j*q + n, n)
               for j in range(min(n, total // q) + 1))


def middle(n, q):
    return n * (q - 1) // 2


def width(n, q):
    total = middle(n, q)
    return cumulative(n, total, q) - cumulative(n, total - 1, q)


def choose_radix():
    lo, hi = 2, 65536
    check(width(N, hi) >= SPACE, 'radix search bounds')
    while lo < hi:
        mid = (lo + hi) // 2
        if width(N, mid) >= SPACE:
            hi = mid
        else:
            lo = mid + 1
    check(width(N, lo - 1) < SPACE <= width(N, lo), 'radix boundary')
    return lo


def unrank(rank, n, q):
    total = middle(n, q)
    digits = []
    for left in range(n - 1, 0, -1):
        # Through digit d, suffix sums range from total-d through total.
        base = cumulative(left, total, q)
        low = max(0, total - left * (q - 1))
        high = min(q - 1, total)
        while low < high:
            d = (low + high) // 2
            through = base - cumulative(left, total - d - 1, q)
            if rank < through:
                high = d
            else:
                low = d + 1
        rank -= base - cumulative(left, total - low, q)
        digits.append(low)
        total -= low
    check(rank == 0 and 0 <= total < q, 'invalid remaining rank')
    return digits + [total]


def test_codebook(q):
    for n, small_q in [(2, 2), (3, 4), (4, 5), (5, 4)]:
        tuples = [t for t in itertools.product(range(small_q), repeat=n)
                  if sum(t) == middle(n, small_q)]
        check(len(tuples) == width(n, small_q), 'small codebook cardinality')
        for i, expected in enumerate(tuples):
            check(tuple(unrank(i, n, small_q)) == expected, 'small codebook order')
    ranks = [0, 1, SPACE // 2, SPACE - 2, SPACE - 1]
    points = [unrank(k, N, q) for k in ranks]
    check(all(a < b for a, b in zip(points, points[1:])), 'large codebook order')
    check(all(sum(p) == middle(N, q) for p in points), 'constant sum')
    # Distinct equal-sum vectors cannot be coordinatewise comparable.
    for a, b in itertools.combinations(points, 2):
        check(any(x < y for x, y in zip(a, b)) and any(x > y for x, y in zip(a, b)),
              'sampled codewords are comparable')


def caps(profile, q):
    if profile == 1:
        # Sixteen base-65536 message digits and a two-digit complement sum.
        # The checksum high digit can never exceed 15. Shorten that chain.
        return [65535] * 16 + [(16 * 65535) >> 16, 65535]
    return [q - 1] * N


def positions(profile, digest, q):
    check(len(digest) == 32, 'transaction digest length')
    if profile == 1:
        msg = [int.from_bytes(digest[i:i+2], 'big') for i in range(0, 32, 2)]
        checksum = 16 * 65535 - sum(msg)
        return msg + [checksum >> 16, checksum & 65535]
    check(profile == 2, 'unknown profile')
    return unrank(int.from_bytes(digest, 'big'), N, q)


def load_kernel(directory):
    src = Path(directory) / 'chains.c'
    lib = Path(directory) / 'chains.so'
    src.write_text(NATIVE)
    cc = shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
    check(cc is not None, 'C compiler required')
    subprocess.run([cc, '-O3', '-std=c11', '-shared', '-fPIC', str(src), '-o', str(lib)], check=True)
    crypto_name = ctypes.util.find_library('crypto')
    check(crypto_name is not None, 'system libcrypto required')
    crypto = ct.CDLL(crypto_name)
    sha = ct.cast(crypto.SHA256, ct.c_void_p)
    kernel = ct.CDLL(str(lib)).chains
    u32p = ct.POINTER(ct.c_uint32)
    kernel.argtypes = [ct.c_void_p, ct.c_ubyte, ct.c_char_p, ct.c_void_p, u32p, u32p]
    kernel.restype = ct.c_int
    vector = ct.c_uint32 * N

    def run(profile, seed, nodes, starts, ends):
        check(len(seed) == 32 and len(nodes) == N * 32, 'chain buffer length')
        check(len(starts) == len(ends) == N, 'chain vector length')
        buf = ct.create_string_buffer(nodes, len(nodes))
        check(kernel(sha, profile, seed, buf, vector(*starts), vector(*ends)) == 0,
              'native chain walk failed')
        return buf.raw

    return run, crypto_name


def python_chains(profile, seed, nodes, starts, ends):
    values = []
    for i, (start, end) in enumerate(zip(starts, ends)):
        prefix = b'C' + bytes([profile]) + seed + bytes([i])
        node = nodes[32*i:32*(i+1)]
        for j in range(start, end):
            node = H(prefix + j.to_bytes(4, 'big') + node)
        values.append(node)
    return b''.join(values)


def root(profile, seed, endpoints):
    return H(LABEL + b'root' + bytes([profile]) + seed + endpoints)


def enroll(profile, pk):
    return H(LABEL + b'enroll' + bytes([profile]) + pk)


def item(data):
    size = len(data)
    check(size <= 65535, 'fixture item length')
    return (bytes([size]) if size < 253 else b'\xfd' + size.to_bytes(2, 'little')) + data


def verify(profile, q, digest, packet, expected, walk):
    # Fixed-length, canonical two-item Bitcoin witness serialization.
    if len(packet) != 69 + 32*N or packet[:2] != b'\x02\x40':
        return False
    if packet[66:69] != b'\xfd' + (32*N).to_bytes(2, 'little'):
        return False
    pk = packet[2:66]
    if not hmac.compare_digest(enroll(profile, pk), expected):
        return False
    digits = positions(profile, digest, q)
    endpoints = walk(profile, pk[:32], packet[69:], digits, caps(profile, q))
    return hmac.compare_digest(root(profile, pk[:32], endpoints), pk[32:])


def timed(fn, *args):
    start = time.thread_time_ns()
    value = fn(*args)
    return value, time.thread_time_ns() - start


def fixture(profile, q, index, walk):
    # Public deterministic fixture seeds make receipt hashes reproducible.
    label = bytes([profile, index])
    master = H(LABEL + b'test-only-key' + label)
    seed = H(LABEL + b'public-seed' + label)
    digest = H(LABEL + b'synthetic-transaction' + bytes([index]))
    ceiling = caps(profile, q)
    zeros = [0] * N

    def keygen():
        starts = b''.join(hmac.digest(master, LABEL + b'start' + bytes([i]), 'sha256')
                          for i in range(N))
        endpoints = walk(profile, seed, starts, zeros, ceiling)
        return starts, seed + root(profile, seed, endpoints)

    (starts, pk), key_ns = timed(keygen)
    expected = enroll(profile, pk)

    def sign():
        digits = positions(profile, digest, q)
        sig = walk(profile, seed, starts, zeros, digits)
        return digits, sig

    (digits, sig), sign_ns = timed(sign)
    packet = b'\x02' + item(pk) + item(sig)
    check(verify(profile, q, digest, packet, expected, python_chains), 'independent chain replay')
    controls = [(H(digest), packet, expected), (digest, packet[:-1], expected),
                (digest, packet + b'\0', expected), (digest, packet, H(expected)),
                (digest, packet[:-1] + bytes([packet[-1] ^ 1]), expected),
                (digest, packet[:66] + b'\xfe' + packet[67:], expected)]
    for msg, frame, commitment in controls:
        check(not verify(profile, q, msg, frame, commitment, walk), 'negative control accepted')
    verify_ns = []
    kernel_ns = []
    decode_ns = []
    for _ in range(5):
        accepted, elapsed = timed(verify, profile, q, digest, packet, expected, walk)
        check(accepted, 'full verify failed')
        verify_ns.append(elapsed)
        _, elapsed = timed(walk, profile, seed, sig, digits, ceiling)
        kernel_ns.append(elapsed)
        _, elapsed = timed(positions, profile, digest, q)
        decode_ns.append(elapsed)
    return {'index': index, 'packet_sha256': H(packet).hex(), 'signature_bytes': len(sig),
            'public_key_bytes': len(pk), 'two_item_witness_bytes': len(packet),
            'keygen_chain_steps': sum(ceiling), 'sign_chain_steps': sum(digits),
            'verify_chain_steps': sum(ceiling) - sum(digits), 'keygen_ns': key_ns,
            'sign_ns': sign_ns, 'verify_ns': verify_ns, 'verify_chain_kernel_ns': kernel_ns,
            'position_decode_ns': decode_ns}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    q = choose_radix()
    test_codebook(q)
    rows = {1: [], 2: []}
    with tempfile.TemporaryDirectory() as directory:
        walk, library = load_kernel(directory)
        for i in range(4):
            for profile in ((1, 2) if i % 2 == 0 else (2, 1)):
                rows[profile].append(fixture(profile, q, i, walk))
    pairs = []
    for base, balanced in zip(rows[1], rows[2]):
        check(base['two_item_witness_bytes'] == balanced['two_item_witness_bytes'], 'unequal wire')
        check(balanced['sign_chain_steps'] == balanced['verify_chain_steps'], 'unequal half layers')
        pairs.append({'index': base['index'],
                      'verify_steps_saved': base['verify_chain_steps'] - balanced['verify_chain_steps'],
                      'median_verify_ns_saved': statistics.median(base['verify_ns']) - statistics.median(balanced['verify_ns'])})
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'machine': platform.machine(), 'libcrypto': library,
                      'constant_sum_radix': q, 'constant_sum': middle(N, q),
                      'previous_radix_width': str(width(N, q-1)), 'selected_radix_width': str(width(N, q)),
                      'checksum_profile': rows[1], 'constant_sum_profile': rows[2], 'paired': pairs,
                      'scope': 'Host thread CPU time. Full verify includes fixed frame parsing, enrolled-key check, digest decoding, native chains and root check. Input digest is supplied. Two-item frame excludes script, control block and funding. Public test keys, one digest each. No wallet rollback protection, physical-device measurement, side-channel result or PQ security reduction.'}, sort_keys=True))


if __name__ == '__main__':
    main()

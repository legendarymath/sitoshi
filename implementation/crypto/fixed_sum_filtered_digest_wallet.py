"""Measure signer search versus verifier work in the 23-chain fixed-sum family.

Standalone experimental encoding. The funded commitment fixes the profile before
signing. A wallet that exhausts its search budget reports failure. Each fixture
key signs at most one payment. Inputs are synthetic payment digests.
"""
import ctypes
import hashlib
import itertools
import json
import math
import os
import platform
import ssl
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

N = 23
LINK = 28
KEYS = 12
BITS = (0, 8, 16)
CLOCK = time.thread_time_ns
H = hashlib.sha256

NATIVE = r'''
#include <openssl/sha.h>
#include <stdint.h>
#include <string.h>

/* Address every link with the profile, public seed, chain and absolute step. */
int walk(unsigned bits, const unsigned char *seed, unsigned char *states,
         const uint32_t *start, const uint32_t *end) {
    unsigned char block[4 + 1 + 12 + 1 + 4 + 28];
    unsigned char digest[SHA256_DIGEST_LENGTH];
    memcpy(block, "SFC1", 4);
    block[4] = (unsigned char)bits;
    memcpy(block + 5, seed, 12);
    for (unsigned i = 0; i < 23; ++i) {
        block[17] = (unsigned char)i;
        unsigned char *value = states + 28 * i;
        if (end[i] < start[i]) return 0;
        for (uint32_t step = start[i]; step < end[i]; ++step) {
            block[18] = (unsigned char)(step >> 24);
            block[19] = (unsigned char)(step >> 16);
            block[20] = (unsigned char)(step >> 8);
            block[21] = (unsigned char)step;
            memcpy(block + 22, value, 28);
            SHA256_CTX ctx;
            if (!SHA256_Init(&ctx) || !SHA256_Update(&ctx, block, sizeof block)
                || !SHA256_Final(digest, &ctx)) return 0;
            memcpy(value, digest, 28);
        }
    }
    return 1;
}
'''


def choose(n, k):
    return math.comb(n, k) if n >= k else 0


def prefix_count(n, total, cap, first_max):
    """Count capped vectors of the given sum with first digit <= first_max."""
    if first_max < 0 or total < 0:
        return 0
    count = 0
    for j in range(min(n - 1, total // (cap + 1)) + 1):
        top = total - j * (cap + 1) + n - 1
        term = math.comb(n - 1, j) * (choose(top, n - 1) - choose(top - first_max - 1, n - 1))
        count += -term if j % 2 else term
    return count


def profile(bits):
    target = 1 << (256 - bits)
    def capacity(cap):
        return prefix_count(N, N * cap // 2, cap, cap)
    hi = 1
    while capacity(hi) < target:
        hi *= 2
    lo = 0
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if capacity(mid) >= target:
            hi = mid
        else:
            lo = mid
    assert capacity(hi - 1) < target <= capacity(hi)
    return hi, N * hi // 2


def unrank(rank, n, total, cap):
    digits = []
    while n > 1:
        lo, hi = max(0, total - (n - 1) * cap), min(cap, total)
        while lo < hi:
            mid = (lo + hi) // 2
            if prefix_count(n, total, cap, mid) > rank:
                hi = mid
            else:
                lo = mid + 1
        rank -= prefix_count(n, total, cap, lo - 1)
        digits.append(lo)
        total -= lo
        n -= 1
    assert rank == 0 and 0 <= total <= cap
    return digits + [total]


def codec_control():
    for n in (2, 3, 4):
        for cap in (1, 2, 3):
            vectors = list(itertools.product(range(cap + 1), repeat=n))
            for total in range(n * cap + 1):
                layer = [v for v in vectors if sum(v) == total]
                assert len(layer) == prefix_count(n, total, cap, cap)
                assert [tuple(unrank(r, n, total, cap)) for r in range(len(layer))] == layer
    for bits in BITS:
        cap, total = profile(bits)
        for r in (0, 1, (1 << (256 - bits)) - 1):
            digits = unrank(r, N, total, cap)
            assert sum(digits) == total and all(0 <= d <= cap for d in digits)


def native_walk(directory):
    src = Path(directory) / 'walk.c'
    lib = Path(directory) / 'walk.so'
    src.write_text(NATIVE)
    subprocess.run(['cc', '-std=c11', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations', str(src), '-o', str(lib), '-lcrypto'], check=True)
    dll = ctypes.CDLL(str(lib))
    u8 = ctypes.c_ubyte
    u32 = ctypes.c_uint32
    dll.walk.argtypes = [ctypes.c_uint, ctypes.POINTER(u8), ctypes.POINTER(u8), ctypes.POINTER(u32), ctypes.POINTER(u32)]
    dll.walk.restype = ctypes.c_int
    def walk(bits, seed, states, start, end):
        buf = (u8 * (N * LINK)).from_buffer_copy(states)
        ok = dll.walk(bits, (u8 * 12).from_buffer_copy(seed), buf, (u32 * N)(*start), (u32 * N)(*end))
        if ok != 1:
            raise RuntimeError('native chain failed')
        return bytes(buf)
    return walk


def reference_walk(bits, seed, states, start, end):
    out = bytearray()
    for i in range(N):
        value = states[i * LINK:(i + 1) * LINK]
        address = b'SFC1' + bytes([bits]) + seed + bytes([i])
        for step in range(start[i], end[i]):
            value = H(address + step.to_bytes(4, 'big') + value).digest()[:LINK]
        out.extend(value)
    return bytes(out)


def commitment(bits, seed, endpoints):
    return H(b'SFK1' + bytes([bits]) + seed + endpoints).digest()


def digest_prefix(bits, root, message, seed):
    return b'SFM1' + bytes([bits]) + root + message + seed


def eligible_rank(prefix, counter, bits):
    rank = int.from_bytes(H(prefix + counter).digest(), 'big')
    return rank if rank < 1 << (256 - bits) else None


def verify(walk, bits, params, root, message, wire):
    if len(wire) != 16 + N * LINK or len(root) != 32 or len(message) != 32:
        return False
    seed, counter = wire[:12], wire[12:16]
    rank = eligible_rank(digest_prefix(bits, root, message, seed), counter, bits)
    if rank is None:
        return False
    cap, total = params
    remaining = unrank(rank, N, total, cap)
    positions = [cap - r for r in remaining]
    ends = walk(bits, seed, wire[16:], positions, [cap] * N)
    return commitment(bits, seed, ends) == root


def fixture(label, key, bits=None):
    suffix = b'' if bits is None else bytes([bits])
    return H(b'Sitoshi fixed-sum search panel v1/' + label + bytes([key]) + suffix).digest()


def trial(walk, key, bits, params):
    cap, total = params
    seed = fixture(b'public-seed', key, bits)[:12]
    secret = fixture(b'test-secret', key, bits)
    message = fixture(b'payment', key)
    starts = b''.join(H(b'SFS1' + secret + bytes([i])).digest()[:LINK] for i in range(N))
    zero = [0] * N
    ends = [cap] * N
    t0 = CLOCK()
    root = commitment(bits, seed, walk(bits, seed, starts, zero, ends))
    keygen_ns = CLOCK() - t0
    t0 = CLOCK()
    prefix = digest_prefix(bits, root, message, seed)
    limit = 1 if bits == 0 else 16 * (1 << bits)
    for index in range(limit):
        counter = index.to_bytes(4, 'big')
        rank = eligible_rank(prefix, counter, bits)
        if rank is not None:
            break
    else:
        return {'key': key, 'completed': False, 'trials': limit, 'search_ns': CLOCK() - t0, 'keygen_ns': keygen_ns}
    search_ns = CLOCK() - t0
    remaining = unrank(rank, N, total, cap)
    positions = [cap - r for r in remaining]
    wire = seed + counter + walk(bits, seed, starts, zero, positions)
    sign_ns = CLOCK() - t0
    assert sum(remaining) == total and len(wire) == 660
    times = []
    for _ in range(5):
        t0 = CLOCK()
        ok = verify(walk, bits, params, root, message, wire)
        times.append(CLOCK() - t0)
        assert ok
    if key == 0:
        assert verify(reference_walk, bits, params, root, message, wire)
        for offset in (0, 15, 16, len(wire) - 1):
            changed = bytearray(wire)
            changed[offset] ^= 1
            assert not verify(walk, bits, params, root, message, bytes(changed))
        for bad in (wire[:-1], wire + b'\x00'):
            assert not verify(walk, bits, params, root, message, bad)
        assert not verify(walk, bits, params, root, H(message).digest(), wire)
        assert not verify(walk, bits, params, H(root).digest(), message, wire)
        other = BITS[(BITS.index(bits) + 1) % len(BITS)]
        assert not verify(walk, other, profile(other), root, message, wire)
    return {'key': key, 'completed': True, 'trials': index + 1, 'keygen_ns': keygen_ns, 'search_ns': search_ns, 'sign_including_search_ns': sign_ns, 'verify_ns': times, 'signature_B': len(wire), 'one_item_witness_B': 1 + 3 + len(wire), 'wire_sha256': H(wire).hexdigest()}


def slh_reference():
    import oqs
    rows = []
    for key in range(KEYS):
        message = fixture(b'payment', key)
        with oqs.Signature('SLH_DSA_PURE_SHA2_128S') as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(message)
            times = []
            for _ in range(5):
                t0 = CLOCK()
                ok = signer.verify(message, sig, pk)
                times.append(CLOCK() - t0)
                assert ok
            rows.append({'key': key, 'signature_B': len(sig), 'verify_ns': times})
    return rows


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    codec_control()
    params = {bits: profile(bits) for bits in BITS}
    rows = {bits: [] for bits in BITS}
    with tempfile.TemporaryDirectory() as directory:
        walk = native_walk(directory)
        for key in range(KEYS):
            for offset in range(len(BITS)):
                bits = BITS[(key + offset) % len(BITS)]
                rows[bits].append(trial(walk, key, bits, params[bits]))
    stock = slh_reference()
    stock_ns = [statistics.median(r['verify_ns']) for r in stock]
    report = {}
    for bits in BITS:
        done = [r for r in rows[bits] if r['completed']]
        assert done and rows[bits][0]['completed'], 'missing independent verifier control'
        ver = [statistics.median(r['verify_ns']) for r in done]
        cap, total = params[bits]
        report[bits] = {'chain_cap': cap, 'verify_links': total, 'sign_links': N * cap - total, 'completed': len(done), 'exhausted': KEYS - len(done), 'median_trials_all_attempts': statistics.median(r['trials'] for r in rows[bits]), 'median_completed_sign_ms': statistics.median(r['sign_including_search_ns'] for r in done) / 1e6, 'median_verify_us': statistics.median(ver) / 1e3, 'median_paired_ratio_to_stock': statistics.median(v / stock_ns[r['key']] for r, v in zip(done, ver))}
    assert report[16]['verify_links'] < report[8]['verify_links'] < report[0]['verify_links']
    print(json.dumps({'raw_profiles': rows, 'stock_slh': stock}, separators=(',', ':')))
    print(json.dumps({'status': 'PASS', 'core': cpu, 'machine': platform.machine(), 'openssl': ssl.OPENSSL_VERSION, 'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0], 'stock_median_verify_us': statistics.median(stock_ns) / 1e3, 'profiles': report, 'scope': 'Python rank decoding and native chain walking are both timed. One-item witness excludes the spend script and control path. This is an independent parameter experiment. Multi-target security, QROM analysis, hardware timing and safe wallet restore remain open.'}))


if __name__ == '__main__':
    main()

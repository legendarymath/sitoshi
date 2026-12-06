"""Compare two experimental one-time hash-chain encodings on the same SHA-256 kernel.

The fixture opens leaves 0..63 of a depth-10 tree. Four external subtree roots
stand for the unused portion. Digests, private starts and subtree fixtures are
public test data. This is an encoding experiment, not an interoperable WOTS+
implementation or a quantum security estimate. Never use its keys for funds.
"""
import ctypes
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import platform
import ssl
import statistics
import struct
import subprocess
import tempfile
import time

W = 4096
N = 64
BASIC = 1
FIXED = 2
CHAINS = {BASIC: 24, FIXED: 23}
SEED = hashlib.sha256(b'Sitoshi constant-sum public test seed').digest()
DOMAIN = b'Sitoshi/chain/step/v1'.ljust(24, b'\x00')
CLOCK = time.thread_time_ns

C_SOURCE = r'''
#include <openssl/sha.h>
#include <stdint.h>
#include <string.h>

void walk(const unsigned char *prefix, uint16_t start, uint16_t end,
          unsigned char *value) {
    SHA256_CTX base, current;
    unsigned char tail[34];
    SHA256_Init(&base);
    SHA256_Update(&base, prefix, 64);
    for (uint32_t step = start; step < end; ++step) {
        tail[0] = (unsigned char)(step >> 8);
        tail[1] = (unsigned char)step;
        memcpy(tail + 2, value, 32);
        current = base;
        SHA256_Update(&current, tail, sizeof tail);
        SHA256_Final(value, &current);
    }
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def cumulative(k, total, radix):
    """Number of k-tuples in [0, radix) whose sum is at most total."""
    if total < 0:
        return 0
    if total >= k * (radix - 1):
        return radix ** k
    return sum((-1) ** j * math.comb(k, j) * math.comb(total - radix*j + k, k)
               for j in range(min(k, total // radix) + 1))


def layer_size(k, total, radix):
    return cumulative(k, total, radix) - cumulative(k, total - 1, radix)


def first_layer(k, radix, capacity):
    # Coefficients of (1 + x + ... + x^(radix-1))^k are symmetric unimodal.
    lo, hi = 0, k * (radix - 1) // 2
    require(layer_size(k, hi, radix) >= capacity, 'insufficient central layer')
    while lo < hi:
        mid = (lo + hi) // 2
        if layer_size(k, mid, radix) >= capacity:
            hi = mid
        else:
            lo = mid + 1
    require(layer_size(k, lo - 1, radix) < capacity <= layer_size(k, lo, radix), 'layer boundary')
    return lo


def unrank(rank, k, total, radix):
    """Lexicographic unranking, with no table proportional to the layer size."""
    digits = []
    while k > 1:
        tail_k = k - 1
        base = cumulative(tail_k, total, radix)
        lo = max(0, total - tail_k * (radix - 1))
        hi = min(radix - 1, total)
        while lo < hi:
            mid = (lo + hi) // 2
            through_mid = base - cumulative(tail_k, total - mid - 1, radix)
            if rank < through_mid:
                hi = mid
            else:
                lo = mid + 1
        rank -= base - cumulative(tail_k, total - lo, radix)
        digits.append(lo)
        total -= lo
        k = tail_k
    require(rank == 0 and 0 <= total < radix, 'invalid residual rank')
    return digits + [total]


def rank_of(digits, radix):
    total = sum(digits)
    rank = 0
    for i, digit in enumerate(digits[:-1]):
        k = len(digits) - i - 1
        rank += cumulative(k, total, radix) - cumulative(k, total - digit, radix)
        total -= digit
    return rank


def positions(profile, digest, layer):
    require(len(digest) == 32, 'digest length')
    value = int.from_bytes(digest, 'big')
    if profile == FIXED:
        distances = unrank(value, 23, layer, W)
        return [W - 1 - distance for distance in distances]
    digits = [(value >> (12 * i)) & (W - 1) for i in reversed(range(22))]
    checksum = sum(W - 1 - digit for digit in digits)
    return digits + [checksum // W, checksum % W]


def prefix(profile, index, chain):
    return DOMAIN + SEED + struct.pack('>HHI', profile, index, chain)


def native_kernel(directory):
    source = Path(directory) / 'chain.c'
    library = Path(directory) / 'chain.so'
    source.write_text(C_SOURCE, encoding='ascii')
    subprocess.run(['cc', '-std=c11', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations',
                    str(source), '-o', str(library), '-lcrypto'], check=True)
    function = ctypes.CDLL(str(library)).walk
    function.argtypes = [ctypes.c_char_p, ctypes.c_uint16, ctypes.c_uint16,
                         ctypes.POINTER(ctypes.c_char)]
    function.restype = None

    def walk(address, start, end, value):
        require(len(address) == 64 and len(value) == 32 and 0 <= start <= end < W, 'chain arguments')
        buf = ctypes.create_string_buffer(value, 32)
        function(address, start, end, buf)
        return buf.raw

    address = prefix(FIXED, 63, 22)
    for start, end in [(0, 0), (0, 1), (253, 258), (4084, 4095)]:
        expected = SEED
        for step in range(start, end):
            expected = sha(address + step.to_bytes(2, 'big') + expected)
        require(walk(address, start, end, SEED) == expected, 'OpenSSL/hashlib chain mismatch')
    return walk


def node(left, right):
    return sha(b'Sitoshi/test/node/' + left + right)


def leaf(profile, index, endpoints):
    return sha(b'Sitoshi/test/leaf/' + struct.pack('>HH', profile, index) + b''.join(endpoints))


def root(leaves, siblings):
    require(len(leaves) == N and len(siblings) == 4, 'tree shape')
    while len(leaves) > 1:
        leaves = [node(leaves[i], leaves[i + 1]) for i in range(0, len(leaves), 2)]
    current = leaves[0]
    for sibling in siblings:
        current = node(current, sibling)
    return current


def header(profile):
    return struct.pack('>BBHH', 1, profile, 0, N)


def fixture(profile, messages, layer, walk):
    # Generate the committed endpoints from the starts independently of signing.
    packet = bytearray(header(profile))
    leaves = []
    signing_ns = 0
    signing_steps = 0
    for index, msg in enumerate(messages):
        addresses = [prefix(profile, index, j) for j in range(CHAINS[profile])]
        secrets = [sha(b'public benchmark private start/' + addr) for addr in addresses]
        endpoints = [walk(addr, 0, W - 1, key) for addr, key in zip(addresses, secrets)]
        leaves.append(leaf(profile, index, endpoints))
        start = CLOCK()
        digits = positions(profile, msg, layer)
        for addr, key, digit in zip(addresses, secrets, digits):
            packet.extend(walk(addr, 0, digit, key))
        signing_ns += CLOCK() - start
        signing_steps += sum(digits)
    siblings = [sha(b'opaque unused subtree/' + bytes([profile, i])) for i in range(4)]
    packet.extend(b''.join(siblings))
    return bytes(packet), root(leaves, siblings), signing_ns, signing_steps


def verify(profile, packet, expected_root, messages, layer, walk):
    count = CHAINS[profile]
    if (len(messages) != N or len(packet) != 6 + 32*(count*N + 4)
            or packet[:6] != header(profile)):
        return False, 0
    offset = 6
    leaves = []
    steps = 0
    for index, msg in enumerate(messages):
        endpoints = []
        for chain, digit in enumerate(positions(profile, msg, layer)):
            value = packet[offset:offset+32]
            offset += 32
            endpoints.append(walk(prefix(profile, index, chain), digit, W - 1, value))
            steps += W - 1 - digit
        leaves.append(leaf(profile, index, endpoints))
    siblings = [packet[pos:pos+32] for pos in range(offset, len(packet), 32)]
    return root(leaves, siblings) == expected_root, steps


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    # Exhaustively compare the codec with direct enumeration on small alphabets.
    for radix, length in [(2, 6), (3, 4), (5, 3)]:
        layers = {}
        for item in itertools.product(range(radix), repeat=length):
            layers.setdefault(sum(item), []).append(item)
        for total, group in layers.items():
            require(layer_size(length, total, radix) == len(group), 'enumerated layer')
            for rank, item in enumerate(group):
                require(tuple(unrank(rank, length, total, radix)) == item, 'enumerated unrank')
                require(rank_of(item, radix) == rank, 'enumerated rank')
    layer = first_layer(23, W, 1 << 256)
    for rank in [0, 1, (1 << 255), (1 << 256) - 1] + [
            int.from_bytes(sha(b'rank/' + bytes([i])), 'big') for i in range(64)]:
        digits = unrank(rank, 23, layer, W)
        require(sum(digits) == layer and rank_of(digits, W) == rank, 'full-size rank round trip')
    # In a fixed layer the final digit is determined by all earlier digits.
    require(W**21 < (1 << 256) <= layer_size(23, layer, W), 'chain count bound')
    messages = [sha(b'synthetic input digest/' + bytes([i])) for i in range(N)]
    runs = {BASIC: [], FIXED: []}
    rows = {}
    with tempfile.TemporaryDirectory() as directory:
        walk = native_kernel(directory)
        fixtures = {p: fixture(p, messages, layer, walk) for p in (BASIC, FIXED)}
        for p, (packet, expected_root, signing_ns, sign_steps) in fixtures.items():
            ok, verify_steps = verify(p, packet, expected_root, messages, layer, walk)
            require(ok, 'honest batch rejected')
            require(sign_steps + verify_steps == N * CHAINS[p] * (W - 1), 'chain accounting')
            if p == FIXED:
                require(verify_steps == N * layer, 'fixed verification budget')
            changed = list(messages)
            changed[0] = sha(b'different synthetic payment')
            altered = bytearray(packet)
            altered[6] ^= 1
            other_proof = packet[:-1] + bytes([packet[-1] ^ 1])
            for bad, msgs in [(bytes(altered), messages), (other_proof, messages),
                              (packet, changed), (packet[:-1], messages), (packet + b'x', messages)]:
                require(not verify(p, bad, expected_root, msgs, layer, walk)[0], 'negative control accepted')
            rows[p] = {'batch_B': len(packet), 'chain_values_B': 32*N*CHAINS[p],
                       'proof_B': 128, 'framing_B': 6, 'sign_chain_steps': sign_steps,
                       'verify_chain_steps': verify_steps, 'sign_openings_ms': signing_ns/1e6,
                       'public_root_hex': expected_root.hex(), 'packet_sha256': sha(packet).hex()}
        for trial in range(6):
            for p in ((BASIC, FIXED) if trial % 2 == 0 else (FIXED, BASIC)):
                packet, expected_root, _, _ = fixtures[p]
                start = CLOCK()
                ok, steps = verify(p, packet, expected_root, messages, layer, walk)
                elapsed = CLOCK() - start
                require(ok and steps == rows[p]['verify_chain_steps'], 'timed replay')
                runs[p].append(elapsed / 1e6)
    require(rows[BASIC]['batch_B'] == 49286 and rows[FIXED]['batch_B'] == 47238, 'wire accounting')
    for p in (BASIC, FIXED):
        rows[p]['verify_ms'] = runs[p]
        rows[p]['median_verify_ms'] = statistics.median(runs[p])
    print(json.dumps({'status': 'PASS', 'inputs': N, 'cpu': cpu, 'machine': platform.machine(),
                      'python': platform.python_version(), 'python_openssl': ssl.OPENSSL_VERSION,
                      'cc': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                      'fixed_sum': layer, 'fixed_layer_capacity': str(layer_size(23, layer, W)),
                      'radix4096_control': rows[BASIC], 'fixed_sum_23': rows[FIXED],
                      'median_paired_fixed_over_control': statistics.median(
                          f/b for f, b in zip(runs[FIXED], runs[BASIC])),
                      'scope': 'Single host thread CPU, including digest encoding, parsing, ctypes, chain hashing and tree verification. Independent fixture prefixes and starts per profile. First 64 aligned leaves, four opaque sibling roots, synthetic digests supplied by verifier. Excludes transaction serialization, sighash generation and key provisioning. Sign time includes encoding and openings after provisioning. Fixed chain work does not imply constant-time signing or decoding. No physical-wallet, reuse-safety or security-level result.'}, sort_keys=True))


if __name__ == '__main__':
    main()

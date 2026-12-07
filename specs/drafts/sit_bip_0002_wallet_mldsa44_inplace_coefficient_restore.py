"""SIT-BIP-0002 wallet research draft. In-place expansion of an imported ML-DSA-44 coefficient field.

The caller authenticates the complete backup before expansion. This draft specifies
only the coefficient field. Its bit order is explicit and interoperability with
another backup codec requires a matching format identifier or a conversion.

Take s1 followed by s2 in stock polynomial order. In each polynomial, d[i] is
its stock three-bit eta encoding, in 0..4. Starting at zero, append d[0] through
d[255] by rank = 5*rank + d[i]. Polynomial p occupies bits 595*p through
595*p+594 of the field, least significant rank bit first. Bit zero of a byte
is its low bit. A rank >= 5**256 is invalid. The caller puts the whole field
at offset zero of a writable 768-byte destination. Success replaces it with
stock eta-packed coefficients. Failure clears all 768 bytes.

Wallet storage only. The RunPod check measures the native decoder on its host.
The signing check retains the other stock secret-key fields. Full reconstruction
from rho and K, authentication, physical signer RAM and leakage are separate tests.
"""
import ctypes
import json
import os
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


POLYS = 8
RANK_BITS = 595
LIMIT = 5**256
GROUP_RADIX = 5**8
FIELD_BYTES = POLYS * RANK_BITS // 8
OUTPUT_BYTES = POLYS * 96
ETA_OFFSET = 32 + 32 + 64  # rho, K, tr
Buffer = ctypes.c_uint8 * OUTPUT_BYTES

NATIVE = r'''
#include <stdint.h>

/* b is a writable 768-byte object. Input occupies its first 595 bytes. */
int expand_eta(uint8_t b[768]) {
    uint32_t discarded = 0;
    for (int p = 7; p >= 0; --p) {
        uint8_t *row = b + 96*p;
        int first = (595*p)/8;
        int shift = (595*p)%8;
        int count = (shift + 595 + 7)/8;
        /* Destination starts at or above source. Copy high bytes first. */
        for (int j = count-1; j >= 0; --j) row[j] = b[first+j];
        for (int j = 0; j < 75; ++j) {
            uint32_t high = j+1 < count ? row[j+1] : 0u;
            row[j] = (uint8_t)((row[j] | (high << 8)) >> shift);
        }
        row[74] &= 7u;

        for (int g = 31; g >= 0; --g) {
            /* Higher groups already contain output. The quotient stays below them. */
            int width = 3*(g+1) < 75 ? 3*(g+1) : 75;
            uint32_t rem = 0;
            for (int j = width-1; j >= 0; --j) {
                uint32_t value = (rem << 8) | row[j];
                uint32_t q = value / 390625u;
                rem = value - q*390625u;
                row[j] = (uint8_t)q;
                if (j >= 3*g) discarded |= q;
            }
            uint32_t packed = 0;
            for (int k = 0; k < 8; ++k) {
                uint32_t q = rem / 5u;
                packed = (packed << 3) | (rem - 5u*q);
                rem = q;
            }
            for (int k = 0; k < 3; ++k) row[3*g+k] = (uint8_t)(packed >> (8*k));
        }
    }
    uint8_t keep = (uint8_t)(0u - (uint32_t)(discarded == 0));
    for (int j = 0; j < 768; ++j) b[j] &= keep;
    return discarded == 0;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def serialize_ranks(ranks):
    require(len(ranks) == POLYS, 'rank count')
    field = 0
    for p, rank in enumerate(ranks):
        require(0 <= rank < 1 << RANK_BITS, 'rank exceeds its field')
        field |= rank << (RANK_BITS * p)
    return field.to_bytes(FIELD_BYTES, 'little')


def ranks_from_stock(stock):
    require(len(stock) == OUTPUT_BYTES, 'stock field length')
    ranks = []
    for start in range(0, OUTPUT_BYTES, 96):
        bits = int.from_bytes(stock[start:start+96], 'little')
        rank = 0
        for i in range(256):
            digit = (bits >> (3*i)) & 7
            require(digit < 5, 'stock eta code')
            rank = 5*rank + digit
        ranks.append(rank)
    return ranks


def stock_from_ranks(ranks):
    result = bytearray()
    for rank in ranks:
        packed = 0
        for i in reversed(range(256)):
            rank, digit = divmod(rank, 5)
            packed |= digit << (3*i)
        require(rank == 0, 'reference rank out of range')
        result.extend(packed.to_bytes(96, 'little'))
    return bytes(result)


def check_bounds():
    require(GROUP_RADIX == 390625 and (LIMIT-1).bit_length() == RANK_BITS, 'native constants')
    require((GROUP_RADIX-1)*256 + 255 < 2**32, 'division intermediate width')
    largest = (1 << RANK_BITS) - 1
    for g in reversed(range(32)):
        width = min(75, 3*(g+1))
        require(largest < 256**width, 'input quotient does not fit')
        largest //= GROUP_RADIX
        if g:
            require(largest < 256**(3*g), 'group write can destroy a quotient byte')
        else:
            require(largest == 1, 'terminal excess for maximum wire rank')
    for p in range(POLYS):
        start, shift = divmod(RANK_BITS*p, 8)
        count = (shift + RANK_BITS + 7)//8
        require(start + count <= FIELD_BYTES and count <= 96, 'source span')
        require(96*p >= start, 'backward copy direction')
        require(p == 0 or 96*p >= (RANK_BITS*p+7)//8, 'unread lower rank overlaps output')


def buffer_for(field, fill):
    require(len(field) == FIELD_BYTES, 'wrong coefficient field length')
    return Buffer.from_buffer_copy(field + bytes([fill])*(OUTPUT_BYTES-FIELD_BYTES))


def boundary_checks(expand):
    patterns = [[0]*POLYS, [LIMIT-1]*POLYS,
                [5**(31*p) for p in range(POLYS)],
                [LIMIT-1 if p % 2 else 1 for p in range(POLYS)]]
    for ranks in patterns:
        expected = stock_from_ranks(ranks)
        for fill in (0, 85, 255):
            buf = buffer_for(serialize_ranks(ranks), fill)
            require(expand(buf) == 1 and bytes(buf) == expected, 'boundary expansion')
    invalid = 0
    for p in range(POLYS):
        for bad in (LIMIT, LIMIT+1, (1 << RANK_BITS)-1):
            ranks = [LIMIT-1]*POLYS
            ranks[p] = bad
            buf = buffer_for(serialize_ranks(ranks), 165)
            require(expand(buf) == 0 and bytes(buf) == bytes(OUTPUT_BYTES), 'invalid rank handling')
            invalid += 1
    return invalid


def check_stock_keys(expand):
    fixture = None
    for index in range(16):
        with oqs.Signature('ML-DSA-44') as original:
            pk = original.generate_keypair()
            sk = original.export_secret_key()
        require(len(sk) == 2560, 'unexpected ML-DSA-44 key layout')
        stock = sk[ETA_OFFSET:ETA_OFFSET+OUTPUT_BYTES]
        field = serialize_ranks(ranks_from_stock(stock))
        buf = buffer_for(field, 165)
        require(expand(buf) == 1 and bytes(buf) == stock, 'coefficient mismatch')
        rebuilt = sk[:ETA_OFFSET] + bytes(buf) + sk[ETA_OFFSET+OUTPUT_BYTES:]
        msg = b'Sitoshi wallet coefficient restore\x00' + bytes([index]) + os.urandom(32)
        with oqs.Signature('ML-DSA-44', secret_key=rebuilt) as signer:
            sig = signer.sign(msg)
        with oqs.Signature('ML-DSA-44') as verifier:
            require(verifier.verify(msg, sig, pk), 'stock verification failed')
        fixture = field
    return fixture


def measure(expand, field):
    # Reset aliased input outside each timed batch because expansion consumes it.
    samples = []
    for _ in range(9):
        buffers = [buffer_for(field, 165) for _ in range(64)]
        start = time.thread_time_ns()
        accepted = sum(expand(buf) for buf in buffers)
        elapsed = time.thread_time_ns() - start
        require(accepted == len(buffers), 'timing replay failed')
        samples.append(elapsed / len(buffers))
    return samples


def main():
    check_bounds()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root/'codec.c').write_text(NATIVE, encoding='ascii')
        subprocess.run(['gcc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-fstack-usage', '-c', 'codec.c', '-o', 'codec.o'], cwd=root, check=True)
        subprocess.run(['gcc', '-shared', 'codec.o', '-o', 'codec.so'], cwd=root, check=True)
        lib = ctypes.CDLL(str(root/'codec.so'))
        expand = lib.expand_eta
        expand.argtypes = [ctypes.POINTER(ctypes.c_uint8)]
        expand.restype = ctypes.c_int
        invalid = boundary_checks(expand)
        fixture = check_stock_keys(expand)
        samples = measure(expand, fixture)
        frame = [line for line in (root/'codec.su').read_text().splitlines() if line.split('\t')[0].endswith(':expand_eta')]
        require(len(frame) == 1, 'missing GCC frame report')
        print(json.dumps({'status': 'inplace_coefficient_expansion_verified', 'stock_keys_compared_and_signed': 16, 'invalid_positional_cases_cleared': invalid, 'separate_field_and_destination_capacity_B': FIELD_BYTES + OUTPUT_BYTES, 'aliased_capacity_B': OUTPUT_BYTES, 'capacity_saved_B': FIELD_BYTES, 'gcc_decoder_frame_report': frame[0], 'pinned_logical_cpu': cpu, 'host_thread_ns_per_decode': samples, 'median_host_thread_ns': statistics.median(samples), 'scope': 'Coefficient buffers only. Host time includes ctypes dispatch. Other stock key fields retained for signing. Physical RAM and side-channel behavior unmeasured.'}))


if __name__ == '__main__':
    main()

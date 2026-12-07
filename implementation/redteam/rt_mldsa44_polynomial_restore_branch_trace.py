"""Audit a fixed-schedule decoder for an ML-DSA-44 wallet coefficient field.

The inner layout is specified here. Polynomial p starts at bit 595*p, least
significant bit first. Its radix-five digit i is the stock eta-packed code at
coefficient i. The caller authenticates the outer backup before decoding.
"""
import ctypes as ct
import hashlib
import json
from pathlib import Path
import random
import subprocess
import tempfile

import oqs


POLYS = 8
DEGREE = 256
LIMIT = 5 ** DEGREE
BITS = (LIMIT - 1).bit_length()
FIELD_BYTES = 595
DIGITS = POLYS * DEGREE
U8 = ct.c_uint8
PTR = ct.POINTER(U8)

CODEC = r'''
#include <stdint.h>

unsigned decode_field(const uint8_t field[595], uint8_t digits[2048]) {
    unsigned invalid = 0;
    for (unsigned p = 0; p < 8; ++p) {
        uint16_t limb[38] = {0};
        for (unsigned b = 0; b < 595; ++b) {
            unsigned pos = 595*p + b;
            uint32_t bit = (field[pos/8] >> (pos%8)) & 1u;
            limb[b/16] |= (uint16_t)(bit << (b%16));
        }
        for (unsigned group = 0; group < 64; ++group) {
            uint32_t rem = 0;
            for (unsigned j = 38; j > 0; --j) {
                uint32_t part = (rem << 16) | limb[j-1];
                limb[j-1] = (uint16_t)(part / 625u);
                rem = part % 625u;
            }
            for (unsigned k = 0; k < 4; ++k) {
                digits[p*256 + group*4 + k] = (uint8_t)(rem % 5u);
                rem /= 5u;
            }
        }
        /* After division by 5^256 the residual of any 595-bit input is 0 or 1. */
        invalid |= limb[0];
    }
    uint8_t mask = (uint8_t)(0u - (unsigned)(invalid == 0));
    for (unsigned i = 0; i < 2048; ++i) digits[i] &= mask;
    return invalid == 0;
}

/* Positive control for the trace observer in this same translation unit. */
static volatile unsigned counter;
__attribute__((noinline)) static void odd_path(void) { ++counter; }
void branch_control(unsigned digit) { if (digit & 1u) odd_path(); }
'''

OBSERVER = r'''
#include <stdint.h>
#include <stddef.h>
#define CAPACITY 262144u
static uintptr_t reference[CAPACITY];
static size_t used, expected;
static unsigned mode, difference;
void trace_begin(unsigned compare) {
    mode = compare ? 2u : 1u;
    used = 0;
    difference = 0;
}
void __sanitizer_cov_trace_pc(void) {
    if (!mode) return;
    uintptr_t pc = (uintptr_t)__builtin_return_address(0);
    if (used >= CAPACITY) difference = 1;
    else if (mode == 1) reference[used] = pc;
    else if (used >= expected || reference[used] != pc) difference = 1;
    ++used;
}
/* -1 denotes overflow, 0 a trace mismatch, and 1 an exact comparison. */
int trace_end(void) {
    unsigned oldmode = mode;
    mode = 0;
    if (used > CAPACITY || used == 0) return -1;
    if (oldmode == 1) expected = used;
    return !difference && used == expected;
}
size_t trace_length(void) { return used; }
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def build(folder):
    (folder / 'codec.c').write_text(CODEC)
    (folder / 'observer.c').write_text(OBSERVER)
    flags = ['gcc', '-std=c11', '-O2', '-fPIC', '-Wall', '-Wextra', '-Werror']
    subprocess.run(flags + ['-fsanitize-coverage=trace-pc', '-c', 'codec.c'], cwd=folder, check=True)
    subprocess.run(flags + ['-shared', '-Wl,-Bsymbolic', 'observer.c', 'codec.o', '-o', 'audit.so'], cwd=folder, check=True)
    lib = ct.CDLL(str(folder / 'audit.so'))
    lib.decode_field.argtypes = [PTR, PTR]
    lib.decode_field.restype = ct.c_uint
    lib.branch_control.argtypes = [ct.c_uint]
    lib.branch_control.restype = None
    lib.trace_begin.argtypes = [ct.c_uint]
    lib.trace_begin.restype = None
    lib.trace_end.argtypes = []
    lib.trace_end.restype = ct.c_int
    lib.trace_length.argtypes = []
    lib.trace_length.restype = ct.c_size_t
    return lib


def field(ranks):
    require(len(ranks) == POLYS and all(0 <= r < 1 << BITS for r in ranks), 'rank framing')
    word = sum(r << (BITS * p) for p, r in enumerate(ranks))
    return word.to_bytes(FIELD_BYTES, 'little')


def unpack_stock(secret):
    require(len(secret) == 2560, 'unexpected stock expanded-key layout')
    word = int.from_bytes(secret[128:896], 'little')
    digits = bytes((word >> (3*i)) & 7 for i in range(DIGITS))
    require(max(digits) <= 4, 'invalid stock eta code')
    return digits


def rank_digits(digits):
    ranks = []
    for start in range(0, DIGITS, DEGREE):
        r = 0
        for digit in reversed(digits[start:start+DEGREE]):
            r = 5*r + digit
        ranks.append(r)
    return ranks


def reference_digits(ranks):
    out = bytearray()
    for r in ranks:
        for _ in range(DEGREE):
            r, digit = divmod(r, 5)
            out.append(digit)
        require(r == 0, 'reference rank out of range')
    return bytes(out)


def run(lib):
    require(BITS == 595 and POLYS*BITS == FIELD_BYTES*8, 'field size')
    require((1 << BITS) < 2*LIMIT and 625*(1 << 16) <= (1 << 32), 'native arithmetic bound')
    lib.trace_begin(0)
    lib.branch_control(0)
    require(lib.trace_end() == 1, 'trace observer failed to record')
    lib.trace_begin(1)
    lib.branch_control(1)
    require(lib.trace_end() == 0, 'observer missed the positive control branch')
    counts = {'valid': 0, 'invalid': 0}

    def check(ranks, expected=None, first=False):
        encoded = (U8 * FIELD_BYTES).from_buffer_copy(field(ranks))
        out = (U8 * DIGITS)()
        ct.memset(out, 0xa5, DIGITS)
        lib.trace_begin(0 if first else 1)
        accepted = lib.decode_field(encoded, out)
        require(lib.trace_end() == 1, 'decoder trace differed, overflowed, or was empty')
        valid = all(r < LIMIT for r in ranks)
        require(accepted == int(valid), 'canonical range check')
        if expected is None:
            expected = reference_digits(ranks) if valid else bytes(DIGITS)
        decoded = bytes(out)
        require(decoded == expected, 'decoded output or invalid-record clearing')
        counts['valid' if valid else 'invalid'] += 1
        return decoded

    check([0]*POLYS, first=True)
    events = lib.trace_length()
    check([LIMIT-1]*POLYS)
    check([(1 << BITS)-1]*POLYS)
    for p in range(POLYS):
        for value in (1, LIMIT-1, LIMIT, LIMIT+1, (1 << BITS)-1):
            ranks = [0]*POLYS
            ranks[p] = value
            check(ranks)
    rng = random.Random(2680)
    for _ in range(32):
        check([rng.randrange(LIMIT) for _ in range(POLYS)])
        check([rng.getrandbits(BITS) for _ in range(POLYS)])

    for i in range(16):
        with oqs.Signature('ML-DSA-44') as fresh:
            public = fresh.generate_keypair()
            secret = fresh.export_secret_key()
        original = unpack_stock(secret)
        recovered = check(rank_digits(original), expected=original)
        packed = sum(d << (3*j) for j, d in enumerate(recovered)).to_bytes(768, 'little')
        reconstructed = secret[:128] + packed + secret[896:]
        require(reconstructed == secret, 'expanded-key byte mismatch')
        challenge = hashlib.sha256(b'Sitoshi coefficient decoder audit' + bytes([i]) + public).digest()
        with oqs.Signature('ML-DSA-44', secret_key=reconstructed) as signer:
            signature = signer.sign(challenge)
        with oqs.Signature('ML-DSA-44') as verifier:
            require(verifier.verify(challenge, signature, public), 'stock signature verification')
    print(json.dumps({'status': 'passed', 'coefficient_field_B': FIELD_BYTES,
                      'instrumented_decoder_records': counts, 'ordered_PC_events_per_record': events,
                      'positive_control_branch_detected': True, 'stock_keys_checked_and_signed': 16,
                      'compiler': subprocess.check_output(['gcc', '-dumpfullversion'], text=True).strip(),
                      'scope': 'Inner coefficient field only. The other expanded-key bytes came from each stock fixture. Trace equality covers GCC-instrumented control-flow events on these records. Device timing, power, memory-bus leakage, outer authentication and compatibility with earlier wire layouts were not measured.'}))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        run(build(Path(tmp)))

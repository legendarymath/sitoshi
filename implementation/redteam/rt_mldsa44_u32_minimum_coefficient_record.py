"""Check a fixed-width ML-DSA-44 coefficient codec for imported wallet backups."""
import ctypes
import json
import os
import pathlib
import random
import subprocess
import tempfile
import time
from statistics import median

import oqs


DIGITS = 2048
PREFIX = 13
PACKED = 768
RECORD = 595
LOW = 16777215
THRESHOLD = 256 * (LOW // 5)


def prove_capacity():
    # This lower bound concerns arbitrary vectors of 2,048 digits in 0..4.
    assert 256 ** (RECORD - 1) < 5 ** DIGITS <= 256 ** RECORD
    assert LOW % 5 == 0 and 256 * LOW <= 2**32
    assert LOW + 5**PREFIX <= 256 * LOW
    # For a state x and k spilled bytes, track (x+1)*256**k.
    # An ordinary digit increases this by at most a factor of 5.
    # A spill replaces x by floor(x/256) before the base-five step.
    # Its factor is at most 5*(x+256)/(x+1) <= 5*(T+255)/T, x>=T.
    # Both branches preserve LOW <= new state < 256*LOW. At a spill,
    # floor(T/256)=LOW/5. Without a spill, 5*(T-1)+4=256*LOW-1.
    steps = DIGITS - PREFIX
    initial_bound = LOW + 5**PREFIX
    spill_slots = RECORD - 4
    upper_numerator = initial_bound * 5**steps * (THRESHOLD + 255)**steps
    forbidden_minimum = (LOW + 1) * 256**(spill_slots + 1)
    assert upper_numerator < forbidden_minimum * THRESHOLD**steps
    return spill_slots


NATIVE = r'''
#include <stdint.h>
#include <string.h>

enum { DIGITS = 2048, PREFIX = 13, SPILLS = 591 };
#define LOW UINT32_C(16777215)
#define TOP (LOW * UINT32_C(256))
#define THRESHOLD ((LOW / UINT32_C(5)) * UINT32_C(256))
#define PREFIX_VALUES UINT32_C(1220703125)

/* Callers provide 2,048 unpacked digits and a separate 595-byte record. */
int encode(const uint8_t *digits, uint8_t *record) {
    uint32_t state = 0;
    unsigned used = 0;
    for (int i = 0; i < PREFIX; ++i) {
        if (digits[i] > 4) return 0;
        state = state * 5u + digits[i];
    }
    state += LOW;
    for (int i = PREFIX; i < DIGITS; ++i) {
        if (digits[i] > 4) return 0;
        if (state >= THRESHOLD) {
            if (used == SPILLS) return 0;
            record[used++] = (uint8_t)state;
            state >>= 8;
        }
        state = state * 5u + digits[i];
    }
    memmove(record + SPILLS - used, record, used);
    memset(record, 0, SPILLS - used);
    for (unsigned i = 0; i < 4; ++i) record[SPILLS + i] = (uint8_t)(state >> (8u * i));
    return 1;
}

int decode(const uint8_t *record, uint8_t *digits) {
    uint32_t state = 0;
    unsigned cursor = SPILLS;
    for (unsigned i = 0; i < 4; ++i) state |= (uint32_t)record[SPILLS + i] << (8u * i);
    if (state < LOW || state >= TOP) return 0;
    for (int i = DIGITS - 1; i >= PREFIX; --i) {
        digits[i] = (uint8_t)(state % 5u);
        state /= 5u;
        /* The no-spill predecessor is >= LOW. A spilled predecessor's
           retained high part is < LOW because its original value was < TOP. */
        if (state < LOW) {
            if (cursor == 0) return 0;
            state = (state << 8) | record[--cursor];
        }
    }
    if (state < LOW || state - LOW >= PREFIX_VALUES) return 0;
    for (unsigned i = 0; i < cursor; ++i) if (record[i] != 0) return 0;
    state -= LOW;
    for (int i = PREFIX - 1; i >= 0; --i) {
        digits[i] = (uint8_t)(state % 5u);
        state /= 5u;
    }
    return 1;
}
'''


U8 = ctypes.c_uint8
DigitArray = U8 * DIGITS
RecordArray = U8 * RECORD


def unpack_eta(raw):
    assert len(raw) == PACKED
    digits = []
    for offset in range(0, PACKED, 3):
        group = int.from_bytes(raw[offset:offset+3], 'little')
        digits.extend((group >> (3*i)) & 7 for i in range(8))
    assert len(digits) == DIGITS and max(digits) <= 4
    return bytes(digits)


def pack_eta(digits):
    raw = bytearray()
    for offset in range(0, DIGITS, 8):
        group = sum(int(digits[offset+i]) << (3*i) for i in range(8))
        raw.extend(group.to_bytes(3, 'little'))
    return bytes(raw)


def reference_record(digits):
    # Independent integer oracle for overflow, byte ordering and padding.
    rank = sum(d * 5**i for i, d in enumerate(reversed(digits[:PREFIX])))
    state = LOW + rank
    spilled = bytearray()
    for digit in digits[PREFIX:]:
        if state * 5 >= 256 * LOW:
            state, byte = divmod(state, 256)
            spilled.append(byte)
        state = 5 * state + digit
        assert LOW <= state < 256 * LOW
    assert len(spilled) <= RECORD - 4
    return bytes(spilled).rjust(RECORD - 4, b'\x00') + state.to_bytes(4, 'little')


def round_trip(codec, values):
    source = DigitArray.from_buffer_copy(values)
    record = RecordArray()
    recovered = DigitArray()
    assert codec.encode(source, record) == 1
    assert bytes(record) == reference_record(values)
    assert codec.decode(record, recovered) == 1
    assert bytes(recovered) == values
    return record, recovered


def boundary_checks(codec):
    cases = [bytes([d])*DIGITS for d in range(5)]
    # Put the state exactly on either side of the first spill decision.
    for state in (THRESHOLD-1, THRESHOLD, THRESHOLD+1):
        rank = state - LOW
        prefix = bytearray(PREFIX)
        for i in reversed(range(PREFIX)):
            rank, prefix[i] = divmod(rank, 5)
        assert rank == 0
        cases.append(bytes(prefix) + bytes(i % 5 for i in range(DIGITS-PREFIX)))
    for values in cases:
        round_trip(codec, values)
    malformed = DigitArray()
    for position in (0, PREFIX, DIGITS-1):
        malformed[position] = 5
        assert codec.encode(malformed, RecordArray()) == 0
        malformed[position] = 0
    for state in (0, LOW-1, 256*LOW, 2**32-1):
        raw = bytes(RECORD-4) + state.to_bytes(4, 'little')
        assert codec.decode(RecordArray.from_buffer_copy(raw), DigitArray()) == 0
    # Every sampled record accepted by the decoder must re-encode identically.
    rng = random.Random(2677)
    accepted = 0
    for _ in range(512):
        raw = rng.randbytes(RECORD)
        digits = DigitArray()
        if codec.decode(RecordArray.from_buffer_copy(raw), digits):
            assert reference_record(bytes(digits)) == raw
            accepted += 1
    return len(cases), accepted


def main():
    spill_slots = prove_capacity()
    with tempfile.TemporaryDirectory() as directory:
        root = pathlib.Path(directory)
        source = root / 'codec.c'
        library = root / 'codec.so'
        source.write_text(NATIVE, encoding='ascii')
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(source), '-o', str(library)], check=True)
        codec = ctypes.CDLL(str(library))
        for function in (codec.encode, codec.decode):
            function.argtypes = [ctypes.POINTER(U8), ctypes.POINTER(U8)]
            function.restype = ctypes.c_int
        edge_cases, accepted = boundary_checks(codec)
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        decode_ns = []
        for _ in range(16):
            with oqs.Signature('ML-DSA-44') as signer:
                signer.generate_keypair()
                secret = signer.export_secret_key()
            assert len(secret) == 2560
            # rho, K and tr occupy the first 128 bytes. The two eta vectors follow.
            original = secret[128:128+PACKED]
            record, recovered = round_trip(codec, unpack_eta(original))
            assert pack_eta(recovered) == original
            start = time.thread_time_ns()
            for _ in range(256):
                assert codec.decode(record, recovered) == 1
            decode_ns.append((time.thread_time_ns()-start)/256)
        print(json.dumps({'status': 'passed', 'coefficient_record_B': RECORD, 'minimum_fixed_record_B_for_all_vectors': RECORD, 'spill_capacity_B': spill_slots, 'terminal_state_B': 4, 'record_B_with_T2672_framing_by_arithmetic': RECORD+64+1+32, 'saved_B_vs_T2677_independent_u32': 615-RECORD, 'liboqs_keys_checked': len(decode_ns), 'original_coefficient_B_checked_per_key': PACKED, 'boundary_vectors': edge_cases, 'canonical_records_among_512_random_strings': accepted, 'logical_cpu': cpu, 'decode_thread_ns_per_key': decode_ns, 'median_decode_thread_ns': median(decode_ns), 'scope': 'Coefficient codec only. Host timings include ctypes and writing 2048 unpacked digits. Framing size is arithmetic. Full restore, authentication and device leakage were not tested. Renormalization depends on secret digits.'}))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Verification requires assertions enabled')
    main()

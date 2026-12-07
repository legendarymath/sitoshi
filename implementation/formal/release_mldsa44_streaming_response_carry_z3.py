from __future__ import annotations

import argparse
from bisect import bisect_right
import ctypes as ct
from hashlib import sha256
import json
from math import comb
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
ORIGINAL = ROOT / 'specs/drafts/sit_bip_0002_r6_5_z3_z1d_equivalence_report_schema_freeze.py'
MARK = '// release-mldsa44-streaming-response-carry-v1'
N, OMEGA = 1024, 80
B, A, FIRST = 1 << 18, 261987, 79
SHORT = 1 << 392
LOW = 1 << 384
OFF = [0]
for weight in range(OMEGA + 1):
    OFF.append(OFF[-1] + comb(N, weight))
H = OFF[-1]
U32_BAD = (1 << 32) - 1

# t is the unsigned 18-bit field in the native signature. The strict norm
# check admits FIRST <= t < FIRST+A. Each write touches only its own bits.
C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>
#define A 261987u
#define FIRST 79u
#define MASK 262143u
#define LIMIT 131072u
/* mode 0 encodes in place, 1 decodes in place, 2 validates native fields. */
uint32_t convert(uint8_t *buf, uint32_t carry, unsigned mode) {
    if (mode > 2 || carry >= LIMIT) return UINT32_MAX;
    for (unsigned step = 0; step < 1024; ++step) {
        unsigned i = mode == 1 ? 1023 - step : step;
        unsigned off = (18*i)/8, shift = (18*i)%8;
        uint8_t *p = buf + off;
        uint32_t raw = (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16);
        uint32_t v = (raw >> shift) & MASK;
        if (mode == 1) {
            uint64_t x = ((uint64_t)carry << 18) | v;
            carry = (uint32_t)(x/A);
            v = FIRST + (uint32_t)(x%A);
        } else {
            if (v < FIRST || v >= FIRST+A) return UINT32_MAX;
            if (mode == 2) continue;
            uint64_t x = (uint64_t)carry*A + (v-FIRST);
            carry = (uint32_t)(x >> 18);
            v = (uint32_t)x & MASK;
        }
        if (carry >= LIMIT) return UINT32_MAX;
        raw = (raw & ~(MASK << shift)) | (v << shift);
        p[0] = (uint8_t)raw;
        p[1] = (uint8_t)(raw >> 8);
        p[2] = (uint8_t)(raw >> 16);
    }
    return carry;
}
'''


def check_unsat(name, *constraints):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*constraints)
    answer = solver.check()
    if answer != z3.unsat:
        raise RuntimeError(f'{name}: {answer}')
    return str(answer)


def proof():
    # ranges[i] is an exclusive bound for the carry after i emitted words.
    ranges = [(H + LOW - 1) // LOW]
    for _ in range(N):
        ranges.append((ranges[-1]*A + B - 1)//B)
    assert len(ranges) == 1025 and max(ranges) <= 1 << 17
    assert ranges[-1] <= 1 << 16
    s, digit, count, x, t = z3.Ints('s digit count x t')
    packed = s*A + digit
    norm = z3.And((1 << 17)-t > -130994, (1 << 17)-t < 130994)
    lemmas = {
        'native_digit_interval': check_unsat('norm', norm != z3.And(t >= FIRST, t < FIRST+A)),
        'carry_bound_induction': check_unsat('step', count > 0, s >= 0, s < count, digit >= 0, digit < A, packed/B >= (count*A+B-1)/B),
        'word_split_inverts': check_unsat('split', x >= 0, (x/B)*B + x%B != x),
        'digit_split_inverts': check_unsat('digits', s >= 0, digit >= 0, digit < A, z3.Or(packed/A != s, packed%A != digit)),
        'native_arithmetic_width': check_unsat('width', s >= 0, s < 1 << 17, digit >= 0, digit < B, z3.Or(s*B+digit >= 1 << 35, s*A+digit >= 1 << 35)),
    }
    return {'lemmas': lemmas, 'initial_carry_count': ranges[0], 'terminal_carry_count_bound': ranges[-1], 'steps': N}


def rank_hint(hint):
    if len(hint) != 84:
        raise ValueError('hint length')
    points = []
    start = 0
    for row, end in enumerate(hint[80:]):
        if not start <= end <= OMEGA:
            raise ValueError('row boundary')
        indices = hint[start:end]
        if any(a >= b for a, b in zip(indices, indices[1:])):
            raise ValueError('row order')
        points.extend(256*row+i for i in indices)
        start = end
    if any(hint[start:80]):
        raise ValueError('hint padding')
    return OFF[len(points)] + sum(comb(p, j) for j, p in enumerate(points, 1))


def hint_from_points(points):
    out = bytearray(84)
    n = 0
    for row in range(4):
        for p in points:
            if p//256 == row:
                out[n] = p%256
                n += 1
        out[80+row] = n
    return bytes(out)


def unrank_hint(rank):
    if not 0 <= rank < H:
        raise ValueError('hint rank')
    k = bisect_right(OFF, rank)-1
    rem = rank-OFF[k]
    points = [0]*k
    upper = N-1
    for j in range(k, 0, -1):
        lo, hi = j-1, upper
        while lo < hi:
            mid = (lo+hi+1)//2
            if comb(mid, j) <= rem:
                lo = mid
            else:
                hi = mid-1
        points[j-1] = lo
        rem -= comb(lo, j)
        upper = lo-1
    assert rem == 0
    return hint_from_points(points)


def native(lib, response, carry, mode):
    if len(response) != 2304:
        raise ValueError('response length')
    buf = (ct.c_uint8*2304).from_buffer_copy(response)
    result = lib.convert(buf, carry, mode)
    if result == U32_BAD:
        raise ValueError('response digit or carry')
    return bytes(buf), result


def encode(lib, sig):
    if len(sig) != 2420:
        raise ValueError('native length')
    rank = rank_hint(sig[2336:])
    if rank < SHORT:
        native(lib, sig[32:2336], 0, 2)
        return sig[:2336] + rank.to_bytes((rank.bit_length()+7)//8, 'little')
    words, carry = native(lib, sig[32:2336], rank//LOW, 0)
    return sig[:32] + words + (rank%LOW).to_bytes(48, 'little') + carry.to_bytes(2, 'little')


def decode(lib, record):
    size = len(record)
    if not 2336 <= size <= 2386:
        raise ValueError('record length')
    words = record[32:2336]
    tail = record[2336:]
    if size == 2386:
        words, high = native(lib, words, int.from_bytes(tail[48:], 'little'), 1)
        rank = high*LOW + int.from_bytes(tail[:48], 'little')
        if rank < SHORT:
            raise ValueError('long alias')
    else:
        if tail.endswith(b'\0'):
            raise ValueError('nonminimal rank')
        native(lib, words, 0, 2)
        rank = int.from_bytes(tail, 'little')
    return record[:32] + words + unrank_hint(rank)


def oracle_response(response, high):
    # Python reads the 2,304-byte field as one integer. This bypasses the
    # native codec's overlapping three-byte loads and its in-place stores.
    source = int.from_bytes(response, 'little')
    output = 0
    for i in range(N):
        digit = (source >> (18*i) & (B-1))-FIRST
        if not 0 <= digit < A:
            raise ValueError('oracle digit')
        high, word = divmod(high*A + digit, B)
        output |= word << (18*i)
    return output.to_bytes(2304, 'little'), high


def reject(func, *args):
    try:
        func(*args)
    except ValueError:
        return
    raise AssertionError('invalid or noncanonical record accepted')


def exercise(lib):
    # Alternate exact norm endpoints, then include every coefficient in the
    # same independently packed integer. Use real signatures separately.
    field = sum((FIRST + (A-1)*(i%2)) << (18*i) for i in range(N)).to_bytes(2304, 'little')
    prefix = bytes(32)+field
    ranks = sorted({x for k in range(81) for x in (OFF[k], OFF[k+1]-1)} | {SHORT-1, SHORT})
    for r in ranks:
        h = unrank_hint(r)
        assert rank_hint(h) == r
        sig = prefix+h
        record = encode(lib, sig)
        assert decode(lib, record) == sig
        if r >= SHORT:
            expected, carry = oracle_response(field, r//LOW)
            assert record == bytes(32)+expected+(r%LOW).to_bytes(48, 'little')+carry.to_bytes(2, 'little')
    assert len(encode(lib, prefix+unrank_hint(H-1))) == 2386
    for r in (0, SHORT-1, H):
        words, carry = oracle_response(field, r//LOW)
        reject(decode, lib, bytes(32)+words+(r%LOW).to_bytes(48, 'little')+carry.to_bytes(2, 'little'))
    reject(decode, lib, prefix+b'\0')
    reject(decode, lib, prefix[:-1])
    reject(decode, lib, prefix+bytes(51))
    reject(decode, lib, bytes(2336))
    bad_hint = bytearray(84)
    bad_hint[79] = 1
    reject(encode, lib, prefix+bad_hint)
    return len(ranks)


def panel(lib):
    total = 0
    lengths = []
    decode_ns = []
    fixed_inverse_ns = []
    modes = {'short': 0, 'long': 0}
    for i in range(96):
        msg = sha256(b'Sitoshi streaming response receipt v1'+i.to_bytes(4, 'big')).digest()
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            record = encode(lib, sig)
            t = time.thread_time_ns()
            restored = decode(lib, record)
            decode_ns.append(time.thread_time_ns()-t)
            assert restored == sig and signer.verify(msg, restored, pk)
            assert not signer.verify(msg+b'!', restored, pk)
            # Exercise the carry path on every real response, regardless of
            # the canonical route taken by this particular hint field.
            high = rank_hint(sig[2336:])//LOW
            body, terminal = native(lib, sig[32:2336], high, 0)
            assert (body, terminal) == oracle_response(sig[32:2336], high)
            t = time.thread_time_ns()
            back, initial = native(lib, body, terminal, 1)
            fixed_inverse_ns.append(time.thread_time_ns()-t)
            assert back == sig[32:2336] and initial == high
        modes['long' if len(record) == 2386 else 'short'] += 1
        total += len(record)
        lengths.append(len(record))
    return {'stock_verified': 96, 'wrong_message_rejections': 96, 'native_signature_bytes': 96*2420, 'relay_body_bytes': total, 'record_range': [min(lengths), max(lengths)], 'canonical_paths': modes, 'oracle_response_comparisons': 96, 'median_full_decode_thread_ns': median(decode_ns), 'median_forced_response_inverse_thread_ns': median(fixed_inverse_ns)}


def integrity():
    release = ROOT / 'specs/releases'
    entries = {}
    for line in (release/'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        names = re.findall(r'Sitoshi-PQ-BTC-v[\d.]+\.pdf', line)
        hashes = re.findall(r'\b[0-9a-fA-F]{64}\b', line)
        if len(names) != 1 or len(hashes) != 1 or names[0] in entries:
            raise ValueError('unexpected release manifest entry')
        entries[names[0]] = hashes[0].lower()
    assert set(entries) == {p.name for p in release.glob('Sitoshi-PQ-BTC-v*.pdf')}
    for name, expected in entries.items():
        assert sha256((release/name).read_bytes()).hexdigest() == expected
    current = entries['Sitoshi-PQ-BTC-v1.3.pdf']
    assert current == '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
    return len(entries), current


def archive(report):
    prior = DRAFT.read_bytes()
    if MARK.encode() in prior:
        return 'already archived'
    p = report['panel']
    section = f'''

{MARK}
= ML-DSA-44 relay records with a bounded response carry

Turn 2436 established a 2,386-byte structural ceiling and recovered 96 native signatures. This independently decodable record also fits in 2,386 bytes. It uses the enclosing record length to select a decoding path. Short records copy the 2,304-byte response directly. A full record holds the 32-byte challenge, 2,304 bytes of response words, 48 low bytes of the hint rank, and a two-byte final carry. The decoder restores the 1,024 coefficients in reverse order. Every response step fits below the 35-bit unsigned limit. Ranking the hint set still uses larger integers.

The replay recovered all {p['stock_verified']} fresh signatures byte for byte. Their relay bodies occupied {p['relay_body_bytes']:,} bytes against {p['native_signature_bytes']:,} native bytes. Stock liboqs verified each payment and rejected each changed message. The structural boundary fixtures exercise both record forms independently of the sampled hint weights. The measurements cover software signatures and relay record bodies. Transaction framing and the stock verification call are outside the decoder timing.

SIT-BIP-0002 remains under review. RT-Q3D.21 passed 33 of 33 checks for the proposed 395,009 WU ceiling over its specified fee-input and change-output shapes. K1 passed 43 of 43 checks on its x86 control. Qualifying cross-CPU evidence for the seven enabled rows remains outstanding at this milestone.
'''
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        tmp = Path(f.name)
    try:
        tmp.write_bytes(prior+section.encode())
        with tempfile.TemporaryDirectory() as directory:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(tmp), str(Path(directory)/'draft.pdf')], cwd=ROOT, check=True, timeout=120)
        if DRAFT.read_bytes() != prior:
            raise RuntimeError('draft changed during candidate compilation')
        os.chmod(tmp, DRAFT.stat().st_mode & 0o777)
        os.replace(tmp, DRAFT)
    finally:
        tmp.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('receipt requires Python assertions')
    formal = proof()
    if hasattr(os, 'sched_getaffinity'):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory)/'carry.c'
        binary = Path(directory)/'carry.so'
        source.write_text(C_SOURCE)
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(source), '-o', str(binary)], check=True)
        lib = ct.CDLL(str(binary))
        lib.convert.argtypes = [ct.POINTER(ct.c_uint8), ct.c_uint32, ct.c_uint]
        lib.convert.restype = ct.c_uint32
        tested = exercise(lib)
        signed = panel(lib)
    replay = subprocess.run([sys.executable, str(ORIGINAL)], cwd=ROOT, stdout=subprocess.PIPE, text=True, check=True, timeout=150)
    lines = [line for line in replay.stdout.splitlines() if line.startswith('PASS:') and 'Z3_Z1D_EQUIV_SCHEMA_R65_FROZEN' in line]
    assert len(lines) == 1 and 'epochs=2400 mismatches=0' in lines[0]
    pdfs, digest = integrity()
    report = {'status': 'PASS', 'z3': z3.get_version_string(), 'proof': formal, 'boundary_ranks': tested, 'worst_record_body_bytes': 2386, 'panel': signed, 'original_replay': lines[0], 'verified_public_pdfs': pdfs, 'public_v13_sha256': digest, 'scope': 'Fresh-key software sample. Full decoding includes Python hint unranking and native calls. The forced inverse includes ctypes and buffer copies. CPU times and sample bytes vary. The carry bound covers response conversion only. Canonical decoding requires an externally framed record length.'}
    report['draft'] = archive(report) if args.archive else 'check only'
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()

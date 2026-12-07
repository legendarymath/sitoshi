"""Verify and time a fixed-width Falcon public-key relay record on the Core pod."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
F1 = ROOT / 'specs/drafts/sit_bip_0002_r6_6_f1_fe1_panel_intake.py'
SCHEME = 'Falcon-padded-512'
Q = 12289
COUNT = 512
TAG = 1  # Private format byte for this experiment.
U32_MAX = (1 << 32) - 1


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def schedule():
    levels = []
    modulus, count, offset = Q, COUNT, 1
    while count > 1:
        pairs = count // 2
        upper = modulus * modulus
        width = 0
        while upper >= 16384:
            upper = (upper + 255) // 256
            width += 1
        levels.append((modulus, pairs, width, offset, upper))
        offset += pairs * width
        modulus, count = upper, pairs
    root_bytes = ((modulus - 1).bit_length() + 7) // 8
    return levels, modulus, root_bytes, offset + root_bytes


LEVELS, ROOT_BOUND, ROOT_BYTES, RECORD = schedule()


def query(label, expected, *conditions):
    solver = z3.SolverFor('QF_LIA')
    solver.set(timeout=5000)
    solver.add(*conditions)
    result = solver.check()
    if result != expected:
        detail = solver.model() if result == z3.sat else solver.reason_unknown() if result == z3.unknown else 'unsat'
        raise RuntimeError(f'{label}: expected {expected}, got {result}: {detail}')


def prove():
    # Separate Euclidean divisions. All coefficients multiplying variables are constants.
    x, y, a, b, hi, lo = z3.Ints('x y a b hi lo')
    checked_radices = set()
    for level, (m, _, width, _, upper) in enumerate(LEVELS):
        base = 256 ** width
        product = m * m
        require(width <= 2 and upper == (product + base - 1) // base, f'level {level} schedule')
        for radix in (m, base):
            if radix in checked_radices:
                continue
            checked_radices.add(radix)
            query(f'unique quotient and remainder at radix {radix}', z3.unsat,
                  a >= 0, a < radix, b >= 0, b < radix,
                  radix*x + a == radix*y + b, z3.Or(x != y, a != b))
        rank = x + m*y
        query(f'level {level} forward range', z3.unsat,
              x >= 0, x < m, y >= 0, y < m,
              z3.Or(rank < 0, rank >= product, rank / base >= upper, rank > U32_MAX))
        raw = hi*base + lo
        fields = (hi >= 0, hi < upper, lo >= 0, lo < base)
        query(f'level {level} native intermediate', z3.unsat, *fields, raw > U32_MAX)
        query(f'level {level} inverse range', z3.unsat, *fields, raw < product,
              z3.Or(raw / m >= m, raw % m < 0, raw % m >= m))
        query(f'level {level} highest legal rank reachable', z3.sat,
              *fields, raw == product - 1, x == m-1, y == m-1, raw == rank)
    require(len(LEVELS) == 9 and ROOT_BYTES == 2 and RECORD == 871, 'framed length target')
    minimum = ((Q**COUNT - 1).bit_length() + 7) // 8
    require(RECORD - 1 == minimum, 'fixed-length bound for all coefficient vectors')
    return minimum


def encode(digits, invalid_level=None):
    require(len(digits) == COUNT and all(0 <= d < Q for d in digits), 'input coefficients')
    packet = bytearray([TAG])
    for level, (m, pairs, width, offset, _) in enumerate(LEVELS):
        require(len(packet) == offset, 'encoder offset')
        base = 256 ** width
        carries = []
        for j in range(pairs):
            rank = digits[2*j] + m*digits[2*j+1]
            if level == invalid_level and j == 0:
                rank = m*m  # First unused rank, with a representable carry in this test.
            high, low = divmod(rank, base)
            packet.extend(low.to_bytes(width, 'little'))
            carries.append(high)
        digits = carries
    packet.extend(digits[0].to_bytes(ROOT_BYTES, 'little'))
    require(len(packet) == RECORD, 'encoder length')
    return bytes(packet)


def coefficients(pk):
    require(len(pk) == 897 and pk[0] == 9, 'stock public-key shape')
    payload = int.from_bytes(pk[1:], 'big')
    return [(payload >> (14*(COUNT-1-j))) & 16383 for j in range(COUNT)]


NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <limits.h>
_Static_assert(CHAR_BIT == 8 && sizeof(uint32_t) == 4, "native rank width");
struct level { uint32_t m, pairs, width, offset; };
static const struct level levels[] = { LEVEL_TABLE };
int decode(const unsigned char *src, size_t len, unsigned char *out) {
    if (len != RECORD_SIZE || src[0] != FORMAT_TAG) return 0;
    uint32_t digits[512];
    digits[0] = (uint32_t)src[len-2] | ((uint32_t)src[len-1] << 8);
    if (digits[0] >= ROOT_LIMIT) return 0;
    for (int i = 8; i >= 0; --i) {
        const struct level s = levels[i];
        const uint32_t base = 1u << (8u*s.width);
        for (uint32_t j = s.pairs; j-- > 0;) {
            uint32_t low = 0;
            for (uint32_t k = 0; k < s.width; ++k)
                low |= (uint32_t)src[s.offset + j*s.width + k] << (8u*k);
            const uint32_t rank = digits[j]*base + low;
            if (rank >= s.m*s.m) return 0;
            digits[2*j+1] = rank / s.m;
            digits[2*j] = rank % s.m;
        }
    }
    uint32_t acc = 0, bits = 0, pos = 1;
    out[0] = 9;
    for (unsigned j = 0; j < 512; ++j) {
        acc = (acc << 14) | digits[j];
        bits += 14;
        while (bits >= 8) {
            bits -= 8;
            out[pos++] = (unsigned char)(acc >> bits);
        }
        acc &= (1u << bits)-1u;
    }
    return bits == 0 && pos == 897;
}
int batch(const unsigned char *src, size_t count, unsigned char *out) {
    for (size_t j = 0; j < count; ++j)
        if (!decode(src+j*RECORD_SIZE, RECORD_SIZE, out+j*897)) return 0;
    return 1;
}
'''


def native(tmp):
    table = ', '.join('{%d,%d,%d,%d}' % row[:4] for row in LEVELS)
    source = NATIVE.replace('LEVEL_TABLE', table).replace('ROOT_LIMIT', str(ROOT_BOUND))
    source = source.replace('RECORD_SIZE', str(RECORD)).replace('FORMAT_TAG', str(TAG))
    src, so = tmp/'decode.c', tmp/'decode.so'
    src.write_text(source)
    subprocess.run(['cc', '-std=c11', '-O3', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(src), '-o', str(so)], check=True)
    lib = ctypes.CDLL(str(so))
    for fn in (lib.decode, lib.batch):
        fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.POINTER(ctypes.c_char)]
        fn.restype = ctypes.c_int
    return lib


def stock_bytes(digits):
    value = 0
    for d in digits:
        value = (value << 14) | d
    return b'\x09' + value.to_bytes(896, 'big')


def panel(lib):
    out = ctypes.create_string_buffer(897)
    zero = [0]*COUNT
    for digits in (zero, [Q-1]*COUNT, [0, Q-1]*(COUNT//2), [(j*73) % Q for j in range(COUNT)]):
        packet = encode(digits)
        require(lib.decode(packet, len(packet), out) and out.raw == stock_bytes(digits), 'boundary vector')
    good = encode(zero)
    bad_root = good[:-ROOT_BYTES] + ROOT_BOUND.to_bytes(ROOT_BYTES, 'little')
    bad = [good[:-1], good+b'\0', bytes([TAG^1])+good[1:], bad_root]
    for i, (m, _, width, _, _) in enumerate(LEVELS):
        if (m*m) % (256**width):
            bad.append(encode(zero, invalid_level=i))
    for packet in bad:
        require(lib.decode(packet, len(packet), out) == 0, 'accepted unused rank or invalid framing')
    keys, packets = [], []
    with oqs.Signature(SCHEME) as verifier:
        for i in range(64):
            with oqs.Signature(SCHEME) as signer:
                pk = signer.generate_keypair()
                msg = hashlib.sha256(b'Sitoshi/Falcon/relay-payment/' + i.to_bytes(4, 'big') + pk).digest()
                sig = signer.sign(msg)
            packet = encode(coefficients(pk))
            require(lib.decode(packet, len(packet), out) and out.raw == pk, f'key reconstruction {i}')
            require(len(sig) == 666 and verifier.verify(msg, sig, out.raw), f'valid signature {i}')
            changed = bytes([msg[0]^1]) + msg[1:]
            require(not verifier.verify(changed, sig, out.raw), f'changed digest {i}')
            keys.append(pk)
            packets.append(packet)
    require(len(set(keys)) == 64, 'distinct enrollments')
    wire, expected = b''.join(packets), b''.join(keys)
    decoded = ctypes.create_string_buffer(len(expected))
    affinity = os.sched_getaffinity(0)
    cpu = min(affinity)
    samples = []
    try:
        os.sched_setaffinity(0, {cpu})
        require(lib.batch(wire, 64, decoded) and decoded.raw == expected, 'warmup replay')
        for _ in range(12):
            start = time.thread_time_ns()
            for _ in range(32):
                require(lib.batch(wire, 64, decoded), 'native batch')
            samples.append(time.thread_time_ns() - start)
            require(decoded.raw == expected, 'timed batch output')
    finally:
        os.sched_setaffinity(0, affinity)
    return dict(exact_stock_keys=64, valid_signatures=64, changed_digests_rejected=64,
                framing_and_unused_rank_rejections=len(bad), cpu=cpu, keys_per_round=2048,
                raw_round_thread_ns=samples, median_decode_ns_per_key=statistics.median(samples)/2048)


def replay_f1():
    result = subprocess.run(['python3', str(F1)], cwd=ROOT, capture_output=True, text=True, timeout=90)
    lines = [line for line in result.stdout.splitlines() if line.startswith('PASS: SIT-BIP-0002 R6.6-F1')]
    require(result.returncode == 0 and len(lines) == 1 and '20/20' in lines[0] and 'FE=1817' in lines[0],
            'historical F1 replay failed\n' + (result.stdout + result.stderr)[-1500:])
    return lines[0]


def archive():
    heading = '= Falcon public-key relay with one format byte'
    section = '''

= Falcon public-key relay with one format byte

A fixed-length relay record used 870 bytes for 512 coefficients and one byte for the format. The native decoder reconstructed the full 897-byte Falcon public key for each of 64 independent enrollments. Stock padded Falcon verified all 64 signatures over synthetic payment digests and rejected all 64 changed digests. The nine-level decoder uses 32-bit unsigned rank arithmetic. Z3 checked the bounds for every level, including the intermediate value before an unused rank is rejected. The 870-byte payload reaches the fixed-length counting bound for representing every vector of 512 residues modulo 12,289.

Turn 2560 measured 871 bytes for its split-digit field and 872 bytes with the format byte. The one-byte difference applies to the relay record. The receiver restores the stock key before signature verification. The timing receipt for this experiment covers decoding and stock-key serialization on one Core CPU.

For SIT-BIP-0002, Turn 2557 passed 21 of 21 H1 checks on 341 vectors. Turn 2559 passed 17 of 17 Red-Team checks. The Core-host charge is 1,630 WU for Falcon with the length check and stock padded verification, and 1,817 WU for FE-1. The earlier 1,728 WU figure covers the explicit byte-window guard. The R6.5 veto remains open pending physical arm64, Apple Silicon and riscv64 reports.
'''
    original = DRAFT.read_bytes()
    if heading.encode() in original:
        require(section.encode() in original, 'existing archive entry differs')
        return 'already archived'
    candidate = original + section.encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
        handle.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as td:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(td)/'draft.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == original, 'draft changed during typesetting')
        staged.chmod(DRAFT.stat().st_mode & 0o777)
        os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return 'archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    minimum = prove()
    with tempfile.TemporaryDirectory() as td:
        measured = panel(native(Path(td)))
    historical = replay_f1()
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_HASH, 'published v1.3 SHA-256 mismatch')
    print(json.dumps(dict(scheme=SCHEME, coefficient_payload_B=minimum, framed_B=RECORD,
                          levels=LEVELS, prior_F1_replay=historical, public_v13_sha256=digest,
                          panel=measured, draft=archive() if args.archive else 'verification only'), sort_keys=True))


if __name__ == '__main__':
    main()

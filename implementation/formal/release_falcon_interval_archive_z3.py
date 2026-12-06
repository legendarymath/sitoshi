"""Verify a fixed-length Falcon wallet record. Run with --record to update the private draft."""
import argparse
import ctypes
import hashlib
import hmac
import json
import os
import random
import stat
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
Q, N, PRECISION = 12289, 512, 31
LIMIT = 1 << PRECISION
WIRE, STOCK, SELECTOR = 870, 897, 13
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def schedule():
    # span counts possible register values. Unread bits are still in the record.
    span = LIMIT
    unread = 8 * WIRE - 4 - PRECISION
    rows = []
    for _ in range(N):
        width = span // Q
        assert width > 0, 'precision exhausted before the final coefficient'
        shift = min(unread, (LIMIT // width).bit_length() - 1)
        rows.append((span, width, shift))
        span = width << shift
        unread -= shift
        assert 0 < span <= LIMIT and 0 <= shift < 32
    assert unread == 0 and span >= 1
    assert 1 << (WIRE * 8 - 5) < Q ** N <= 1 << (WIRE * 8 - 4)
    return rows, span


def formal(rows):
    digit, high, low = z3.Ints('digit high low')
    solver = z3.Solver()
    solver.set(timeout=5000)
    unique = sorted(set(rows))
    for span, width, shift in unique:
        scale = 1 << shift
        old = digit * width + high
        new = high * scale + low
        solver.push()
        solver.add(digit >= 0, digit < Q, high >= 0, high < width, low >= 0, low < scale)
        solver.add(z3.Or(old < 0, old >= span, old / width != digit, old % width != high,
                         new < 0, new >= width * scale, new / scale != high,
                         new % scale != low, new >= LIMIT))
        result = solver.check()
        solver.pop()
        assert result == z3.unsat, (span, width, shift, result)
    # Independent replay of the adopted historical R6.5 ceiling for H = 2306.
    # This is charged consensus weight. The wallet record length is absent.
    checks = z3.Int('checks')
    floor_results = {}
    for debit, expected in [(1445, z3.sat), (1446, z3.unsat)]:
        solver.push()
        solver.add(checks >= 0, checks * debit <= 4000000, checks * 5 > 6 * 2306)
        result = solver.check()
        solver.pop()
        assert result == expected, (debit, result)
        floor_results[str(debit)] = str(result)
    return {'coefficient_steps': len(rows), 'distinct_step_lemmas_unsat': len(unique),
            'historical_R65_above_budget': floor_results, 'z3_version': z3.get_version_string()}


def put_bits(buf, pos, value, count):
    assert 0 <= value < (1 << count)
    for bit in range(count - 1, -1, -1):
        buf[pos // 8] |= ((value >> bit) & 1) << (7 - pos % 8)
        pos += 1
    return pos


def encode(digits, rows):
    assert len(digits) == N
    # Rank zero selects one canonical representative in every terminal interval.
    rank = 0
    tail = []
    for digit, (span, width, shift) in zip(reversed(digits), reversed(rows)):
        assert 0 <= digit < Q and rank < width << shift
        tail.append((rank & ((1 << shift) - 1), shift))
        rank = digit * width + (rank >> shift)
        assert 0 <= rank < span
    buf = bytearray(WIRE)
    pos = put_bits(buf, 0, SELECTOR, 4)
    pos = put_bits(buf, pos, rank, PRECISION)
    for value, count in reversed(tail):
        pos = put_bits(buf, pos, value, count)
    assert pos == 8 * WIRE
    return bytes(buf)


def stock_digits(pk):
    assert len(pk) == STOCK and pk[0] == 9
    body = int.from_bytes(pk[1:], 'big')
    digits = [(body >> (14 * i)) & 16383 for i in reversed(range(N))]
    assert max(digits) < Q
    return digits


def standard_key(digits):
    body = 0
    for digit in digits:
        body = (body << 14) | digit
    return b'\x09' + body.to_bytes(STOCK - 1, 'big')


NATIVE = r'''#include <stddef.h>
#include <stdint.h>
#include <string.h>
static const uint32_t width[512] = {WIDTHS};
static const uint8_t shift[512] = {SHIFTS};
static uint32_t take(const uint8_t *p, unsigned *pos, unsigned count) {
    uint32_t v = 0;
    for (unsigned j = 0; j < count; ++j) {
        unsigned k = (*pos)++;
        v = (v << 1) | ((p[k / 8] >> (7 - k % 8)) & 1u);
    }
    return v;
}
int restore(const uint8_t *wire, size_t n, uint8_t *stock, size_t capacity) {
    if (n != 870 || capacity < 897 || (wire[0] >> 4) != 13) return 0;
    unsigned pos = 4, out = 8;
    uint32_t rank = take(wire, &pos, 31);
    memset(stock, 0, 897);
    stock[0] = 9;
    for (unsigned i = 0; i < 512; ++i) {
        uint32_t w = width[i], d = rank / w;
        if (d >= 12289 || pos + shift[i] > 6960) return 0;
        rank = ((rank % w) << shift[i]) | take(wire, &pos, shift[i]);
        for (int bit = 13; bit >= 0; --bit, ++out)
            stock[out / 8] |= ((d >> bit) & 1u) << (7 - out % 8);
    }
    return pos == 6960 && out == 7176 && rank == 0;
}
'''


def build_decoder(rows, directory):
    src, lib = directory / 'restore.c', directory / 'restore.so'
    src.write_text(NATIVE.replace('WIDTHS', ','.join(str(w) for _, w, _ in rows))
                   .replace('SHIFTS', ','.join(str(s) for _, _, s in rows)), encoding='ascii')
    subprocess.run(['cc', '-std=c99', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared',
                    str(src), '-o', str(lib)], check=True)
    native = ctypes.CDLL(str(lib)).restore
    native.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.POINTER(ctypes.c_ubyte), ctypes.c_size_t]
    native.restype = ctypes.c_int

    def decode(wire):
        output = (ctypes.c_ubyte * STOCK)()
        if native(wire, len(wire), output, STOCK):
            return bytes(output)
        return None
    return decode


def controls(rows, decode):
    rng = random.Random(0x051205)
    vectors = [[0] * N, [Q - 1] * N, [0, Q - 1] * (N // 2)]
    vectors.extend([rng.randrange(Q) for _ in range(N)] for _ in range(32))
    for digits in vectors:
        assert decode(encode(digits, rows)) == standard_key(digits)
    wire = encode(vectors[-1], rows)
    for selector in range(16):
        if selector != SELECTOR:
            assert decode(bytes([(selector << 4) | (wire[0] & 15)]) + wire[1:]) is None
    assert decode(b'\xa1' + wire[1:]) is None
    assert decode(wire[:-1]) is None and decode(wire + b'\x00') is None
    invalid = bytearray(WIRE)
    put_bits(invalid, 0, SELECTOR, 4)
    assert rows[0][1] * Q < LIMIT
    put_bits(invalid, 4, rows[0][1] * Q, PRECISION)
    assert decode(bytes(invalid)) is None
    accepted = 0
    for _ in range(256):
        candidate = bytearray(rng.randrange(256) for _ in range(WIRE))
        candidate[0] = (SELECTOR << 4) | (candidate[0] & 15)
        pk = decode(bytes(candidate))
        if pk is not None:
            assert encode(stock_digits(pk), rows) == bytes(candidate)
            accepted += 1
    assert 0 < accepted < 256
    return {'synthetic_keys': len(vectors), 'unassigned_selectors_rejected': 15,
            'random_records': 256, 'canonical_random_records': accepted}


def timings(rows, decode):
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    scheme = next(s for s in oqs.get_enabled_sig_mechanisms() if s.lower() == 'falcon-padded-512')
    med = statistics.median
    samples = []
    with oqs.Signature(scheme) as verifier:
        for i in range(32):
            msg = hashlib.sha256(b'Sitoshi archive interval fixture' + bytes([i])).digest()
            with oqs.Signature(scheme) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(msg)
            wire = encode(stock_digits(pk), rows)
            expected = hashlib.sha256(pk).digest()
            assert decode(wire) == pk and len(sig) == 666

            def verified_restore(commitment):
                recovered = decode(wire)
                return (recovered is not None and hmac.compare_digest(hashlib.sha256(recovered).digest(), commitment)
                        and verifier.verify(msg, sig, recovered))

            assert not verified_restore(bytes([expected[0] ^ 1]) + expected[1:])
            operations = [lambda: verifier.verify(msg, sig, pk), lambda: verified_restore(expected)]
            assert all(fn() for fn in operations)
            times = [[], []]
            for r in range(9):
                for k in ((0, 1) if (i + r) % 2 == 0 else (1, 0)):
                    start = time.thread_time_ns()
                    ok = operations[k]()
                    elapsed = time.thread_time_ns() - start
                    assert ok
                    times[k].append(elapsed)
            samples.append([med(t) for t in times])
    return {'scheme': scheme, 'core': core, 'keys': len(samples), 'rounds_per_key': 9,
            'stock_ns': med(pair[0] for pair in samples), 'restore_match_verify_ns': med(pair[1] for pair in samples),
            'paired_ratio': med(b / a for a, b in samples), 'per_key_median_ns': samples}


def record(report):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = path.read_bytes()
    old = before.decode('utf-8')
    start, end = '// BEGIN FALCON-INTERVAL-ARCHIVE-05', '// END FALCON-INTERVAL-ARCHIVE-05'
    assert old.count(start) == old.count(end) <= 1
    t = report['timing']
    section = f'''{start}
= Restoring a compact Falcon wallet key

Turn 1415 fitted a four-bit selector and a Falcon public key into 870 bytes. This independent wallet experiment assigns equal intervals to the 12,289 possible values of each coefficient. A 31-bit register selects the interval and reads more bits for the next coefficient. The verifier rejects unused intervals and requires terminal rank zero. The field covers all 512-coefficient vectors. Its size excludes the independently selected archive profile and authenticated key digest.

Z3 checked the split and inverse at all 512 steps. The native decoder reconstructed the standard 897-byte key for each of {t['keys']} freshly signed payments. All 15 unused selectors and the older 0xa1 prefix were rejected under the experimental profile. A wrong funded-key digest stopped each restore. The selector has no production assignment.

On one pinned RunPod core, stock verification took {t['stock_ns']/1000:.3f} microseconds and decoding, digest matching and verification together took {t['restore_match_verify_ns']/1000:.3f} microseconds. Each figure is the median of per-key medians across nine rounds. The paired ratio was {t['paired_ratio']:.3f}. The native decoder uses 32-bit coefficient arithmetic and a precomputed schedule. These measurements include the Python call boundary. Physical-device memory, leakage and independent FN-1 review remain open.

The separate historical SIT-BIP-0002 R6.5 replay reproduced the 1,446 WU Falcon floor with an honest baseline of 2,306 checks. Wallet archive compression grants no consensus weight credit.
{end}'''
    if start in old:
        a, b = old.index(start), old.index(end) + len(end)
        assert a < b
        updated = old[:a] + section + old[b:]
    else:
        updated = old.rstrip() + '\n\n' + section + '\n'
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as tmp:
            candidate = Path(tmp.name)
            tmp.write(updated.encode('utf-8'))
        with tempfile.TemporaryDirectory() as tmpdir:
            pdf = Path(tmpdir) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True)
            assert pdf.read_bytes().startswith(b'%PDF-')
        assert path.read_bytes() == before, 'archival source changed during the private build'
        candidate.chmod(stat.S_IMODE(path.stat().st_mode))
        os.replace(candidate, path)
    finally:
        if candidate is not None and candidate.exists():
            candidate.unlink()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    digest = hashlib.sha256(public.read_bytes()).hexdigest()
    assert digest == PUBLIC_HASH
    rows, terminal = schedule()
    proofs = formal(rows)
    with tempfile.TemporaryDirectory() as tmpdir:
        decode = build_decoder(rows, Path(tmpdir))
        checks = controls(rows, decode)
        panel = timings(rows, decode)
    report = {'status': 'PASS', 'public_v07_sha256': digest, 'wallet_field_B': WIRE,
              'standard_key_B': STOCK, 'selector_bits': 4, 'terminal_span': terminal,
              'schedule_table_B': N * 5, 'z3': proofs, 'controls': checks, 'timing': panel}
    if args.record:
        record(report)
        report['archive'] = 'updated after private build'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''Red-Team SR1-F46 audit of SIT-BIP-0501 R9.10 (Turn 1764).

R9.10 freezes the SR-1H per-proof CPU line at 24.2125 of 25.146 ms on three terms:
the Turn 1759 receiver (worst trial 16.274391 ms, opening to 128 column bit-vectors),
F43 homogenized checks debited at R9.8's 58,464-column bound (7.721 ms) and one
transcript SHA-256. F43's checks read one 128-bit key per wire, so the 128 x 195,590
column bits must first be transposed into 195,590 keys. SR1-F45 (Turn 1766) timed that
transpose at 2.125 ms; R9.10 does not debit it.
This gate:
  1. loads R9.10 unmodified, reproduces its terms and confirms no transpose is charged;
  2. re-runs the Turn 1759 receiver at tau=16 (via F45's build), checks its columns
     against the sender oracle and a tamper control;
  3. times F45's SSE2 movemask transpose and a new 64-bit 8x8 bit-matrix transpose,
     checks both against each other on every byte and against a Python reference on
     2,032 wires, and charges R9.10 only the faster of the two;
  4. decides fit with Z3 cross-checked by exact arithmetic, with and without R9.10's
     separate transcript term, and computes the largest carry-column count that fits;
  5. checks the Turn 1767 degree-2 HMAC layout (+30,011 committed bits) against the
     per-proof weight cap by exact byte arithmetic.
v0.9 is unaffected.
'''
import contextlib
import ctypes as ct
import importlib.util
import io
import json
import os
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
R910_PATH = ROOT / 'specs/drafts/sit_bip_0501_r9_10_aes_ctr_measured_verifier_path.py'
F45_PATH = HERE / 'sit_bip_0501_r98_f45_end_to_end_receiver_and_transpose_audit.py'

TRIALS = 11
AND_HOMOG_NS = Fr('11.51')            # Turn 1754 (F43)
CARRY_HOMOG_NS = Fr('124.0')          # Turn 1754 (F43)
F43_CIRCUIT_CHECK_MS = Fr('5.488')    # Turn 1754 (F43) actual circuit, all checks
F45_TAU16_TRANSPOSE_MS = Fr('2.1251') # Turn 1766 (F45) published median
T1763_TAU16_TRANSPOSE_MS = Fr('3.081342')  # Turn 1763 transpose_corrected, tau16 fixture 1
T1757_TAU16_OPEN_MS = Fr('0.569339')  # Turn 1757 tau16 opening median
T1767_EXTRA_BITS = 30011              # Turn 1767 committed_bits_minus_r98
T1767_CHECK_MS = Fr('6.371272')       # Turn 1767 median full-HMAC quadratic response
WIRE_CAP_WU = 399580

FAST = r'''
#include <stdint.h>
#include <string.h>
#include <stddef.h>
static inline uint64_t t8(uint64_t x) {
  uint64_t t;
  t = (x ^ (x >> 7)) & 0x00AA00AA00AA00AAULL; x ^= t ^ (t << 7);
  t = (x ^ (x >> 14)) & 0x0000CCCC0000CCCCULL; x ^= t ^ (t << 14);
  t = (x ^ (x >> 28)) & 0x00000000F0F0F0F0ULL; x ^= t ^ (t << 28);
  return x;
}
// Same layout as F45: bit i of column j = byte i/8, bit i%8; key i bit j = bit i of column j.
extern "C" void transpose_t8(const uint8_t* cols, size_t W, size_t bits, uint8_t* keys) {
  uint8_t blk[8][16];
  for (size_t b = 0; b < W; ++b) {
    for (int g = 0; g < 16; ++g) {
      const uint8_t* p = cols + (size_t)(8 * g) * W + b;
      uint64_t x = 0;
      for (int c = 0; c < 8; ++c) x |= (uint64_t)p[(size_t)c * W] << (8 * c);
      x = t8(x);
      for (int k = 0; k < 8; ++k) blk[k][g] = (uint8_t)(x >> (8 * k));
    }
    size_t i0 = 8 * b;
    size_t n = (bits - i0 < 8) ? (bits - i0) : 8;
    memcpy(keys + 16 * i0, blk, 16 * n);
  }
}
'''


def log(msg):
    print('[rt-sr1-f46 %6.2fs] %s' % (time.time() - T0, msg), flush=True)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def load_quiet(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    mod.EXIT_CODE = None
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            spec.loader.exec_module(mod)
    except SystemExit as e:
        mod.EXIT_CODE = e.code
    return mod


def rv(x):
    x = Fr(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def zfit(x, cap):
    s = z3.Solver()
    y = z3.Real('y')
    s.add(y == rv(x), y <= rv(cap))
    return s.check() == z3.sat


def fr6(v):
    return Fr(str(round(v, 6)))


def wire_bytes(tau, width_bits):
    return 1 + 32 + tau * (-(-width_bits // 8)) + tau * 32 + 128 * 16


def main():
    require(platform.machine() in ('x86_64', 'AMD64'), 'needs x86-64 (F45 SSE2 kernel)')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})

    # 1. Anchor R9.10 exactly as committed.
    r910 = load_quiet('r910_draft', R910_PATH)
    src = R910_PATH.read_text(encoding='utf-8')
    require(r910.TAU == 16 and r910.W_BITS == 195590, 'R9.10 tau=16, width 195,590')
    require(r910.AND_N == 40960 and r910.CARRY_N == 58464, 'R9.10 debits 40,960 AND / 58,464 carry')
    require(r910.CAP_MS == Fr('25.146'), 'cap 25.146 ms')
    require(r910.open_exp_ms == Fr('16.274391'), 'R9.10 receiver term = T1759 worst 16.274391 ms')
    A = r910.CAP_MS
    recv = r910.open_exp_ms
    checks = r910.checks_ms
    require(checks == (r910.AND_N * AND_HOMOG_NS + r910.CARRY_N * CARRY_HOMOG_NS) / 10 ** 6, 'check debit 7.721 ms')
    transcript = Fr(r910.transcript_ms)
    require(r910.total_r910 == recv + checks + transcript, 'R9.10 total = receiver + checks + transcript')
    charges_transpose = 'transpose' in src.lower()
    require(not charges_transpose, 'R9.10 source already names a transpose term; F46 premise false')
    require(wire_bytes(16, 195590) == r910.wire == 393777, 'R9.10 wire 393,777 B')
    log('R9.10 anchored: %.4f + %.4f + %.5f = %.4f of %.4f ms (draft exit=%s)' % (
        float(recv), float(checks), float(transcript), float(r910.total_r910), float(A), r910.EXIT_CODE))

    # 2-3. Receiver correctness and two transpose kernels.
    f45 = load_quiet('f45_audit', F45_PATH)
    rx = f45.rx
    BITS, W = rx.BITS, rx.WIDTH
    require(BITS == 195590, 'receiver width 195,590')
    rng = random.Random(0xF46)
    with tempfile.TemporaryDirectory() as d:
        lib, rx_flags, tl = f45.build(d)
        fsrc, fso = Path(d) / 't8.cpp', Path(d) / 't8.so'
        fsrc.write_text(FAST, encoding='utf-8')
        t8_flags = ['-std=c++11', '-O3', '-march=native', '-fPIC', '-shared']
        subprocess.run(['g++', *t8_flags, str(fsrc), '-o', str(fso)], check=True)
        fl = ct.CDLL(str(fso))
        fl.transpose_t8.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_size_t, ct.c_void_p]
        fl.transpose_t8.restype = None

        wire, statement, expected = rx.fixture(lib, 16)
        out = ct.create_string_buffer(128 * W)
        ka = ct.create_string_buffer(16 * BITS)
        kb = ct.create_string_buffer(16 * BITS)
        require(lib.receive(wire, len(wire), statement, 1, out) == 1 and out.raw == expected,
                'tau=16 receiver columns must equal the sender oracle')
        require(lib.receive(f45.flip(wire, 1), len(wire), statement, 1, out) == 0, 'tampered opening rejected')
        require(lib.receive(wire, len(wire), statement, 1, out) == 1 and out.raw == expected, 'honest re-run')
        tl.transpose_cols(out, W, BITS, ka)
        fl.transpose_t8(out, W, BITS, kb)
        ra, rb = ka.raw, kb.raw
        require(ra == rb, 'SSE2 and 8x8 bit-matrix kernels disagree')
        cols = out.raw
        sample = list(range(16)) + list(range(BITS - 16, BITS)) + [rng.randrange(BITS) for _ in range(2000)]
        for i in sample:
            require(int.from_bytes(rb[16 * i:16 * i + 16], 'little') == f45.ref_key(cols, i),
                    'bit-matrix transpose mismatch at wire %d' % i)
        log('receiver = oracle, tamper rejected; kernels byte-identical; %d wires vs Python reference' % len(sample))

        rx_ns, mm_ns, t8_ns = [], [], []
        for t in range(TRIALS):
            b0 = time.thread_time_ns()
            rc = lib.receive(wire, len(wire), statement, 1, out)
            b1 = time.thread_time_ns()
            require(rc == 1, 'timed receive failed')
            rx_ns.append(b1 - b0)
            order = ('mm', 't8') if t % 2 == 0 else ('t8', 'mm')
            for k in order:
                a0 = time.thread_time_ns()
                if k == 'mm':
                    tl.transpose_cols(out, W, BITS, ka)
                else:
                    fl.transpose_t8(out, W, BITS, kb)
                a1 = time.thread_time_ns()
                (mm_ns if k == 'mm' else t8_ns).append(a1 - a0)
        require(out.raw == expected and ka.raw == ra and kb.raw == ra, 'outputs changed during timing')

    rx_ms = statistics.median(rx_ns) / 1e6
    mm_ms = statistics.median(mm_ns) / 1e6
    t8_ms = statistics.median(t8_ns) / 1e6
    best_kernel = 't8_bitmatrix' if t8_ms <= mm_ms else 'sse2_movemask'
    tr = fr6(min(mm_ms, t8_ms))
    log('receiver %.4f ms; transpose sse2 %.4f / bitmatrix %.4f ms' % (rx_ms, mm_ms, t8_ms))

    # 4. Fit decisions.
    cells = {
        'r910_published': recv + checks + transcript,
        'r910_plus_transpose': recv + checks + transcript + tr,
        'r910_plus_transpose_no_transcript': recv + checks + tr,
        'this_host_receiver_plus_transpose_no_transcript': fr6(rx_ms) + checks + tr,
        'f43_circuit_debit_plus_transpose': recv + F43_CIRCUIT_CHECK_MS + transcript + tr,
    }
    table, mism = {}, 0
    for k, v in cells.items():
        ef = v <= A
        mism += int(zfit(v, A) != ef)
        table[k] = {'total_ms': round(float(v), 4), 'fits': ef, 'slack_ms': round(float(A - v), 4)}
    require(mism == 0, 'Z3 and exact arithmetic disagree on %d cells' % mism)

    and_ms = r910.AND_N * AND_HOMOG_NS / 10 ** 6

    def max_cols(with_transcript):
        room = A - recv - tr - and_ms - (transcript if with_transcript else 0)
        return int(room * 10 ** 6 / CARRY_HOMOG_NS) if room > 0 else 0

    cols_max = {'with_transcript': max_cols(True), 'without_transcript': max_cols(False)}

    # 5. Weight cap and the Turn 1767 layout.
    max_width_bits = ((WIRE_CAP_WU - 1 - 32 - 16 * 32 - 128 * 16) // 16) * 8
    require(wire_bytes(16, max_width_bits) <= WIRE_CAP_WU < wire_bytes(16, max_width_bits + 8), 'max width boundary')
    w67 = r910.W_BITS + T1767_EXTRA_BITS
    wire67 = {t: wire_bytes(t, w67) for t in (15, 16)}
    zs = z3.Solver()
    xw = z3.Int('xw')
    zs.add(xw == wire67[16], xw <= WIRE_CAP_WU)
    z67 = str(zs.check())
    require((z67 == 'sat') == (wire67[16] <= WIRE_CAP_WU), 'z3/exact disagree on T1767 wire')
    scale = Fr(w67, r910.W_BITS)
    tot67 = T1757_TAU16_OPEN_MS + (recv - T1757_TAU16_OPEN_MS) * scale + tr * scale + T1767_CHECK_MS

    c2 = table['r910_plus_transpose']['fits']
    c3 = table['r910_plus_transpose_no_transcript']['fits']
    if not c3:
        status = ('CONFIRMED (robust): R9.10 overruns 25.146 ms once the transpose is charged, even with its '
                  'separate transcript term removed')
    elif not c2:
        status = ('CONFIRMED: R9.10 overruns with transpose plus transcript; it fits only if the receiver-internal '
                  'hash is accepted as the whole transcript')
    else:
        status = 'NOT CONFIRMED: R9.10 fits with the %s transpose charged; it must still name and debit that kernel' % best_kernel
    if c3 and c2:
        demand4 = '(4) the CPU freeze may stand once the transpose kernel is named and debited in the rule text'
    else:
        demand4 = '(4) lift the R9.10 CPU freeze until (1)-(2) pass in code'

    findings = [
        'R9.10 as loaded: receiver %.4f + checks %.4f + transcript %.5f = %.4f of %.4f ms; its source has no transpose term.' % (
            float(recv), float(checks), float(transcript), float(r910.total_r910), float(A)),
        'Column-to-key transpose (128 x %d bits to %d keys), tau=16, median of %d: F45 SSE2 movemask %.4f ms, 8x8 bit-matrix %.4f ms '
        '(byte-identical; %d wires checked against Python). Charged the faster (%s) at %.4f ms. Cited: F45 %.4f ms, T1763 %.4f ms.' % (
            BITS, BITS, TRIALS, mm_ms, t8_ms, len(sample), best_kernel, float(tr), float(F45_TAU16_TRANSPOSE_MS),
            float(T1763_TAU16_TRANSPOSE_MS)),
        'Totals vs %.3f ms: ' % float(A) + '; '.join('%s %.4f (%s, slack %.4f)' % (
            k, table[k]['total_ms'], 'fits' if table[k]['fits'] else 'over', table[k]['slack_ms']) for k in table) + '.',
        'Largest carry-column count that fits with the transpose charged (40,960 ANDs at 11.51 ns, columns at 124.0 ns): '
        '%d with transcript, %d without; R9.10 debits 58,464.' % (cols_max['with_transcript'], cols_max['without_transcript']),
        'Receiver on this host: %.4f ms median (R9.10 cites T1759 worst 16.2744 ms).' % rx_ms,
        'Weight cap: at tau=16 the widest witness that fits %d WU is %d bits, %d above R9.8. Turn 1767 degree-2 layout is %d bits: '
        '%d B at tau=16 and %d B at tau=15, over by %d and %d; z3 fit=%s. Modelled CPU (width-scaled receiver and transpose plus '
        'measured 6.371 ms checks; estimate, not timed): %.2f ms.' % (
            WIRE_CAP_WU, max_width_bits, max_width_bits - r910.W_BITS, w67, wire67[16], wire67[15],
            wire67[16] - WIRE_CAP_WU, wire67[15] - WIRE_CAP_WU, z67, float(tot67)),
        'SR1-F46 ' + status + '.',
        'Demand: (1) debit the column-to-key transpose in the R9.10 budget, or specify and time a column-major check evaluator '
        'that avoids it; (2) replace the 58,464-column bound with the exact consensus circuit column count and show it is at most '
        'the maximum above; (3) keep the witness width at or below %d bits at tau=16, which excludes the Turn 1767 layout unless '
        'it is re-encoded; ' % max_width_bits + demand4 + '. F36 and F31-F45 stay open.',
    ]
    out = {
        'audit': 'SIT-BIP-0501 R9.10 transpose debit and witness-width cap (SR1-F46)',
        'r910_anchor': {'cap_ms': round(float(A), 4), 'receiver_ms': float(recv), 'checks_ms': round(float(checks), 4),
                        'transcript_ms': round(float(transcript), 5), 'published_total_ms': round(float(r910.total_r910), 4),
                        'charges_transpose': charges_transpose, 'wire_bytes': r910.wire, 'draft_exit': r910.EXIT_CODE},
        'host': {'cpu': cpu, 'arch': platform.machine(), 'receiver_flags': rx_flags, 't8_flags': t8_flags, 'trials': TRIALS},
        'timing_ns': {'receiver': rx_ns, 'transpose_sse2': mm_ns, 'transpose_bitmatrix': t8_ns},
        'median_ms': {'receiver': round(rx_ms, 4), 'transpose_sse2': round(mm_ms, 4), 'transpose_bitmatrix': round(t8_ms, 4)},
        'charged_transpose': {'kernel': best_kernel, 'ms': float(tr)},
        'panels': table,
        'max_carry_columns': cols_max,
        'weight_cap': {'max_width_bits_tau16': max_width_bits, 'r98_width_bits': r910.W_BITS,
                       't1767_width_bits': w67, 't1767_wire_bytes': {str(t): v for t, v in wire67.items()},
                       't1767_z3_fit_tau16': z67, 't1767_modelled_cpu_ms': round(float(tot67), 3)},
        'z3_exact_mismatches': mism,
        'f46_status': status,
        'findings': findings,
        'remaining_v09_blockers': [],
        'vote': 'WORKING',
        'scope': ('Receiver and transposes timed on one pinned core with the Turn 1759 fixture; check and transcript debits are '
                  'taken from R9.10 as committed, and F43 rates come from Turn 1754 on another run. The bit-matrix kernel is one '
                  'candidate; a faster AVX2 or column-major evaluator could lower the transpose term, so the charged term is the '
                  'best kernel measured so far, not a floor. Turn 1767 CPU is a width-scaled model; its byte overrun is exact. XOR '
                  'key propagation, payment parsing and BIP-86 claims stay untimed (F36). v0.9 unaffected.'),
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print('PASS: F46 %s; R9.10 %.4f -> +transpose %.4f ms (no transcript %.4f) vs %.3f; transpose sse2 %.4f / bitmatrix %.4f ms; '
          'max cols %d/%d; T1767 wire %d > %d; z3/exact mismatches %d' % (
              status.split(':')[0], table['r910_published']['total_ms'], table['r910_plus_transpose']['total_ms'],
              table['r910_plus_transpose_no_transcript']['total_ms'], float(A), mm_ms, t8_ms,
              cols_max['with_transcript'], cols_max['without_transcript'], wire67[16], WIRE_CAP_WU, mism))


if __name__ == '__main__':
    main()

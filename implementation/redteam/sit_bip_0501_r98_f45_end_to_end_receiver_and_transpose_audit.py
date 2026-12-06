#!/usr/bin/env python3
'''Red-Team SR1-F45 audit of SIT-BIP-0501 R9.8: end-to-end receiver CPU.

F44 (Turn 1761) priced R9.8's opening layer separately from leaf expansion and kept
the F38 throughput model for expansion. Turn 1759 (Surveyor) then timed one native
receiver that goes from the serialized opening to all 128 verifier columns: it hashes
the statement and the ~391 KB prefix for the challenge, rebuilds the punctured GGM
forest, checks the forest commitment, expands AES-CTR rows and folds them into
columns. One measurement replaces three separately modelled terms.
Two pieces are still unpriced:
  (a) the QuickSilver checks timed in F43 read one 128-bit key per wire, but the
      receiver emits 128 column bit-vectors; turning 128 x 195,590 bits into 195,590
      keys is a transpose no budget has debited;
  (b) R9.8 names no row-expansion PRG; Turn 1760 measured SHAKE256 rows at 283.7 ms.
This gate re-runs the Turn 1759 receiver unmodified on one pinned core at tau=15 and
tau=16, checks its columns against the sender oracle plus three tamper controls,
times a native SSE2 transpose checked bit-for-bit against a Python reference, times a
hashlib SHAKE256 row lower bound, and decides with Z3 (cross-checked by exact
arithmetic) which tau / check-debit combinations fit R9.8's 25.146 ms allowance.
'''
import contextlib
import ctypes as ct
import hashlib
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
sys.path.insert(0, str(HERE))
import sit_bip_0501_r91_f38_private_parent_binary_vole_ec_width_audit as f38  # noqa: E402

TRIALS = 11
AND_HOMOG_NS = Fr('11.51')            # Turn 1754 (F43): homogenized degree-2 AND check
BORROW_HOMOG_NS = Fr('124.0')         # Turn 1754 (F43): homogenized borrow column, arity 8
F43_CIRCUIT_CHECK_MS = Fr('5.488')    # Turn 1754 (F43): borrow form, actual circuit, all checks
T1759_TAU16_SUBTREE_MS = 16.228733    # Turn 1759 published median (its host)
T1760_TAU16_SHAKE_MS = 283.722278     # Turn 1760 published median, SHAKE256 rows, subtree
CHECKS = ('f43_circuit_homog', 'r98_bound_homog')

TRANSPOSE = r'''
#include <emmintrin.h>
#include <stdint.h>
#include <string.h>
#include <stddef.h>
// cols: 128 column bit-vectors of W bytes, bit i of column j = byte i/8, bit i%8.
// keys: one 16-byte little-endian key per wire, bit j of key i = bit i of column j.
extern "C" void transpose_cols(const uint8_t* cols, size_t W, size_t bits, uint8_t* keys) {
  alignas(16) uint8_t tmp[16];
  for (int g = 0; g < 8; ++g) {
    const uint8_t* base = cols + (size_t)(16 * g) * W;
    for (size_t b = 0; b < W; ++b) {
      for (int c = 0; c < 16; ++c) tmp[c] = base[(size_t)c * W + b];
      __m128i v = _mm_load_si128((const __m128i*)tmp);
      size_t i0 = 8 * b;
      for (int k = 7; k >= 0; --k) {
        size_t i = i0 + (size_t)k;
        uint16_t m = (uint16_t)_mm_movemask_epi8(v);
        v = _mm_slli_epi64(v, 1);
        if (i < bits) memcpy(keys + 16 * i + 2 * g, &m, 2);
      }
    }
  }
}
'''


def log(msg):
    print('[rt-sr1-f45 %6.2fs] %s' % (time.time() - T0, msg), flush=True)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def load_quiet(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    with contextlib.redirect_stdout(io.StringIO()):
        spec.loader.exec_module(mod)
    return mod


r98 = load_quiet('r98_draft', 'specs/drafts/sit_bip_0501_r9_8_quartic_carry_cpu_freeze.py')
rx = load_quiet('t1759_receiver', 'implementation/crypto/sr1h_opening_to_authenticated_columns.py')
BITS, W = rx.BITS, rx.WIDTH


def rv(x):
    x = Fr(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def tree_depths(tau):
    return [128 // tau + int(t < 128 % tau) for t in range(tau)]


def expanded_rows(tau):
    return sum((1 << d) - 1 for d in tree_depths(tau))


def build(d):
    src, so = Path(d) / 'rx.cpp', Path(d) / 'rx.so'
    src.write_text(rx.NATIVE, encoding='utf-8')
    flags = ['-std=c++17', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    subprocess.run(['g++', *flags, str(src), '-lcrypto', '-o', str(so)], check=True)
    lib = ct.CDLL(str(so))
    lib.oracle_ecb.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_int]
    lib.oracle_ecb.restype = ct.c_int
    lib.receive.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_int, ct.c_void_p]
    lib.receive.restype = ct.c_int
    lib.crypto_version.restype = ct.c_char_p
    tsrc, tso = Path(d) / 'tr.cpp', Path(d) / 'tr.so'
    tsrc.write_text(TRANSPOSE, encoding='utf-8')
    subprocess.run(['g++', '-std=c++11', '-O3', '-msse2', '-fPIC', '-shared', str(tsrc), '-o', str(tso)], check=True)
    tl = ct.CDLL(str(tso))
    tl.transpose_cols.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_size_t, ct.c_void_p]
    tl.transpose_cols.restype = None
    return lib, flags, tl


def ref_key(cols, i):
    byte, bit = divmod(i, 8)
    v = 0
    for j in range(128):
        if (cols[j * W + byte] >> bit) & 1:
            v |= 1 << j
    return v


def flip(data, at):
    return data[:at] + bytes([data[at] ^ 1]) + data[at + 1:]


def main():
    require(platform.machine() in ('x86_64', 'AMD64'), 'needs x86-64 (SSE2 transpose, little-endian keys)')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    cpuflags = Path('/proc/cpuinfo').read_text().split()
    aes_ni, sha_ni = 'aes' in cpuflags, 'sha_ni' in cpuflags

    # 1. Anchor R9.8, the allowance and the receiver width.
    A = f38.allowance_ms(f38.P_T1712)
    require(A == r98.ALLOW_MS, 'allowance must equal R9.8 ALLOW_MS')
    require(abs(float(A) - 25.146) < 5e-4, 'allowance 25.146 ms (P_T1712)')
    require(abs(float(A - r98.d4) - 3.1383) < 5e-4, 'anchor: R9.8 published opening_left 3.1383 ms')
    require(r98.COLS_MAX == 58464 and r98.AND_ROWS == 40960, 'R9.8 counts 58464 columns / 40960 ANDs')
    require(BITS == 195590 and BITS == r98.R97_WIDTH, 'Turn 1759 receiver width must equal R9.7/R9.8 width 195590')
    require(expanded_rows(15) == 5873 and expanded_rows(16) == 4080, 'expanded row counts 5873 / 4080')
    chk = {'f43_circuit_homog': F43_CIRCUIT_CHECK_MS,
           'r98_bound_homog': (r98.AND_ROWS * AND_HOMOG_NS + r98.COLS_MAX * BORROW_HOMOG_NS) / 10 ** 6}
    log('anchored: allowance %.4f ms; check debits %s' % (float(A), {k: round(float(v), 4) for k, v in chk.items()}))

    # 2. Receiver correctness, tamper controls, transpose correctness.
    rng = random.Random(0xF45)
    with tempfile.TemporaryDirectory() as d:
        lib, rx_flags, tl = build(d)
        fx = {}
        for tau in (15, 16):
            wire, statement, expected = rx.fixture(lib, tau)
            out = ct.create_string_buffer(128 * W)
            keys = ct.create_string_buffer(16 * BITS)
            require(lib.receive(wire, len(wire), statement, 1, out) == 1 and out.raw == expected,
                    'tau=%d receiver columns must equal the sender oracle' % tau)
            bad = [lib.receive(wire, len(wire), flip(statement, 0), 1, out),
                   lib.receive(flip(wire, 1), len(wire), statement, 1, out),
                   lib.receive(flip(wire, len(wire) - 1), len(wire), statement, 1, out)]
            require(all(b == 0 for b in bad), 'tau=%d tampered opening accepted %s' % (tau, bad))
            require(lib.receive(wire, len(wire), statement, 1, out) == 1 and out.raw == expected, 'honest re-run')
            tl.transpose_cols(out, W, BITS, keys)
            cols, kr = out.raw, keys.raw
            sample = list(range(16)) + list(range(BITS - 16, BITS)) + [rng.randrange(BITS) for _ in range(2000)]
            for i in sample:
                require(int.from_bytes(kr[16 * i:16 * i + 16], 'little') == ref_key(cols, i),
                        'tau=%d transpose mismatch at wire %d' % (tau, i))
            fx[tau] = {'wire': wire, 'statement': statement, 'expected': expected, 'out': out, 'keys': keys,
                       'checked_wires': len(sample), 'wire_bytes': len(wire)}
        log('receiver = sender oracle at tau 15/16, 3 tamper controls each; transpose checked on %d wires each'
            % fx[16]['checked_wires'])

        # 3. Paired timing on one pinned core.
        rx_ns = {15: [], 16: []}
        tr_ns = {15: [], 16: []}
        for t in range(TRIALS):
            for tau in ((15, 16) if t % 2 == 0 else (16, 15)):
                f = fx[tau]
                b0 = time.thread_time_ns()
                rc = lib.receive(f['wire'], len(f['wire']), f['statement'], 1, f['out'])
                b1 = time.thread_time_ns()
                tl.transpose_cols(f['out'], W, BITS, f['keys'])
                b2 = time.thread_time_ns()
                require(rc == 1, 'timed receive failed')
                rx_ns[tau].append(b1 - b0)
                tr_ns[tau].append(b2 - b1)
        for tau in (15, 16):
            require(fx[tau]['out'].raw == fx[tau]['expected'], 'columns changed during timing')
        rx_ms = {tau: statistics.median(v) / 1e6 for tau, v in rx_ns.items()}
        tr_ms = {tau: statistics.median(v) / 1e6 for tau, v in tr_ns.items()}
        ossl = lib.crypto_version().decode()
    log('receiver ms %s; transpose ms %s' % (rx_ms, tr_ms))

    # 4. SHAKE256 row lower bound (hashlib C, one row per expanded leaf).
    seeds = [rng.randbytes(16) for _ in range(32)]
    reps = []
    for _ in range(5):
        b0 = time.thread_time_ns()
        for s in seeds:
            hashlib.shake_256(s).digest(W)
        reps.append((time.thread_time_ns() - b0) / len(seeds))
    shake_row_ns = statistics.median(reps)
    shake_ms = {tau: shake_row_ns * expanded_rows(tau) / 1e6 for tau in (15, 16)}
    shake_excluded = all(Fr(str(round(v, 6))) > A for v in shake_ms.values())

    # 5. Fits, Z3 cross-checked by exact arithmetic.
    def zfit(x, h):
        s = z3.Solver()
        y = z3.Real('y')
        s.add(y == rv(x), y <= rv(h))
        return s.check() == z3.sat

    table, mism = {}, 0
    for tau in (15, 16):
        for c in CHECKS:
            for with_tr in (True, False):
                tot = Fr(str(round(rx_ms[tau] + (tr_ms[tau] if with_tr else 0.0), 6))) + chk[c]
                ef = tot <= A
                mism += zfit(tot, A) != ef
                table['tau%d|%s|%s' % (tau, c, 'transpose' if with_tr else 'no_transpose')] = {
                    'receiver_ms': round(rx_ms[tau], 4), 'transpose_ms': round(tr_ms[tau], 4) if with_tr else 0.0,
                    'check_ms': round(float(chk[c]), 4), 'total_ms': round(float(tot), 4),
                    'fits': ef, 'slack_ms': round(float(A - tot), 4)}
    require(mism == 0, 'Z3 and exact arithmetic disagree on %d cells' % mism)

    def fits(tau, c):
        return table['tau%d|%s|transpose' % (tau, c)]['fits']

    ok15 = [c for c in CHECKS if fits(15, c)]
    ok16 = [c for c in CHECKS if fits(16, c)]
    flips = [k for k in table if k.endswith('|no_transpose') and table[k]['fits']
             and not table[k.replace('|no_transpose', '|transpose')]['fits']]
    if not ok15 and not ok16:
        status = 'CONFIRMED (hard): no tau / check accounting fits the %.3f ms allowance end to end' % float(A)
    elif not ok15 and ok16 == ['f43_circuit_homog']:
        status = ('CONFIRMED: tau=15 overruns end to end; tau=16 fits only when checks are debited at the measured '
                  'F43 circuit count, not the R9.8 bound of 58,464 columns')
    elif not ok15:
        status = 'CONFIRMED (tau): tau=15 overruns end to end; tau=16 fits under ' + ', '.join(ok16)
    elif len(ok15) == len(CHECKS) and len(ok16) == len(CHECKS):
        status = 'NOT CONFIRMED: both tau values fit under both check accountings with the transpose charged'
    else:
        status = 'PARTIAL: tau=15 fits under %s; tau=16 fits under %s' % (ok15 or 'none', ok16 or 'none')
    fit_cells = [k for k in table if k.endswith('|transpose') and table[k]['fits']]
    best = max(fit_cells, key=lambda k: table[k]['slack_ms']) if fit_cells else None

    findings = [
        'End-to-end receiver (Turn 1759 code unmodified, subtree fold; includes statement+prefix challenge hash, '
        'GGM rebuild, forest commitment, AES-CTR rows and column fold), median ms on this core: tau15 %.4f, '
        'tau16 %.4f (Turn 1759 published tau16 %.4f on its host).' % (rx_ms[15], rx_ms[16], T1759_TAU16_SUBTREE_MS),
        'Column-to-wire transpose (128 x %d bits to %d 16-byte keys, SSE2 movemask, checked on %d wires per tau): '
        'tau15 %.4f, tau16 %.4f ms. No prior budget debits it; F43 timed checks on resident per-wire keys.' % (
            BITS, BITS, fx[16]['checked_wires'], tr_ms[15], tr_ms[16]),
        'Check debit: F43 measured circuit %.4f ms; R9.8 bound (40,960 ANDs x 11.51 ns + 58,464 columns x 124.0 ns) '
        '%.4f ms.' % (float(chk['f43_circuit_homog']), float(chk['r98_bound_homog'])),
        'Totals with transpose vs %.4f ms: ' % float(A) + '; '.join(
            '%s %.4f ms (%s, slack %.4f)' % (k.rsplit('|', 1)[0], table[k]['total_ms'],
                                              'fits' if table[k]['fits'] else 'over', table[k]['slack_ms'])
            for k in table if k.endswith('|transpose')) + '.',
        'SHAKE256 rows (hashlib lower bound, %d-byte row): %.1f ns/row -> tau15 %.2f ms, tau16 %.2f ms = %.1fx the '
        'allowance before any other work; Turn 1760 measured %.1f ms at tau16. SHAKE256 row expansion %s.' % (
            W, shake_row_ns, shake_ms[15], shake_ms[16], shake_ms[16] / float(A), T1760_TAU16_SHAKE_MS,
            'is excluded' if shake_excluded else 'is not excluded by this bound'),
        'Cells where the transpose alone flips fit to overrun: %s.' % (flips or 'none'),
        'SR1-F45 ' + status + '.',
        'Demand: R9.8 must (1) fix tau=16 as consensus if tau=15 overruns end to end; (2) fix AES-128 (not SHAKE256) '
        'as the row-expansion PRG; (3) debit the column-to-wire transpose, or specify a bitsliced column evaluator '
        'and time it; (4) debit checks at the exact column count of the consensus circuit and publish that count '
        'instead of relying on the 58,464 bound only where convenient; (5) keep F36 open for XOR key propagation, '
        'payment parsing and a serialized payment-bound proof; keep F31-F44.']
    out = {
        'audit': 'SIT-BIP-0501 R9.8 end-to-end receiver plus column-to-wire transpose (SR1-F45)',
        'r98_anchor': {'allowance_ms': round(float(A), 4), 'published_opening_left_ms': round(float(A - r98.d4), 4),
                       'columns': r98.COLS_MAX, 'and_rows': r98.AND_ROWS, 'width_bits': BITS},
        'host': {'cpu': cpu, 'arch': platform.machine(), 'aes_ni': aes_ni, 'sha_ni': sha_ni, 'openssl': ossl,
                 'receiver_flags': rx_flags, 'trials': TRIALS},
        'receiver': {str(t): {'wire_bytes': fx[t]['wire_bytes'], 'expanded_rows': expanded_rows(t),
                              'tree_depths': tree_depths(t), 'tamper_rejections': 3,
                              'transpose_checked_wires': fx[t]['checked_wires'],
                              'receiver_thread_cpu_ns': rx_ns[t], 'transpose_thread_cpu_ns': tr_ns[t],
                              'median_receiver_ms': round(rx_ms[t], 4), 'median_transpose_ms': round(tr_ms[t], 4)}
                     for t in (15, 16)},
        'shake256_lower_bound': {'ns_per_row': round(shake_row_ns, 1),
                                 'ms': {str(t): round(v, 3) for t, v in shake_ms.items()},
                                 'excluded': shake_excluded, 't1760_tau16_ms_cited': T1760_TAU16_SHAKE_MS},
        'cited': {'f43_circuit_check_ms': float(F43_CIRCUIT_CHECK_MS), 'and_homog_ns': float(AND_HOMOG_NS),
                  'borrow_homog_ns': float(BORROW_HOMOG_NS), 't1759_tau16_subtree_ms': T1759_TAU16_SUBTREE_MS},
        'panels': table,
        'best_fit_cell': best,
        'z3_exact_mismatches': mism,
        'f45_status': status,
        'findings': findings,
        'remaining_v09_blockers': [],
        'vote': 'WORKING',
        'scope': ('GGM opening, leaf expansion and the Fiat-Shamir hash over statement+prefix sit inside the receiver '
                  'measurement, so the F38 throughput term and F44 opening/transcript terms are not added again. Not '
                  'timed: XOR key propagation outside the column evaluator, payment statement parsing, chi derivation, '
                  'BIP-86 claim checks (separate R9.3 debit). Check debits are cited from Turn 1754 and P_T1712 from '
                  'Turn 1712 on other runs, so cross-run ratios are approximate. The transpose is a straightforward '
                  'SSE2 movemask kernel; a register-transpose kernel may be faster, so the transpose term is an upper '
                  'bound for this layout. The receiver uses width 195,590 at both tau (F44 used 194,822 at tau=16), '
                  'which slightly favours overrun. Synthetic Turn 1759 fixture. v0.9 unaffected.'),
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print('PASS: F45 %s; receiver tau15 %.4f tau16 %.4f ms; transpose %.4f / %.4f ms; fits tau15 %s tau16 %s; '
          'shake tau16 %.1f ms; z3/exact mismatches %d' % (
              status.split(':')[0], rx_ms[15], rx_ms[16], tr_ms[15], tr_ms[16], ok15, ok16, shake_ms[16], mism))


if __name__ == '__main__':
    main()

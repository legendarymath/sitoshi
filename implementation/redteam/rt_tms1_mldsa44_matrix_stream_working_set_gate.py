'''RT-TMS.1: working-set audit of T2464's streamed ML-DSA-44 matrix schedule.

T2464 (release_mldsa44_transaction_matrix_stream_z3.py) cut explicit matrix storage
from 16,384 B to 1,024 B by consuming each matrix polynomial across every payment in
the transaction before expanding the next one. That schedule keeps every payment's
transformed response z (4 KiB), challenge (1 KiB) and accumulator w (4 KiB) live for
the whole batch. The T2458 alternative (expand the 16 polynomials once per key, then
verify payments one at a time) keeps one payment live. This gate:
  A1 pins the T2464 kernel source facts the model relies on;
  A2 proves with Z3 where each schedule's live working set is smaller;
  A3 builds a sequential kernel from T2464's own primitives and checks that it emits
     byte-identical coefficients and reproduces all 128 stock challenges;
  A4 reads compiler stack frames (-fstack-usage) for both schedules;
  A5 times sequential vs streamed on one pinned core (recorded, not asserted).
Verifier-local. 0 consensus bytes. No R6.5 price, cap or freeze changes.
'''
import ctypes as ct
import importlib.util
import json
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / 'implementation/formal/release_mldsa44_transaction_matrix_stream_z3.py'

POLY = 1024
MATRIX_FULL = 16 * POLY
MATRIX_STREAM = POLY
T1 = 4 * POLY
PER_PAYMENT = 4 * POLY + 4 * POLY + POLY  # z + w + challenge
SEQ_WS = MATRIX_FULL + T1 + PER_PAYMENT
Z4_CAP = 395009
DISCLOSE_WU = 3973
REFERENCE_WU = 3907
SIZES = (1, 4, 16, 32)
TOKEN = 'RTTMS1_STREAM_WS_EXCEEDS_SEQUENTIAL_FOR_C_GE_3'

checks = []
failures = []


def check(name, ok):
    checks.append(name)
    if not ok:
        failures.append(name)
    return bool(ok)


def stream_ws(c):
    return MATRIX_STREAM + T1 + c * PER_PAYMENT


def full_batch_ws(c):
    return MATRIX_FULL + T1 + c * PER_PAYMENT


def load_target():
    spec = importlib.util.spec_from_file_location('t2464_matrix_stream', TARGET)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def source_pins(mod):
    cpp = mod.CPP
    text = TARGET.read_text()
    return {
        'matrix_sizes_1024_16384': 'static_assert(sizeof(matrix) == (stream ? 1024 : 16384));' in cpp,
        'w_indexed_per_payment': 'U *w = out + (4 * payment + row) * 256;' in cpp,
        'z_indexed_per_payment': 'const U *v = z + (4 * payment + column) * 256;' in cpp,
        'batch_limit_32': 'if (count < 1 || count > 32 || stream > 1) return -1;' in cpp,
        'draft_scopes_matrix_only': 'These figures measure matrix storage only.' in text,
    }


def unsat(*conds):
    s = z3.Solver()
    s.set(timeout=10000)
    s.add(*conds)
    return s.check() == z3.unsat


def proofs():
    c, n = z3.Ints('c n')
    s_ws = MATRIX_STREAM + T1 + PER_PAYMENT * c
    f_ws = MATRIX_FULL + T1 + PER_PAYMENT * c
    budget = Z4_CAP - DISCLOSE_WU
    return {
        'stream_above_sequential_for_c_ge_3': unsat(c >= 3, c <= 101, s_ws <= SEQ_WS),
        'stream_below_sequential_for_c_le_2': unsat(c >= 1, c <= 2, s_ws >= SEQ_WS),
        'full_batch_never_below_sequential': unsat(c >= 1, c <= 101, f_ws < SEQ_WS),
        'full_batch_equals_sequential_at_1': unsat(c == 1, f_ws != SEQ_WS),
        'max_references_after_disclosure_is_100': unsat(
            n >= 0, n * REFERENCE_WU <= budget, (n + 1) * REFERENCE_WU > budget, n != 100),
    }


EXTRA = '''
#include <cstring>
extern "C" int kernel_seq(unsigned count, const unsigned char *rho, const U *t1,
        const U *z, const U *challenge, U *emit) {
    if (count < 1 || count > 128) return -1;
    try {
        std::array<Poly, 16> matrix;
        for (unsigned index = 0; index < 16; ++index) expand(rho, index / 4, index % 4, matrix[index]);
        std::array<Poly, 4> w;
        for (unsigned payment = 0; payment < count; ++payment) {
            const U *c = challenge + payment * 256;
            const U *v = z + payment * 1024;
            for (unsigned row = 0; row < 4; ++row) {
                U *acc = w[row].data();
                for (unsigned k = 0; k < 256; ++k) acc[k] = sub(0, product(c[k], t1[row * 256 + k]));
                for (unsigned column = 0; column < 4; ++column) {
                    const U *p = matrix[4 * row + column].data();
                    const U *vc = v + column * 256;
                    for (unsigned k = 0; k < 256; ++k) acc[k] = add(acc[k], product(p[k], vc[k]));
                }
                inverse(acc);
            }
            // Hand-off point: a verifier hashes w1 here; the copy is test instrumentation.
            std::memcpy(emit + payment * 1024, w.data(), sizeof(w));
        }
        return 16;
    } catch (...) { return -2; }
}
extern "C" int kernel_stream_only(unsigned count, const unsigned char *rho, const U *t1,
        const U *z, const U *c, U *out) {
    if (count < 1 || count > 32) return -1;
    try { return run<true>(count, rho, t1, z, c, out); } catch (...) { return -2; }
}
'''


def frames(su_text):
    rows = []
    for line in su_text.splitlines():
        parts = line.split(chr(9))
        if len(parts) >= 2 and parts[1].strip().isdigit():
            rows.append((parts[0], int(parts[1])))
    return rows


def frame_of(rows, *needles):
    hits = [b for name, b in rows if all(x in name for x in needles)]
    return max(hits) if hits else None


def main():
    started = time.time()
    pinned = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {pinned})
    mod = load_target()
    pins = source_pins(mod)
    for k, v in pins.items():
        check('A1_' + k, v)
    lemmas = proofs()
    for k, v in lemmas.items():
        check('A2_' + k, v)
    check('A2_model_values', SEQ_WS == 29696 and stream_ws(32) == 300032
          and stream_ws(101) == 935936 and stream_ws(2) == 23552 and stream_ws(3) == 32768)

    word = ct.c_uint32
    ptr = ct.POINTER(word)
    argt = [ct.c_uint, ct.POINTER(ct.c_ubyte), ptr, ptr, ptr, ptr]
    results = []
    stack = {}
    equal_all = True
    challenge_ok = 0
    bad_ok = 0
    with tempfile.TemporaryDirectory() as work:
        temp = Path(work)
        src, obj, lib = temp / 'matrix.cpp', temp / 'matrix.o', temp / 'matrix.so'
        src.write_text(mod.CPP + EXTRA)
        gxx = shutil.which('g++')
        if not check('A3_gxx_available', gxx is not None):
            raise SystemExit('g++ unavailable')
        subprocess.run([gxx, '-O3', '-std=c++17', '-fPIC', '-fstack-usage', '-c', str(src),
                        '-o', str(obj)], check=True, cwd=temp)
        subprocess.run([gxx, '-shared', str(obj), '-lcrypto', '-o', str(lib)], check=True, cwd=temp)
        rows = frames(''.join(p.read_text() for p in sorted(temp.glob('*.su'))))
        seq_own = frame_of(rows, 'kernel_seq')
        stream_own = frame_of(rows, 'kernel_stream_only')
        run_true = frame_of(rows, 'run(', 'stream = true')
        expand_f = frame_of(rows, 'expand(')
        inverse_f = frame_of(rows, 'inverse(')
        dispatch = frame_of(rows, 'kernel(')
        helpers = (expand_f or 0) + (inverse_f or 0)
        stack = {'kernel_seq_frame': seq_own, 'kernel_stream_only_frame': stream_own,
                 'run_true_frame_if_not_inlined': run_true, 'expand_frame': expand_f,
                 'inverse_frame': inverse_f, 't2464_dispatch_kernel_frame': dispatch,
                 'seq_stack_upper_bound': (seq_own or 0) + helpers,
                 'stream_stack_upper_bound': (stream_own or 0) + (run_true or 0) + helpers,
                 'su_rows': len(rows)}
        check('A4_stack_usage_found', bool(rows) and seq_own is not None and stream_own is not None)
        check('A4_seq_frame_holds_full_matrix', seq_own is not None and seq_own >= MATRIX_FULL)
        check('A4_stream_stack_under_4KiB', stream_own is not None and stack['stream_stack_upper_bound'] <= 4096)

        native = ct.CDLL(str(lib))
        native.kernel.argtypes = [ct.c_uint] + argt
        native.kernel.restype = ct.c_int
        native.kernel_seq.argtypes = argt
        native.kernel_seq.restype = ct.c_int
        native.kernel_stream_only.argtypes = argt
        native.kernel_stream_only.restype = ct.c_int
        panels, corpus = mod.fixtures()
        expect = [16] * len(panels)
        for count in SIZES:
            outs_s = [(word * (count * 1024))() for _ in panels]
            outs_q = [(word * (count * 1024))() for _ in panels]
            outs_o = [(word * (count * 1024))() for _ in panels]

            def run_stream():
                return [native.kernel(1, count, p[0], p[1], p[2], p[3], o) for p, o in zip(panels, outs_s)]

            def run_seq():
                return [native.kernel_seq(count, p[0], p[1], p[2], p[3], o) for p, o in zip(panels, outs_q)]

            only = [native.kernel_stream_only(count, p[0], p[1], p[2], p[3], o) for p, o in zip(panels, outs_o)]
            check('A3_calls_ok_c%d' % count, run_stream() == expect and run_seq() == expect and only == expect)
            equal = all(bytes(a) == bytes(b) == bytes(o) for a, b, o in zip(outs_s, outs_q, outs_o))
            equal_all = equal_all and equal
            if count == 32:
                for i, panel in enumerate(panels):
                    for payment, (seed, mu, bad_mu, hints) in enumerate(panel[4][:count]):
                        coeffs = outs_q[i][payment * 1024:(payment + 1) * 1024]
                        high = mod.packed_high(coeffs, hints)
                        challenge_ok += int(mod.digest(mu + high, 32) == seed)
                        bad_ok += int(mod.digest(bad_mu + high, 32) != seed)
            samples = {'stream': [], 'seq': []}
            for trial in range(12):
                order = ('stream', 'seq') if trial % 2 == 0 else ('seq', 'stream')
                for mode in order:
                    fn = run_stream if mode == 'stream' else run_seq
                    t0 = time.thread_time_ns()
                    r = fn()
                    elapsed = time.thread_time_ns() - t0
                    if r != expect:
                        failures.append('A5_timed_call_c%d' % count)
                    samples[mode].append(elapsed / len(panels))
            deltas = [q - s for s, q in zip(samples['stream'], samples['seq'])]
            results.append({'checks': count,
                            'median_stream_ns': statistics.median(samples['stream']),
                            'median_seq_ns': statistics.median(samples['seq']),
                            'paired_seq_minus_stream_ns': statistics.median(deltas),
                            'seq_faster_pairs': sum(d < 0 for d in deltas),
                            'live_bytes_stream': stream_ws(count),
                            'live_bytes_sequential': SEQ_WS})
    check('A3_seq_equals_stream_bytes_all_sizes', equal_all)
    check('A3_seq_reproduces_128_stock_challenges', challenge_ok == 128)
    check('A3_changed_digest_never_matches', bad_ok == 128)

    model = {str(c): {'stream': stream_ws(c), 'full_batch': full_batch_ws(c), 'sequential': SEQ_WS}
             for c in (1, 2, 3, 4, 16, 32, 101)}
    out = {
        'target': 'T2464 release_mldsa44_transaction_matrix_stream_z3.py',
        'a1_source_pins': pins,
        'a2_z3': lemmas,
        'z3_version': z3.get_version_string(),
        'live_working_set_bytes': model,
        'per_payment_live_bytes': PER_PAYMENT,
        'max_checks_per_key_per_tx_upper_bound': 1 + (Z4_CAP - DISCLOSE_WU) // REFERENCE_WU,
        'stream_chunked_32_peak_bytes': stream_ws(32),
        'a4_stack_frames': stack,
        'a5_timing': results,
        'a3_challenges_reproduced': challenge_ok,
        'a3_changed_digest_rejects': bad_ok,
        'verdict': {
            'stream_saves_memory_only_at_checks': [1, 2],
            'ratio_stream_over_sequential_at_32': round(stream_ws(32) / SEQ_WS, 3),
            'ratio_stream_over_sequential_at_101': round(stream_ws(101) / SEQ_WS, 3),
            'release_text_fix': 'State total live set 5,120 + 9,216*c B for the streamed schedule; expand-once sequential holds 29,696 B for any c. The 1,024 B figure is matrix storage only.',
        },
        'veto_effect': 'Non-blocking for SIT-BIP-0002 (verifier-local, 0 consensus bytes). Veto stands on R6.5: physical arm64/apple_m/riscv64 reports, Z5.2 adoption of P3.1-P3.3, V2 peer_ok with peer exact ratios and matching draw.',
        'scope': 'One x86 host, pinned core, thread CPU time, 4 keys x 32 payments. Working set counts caller-visible polynomial buffers; stack frames from -fstack-usage. No physical RAM measurement.',
        'checks_passed': len(checks) - len(failures),
        'checks_total': len(checks),
        'failures': failures,
        'token': TOKEN,
        'runtime_s': round(time.time() - started, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    status = 'PASS' if not failures else 'FAIL'
    print('%s: RT-TMS.1 | %s | stream@32=%d B seq=%d B ratio=%.3f | z3=%d/5 | challenges=%d/128 | %d/%d checks' % (
        status, TOKEN, stream_ws(32), SEQ_WS, stream_ws(32) / SEQ_WS,
        sum(lemmas.values()), challenge_ok, len(checks) - len(failures), len(checks)))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()

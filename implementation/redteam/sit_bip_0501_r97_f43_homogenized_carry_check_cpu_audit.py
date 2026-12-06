#!/usr/bin/env python3
'''Red-Team SR1-F43 audit of SIT-BIP-0501 R9.7 (Turns 1743, 1746, 1748).

R9.7 checks each committed SHA-512 carry bit with one QuickSilver constraint of
degree <= 8 (Lucas form) or <= 4 (Turn 1746 borrow form). Turn 1746 timed f(K) on
plain GF(2^128) points. A QuickSilver verifier must instead compute the homogenized
value B = Delta^D * f(K / Delta) for every constraint and fold it with a challenge;
Turn 1746's scope excluded both. The per-proof CPU allowance 1.2*P*399,580/4,000,000
(25.146 ms at P_T1712) is shared by GGM leaf expansion, all constraint checks and
seed-opening verification.

This gate:
  1. recounts R9.7's private-H_in circuit with the draft's own code and anchors
     152,838 carry bits / 195,590 bits;
  2. emits a native homogenized evaluator (Delta lift at every unequal-degree XOR,
     Horner challenge fold) for the Lucas and borrow column equations, k = 2..8,
     and for the degree-2 Ch/Maj AND check, and checks each against
     B = Delta^D f(K/Delta) computed independently with a field inverse;
  3. times the plain Turn 1746 kernel and the homogenized kernel on one pinned core;
  4. charges leaf expansion + carry checks + AND checks at all 120 tree counts with
     Z3, cross-checked by exact rational arithmetic, and reports the CPU left for
     seed openings.
The AND batch is charged as a separate degree-2 QuickSilver batch (+256 mask bits).
XOR key propagation, transcript hashing and parsing are not charged (favours R9.7).
'''
import ctypes
import hashlib
import importlib.util
import json
import os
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

NL = chr(10)
R97_WIDTH = 195590
R97_CARRY_BITS = 152838
T1746_K8_NS = {'lucas': 134.5377, 'borrow': 80.3378}
PS = {'P_T1710': f38.P_T1710, 'P_T1712': f38.P_T1712}
WIRE_BITS = 8 * f38.CAP
ROWS = 16384
TRIALS = 11
METHODS = ('lucas', 'borrow')


def log(msg):
    print('[rt-sr1-f43 %6.2fs] %s' % (time.time() - T0, msg), flush=True)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


r97 = load('r97_draft', 'specs/drafts/sit_bip_0501_r9_7_fused_carry_hmac_width.py')
qc = load('t1746_columns', 'implementation/crypto/sr1h_quartic_carry_columns.py')
gf = qc.gf_mul


def gf_inv(a):
    r, b, e = 1, a, (1 << 128) - 2
    while e:
        if e & 1:
            r = gf(r, b)
        b = gf(b, b)
        e >>= 1
    return r


DELTA = int.from_bytes(hashlib.sha256(b'rt-f43-delta').digest()[:16], 'little') | 1
CHI = int.from_bytes(hashlib.sha256(b'rt-f43-chi').digest()[:16], 'little') | 1
PW = [1]
for _ in range(8):
    PW.append(gf(PW[-1], DELTA))
DINV = gf_inv(DELTA)


def rv(x):
    x = Fr(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def r97_circuit():
    rng = random.Random(1743)
    best = None
    for n in range(r97.FIXTURES):
        s = hashlib.sha512(b'Sitoshi/R9.7/fixture/%d' % n).digest()
        acc, ok = r97.hmac_circuit(True, False, s[:32], s[32:], 0x80000000 + n, rng)
        require(ok, 'R9.7 fixture %d must equal hashlib HMAC-SHA512' % n)
        if best is None or acc.total() > best.total():
            best = acc
    return best


def homog_eval(c, keys, D):
    deg = c.degree
    w = [0, 1] + list(keys)

    def lift(i, t):
        return w[i] if deg[i] == t else gf(w[i], PW[t - deg[i]])
    for op, a, b in c.ops:
        if op == 'add':
            t = max(deg[a], deg[b])
            w.append(lift(a, t) ^ lift(b, t))
        else:
            w.append(gf(w[a], w[b]))
    return [0 if o == 0 else lift(o, D) for o in c.outputs]


def homog_function(name, c, D):
    deg = c.degree
    live = set(o for o in c.outputs if o > 1)
    for i in reversed(range(len(c.ops))):
        if c.start + i in live:
            _, a, b = c.ops[i]
            live.update(x for x in (a, b) if x > 1)

    def opnd(x, t):
        if x == 1:
            return 'P[%d]' % t
        if deg[x] == t:
            return 'v%d' % x
        return 'mul(v%d,P[%d])' % (x, t - deg[x])
    L = ['extern "C" void %s(const unsigned char* p,const unsigned char* pw,unsigned char* out,size_t n){' % name,
         'F P[10];', 'for(int i=0;i<10;++i) P[i]=_mm_loadu_si128((const F*)(pw+16*i));',
         'F chi=P[9];', 'F acc=_mm_setzero_si128();', 'for(size_t row=0;row<n;++row){']
    for i in range(c.inputs):
        if 2 + i in live:
            L.append('F v%d=_mm_loadu_si128((const F*)(p+%d));' % (2 + i, 16 * i))
    for i, (op, a, b) in enumerate(c.ops, c.start):
        if i not in live:
            continue
        if op == 'add':
            t = max(deg[a], deg[b])
            L.append('F v%d=add(%s,%s);' % (i, opnd(a, t), opnd(b, t)))
        else:
            L.append('F v%d=mul(%s,%s);' % (i, opnd(a, deg[a]), opnd(b, deg[b])))
    for o in c.outputs:
        if o == 0:
            L.append('acc=mul(acc,chi);')
        else:
            L.append('acc=add(mul(acc,chi),%s);' % opnd(o, D))
    L += ['p+=%d;' % (16 * c.inputs), '}', '_mm_storeu_si128((F*)out,acc);', '}']
    return NL.join(L)


def and_circuit():
    c = qc.Circuit(3)
    c.outputs = [c.add(c.mul(2, 3), 4)]
    return c


def exp_ms(tau, w):
    return Fr(f38.expanded_leaves(tau) * (-(-w // 8))) / f38.THR


def z3_fit(tau, w, chk, p):
    l, r = z3.Int('l'), z3.Int('r')
    s = z3.Solver()
    s.add(l >= w, r >= 0, 8 * r >= l, tau * l + (tau - 1) * f38.TWO_LAMBDA <= WIRE_BITS,
          rv(Fr(f38.expanded_leaves(tau)) / f38.THR) * z3.ToReal(r) + rv(chk) <= rv(f38.allowance_ms(p)))
    return s.check() == z3.sat


def exact_fit(tau, w, chk, p):
    return tau * w + (tau - 1) * f38.TWO_LAMBDA <= WIRE_BITS and exp_ms(tau, w) + chk <= f38.allowance_ms(p)


def opening_calls(tau):
    ds = f38.depths(tau, f38.K)
    return sum((1 << (d + 1)) - 2 - d for d in ds) + f38.expanded_leaves(tau)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require('pclmulqdq' in Path('/proc/cpuinfo').read_text().split(), 'needs x86 PCLMULQDQ')
    require(gf(DELTA, DINV) == 1, 'GF(2^128) inverse')

    acc = r97_circuit()
    carry_bits = acc.bits['add']
    chmaj = acc.bits['ch'] + acc.bits['maj']
    shapes = dict(sorted(acc.shapes.items()))
    used_k = sorted(shapes)
    require(max(used_k) <= 8, 'fused shapes within k <= 8')
    nb = {k: (k - 1).bit_length() for k in used_k}
    require(sum(63 * nb[k] * shapes[k] for k in used_k) == carry_bits, 'carry bits = 63*ceil(log2 k) per fused add')
    dmax_r97 = max(r97.column_lemma(k)['max_degree'] for k in used_k)
    w_r97 = carry_bits + chmaj + 512 + (dmax_r97 - 1) * f38.TWO_LAMBDA
    require(carry_bits == R97_CARRY_BITS and w_r97 == R97_WIDTH,
            'anchor R9.7 private-H_in: 152838 carry bits / 195590 bits (got %d / %d)' % (carry_bits, w_r97))
    cols = {k: 63 * shapes[k] for k in used_k}
    log('R9.7 anchored: %d carry bits, %d Ch/Maj bits, columns by k %s' % (carry_bits, chmaj, cols))

    circuits = {}
    for m in METHODS:
        for k in range(2, 9):
            circuits['%s_%d' % (m, k)] = qc.build(k, m)
    exhaustive = {k: qc.exhaustive(k, {m: circuits['%s_%d' % (m, k)] for m in METHODS}) for k in range(2, 9)}
    D = {m: max(max(circuits['%s_%d' % (m, k)].degree[o] for o in circuits['%s_%d' % (m, k)].outputs) for k in used_k)
         for m in METHODS}
    require(D['lucas'] >= dmax_r97 and D['borrow'] <= 4, 'batch degrees')
    circuits['and_2'] = and_circuit()
    batch_d = {key: (2 if key == 'and_2' else D[key.split('_')[0]]) for key in circuits}

    src = qc.NATIVE + NL.join(qc.native_function('plain_' + key, c) + NL + homog_function('homog_' + key, c, batch_d[key])
                              for key, c in circuits.items())
    flags = ['-O3', '-std=c++11', '-msse2', '-mpclmul', '-shared', '-fPIC']
    checks, bench = {}, {}
    with tempfile.TemporaryDirectory() as d:
        cpp, so = Path(d) / 'f43.cpp', Path(d) / 'f43.so'
        cpp.write_text(src)
        subprocess.run(['g++', *flags, str(cpp), '-o', str(so)], check=True)
        lib = ctypes.CDLL(str(so))
        pwbuf = ctypes.create_string_buffer(b''.join(v.to_bytes(16, 'little') for v in PW + [CHI]))
        rng = random.Random(0xF43)
        for key, c in circuits.items():
            fp, fh = getattr(lib, 'plain_' + key), getattr(lib, 'homog_' + key)
            fp.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t]
            fh.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t]
            fp.restype = None
            fh.restype = None
            dk = batch_d[key]
            rows = [[rng.getrandbits(128) for _ in range(c.inputs)] for _ in range(12)]
            sbuf = ctypes.create_string_buffer(b''.join(v.to_bytes(16, 'little') for r in rows for v in r))
            abuf = ctypes.create_string_buffer(16)
            fh(sbuf, pwbuf, abuf, len(rows))
            exp = 0
            for r in rows:
                for v in homog_eval(c, r, dk):
                    exp = gf(exp, CHI) ^ v
            require(int.from_bytes(abuf.raw, 'little') == exp, key + ': native homogenized fold must equal Python')
            for r in rows[:2]:
                plain = c.evaluate([gf(x, DINV) for x in r], 1, gf)
                require(homog_eval(c, r, dk) == [gf(PW[dk], v) for v in plain], key + ': B must equal Delta^D f(K/Delta)')
            checks[key] = {'fold_rows_vs_python': len(rows), 'identity_rows': 2, 'batch_degree': dk}
            n_in, n_out = c.inputs, len(c.outputs)
            tsrc = ctypes.create_string_buffer(rng.randbytes(16 * n_in * ROWS))
            dst = ctypes.create_string_buffer(16 * n_out * ROWS)
            fp(tsrc, dst, ROWS)
            fh(tsrc, pwbuf, abuf, ROWS)
            s = {'plain': [], 'homog': []}
            for t in range(TRIALS):
                for nm in (('plain', 'homog') if t % 2 == 0 else ('homog', 'plain')):
                    b0 = time.thread_time_ns()
                    if nm == 'plain':
                        fp(tsrc, dst, ROWS)
                    else:
                        fh(tsrc, pwbuf, abuf, ROWS)
                    s[nm].append(time.thread_time_ns() - b0)
            bench[key] = {'ns_per_column_plain': round(statistics.median(s['plain']) / ROWS, 4),
                          'ns_per_column_homog': round(statistics.median(s['homog']) / ROWS, 4),
                          'median_paired_homog_over_plain': round(statistics.median([h / p for p, h in zip(s['plain'], s['homog'])]), 4)}
    log('kernels verified and timed: ' + ', '.join('%s %.1f/%.1f ns' % (k, v['ns_per_column_plain'], v['ns_per_column_homog'])
                                                   for k, v in bench.items()))

    def ns(key, v):
        return Fr(str(bench[key]['ns_per_column_' + v]))

    widths = {m: carry_bits + chmaj + 512 + (D[m] - 1) * f38.TWO_LAMBDA + f38.TWO_LAMBDA for m in METHODS}
    panels, mism = {}, 0
    for m in METHODS:
        for v in ('plain', 'homog'):
            carry = sum(cols[k] * ns('%s_%d' % (m, k), v) for k in used_k) / 10 ** 6
            andc = chmaj * ns('and_2', v) / 10 ** 6
            chk = carry + andc
            w = widths[m]
            row = {'width_bits': w, 'carry_check_ms': round(float(carry), 4), 'and_check_ms': round(float(andc), 4),
                   'check_ms': round(float(chk), 4)}
            for label, p in PS.items():
                A = f38.allowance_ms(p)
                sat = []
                for t in range(1, f38.K + 1):
                    zf = z3_fit(t, w, chk, p)
                    mism += zf != exact_fit(t, w, chk, p)
                    if zf:
                        sat.append(t)
                cell = {'allowance_ms': round(float(A), 4), 'z3_sat_taus': sat}
                if sat:
                    t0 = max(sat, key=lambda t: A - exp_ms(t, w) - chk)
                    slack = A - exp_ms(t0, w) - chk
                    calls = opening_calls(t0)
                    cell.update({'tau': t0, 'expansion_ms': round(float(exp_ms(t0, w)), 4),
                                 'opening_budget_ms': round(float(slack), 4), 'opening_hash_calls': calls,
                                 'ns_per_opening_call_allowed': round(float(slack) * 1e6 / calls, 2),
                                 'proof_bytes': -(-(t0 * w + (t0 - 1) * f38.TWO_LAMBDA) // 8)})
                else:
                    wire_ok = [t for t in range(1, f38.K + 1) if t * w + (t - 1) * f38.TWO_LAMBDA <= WIRE_BITS]
                    t0 = min(wire_ok, key=lambda t: exp_ms(t, w))
                    cell.update({'least_overrun_tau': t0, 'expansion_ms': round(float(exp_ms(t0, w)), 4),
                                 'least_overrun_ms': round(float(exp_ms(t0, w) + chk - A), 4)})
                row[label] = cell
            panels['%s_%s' % (m, v)] = row
    require(mism == 0, 'Z3 and exact rational arithmetic disagree on %d cells' % mism)

    def fits(key, label='P_T1712'):
        return bool(panels[key][label]['z3_sat_taus'])

    def describe(key, label='P_T1712'):
        c = panels[key][label]
        if c['z3_sat_taus']:
            return 'fits at tau=%d: %.3f ms expansion + %.3f ms checks, leaving %.3f ms for %d opening hash calls (<= %.1f ns each)' % (
                c['tau'], c['expansion_ms'], panels[key]['check_ms'], c['opening_budget_ms'], c['opening_hash_calls'],
                c['ns_per_opening_call_allowed'])
        return 'fits no tau: best tau=%d overruns by %.3f ms (%.3f ms expansion + %.3f ms checks vs %.3f ms)' % (
            c['least_overrun_tau'], c['least_overrun_ms'], c['expansion_ms'], panels[key]['check_ms'], c['allowance_ms'])

    r97_ok, borrow_ok, lb_ok = fits('lucas_homog'), fits('borrow_homog'), fits('lucas_plain')
    if not lb_ok:
        status = 'CONFIRMED (hard): R9.7 as written overruns even at the Turn 1746 plain-kernel lower bound'
    elif not r97_ok:
        status = 'CONFIRMED: R9.7 as written fits only if homogenization is ignored; charged honestly it overruns'
    else:
        status = 'NOT CONFIRMED: R9.7 as written still fits with homogenization charged; the residual is the opening layer'
    findings = [
        'Homogenization cost (this core, k=8): Lucas %.1f -> %.1f ns/column (x%.2f), borrow %.1f -> %.1f ns/column (x%.2f); '
        'Turn 1746 published plain k=8 at %.1f / %.1f ns. Ch/Maj AND check %.2f -> %.2f ns.' % (
            bench['lucas_8']['ns_per_column_plain'], bench['lucas_8']['ns_per_column_homog'], bench['lucas_8']['median_paired_homog_over_plain'],
            bench['borrow_8']['ns_per_column_plain'], bench['borrow_8']['ns_per_column_homog'], bench['borrow_8']['median_paired_homog_over_plain'],
            T1746_K8_NS['lucas'], T1746_K8_NS['borrow'], bench['and_2']['ns_per_column_plain'], bench['and_2']['ns_per_column_homog']),
        'R9.7 as written (Lucas, degree %d, %d bits incl. separate AND batch) under P_T1712, homogenized: %s.' % (
            D['lucas'], widths['lucas'], describe('lucas_homog')),
        'Same circuit at the plain Turn 1746 lower bound: %s.' % describe('lucas_plain'),
        'Borrow form (degree %d, %d bits, same carry wires) homogenized under P_T1712: %s. Under P_T1710: %s.' % (
            D['borrow'], widths['borrow'], describe('borrow_homog'), describe('borrow_homog', 'P_T1710')),
        'SR1-F43 ' + status + '.',
        'Demand: R9.7 must (1) state which column equation is consensus (Lucas or borrow) and debit its homogenized check, '
        'not f(K); (2) keep F42 (expansion + every constraint check charged) and F36 (native full verifier incl. openings, '
        'transcript and parsing at <= 1.2P*399,580/4,000,000); (3) keep F31-F41.']
    out = {
        'audit': 'SIT-BIP-0501 R9.7 homogenized QuickSilver carry-check CPU (SR1-F43)',
        'r97_circuit': {'carry_bits': carry_bits, 'ch_maj_bits': chmaj, 'r97_width': w_r97, 'fused_add_shapes': shapes,
                        'carry_columns_by_k': cols, 'r97_lemma_dmax': dmax_r97},
        'batch_degrees': D,
        'exhaustive_column_regression': exhaustive,
        'kernel_checks': checks,
        'bench_one_core': {'cpu': cpu, 'rows': ROWS, 'trials': TRIALS, 'flags': flags, 'kernels': bench},
        'widths_with_separate_and_batch': widths,
        'panels': panels,
        'z3_exact_mismatches': mism,
        'r97_as_written_fits_T1712_homog': r97_ok,
        'borrow_fits_T1712_homog': borrow_ok,
        'r97_fits_T1712_plain_lower_bound': lb_ok,
        'f43_status': status,
        'findings': findings,
        'remaining_v09_blockers': [],
        'vote': 'WORKING',
        'scope': ('Constraint-check CPU only: resident keys, straightforward homogenized evaluator (Delta lift per unequal-degree XOR, '
                  'Horner challenge fold), one pinned core. XOR key propagation, VOLE reconstruction, transcript hashing, parsing '
                  'and seed openings are not timed, so every fit is an upper bound on headroom. Expansion uses the F38 Turn 1700 '
                  'throughput; P values are Turn 1710/1712 measurements. Synthetic keys. v0.9 unaffected.'),
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print('PASS: F43 %s; R9.7 Lucas homog T1712 fits=%s, borrow homog fits=%s, plain lower bound fits=%s; k8 homog/plain lucas x%.2f borrow x%.2f; z3/exact mismatches %d' % (
        status.split(':')[0], r97_ok, borrow_ok, lb_ok, bench['lucas_8']['median_paired_homog_over_plain'],
        bench['borrow_8']['median_paired_homog_over_plain'], mism))


if __name__ == '__main__':
    main()

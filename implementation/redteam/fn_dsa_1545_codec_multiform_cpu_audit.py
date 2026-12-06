#!/usr/bin/env python3
"""Red-Team FN-1545-F1/F2: audit Turn 1545's Falcon signature codec.

Target: implementation/consensus/falcon_signature_coefficient_wire.py (imported
unmodified). Turn 1545 measured stock, zero-trimmed and rANS encodings of
Falcon-padded-512 signatures. This audit asks two admission questions that
R6.28 (non-malleability) and R6.5 (CPU-honest charge) would put to any codec
row:

F1  Multi-form malleability. Does one valid signature have more than one
    accepted wire form that a third party can produce without the key? Each
    extra form is a different wtxid for the same txid. We also run a
    byte-exhaustive substitution sweep over rANS and trim blobs to test whether
    any single form is non-injective (a mutated blob that still decodes to the
    original signature, or that verifies).

F2  CPU pricing. The adopted Falcon row charges 1,446 WU, sized so that
    floor(4e6/1446) = 2,766 stock checks <= 2,767.2 = 1.2 x 2,306 (H). A codec
    that adds decode time rho > 1 per check breaks that bound unless its charge
    rises. We time the native decoder in isolation (C loop, thread CPU clock),
    time stock verification on the same pinned core, derive the minimal safe
    charge, check it with Z3, and compare the charge increase with the codec's
    byte saving.

Scope: research codec only; no row is registered. Charged-weight model is
max(input witness bytes, per-row floor), the R6.5/R6.8 floor-debit reading.
"""
import ctypes
import hashlib
import importlib.util
import json
import math
import os
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / 'implementation/consensus/falcon_signature_coefficient_wire.py'
KEYS = 64
DECODE_ITERS = 2000
VERIFY_REPS = 40
PY_REPS = 12
BLOCK_WU = 4_000_000
H_STOCK = 2306                 # honest Falcon checks per block (R6.5 / SIT-BIP-0303)
CAP = Fraction(12, 10) * H_STOCK  # 2767.2 stock-check equivalents
C_STOCK = 1446
T1545 = {'n1024_stock_ns': 41126735.5, 'n1024_rans_ns': 61270436.0,
         'n16_stock_ns': 635658.5, 'n16_rans_ns': 944011.0}
T0 = time.time()


def log(msg):
    print(f'[rt-fn1545 {time.time()-T0:6.2f}s] {msg}', file=sys.stderr, flush=True)


def load_target():
    spec = importlib.util.spec_from_file_location('falcon_wire_1545', TARGET)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


BENCH = r'''
long long bench(const uint8_t *src, size_t len, const uint16_t *freq,
                const uint16_t *base, const uint8_t *symbol, uint8_t *out,
                unsigned iters) {
    struct timespec a, b;
    int ok = 1;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &a);
    for (unsigned k = 0; k < iters; ++k) {
        ok &= restore(src, len, freq, base, symbol, out);
        __asm__ __volatile__("" ::: "memory");
    }
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &b);
    if (!ok) return -1;
    return (long long)(b.tv_sec - a.tv_sec) * 1000000000LL + (b.tv_nsec - a.tv_nsec);
}
'''


def compile_bench(mod, tmp, freq, base):
    src = tmp / 'bench.c'
    lib = tmp / 'bench.so'
    src.write_text('#define _POSIX_C_SOURCE 200809L\n#include <time.h>\n' + mod.READER + BENCH, encoding='ascii')
    subprocess.run(['cc', '-std=c11', '-O3', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared',
                    str(src), '-o', str(lib)], check=True)
    fn = ctypes.CDLL(str(lib)).bench
    u16p = ctypes.POINTER(ctypes.c_uint16)
    fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t, u16p, u16p, ctypes.c_char_p, ctypes.c_void_p, ctypes.c_uint]
    fn.restype = ctypes.c_longlong
    freq_c = (ctypes.c_uint16 * 128)(*freq)
    base_c = (ctypes.c_uint16 * 128)(*base)
    lookup = b''.join(bytes([i]) * f for i, f in enumerate(freq))
    out = ctypes.create_string_buffer(mod.SIG_BYTES)

    def run(blob, iters):
        ns = fn(blob, len(blob), freq_c, base_c, lookup, out, iters)
        if ns < 0:
            raise AssertionError('native bench decode failed')
        return ns
    return run


def fixtures(mod, freq, base, reader, verifier):
    rows = []
    for i in range(KEYS):
        with oqs.Signature(mod.ALGORITHM) as signer:
            pk = signer.generate_keypair()
            msg = hashlib.sha256(b'Sitoshi/RedTeam/FN1545/v1\0' + i.to_bytes(4, 'big') + pk).digest()
            sig = signer.sign(msg)
        if not verifier.verify(msg, sig, pk):
            raise AssertionError('honest Falcon signature failed')
        blobs = mod.encode(sig, freq, base)   # needs only the signature: no key, no signer
        rows.append((pk, msg, sig, blobs))
    return rows


def multiform(mod, reader, verifier, rows):
    all3, digests, infl = 0, set(), []
    for pk, msg, sig, blobs in rows:
        forms = {'stock': blobs['stock'], 'trim': blobs['trim'], 'rans': blobs['rans']}
        if len(set(forms.values())) != 3:
            raise AssertionError('forms not distinct')
        dec = {'stock': forms['stock'], 'trim': reader(forms['trim']), 'rans': reader(forms['rans'])}
        if all(d == sig and verifier.verify(msg, d, pk) for d in dec.values()):
            all3 += 1
        for m, b in forms.items():
            digests.add(hashlib.sha256(hashlib.sha256(mod.first_use_witness(pk, b)).digest()).digest())
        infl.append(len(mod.first_use_witness(pk, forms['stock'])) - len(mod.first_use_witness(pk, forms['rans'])))
    return {'signatures': len(rows), 'all_three_forms_decode_and_verify': all3,
            'distinct_witness_digests': len(digests), 'witness_digests_per_signature': len(digests) / len(rows),
            'key_needed_to_transcode': False,
            'rans_to_stock_inflation_B': {'mean': statistics.mean(infl), 'max': max(infl), 'min': min(infl)},
            'inflation_64_inputs_vB': sum(infl) / 4}


def sweep(reader, verifier, pk, msg, sig, blob):
    c = {'blob_B': len(blob), 'tested': 0, 'decode_reject': 0, 'verify_reject': 0,
         'decodes_to_original': 0, 'verify_accepted': 0, 'raised': 0}
    buf = bytearray(blob)
    for p in range(len(buf)):
        orig = buf[p]
        for v in range(256):
            if v == orig:
                continue
            buf[p] = v
            c['tested'] += 1
            try:
                dec = reader(bytes(buf))
            except ValueError:
                c['decode_reject'] += 1
                continue
            if dec == sig:
                c['decodes_to_original'] += 1
                continue
            try:
                ok = verifier.verify(msg, dec, pk)
            except Exception:
                c['raised'] += 1
                continue
            c['verify_accepted' if ok else 'verify_reject'] += 1
        buf[p] = orig
    return c


def time_verify(verifier, rows):
    per = []
    for _ in range(VERIFY_REPS):
        t = time.thread_time_ns()
        for pk, msg, sig, _ in rows:
            if not verifier.verify(msg, sig, pk):
                raise AssertionError('verify failed in timing')
        per.append((time.thread_time_ns() - t) / len(rows))
    return statistics.median(per)


def time_decode(bench, rows, mode):
    per = [bench(b[mode], DECODE_ITERS) / DECODE_ITERS for *_, b in rows]
    return statistics.median(per), max(per)


def time_python_path(reader, verifier, rows):
    ratios = []
    for _ in range(PY_REPS):
        t = time.thread_time_ns()
        for pk, msg, sig, b in rows:
            if not verifier.verify(msg, sig, pk):
                raise AssertionError
        s = time.thread_time_ns() - t
        t = time.thread_time_ns()
        for pk, msg, sig, b in rows:
            if not verifier.verify(msg, reader(b['rans']), pk):
                raise AssertionError
        ratios.append((time.thread_time_ns() - t) / s)
    return statistics.median(ratios)


def min_safe_charge(rho):
    c = C_STOCK - 1
    while (BLOCK_WU // c) * rho > CAP:
        c += 1
    return c


def z3_checks(rho, c_new):
    r = z3.Q(rho.numerator, rho.denominator)
    cap = z3.Q(CAP.numerator, CAP.denominator)
    out = {}
    s = z3.Solver(); s.add((BLOCK_WU // C_STOCK) * r > cap); out['rans_block_at_1446_over_cap'] = str(s.check())
    s = z3.Solver(); s.add((BLOCK_WU // c_new) * r > cap); out['rans_block_at_c_new_over_cap'] = str(s.check())
    s = z3.Solver(); s.add((BLOCK_WU // (c_new - 1)) * r > cap); out['rans_block_at_c_new_minus_1_over_cap'] = str(s.check())
    s = z3.Solver(); s.add((BLOCK_WU // C_STOCK) * z3.RealVal(1) > cap); out['stock_block_at_1446_over_cap'] = str(s.check())
    n, C, x = z3.Reals('n C x')
    s = z3.Solver()
    s.add(n >= 0, C > 0, x >= 1, n * C <= BLOCK_WU, 6 * H_STOCK * C >= 5 * BLOCK_WU * x, n * x > cap)
    out['lemma_charge_scaled_by_rho_over_cap'] = str(s.check())
    return out


def charged(bytes_, floor):
    return max(bytes_, floor)


def main():
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    log('import Turn 1545 codec unmodified')
    mod = load_target()
    freq, base = mod.model()
    assert BLOCK_WU // 1446 == 2766 and 2766 <= CAP < BLOCK_WU // 1445
    with tempfile.TemporaryDirectory() as tmpd, oqs.Signature(mod.ALGORITHM) as verifier:
        tmp = Path(tmpd)
        reader = mod.compile_reader(tmp, freq, base)
        bench = compile_bench(mod, tmp, freq, base)
        log(f'{KEYS} independent Falcon-padded-512 keys')
        rows = fixtures(mod, freq, base, reader, verifier)
        log('F1 multi-form check')
        f1 = multiform(mod, reader, verifier, rows)
        sweeps = {}
        for name, idx, mode in (('rans_0', 0, 'rans'), ('rans_1', 1, 'rans'), ('trim_0', 2, 'trim')):
            pk, msg, sig, b = rows[idx]
            log(f'F1 byte-exhaustive sweep {name} ({len(b[mode])} B)')
            sweeps[name] = sweep(reader, verifier, pk, msg, sig, b[mode])
        log('F2 timing on pinned core')
        ver_ns = time_verify(verifier, rows)
        rans_med, rans_max = time_decode(bench, rows, 'rans')
        trim_med, trim_max = time_decode(bench, rows, 'trim')
        py_ratio = time_python_path(reader, verifier, rows)
        sizes = {m: statistics.mean(len(b[m]) for *_, b in rows) for m in ('stock', 'trim', 'rans')}
        fu = {m: statistics.mean(len(mod.first_use_witness(pk, b[m])) for pk, _, _, b in rows) for m in sizes}
        kr = {m: statistics.mean(len(mod.compact_size(len(b[m]))) + len(b[m]) for *_, b in rows) for m in sizes}

    rho_rans = Fraction(round(ver_ns + rans_max), round(ver_ns))
    rho_trim = Fraction(round(ver_ns + trim_max), round(ver_ns))
    c_rans = min_safe_charge(rho_rans)
    c_trim = min_safe_charge(rho_trim)
    c_formula = math.ceil(Fraction(5 * BLOCK_WU) * rho_rans / (6 * H_STOCK))
    assert c_rans <= c_formula
    floors = {'stock': C_STOCK, 'trim': c_trim, 'rans': c_rans}
    econ = {}
    for label, wit in (('first_use', fu), ('key_reference', kr)):
        ch = {m: charged(wit[m], floors[m]) for m in wit}
        econ[label] = {'witness_B': {m: round(wit[m], 2) for m in wit},
                       'charged_WU': {m: round(ch[m], 2) for m in ch},
                       'rans_minus_stock_WU': round(ch['rans'] - ch['stock'], 2),
                       'trim_minus_stock_WU': round(ch['trim'] - ch['stock'], 2)}
    z = z3_checks(rho_rans, c_rans)
    z_expected = {'rans_block_at_1446_over_cap': 'sat', 'rans_block_at_c_new_over_cap': 'unsat',
                  'rans_block_at_c_new_minus_1_over_cap': 'sat', 'stock_block_at_1446_over_cap': 'unsat',
                  'lemma_charge_scaled_by_rho_over_cap': 'unsat'}

    # Integrity gates (the audit ran as designed).
    assert f1['all_three_forms_decode_and_verify'] == KEYS, f1
    assert f1['distinct_witness_digests'] == 3 * KEYS
    for s in sweeps.values():
        assert s['tested'] == 255 * s['blob_B']
        assert s['tested'] == s['decode_reject'] + s['verify_reject'] + s['decodes_to_original'] + s['verify_accepted'] + s['raised']
    assert float(rho_rans) > float(CAP / (BLOCK_WU // C_STOCK)), 'decode overhead below cap threshold'
    assert z == z_expected, z

    injective = all(s['decodes_to_original'] == 0 and s['verify_accepted'] == 0 for s in sweeps.values())
    out = {
        'status': 'PASS',
        'target': 'Turn 1545 falcon_signature_coefficient_wire.py (stock / trim / rANS Falcon-padded-512 codec)',
        'pinned_cpu': core, 'liboqs': oqs.oqs_version(), 'z3_version': z3.get_version_string(),
        'f1_multiform': f1,
        'f1_byte_sweeps': sweeps,
        'f1_single_form_injective': injective,
        'f2_timing_ns': {'stock_verify_median': round(ver_ns, 1),
                         'rans_native_decode_median': round(rans_med, 1), 'rans_native_decode_max': round(rans_max, 1),
                         'trim_native_decode_median': round(trim_med, 1), 'trim_native_decode_max': round(trim_max, 1)},
        'f2_rho': {'rans_native_max': round(float(rho_rans), 4), 'trim_native_max': round(float(rho_trim), 4),
                   'rans_python_path_paired_median': round(py_ratio, 4),
                   'turn1545_published_n1024': round(T1545['n1024_rans_ns'] / T1545['n1024_stock_ns'], 4),
                   'turn1545_published_n16': round(T1545['n16_rans_ns'] / T1545['n16_stock_ns'], 4),
                   'cap_break_threshold': round(float(CAP / (BLOCK_WU // C_STOCK)), 6)},
        'f2_block': {'rans_block_at_1446_stock_eq': round(float((BLOCK_WU // C_STOCK) * rho_rans), 1),
                     'cap_stock_eq': float(CAP), 'min_safe_charge_rans_WU': c_rans,
                     'formula_charge_rans_WU': c_formula, 'min_safe_charge_trim_WU': c_trim},
        'f2_mean_signature_B': {m: round(v, 2) for m, v in sizes.items()},
        'f2_economics_charged_max_bytes_floor': econ,
        'z3': z, 'z3_expected': z_expected,
        'erratum_R6_28_2': ('0 B: a registered row admits exactly one wire encoding per signature; any codec is a '
                            'separate row whose type is bound into the committed key (tapleaf key type), so a third '
                            'party cannot transcode; the row must pass the R6.28.1 byte gate on the encoded form, and '
                            'rho includes decode time.'),
        'severity': 'blocking for any future Falcon codec row; non-blocking for v0.8 (codec unregistered, adopted rows unchanged)',
        'verdict': ('FN-1545-F1 CONFIRMED (3 third-party-transcodable forms per signature); '
                    f'FN-1545-F2 CONFIRMED (rho {float(rho_rans):.3f} needs {c_rans} WU vs 1446)'),
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print(f"PASS: {out['verdict']}; single-form injective={injective}; "
          f"key-reference rans-stock {econ['key_reference']['rans_minus_stock_WU']} WU, "
          f"first-use rans-stock {econ['first_use']['rans_minus_stock_WU']} WU")


if __name__ == '__main__':
    main()

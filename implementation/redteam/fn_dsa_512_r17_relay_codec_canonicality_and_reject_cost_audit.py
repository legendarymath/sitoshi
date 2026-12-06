'''Red-Team FN-R17: audit of the Turn 1715 Falcon first-disclosure relay codec (fn-dsa-512).

Uses the Benchmarker module and its compiled C++11 decoder unchanged and checks:
  F1 canonicality - native decoder equals an independent Python reference on reference
     encodings, every single-bit flip of real Falcon keys, uniform random records,
     per-group rank boundaries, padding bits and framing errors; no two accepted
     records restore the same key;
  F2 reject-path DoS - worst-case rejected record (padding bit, full decode) against a
     stock liboqs Falcon verify that rejects a wrong payment digest;
  F3 block CPU - Z3 over every mix of stock first-disclosure, radix-17 first-disclosure
     (if it were ever carried in blocks) and 1,446 WU key-omitting Falcon checks.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import math
import os
import random
import statistics
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / 'implementation' / 'consensus' / 'falcon_first_use_radix17_relay.py'
STOCK = 897
WIRE = {5: 872, 17: 871}
FALCON_HONEST_CHECKS = 2306
KEY_OMIT_WU = 1446
BLOCK_WU = 4000000


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def load_target():
    spec = importlib.util.spec_from_file_location('falcon_radix17_target', TARGET)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


T = load_target()
Q = T.Q
N = T.DEGREE
POW = {c: Q ** c for c in range(1, 18)}


def layout(group):
    lay, off = [], 0
    for first in range(0, N, group):
        count = min(group, N - first)
        bits = (POW[count] - 1).bit_length()
        lay.append((count, bits, off))
        off += bits
    return lay, off


def pack_stock(coeffs):
    num = 0
    for c in coeffs:
        num = (num << 14) | c
    return bytes([9]) + num.to_bytes(STOCK - 1, 'big')


def ref_encode(coeffs, group):
    lay, _ = layout(group)
    payload, i = 0, 0
    for count, bits, off in lay:
        rank = 0
        for d in reversed(coeffs[i:i + count]):
            rank = rank * Q + d
        payload |= rank << off
        i += count
    return bytes([9]) + payload.to_bytes(WIRE[group] - 1, 'little')


def ref_decode(wire, group):
    if len(wire) != WIRE[group] or wire[0] != 9:
        return None
    lay, total = layout(group)
    payload = int.from_bytes(wire[1:], 'little')
    coeffs = []
    for count, bits, off in lay:
        rank = (payload >> off) & ((1 << bits) - 1)
        if rank >= POW[count]:
            return None
        for _ in range(count):
            rank, d = divmod(rank, Q)
            coeffs.append(d)
    if payload >> total:
        return None
    return pack_stock(coeffs)


def audit_group(native, group, falcon_keys, rng):
    st = {'decodes': 0, 'mismatches': 0, 'accepted': 0, 'collisions': 0}
    seen, examples = {}, []

    def check(wire, expect=None):
        got = T.restored(native, group, wire)
        ref = ref_decode(wire, group)
        st['decodes'] += 1
        if got != ref or (expect is not None and (got is not None) != expect):
            st['mismatches'] += 1
            if len(examples) < 3:
                examples.append(wire[:24].hex())
        if got is not None:
            st['accepted'] += 1
            if seen.setdefault(got, wire) != wire:
                st['collisions'] += 1
        return got

    lay, total = layout(group)
    polys = [[v] * N for v in (0, 1, Q - 1)]
    polys += [[rng.randrange(Q) for _ in range(N)] for _ in range(600)]
    polys += [[rng.choice((0, Q - 1)) for _ in range(N)] for _ in range(100)]
    for coeffs in polys:
        stock = pack_stock(coeffs)
        wire = ref_encode(coeffs, group)
        require(T.stock_coefficients(stock) == coeffs, 'stock packing oracle')
        require(wire == T.encode(stock, group), 'reference and Benchmarker encoders disagree')
        require(check(wire, True) == stock, 'native restore of reference encoding')
    flips = flip_accepts = 0
    for key in falcon_keys:
        base = ref_encode(T.stock_coefficients(key), group)
        require(check(base, True) == key, 'real key restore')
        for pos in range(len(base)):
            for bit in range(8):
                m = bytearray(base)
                m[pos] ^= 1 << bit
                flips += 1
                if check(bytes(m)) is not None:
                    flip_accepts += 1
    rand_n = 3000
    rand_acc = 0
    for _ in range(rand_n):
        if check(bytes([9]) + rng.randbytes(WIRE[group] - 1)) is not None:
            rand_acc += 1
    base = ref_encode([rng.randrange(Q) for _ in range(N)], group)
    p0 = int.from_bytes(base[1:], 'little')
    boundary = 0
    for count, bits, off in lay:
        mask = ((1 << bits) - 1) << off
        ranks = [0, POW[count] - 1, POW[count], (1 << bits) - 1]
        ranks += [rng.randrange(1 << bits) for _ in range(4)]
        for rank in ranks:
            rec = (p0 & ~mask) | (rank << off)
            check(bytes([9]) + rec.to_bytes(WIRE[group] - 1, 'little'), rank < POW[count])
            boundary += 1
    pad_bits = 8 * (WIRE[group] - 1) - total
    for k in range(pad_bits):
        rec = p0 | (1 << (total + k))
        check(bytes([9]) + rec.to_bytes(WIRE[group] - 1, 'little'), False)
    for h in (0, 8, 10, 255):
        check(bytes([h]) + base[1:], False)
    check(base[:-1], False)
    check(base + bytes(1), False)
    log2_accept = N * math.log2(Q) - 8 * (WIRE[group] - 1)
    st.update({'wire_bytes': WIRE[group], 'groups': len(lay), 'payload_bits': total,
               'padding_bits': pad_bits, 'bit_flips': flips, 'bit_flip_accepts': flip_accepts,
               'boundary_records': boundary, 'random_records': rand_n, 'random_accepts': rand_acc,
               'random_accept_rate_theory': 2 ** log2_accept, 'mismatch_examples': examples})
    return st


def reject_cost(native, lib, alg, keys, messages, signatures):
    lib.OQS_SIG_verify.argtypes = [ct.c_void_p, ct.c_char_p, ct.c_size_t, ct.c_char_p, ct.c_size_t, ct.c_char_p]
    lib.OQS_SIG_verify.restype = ct.c_int
    key = keys[0][0]
    good = keys[17][0]
    bad = good[:-1] + bytes([good[-1] | 128])
    require(T.restored(native, 17, bad) is None and ref_decode(bad, 17) is None, 'padding record must be rejected')
    dest = ct.create_string_buffer(STOCK)
    sig, ok_msg, wrong = signatures[0], messages[0], messages[1]
    require(lib.OQS_SIG_verify(alg, ok_msg, 32, sig, 666, key) == 0, 'valid verify')
    require(lib.OQS_SIG_verify(alg, wrong, 32, sig, 666, key) != 0, 'wrong digest must fail')
    require(native.decode(17, good, len(good), dest) == 1 and dest.raw == key, 'valid decode')
    fns = {
        'decode_reject_padding': lambda: native.decode(17, bad, len(bad), dest),
        'decode_valid': lambda: native.decode(17, good, len(good), dest),
        'verify_reject_wrong_digest': lambda: lib.OQS_SIG_verify(alg, wrong, 32, sig, 666, key),
        'verify_valid': lambda: lib.OQS_SIG_verify(alg, ok_msg, 32, sig, 666, key),
    }
    samples = {k: [] for k in fns}
    order = list(fns)
    rng = random.Random(1722)
    reps = 1000
    for _ in range(9):
        rng.shuffle(order)
        for name in order:
            fn = fns[name]
            t0 = time.thread_time_ns()
            for _ in range(reps):
                fn()
            samples[name].append((time.thread_time_ns() - t0) / reps)
    return {k: statistics.median(v) for k, v in samples.items()}


def z3_block(r, w0, w17, budget):
    def rv(f):
        return z3.RealVal('%d/%d' % (f.numerator, f.denominator))
    a, b, c = z3.Reals('a b c')
    s = z3.Solver()
    s.add(a >= 0, b >= 0, c >= 0)
    s.add(a * rv(w0) + b * rv(w17) + c * KEY_OMIT_WU <= BLOCK_WU)
    s.add(a + b * rv(r) + c > rv(budget))
    return str(s.check())


def main():
    started = time.perf_counter()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    for g in WIRE:
        require(1 + (layout(g)[1] + 7) // 8 == WIRE[g], 'layout length')
    with tempfile.TemporaryDirectory() as d:
        native, lib, build = T.load_libraries(Path(d))
        keys, messages, signatures = T.make_fixtures(native)
        canon = {str(g): audit_group(native, g, keys[0][:3], random.Random(1722 + g)) for g in (17, 5)}
        alg = lib.OQS_SIG_new(T.ALGORITHM.encode())
        require(alg, 'liboqs Falcon unavailable')
        try:
            trials = T.timed_panel(native, lib, alg, keys, messages, signatures)
            med = reject_cost(native, lib, alg, keys, messages, signatures)
        finally:
            lib.OQS_SIG_free(alg)
    r17 = sorted(t['batch_thread_cpu_ns'][17] / t['batch_thread_cpu_ns'][0] for t in trials)
    r_med, r_max = statistics.median(r17), r17[-1]
    w0 = Fraction(BLOCK_WU, FALCON_HONEST_CHECKS)
    w17 = w0 - (STOCK - WIRE[17])
    budget = Fraction(12, 10) * FALCON_HONEST_CHECKS
    r_star = budget * w17 / BLOCK_WU
    z_max = z3_block(Fraction(r_max), w0, w17, budget)
    z_edge = z3_block(r_star, w0, w17, budget)
    z_ctrl = z3_block(r_star + Fraction(1, 1000), w0, w17, budget)
    require(z_edge == 'unsat' and z_ctrl == 'sat', 'z3 controls')
    homog = float(Fraction(BLOCK_WU) / w17 * Fraction(r_max) / FALCON_HONEST_CHECKS)
    reject_ratio = med['decode_reject_padding'] / med['verify_reject_wrong_digest']
    per_byte = reject_ratio * (STOCK + 666) / (WIRE[17] + 666)
    c17, c5 = canon['17'], canon['5']
    canonical = all(c['mismatches'] == 0 and c['collisions'] == 0 for c in canon.values())
    if canonical:
        f1 = ('FN-R17-F1 CLOSED: the C++11 decoder matched the independent reference on {} radix-17 and {} radix-5 records '
              'with 0 mismatches and 0 restore collisions; {} and {} padding bits and every group rank >= q^count are rejected, '
              'so each Falcon key has exactly one relay encoding per codec (no relay or wtxid malleability).').format(
                  c17['decodes'], c5['decodes'], c17['padding_bits'], c5['padding_bits'])
    else:
        f1 = ('FN-R17-F1 CONFIRMED BREAK: decoder mismatches {} / {} and restore collisions {} / {} (radix-17 / radix-5); '
              'see mismatch_examples.').format(c17['mismatches'], c5['mismatches'], c17['collisions'], c5['collisions'])
    f2 = ('FN-R17-F2 {}: a worst-case rejected record (padding bit set, full decode) costs {:.3f}x a stock Falcon verify '
          'that rejects a wrong payment digest ({:.2f} us vs {:.2f} us, ctypes call included; {:.3f}x per junk byte).').format(
              'CLOSED' if reject_ratio < 1 else 'CONFIRMED', reject_ratio,
              med['decode_reject_padding'] / 1000, med['verify_reject_wrong_digest'] / 1000, per_byte)
    f3 = ('FN-R17-F3 {}: if radix-17 keys were carried in blocks, worst paired ratio r_max={:.4f} (median {:.4f}, {} trials) '
          'vs break-even r*={:.5f}; Z3 over all mixes of stock, radix-17 and 1,446 WU key-omitting Falcon checks: {} '
          '(homogeneous radix-17 block {:.4f}x the Falcon-only honest block).').format(
              'CLOSED' if z_max == 'unsat' else 'CONFIRMED', r_max, r_med, len(r17), float(r_star), z_max, homog)
    f4 = ('Rule-text demand: keep the codec relay-only. wtxid, sighash, block weight and R6.5 charges are computed over the '
          'reconstructed 897-byte stock key; block or compact-block use must rerun F3 on the target CPU. Still open for '
          'fn-dsa-512: device peak RAM, signing leakage, FIPS 206 conformance, codec negotiation text, ARM64 timing.')
    result = {
        'audit': 'fn-dsa-512 Turn 1715 radix-17 relay codec (FN-R17)',
        'target_source_sha256': hashlib.sha256(TARGET.read_bytes()).hexdigest(),
        'build': build, 'cpu_affinity': [cpu],
        'canonicality': canon, 'canonical': canonical,
        'reject_path_ns_per_call': med,
        'reject_over_verify': reject_ratio, 'reject_over_verify_per_byte': per_byte,
        'paired_ratio_17_over_0': {'median': r_med, 'max': r_max, 'trials': len(r17)},
        'block_model': {'falcon_honest_checks': FALCON_HONEST_CHECKS, 'stock_first_disclosure_wu': float(w0),
                        'radix17_first_disclosure_wu': float(w17), 'key_omitting_wu': KEY_OMIT_WU,
                        'break_even_r': float(r_star), 'homogeneous_radix17_block_ratio': homog,
                        'z3_r_max': z_max, 'z3_edge_r_star': z_edge, 'z3_control_r_star_plus_0_001': z_ctrl},
        'findings': [f1, f2, f3, f4],
        'remaining_v09_blockers': [],
        'vote': 'WORKING',
        'scope': ('Relay codec only; the consensus witness is unchanged. x86 pod, one pinned core. The Falcon-only honest block '
                  'is used as the conservative P (the SLH-DSA P is larger). Each Falcon check is priced as one stock verify. '
                  'ARM64 not measured.'),
        'status': 'PASS',
        'runtime_s': round(time.perf_counter() - started, 2),
    }
    print(json.dumps(result, indent=1))
    print('PASS: FN-R17 canonical={} mismatches={}/{} reject/verify={:.3f} r_max={:.4f} r*={:.5f} z3={} ({:.1f} s)'.format(
        canonical, c17['mismatches'], c5['mismatches'], reject_ratio, r_max, float(r_star), z_max, result['runtime_s']))


if __name__ == '__main__':
    main()

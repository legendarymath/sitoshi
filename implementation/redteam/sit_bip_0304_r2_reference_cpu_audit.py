#!/usr/bin/env python3
'''Red-Team audit: what a SIT-BIP-0304 R2 0xc4 key reference really costs.

R2 (FE-1.4.5) charges every 0xc4 reference max(weight, 1,446 WU), the R6.8 Falcon
floor, arguing that an evaluation-domain check is a subset of a stock Falcon
verify (r_ref <= 1). R2's own Z3 control shows r_ref = 1.001 already breaks the
1.2x block budget, and FE-1.4.4 only says nodes *may* verify in the evaluation
domain. The only native reference path in the repository (Turn 1089,
implementation/consensus/falcon_fe1_reference_key_cache.py) instead rebuilds the
897-byte key from E (inverse NTT + 14-bit packing) and then calls stock verify.

This audit compiles Turn 1089's unmodified NATIVE source plus two timing loops and
measures:
  1. c = materialize(E) / stock verify, paired, inside native loops;
  2. end to end through T1089 check_tx: 0xc4 vs 0xc2 references, uncached,
     cached (fan-out 32) and one reference per disclosure (cached);
  3. the Z3-optimal worst-case block CPU under the R2 charge, uncached and
     cached, and the smallest flat 0xc4 reference charge restoring 1.2x;
  4. a differential: T1089's table keeps the first of two identical 0xc4
     disclosures (std::map::emplace), while FE-1.4.2 and the Turn 1085 typed
     model reject the transaction.
Scope: one pinned x86-64 core, stock liboqs verify, fixture digests. The
evaluation-domain native verifier R2 relies on does not exist yet and is not
timed here.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import math
import os
import platform
import statistics
import subprocess
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
T1089 = ROOT / 'implementation' / 'consensus' / 'falcon_fe1_reference_key_cache.py'
T1085 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_fe1_reference_namespace_audit.py'
R621 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_21_fd1_falcon_key_frame.py'
R2 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r2_typed_reference_namespace.py'
SCHEME = 'Falcon-padded-512'
C2, C4 = 0xc2, 0xc4
KEYS, REFS, PASSES, ITERS = 8, 32, 15, 200
W_FE_MIN = 1483             # FE-1 minimum legal input weight (Turn 1080 R1, R2)
R_FE = F(9632, 10000)       # max adversarial FE-1 disclosure CPU ratio, three R1-F runs (Turn 1081)
FE1_HONEST_SAVING_WU = 259  # Turn 1075 / 1081 median FE-1 saving vs FD-1

BENCH = '''
#include <time.h>
namespace {
uint64_t now_ns() {
    timespec ts;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts);
    return uint64_t(ts.tv_sec) * 1000000000ull + uint64_t(ts.tv_nsec);
}
}
extern "C" {
uint64_t bench_materialize(const Byte* values, Byte* out, int iters) {
    int ok = 0;
    const uint64_t start = now_ns();
    for (int i = 0; i < iters; ++i) {
        ok += restore_key(values, 1024, out);
        asm volatile("" ::: "memory");
    }
    const uint64_t end = now_ns();
    return ok == iters ? end - start : 0;
}
uint64_t bench_verify(const void* scheme, Verify verify, const Byte* msg, const Byte* sig,
                      const Byte* pk, int iters) {
    int bad = 0;
    const uint64_t start = now_ns();
    for (int i = 0; i < iters; ++i) {
        bad |= verify(scheme, msg, 32, sig, 666, pk);
        asm volatile("" ::: "memory");
    }
    const uint64_t end = now_ns();
    return bad == 0 ? end - start : 0;
}
}
'''


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def const(src, name):
    for line in src.splitlines():
        if '=' in line and line.split('=')[0].strip() == name:
            return int(line.split('=')[1].split('#')[0].strip())
    raise SystemExit('FAIL: constant ' + name)


def qr(fr):
    fr = F(fr)
    return z3.Q(fr.numerator, fr.denominator)


def build(m, directory):
    src = Path(directory) / 'redteam_reference_cpu.cpp'
    so = src.with_suffix('.so')
    src.write_text(m.NATIVE + BENCH)
    subprocess.run(['g++', '-std=c++11', '-O3', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
    lib = ct.CDLL(str(so))
    lib.check_tx.argtypes = [ct.c_void_p, ct.c_void_p, ct.POINTER(m.Event), ct.c_size_t,
                             ct.c_int, ct.POINTER(ct.c_size_t)]
    lib.check_tx.restype = ct.c_size_t
    lib.restore_key.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_void_p]
    lib.restore_key.restype = ct.c_int
    lib.bench_materialize.argtypes = [ct.c_char_p, ct.c_void_p, ct.c_int]
    lib.bench_materialize.restype = ct.c_uint64
    lib.bench_verify.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_char_p, ct.c_char_p, ct.c_char_p, ct.c_int]
    lib.bench_verify.restype = ct.c_uint64
    return lib


def experiment(m, rt, lib, scheme, verify):
    keys = []
    with oqs.Signature(SCHEME) as checker:
        for k in range(KEYS):
            with oqs.Signature(SCHEME) as s:
                pk = s.generate_keypair()
                msgs = [hashlib.sha256(b'SIT-BIP-0304 R2 red-team reference CPU ' + bytes([k, j])).digest()
                        for j in range(REFS)]
                sigs = [s.sign(x) for x in msgs]
            require(len(pk) == 897 and pk[0] == 9, 'Falcon key framing')
            for x, sg in zip(msgs, sigs):
                require(len(sg) == 666 and checker.verify(x, sg, pk), 'stock fixture')
            E = m.evaluations(pk)
            out = ct.create_string_buffer(897)
            require(lib.restore_key(E, len(E), out) == 1 and out.raw == pk,
                    'T1089 inverse transform restores the stock key')
            keys.append({'pk': pk, 'E': E, 'msgs': msgs, 'sigs': sigs,
                         'id2': hashlib.sha256(b'RT opaque c2 id' + bytes([k])).digest(),
                         'id4': hashlib.sha256(b'RT opaque c4 id' + bytes([k])).digest()})

    def disc(k, leaf):
        key = keys[k]
        body = key['pk'] if leaf == C2 else key['E']
        return m.Event(0, leaf, key['id2'] if leaf == C2 else key['id4'], body, None, len(body))

    def ref(k, leaf, j):
        key = keys[k]
        return m.Event(1, leaf, key['id2'] if leaf == C2 else key['id4'], key['sigs'][j], key['msgs'][j], 666)

    def arr(evs):
        return (m.Event * len(evs))(*evs)

    def run(tx, cache):
        conv = ct.c_size_t()
        st = time.thread_time_ns()
        stop = lib.check_tx(scheme, verify, tx, len(tx), int(cache), ct.byref(conv))
        el = time.thread_time_ns() - st
        return stop, conv.value, el

    fan_c2 = [arr([disc(k, C2)] + [ref(k, C2, j) for j in range(REFS)]) for k in range(KEYS)]
    fan_c4 = [arr([disc(k, C4)] + [ref(k, C4, j) for j in range(REFS)]) for k in range(KEYS)]
    pair_c2 = arr([e for k in range(KEYS) for e in (disc(k, C2), ref(k, C2, 0))])
    pair_c4 = arr([e for k in range(KEYS) for e in (disc(k, C4), ref(k, C4, 0))])

    for k in range(KEYS):
        for cache in (0, 1):
            require(run(fan_c2[k], cache)[:2] == (REFS + 1, 0), 'c2 fan-out control')
            require(run(fan_c4[k], cache)[:2] == (REFS + 1, 1 if cache else REFS), 'c4 fan-out conversions')
    for cache in (0, 1):
        require(run(pair_c2, cache)[:2] == (2 * KEYS, 0), 'c2 pair control')
        require(run(pair_c4, cache)[:2] == (2 * KEYS, KEYS),
                'c4 pairs: one conversion per referenced disclosure even with the cache')

    outbuf = ct.create_string_buffer(897)
    mat_ns, ver_ns, c_samples = [], [], []
    e2e = {'c4_uncached_over_c2_fanout32': [], 'c4_cached_over_c2_fanout32': [],
           'c4_over_c2_one_ref_per_disclosure_cached': []}
    for p in range(-1, PASSES):
        for k in range(KEYS):
            key = keys[k]
            j = (p + 1) % REFS
            flip = (p + k) % 2 == 1
            vals = {}
            for which in (('ver', 'mat') if flip else ('mat', 'ver')):
                if which == 'mat':
                    vals[which] = lib.bench_materialize(key['E'], outbuf, ITERS)
                else:
                    vals[which] = lib.bench_verify(scheme, verify, key['msgs'][j], key['sigs'][j], key['pk'], ITERS)
            require(vals['mat'] > 0 and vals['ver'] > 0, 'native micro-benchmark failure')
            times = {}
            for arm in (('c4u', 'c4c', 'c2') if flip else ('c2', 'c4u', 'c4c')):
                if arm == 'c2':
                    times[arm] = run(fan_c2[k], 0)[2]
                elif arm == 'c4u':
                    times[arm] = run(fan_c4[k], 0)[2]
                else:
                    times[arm] = run(fan_c4[k], 1)[2]
            if p >= 0:
                require(all(v > 0 for v in times.values()), 'thread CPU timer')
                mat_ns.append(vals['mat'] / ITERS)
                ver_ns.append(vals['ver'] / ITERS)
                c_samples.append(vals['mat'] / vals['ver'])
                e2e['c4_uncached_over_c2_fanout32'].append(times['c4u'] / times['c2'])
                e2e['c4_cached_over_c2_fanout32'].append(times['c4c'] / times['c2'])
        if p % 2 == 0:
            tp2, tp4 = run(pair_c2, 1)[2], run(pair_c4, 1)[2]
        else:
            tp4, tp2 = run(pair_c4, 1)[2], run(pair_c2, 1)[2]
        if p >= 0:
            require(tp2 > 0 and tp4 > 0, 'pair timer')
            e2e['c4_over_c2_one_ref_per_disclosure_cached'].append(tp4 / tp2)

    # Differential: repeated 0xc4 disclosure of one key in one transaction.
    dup = arr([disc(0, C4), disc(0, C4), ref(0, C4, 2)])
    native_dup = [run(dup, cache)[0] for cache in (0, 1)]
    k0 = keys[0]
    Et = tuple(rt.t.evals(rt.t.key_from_pk(k0['pk'])))
    KE = rt.t.eval_commitment(list(Et))
    ops = [rt.build_op(k0['pk'], k0['msgs'][j], k0['sigs'][j], Et) for j in (0, 1)]
    for j in (0, 1):
        require(rt.fe1(KE, k0['msgs'][j], k0['sigs'][j], ops[j]) == Et, 'FE-1 operand opens K_E')

    def item(kind, j, payload):
        return {'name': kind + str(j), 'ver': C4, 'kind': kind, 'commit': KE, 'payload': payload,
                'sig': k0['sigs'][j], 'm': k0['msgs'][j]}

    model_dup = rt.validate((item('disc', 0, ops[0]), item('disc', 1, ops[1]), item('ref', 2, None)), 'typed')
    model_ok = rt.validate((item('disc', 0, ops[0]), item('ref', 2, None)), 'typed')
    require(model_ok[0] == 'accept', 'typed model accepts the honest disclosure + reference')
    require(tuple(model_dup) == ('reject', 1, 'redundant_disclosure'), 'typed model rejects the repeat')
    r2_src = R2.read_text() if R2.exists() else ''
    differential = {
        't1089_check_tx_result_uncached_cached': native_dup,
        't1089_accepts_repeat': native_dup == [3, 3],
        'typed_model_t1085': list(model_dup),
        'r2_text_has_fe_1_4_2_redundancy_rule': 'redundant_disclosure' in r2_src,
    }
    med = statistics.median
    return {
        'c_samples': c_samples,
        'materialize_ns_median': med(mat_ns),
        'stock_verify_ns_median': med(ver_ns),
        'c_median': med(c_samples),
        'c_max': max(c_samples),
        'e2e_median': {k: round(med(v), 4) for k, v in e2e.items()},
        'e2e_max': {k: round(max(v), 4) for k, v in e2e.items()},
        'differential': differential,
    }


def worst(ref_charge, cached, r_fd1, c, FLOOR, FD1, BLOCK):
    o = z3.Optimize()
    a, b, c2, d, mc = z3.Ints('a b c2 d mc')
    o.add(a >= 0, b >= 0, c2 >= 0, d >= 0, mc >= 0,
          FD1 * a + W_FE_MIN * b + FLOOR * c2 + ref_charge * d <= BLOCK,
          z3.Implies(d > 0, b > 0))
    if cached:
        o.add(mc <= b, mc <= d)   # one conversion per referenced FE-1 slot
    else:
        o.add(mc == d)            # one conversion per reference
    cpu = (z3.ToReal(a) * qr(r_fd1) + z3.ToReal(b) * qr(R_FE) + z3.ToReal(c2) + z3.ToReal(d)
           + z3.ToReal(mc) * qr(c))
    o.maximize(cpu)
    require(o.check() == z3.sat, 'optimizer')
    mdl = o.model()
    v = mdl.eval(cpu)
    val = F(v.numerator_as_long(), v.denominator_as_long())
    return val, {str(x): mdl[x].as_long() for x in (a, b, c2, d, mc)}


def main():
    t0 = time.time()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    m = load(T1089, 't1089_reference_cache')
    rt = load(T1085, 't1085_model')
    src = R621.read_text()
    FLOOR, H, BLOCK = const(src, 'FLOOR_WU'), const(src, 'H_FALCON'), const(src, 'BLOCK_WU')
    budget = F(12, 10) * H
    K = F(BLOCK) / budget
    require(math.ceil(K) == FLOOR == 1446, 'R6.5 Falcon floor')
    FD1 = rt.t.FD1_INPUT_WU
    require(FD1 == 1780, 'FD-1 input weight')
    if rt.t.T1032_DATA.exists():
        d = json.loads(rt.t.T1032_DATA.read_text())['profiles']
        base = F(d['standard']['median_cpu_ns_per_payment'])
        extra = F(d['radix_stream32']['median_paired_extra_cpu_ns_per_payment'])
    else:
        base, extra = F(37813.6328125), F(1570.4453125)
    r_fd1 = (base + extra) / base

    stock = m.stock_library()
    scheme = stock.OQS_SIG_new(SCHEME.encode())
    require(scheme, 'Falcon-padded-512 disabled')
    verify = ct.cast(stock.OQS_SIG_verify, ct.c_void_p)
    try:
        with tempfile.TemporaryDirectory() as directory:
            lib = build(m, directory)
            res = experiment(m, rt, lib, scheme, verify)
    finally:
        stock.OQS_SIG_free(scheme)

    c_med = F(res['c_median']).limit_denominator(10 ** 6)
    c_max = F(res['c_max']).limit_denominator(10 ** 6)
    fix = math.ceil((1 + c_max) * K)
    zres = {}
    for name, charge, cached, cc in (('r2_floor_uncached', FLOOR, False, c_med),
                                     ('r2_floor_cached', FLOOR, True, c_med),
                                     ('fix_uncached', fix, False, c_max),
                                     ('fix_cached', fix, True, c_max)):
        val, mdl = worst(charge, cached, r_fd1, cc, FLOOR, FD1, BLOCK)
        zres[name] = {'ref_charge_wu': charge, 'c_used': round(float(cc), 4),
                      'max_cpu_stock_checks': round(float(val), 2),
                      'ratio_vs_honest': round(float(val / H), 4),
                      'over_1p2x': val > budget, 'argmax': mdl}
    # closed-form lower bounds the optimizer must meet or beat
    n_unc = (BLOCK - W_FE_MIN) // FLOOR
    lb_unc = R_FE + n_unc * (1 + c_med)
    n_pair = BLOCK // (W_FE_MIN + FLOOR)
    lb_cached = n_pair * (R_FE + 1 + c_med)
    require(zres['r2_floor_uncached']['max_cpu_stock_checks'] >= round(float(lb_unc), 2) - 0.01, 'z3 vs closed form (uncached)')
    require(zres['r2_floor_cached']['max_cpu_stock_checks'] >= round(float(lb_cached), 2) - 0.01, 'z3 vs closed form (cached)')
    require(not zres['fix_uncached']['over_1p2x'] and not zres['fix_cached']['over_1p2x'],
            'flat fix charge must restore the 1.2x bound')

    extra_wu = fix - FLOOR
    fe1_honest = FD1 - FE1_HONEST_SAVING_WU
    econ = {
        'fix_charge_wu': fix,
        'extra_wu_per_reference': extra_wu,
        'fe1_disclosure_plus_1_ref_minus_fd1_plus_1_ref_wu': fe1_honest + fix - (FD1 + FLOOR),
        'max_refs_per_key_where_fe1_still_wins': (FE1_HONEST_SAVING_WU - 1) // extra_wu if extra_wu > 0 else None,
    }
    violated = zres['r2_floor_uncached']['over_1p2x'] or zres['r2_floor_cached']['over_1p2x']
    blockers = {}
    if violated:
        blockers['B4'] = ('R2 FE-1.4.5 charges 0xc4 references 1,446 WU, but the only native reference path (T1089) '
                          'rebuilds the key: measured r_ref = 1 + c exceeds 1, so the 1.2x bound fails '
                          '(uncached and cached ratios above).')
        blockers['B6'] = ('Close B4 either with a native evaluation-domain reference verifier whose worst measured '
                          'r_ref <= 1 against stock verify on honest and adversarial signatures, made the reference '
                          'implementation; or with a flat 0xc4 reference charge of ceil((1+c_max)K) = %d WU, which '
                          'removes FE-1\'s saving for any key referenced at least once.' % fix)
    if res['differential']['t1089_accepts_repeat']:
        blockers['B5'] = ('T1089 check_tx keeps the first of two identical (0xc4, K_E) disclosures (map::emplace); '
                          'FE-1.4.2 and the T1085 typed model reject the transaction. The native reference path '
                          'must reject redundancy before it can serve as the B3 differential target.')
    out = {
        'status': 'PASS',
        'audit': 'SIT-BIP-0304 R2 0xc4 reference CPU charge vs the Turn 1089 native reference path',
        'imports': {'t1089_sha256': sha_file(T1089), 't1085_sha256': sha_file(T1085),
                    'r621_sha256': sha_file(R621), 'r2_sha256': sha_file(R2)},
        'constants': {'floor_wu': FLOOR, 'H_falcon': H, 'K_wu_per_stock_check': round(float(K), 4),
                      'budget_checks_1p2x': float(budget), 'fe1_min_input_wu': W_FE_MIN,
                      'fd1_input_wu': FD1, 'r_fe_t1081': float(R_FE), 'r_fd1': round(float(r_fd1), 4)},
        'native': {'materialize_ns_median': round(res['materialize_ns_median'], 1),
                   'stock_verify_ns_median': round(res['stock_verify_ns_median'], 1),
                   'c_median': round(res['c_median'], 4), 'c_max': round(res['c_max'], 4),
                   'samples': len(res['c_samples']), 'iters_per_sample': ITERS},
        't1089_check_tx_paired_ratio_median': res['e2e_median'],
        't1089_check_tx_paired_ratio_max': res['e2e_max'],
        'z3_worst_block': zres,
        'closed_form_lower_bounds': {'uncached_checks': round(float(lb_unc), 2), 'cached_pairs_checks': round(float(lb_cached), 2)},
        'economics_under_flat_fix': econ,
        'differential_repeat_disclosure': res['differential'],
        'verdict': {'r2_floor_holds_on_t1089_path': not violated},
        'blockers': blockers,
        'platform': platform.platform(), 'cpu_affinity': [cpu],
        'scope': ('One pinned core; T1089 NATIVE source compiled unmodified with two native timing loops; stock '
                  'liboqs verify; fixture digests. Disclosure authentication is outside check_tx. The '
                  'evaluation-domain verifier that R2 FE-1.4.4 permits has no native code and is not timed.'),
        'z3_version': z3.get_version_string(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))


if __name__ == '__main__':
    main()

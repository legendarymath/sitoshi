#!/usr/bin/env python3
'''Red-Team R621-F1: SIT-BIP-0002 per-check floors mix two meanings of H.

R6.8.3 freezes C[alg] = ceil(5*4,000,000 / (6*H[alg])) with H = 1024 / 2306 / 496
('honest full-key checks per block', Turn 33). R6.21 (Turn 1330) reads H as CPU
equivalence to ML-DSA-44: H_x = 1024 * t_mldsa / t_x. The two readings disagree.

Anchor A (R6.21: one global CPU budget T_A = 1024 ML-DSA-44 verifies): does the frozen
  floor keep a block of key-omitting reference checks at or below 1.2 * T_A?
Anchor B (R6.8.3 as frozen: H = honest full-key spends that fit by weight): each algorithm
  is bounded only against its own honest block, so the cross-algorithm worst case is the
  slowest algorithm's honest block.
Anchor C (Bitcoin today, BIP-342): 4,000,000 / 50 = 80,000 Schnorr checks per block;
  measured only if a libsecp256k1 binding (coincurve) is importable.

Every ratio is paired and interleaved against ML-DSA-44 in one process on one core.
Python call overhead pulls slow/fast ratios toward 1, so Python ratios understate any
slowdown. Violations use the smallest per-round ratio across native and Python paths.
'''
import ctypes
import ctypes.util
import gc
import hashlib
import json
import math
import os
import re
import statistics
import time
import warnings
from fractions import Fraction

warnings.filterwarnings('ignore')
import oqs  # noqa: E402
import z3  # noqa: E402

BLOCK_WU = 4_000_000
ANCHOR_H = 1024
STRIPPED_WU = 164
WITNESS_FIXED = 71
BIP342_CHECKS = BLOCK_WU // 50
FROZEN = {
    'ML-DSA-44': (1024, 3256),
    'Falcon-padded-512': (2306, 1446),
    'SLH-DSA-SHA2-128s': (496, 6721),
}
T1330_FLOOR = {'Falcon-padded-512': 6585, 'Falcon-512': 6604, 'SLH-DSA-SHA2-128s': 76680,
               'MAYO-1': 7713, 'MAYO-2': 3886, 'SQIsign-smallest': 705291, 'FAEST-128s': 3881983}
WANT = [
    ('ML-DSA-44', [r'ML-DSA-44'], True),
    ('Falcon-padded-512', [r'Falcon-padded-512'], True),
    ('SLH-DSA-SHA2-128s', [r'SLH_DSA_PURE_SHA2_128S', r'SLH-DSA-SHA2-128s', r'SPHINCS[+]-SHA2-128s-simple'], True),
    ('Falcon-512', [r'Falcon-512'], False),
    ('MAYO-1', [r'MAYO[-_]1'], False),
    ('MAYO-2', [r'MAYO[-_]2'], False),
    ('FAEST-128s', [r'FAEST[-_]128S'], False),
]


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def charge(h):
    return math.ceil(Fraction(5 * BLOCK_WU) / (6 * Fraction(h)))


def floor_for_ratio(r, anchor_scale=Fraction(1)):
    # Smallest C with (BLOCK_WU / C) * r <= 1.2 * ANCHOR_H * anchor_scale.
    return math.ceil(Fraction(5 * BLOCK_WU) * r / (6 * ANCHOR_H * anchor_scale))


def frac(x):
    return Fraction(int(round(x * 100000)), 100000)


def pick(mechs, patterns):
    for p in patterns:
        rx = re.compile(p, re.I)
        for m in mechs:
            if rx.fullmatch(m):
                return m
    return None


def native_lib():
    path = None
    for get in (lambda: oqs.oqs.native(), lambda: oqs.oqs._liboqs):
        try:
            h = get()
            if h is not None and getattr(h, '_name', None):
                path = h._name
                break
        except Exception:
            pass
    if path is None:
        path = ctypes.util.find_library('oqs')
    if not path:
        return None, None
    lib = ctypes.CDLL(path)  # private CDLL object, so these argtypes never touch liboqs-python
    lib.OQS_SIG_new.restype = ctypes.c_void_p
    lib.OQS_SIG_new.argtypes = [ctypes.c_char_p]
    lib.OQS_SIG_verify.restype = ctypes.c_int
    lib.OQS_SIG_verify.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_size_t,
                                   ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_SIG_free.argtypes = [ctypes.c_void_p]
    return lib, path


class Alg:
    def __init__(self, label, mech, nmsg, lib):
        self.label, self.mech = label, mech
        self.signer = oqs.Signature(mech)
        self.ver = oqs.Signature(mech)
        self.pk = self.signer.generate_keypair()
        self.msgs = [hashlib.sha256(b'R621-F1|' + mech.encode() + bytes([i])).digest() for i in range(nmsg)]
        self.sigs = [self.signer.sign(m) for m in self.msgs]
        det = dict(self.signer.details)
        self.sig_cap = int(det.get('length_signature', max(map(len, self.sigs))))
        self.pk_len = len(self.pk)
        self.nat, self.nat_err = None, None
        if lib is not None:
            try:
                p = lib.OQS_SIG_new(mech.encode())
                if not p:
                    raise RuntimeError('OQS_SIG_new returned NULL')
                self.nat = (lib, p)
            except Exception as e:
                self.nat_err = repr(e)[:160]

    def py_ok(self, m, s):
        try:
            return bool(self.ver.verify(m, s, self.pk))
        except Exception:
            return False

    def nat_ok(self, m, s):
        lib, p = self.nat
        return lib.OQS_SIG_verify(p, m, len(m), s, len(s), self.pk) == 0

    def negatives(self):
        bad_m = bytearray(self.msgs[0])
        bad_m[0] ^= 1
        bad_s = bytearray(self.sigs[0])
        bad_s[len(bad_s) // 2] ^= 0x10
        out = {'py_honest': all(self.py_ok(m, s) for m, s in zip(self.msgs, self.sigs)),
               'py_flip_msg_rejected': not self.py_ok(bytes(bad_m), self.sigs[0]),
               'py_flip_sig_rejected': not self.py_ok(self.msgs[0], bytes(bad_s))}
        if self.nat:
            out.update({'nat_honest': all(self.nat_ok(m, s) for m, s in zip(self.msgs, self.sigs)),
                        'nat_flip_msg_rejected': not self.nat_ok(bytes(bad_m), self.sigs[0]),
                        'nat_flip_sig_rejected': not self.nat_ok(self.msgs[0], bytes(bad_s))})
        return out

    def runner(self, native):
        n = len(self.msgs)
        label = self.label
        if native:
            lib, p = self.nat
            fn = lib.OQS_SIG_verify
            pk = self.pk
            items = [(m, len(m), s, len(s)) for m, s in zip(self.msgs, self.sigs)]

            def run(k, i0):
                for j in range(k):
                    m, ml, s, sl = items[(i0 + j) % n]
                    if fn(p, m, ml, s, sl, pk) != 0:
                        raise RuntimeError('native honest reject ' + label)
        else:
            v, pk, msgs, sigs = self.ver, self.pk, self.msgs, self.sigs

            def run(k, i0):
                for j in range(k):
                    i = (i0 + j) % n
                    if not v.verify(msgs[i], sigs[i], pk):
                        raise RuntimeError('python honest reject ' + label)
        return run

    def close(self):
        if self.nat:
            lib, p = self.nat
            lib.OQS_SIG_free(p)
            self.nat = None
        for s in (self.signer, self.ver):
            try:
                s.free()
            except Exception:
                pass


def per_call(run, target_ns=400_000):
    run(3, 0)
    t = time.perf_counter_ns()
    run(1, 0)
    one = max(1, time.perf_counter_ns() - t)
    return int(max(1, min(4096, target_ns // one)))


def paired(run_a, run_x, budget_ns, min_rounds=9, max_rounds=301):
    ka, kx = per_call(run_a), per_call(run_x)
    ta, tx, rr = [], [], []
    start = time.perf_counter_ns()
    r = 0
    gc.disable()
    try:
        while r < max_rounds and (r < min_rounds or time.perf_counter_ns() - start < budget_ns):
            res = {}
            for which in ((0, 1) if r % 2 == 0 else (1, 0)):
                run, k = (run_a, ka) if which == 0 else (run_x, kx)
                t = time.perf_counter_ns()
                run(k, r)
                res[which] = (time.perf_counter_ns() - t) / k
            ta.append(res[0])
            tx.append(res[1])
            rr.append(res[1] / res[0])
            r += 1
    finally:
        gc.enable()
    s = sorted(rr)
    return {'rounds': r, 'k_anchor': ka, 'k_x': kx,
            'anchor_median_ns': round(statistics.median(ta), 1),
            'x_median_ns': round(statistics.median(tx), 1),
            'ratio_min': round(s[0], 5), 'ratio_median': round(statistics.median(s), 5),
            'ratio_p90': round(s[int(0.9 * (len(s) - 1))], 5)}


def schnorr_runner():
    try:
        import coincurve
    except Exception as e:
        return None, {'available': False, 'reason': 'coincurve not importable: ' + repr(e)[:100]}
    sk = coincurve.PrivateKey(hashlib.sha256(b'R621-F1 schnorr key').digest())
    msgs = [hashlib.sha256(b'R621-F1 schnorr msg' + bytes([i])).digest() for i in range(4)]
    try:
        xo = coincurve.PublicKeyXOnly.from_secret(sk.secret)
        sigs = [sk.sign_schnorr(m) for m in msgs]

        def ok(i, m=None):
            return bool(xo.verify(sigs[i], msgs[i] if m is None else m))
        kind = 'bip340_schnorr_libsecp256k1'
    except Exception:
        pub = sk.public_key
        sigs = [sk.sign(m, hasher=None) for m in msgs]

        def ok(i, m=None):
            return bool(pub.verify(sigs[i], msgs[i] if m is None else m, hasher=None))
        kind = 'ecdsa_libsecp256k1_proxy'
    honest = all(ok(i) for i in range(4))
    try:
        forged = ok(0, msgs[1])
    except Exception:
        forged = False
    if not honest or forged:
        return None, {'available': False, 'reason': 'self-test failed', 'kind': kind}

    def run(k, i0):
        for j in range(k):
            if not ok((i0 + j) & 3):
                raise RuntimeError('schnorr honest reject')
    return run, {'available': True, 'kind': kind, 'coincurve': getattr(coincurve, '__version__', None)}


def z3_violation(charged, r, scale=Fraction(1)):
    # Is there n with n*charged <= BLOCK_WU and n*r > 1.2*ANCHOR_H*scale ?
    bound = Fraction(6, 5) * ANCHOR_H * scale
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n >= 0, n * charged <= BLOCK_WU,
          n * r.numerator * bound.denominator > bound.numerator * r.denominator)
    return str(s.check())


def main():
    core = None
    if hasattr(os, 'sched_getaffinity'):
        cpus = sorted(os.sched_getaffinity(0))
        if cpus:
            core = cpus[len(cpus) // 2]
            try:
                os.sched_setaffinity(0, {core})
            except OSError:
                core = None
    for lab, (h, c) in FROZEN.items():
        assert charge(h) == c, (lab, charge(h), c)

    mechs = list(oqs.get_enabled_sig_mechanisms())
    chosen = {}
    for lab, pats, req in WANT:
        m = pick(mechs, pats)
        if m:
            chosen[lab] = m
        elif req:
            raise SystemExit('required mechanism missing: ' + lab)
    sq = []
    for m in mechs:
        if m.lower().startswith('sqisign'):
            try:
                with oqs.Signature(m) as s:
                    sq.append((int(dict(s.details).get('length_signature', 1 << 30)), m))
            except Exception:
                pass
    if sq:
        chosen['SQIsign-smallest'] = sorted(sq)[0][1]

    lib, lib_path = native_lib()
    algs, errors = {}, {}
    for lab, mech in chosen.items():
        try:
            algs[lab] = Alg(lab, mech, 4 if lab in FROZEN else 2, lib)
        except Exception as e:
            if lab in FROZEN:
                raise
            errors[lab] = repr(e)[:200]
    anchor = algs['ML-DSA-44']
    neg = {lab: a.negatives() for lab, a in algs.items()}
    bad = {lab: v for lab, v in neg.items() if not all(v.values())}
    assert not bad, bad

    meas = {}
    for lab, a in algs.items():
        if lab == 'ML-DSA-44':
            continue
        big = lab in FROZEN or lab == 'Falcon-512'
        try:
            m = {'python': paired(anchor.runner(False), a.runner(False), 2_000_000_000 if big else 1_200_000_000)}
            if a.nat and anchor.nat:
                m['native'] = paired(anchor.runner(True), a.runner(True), 3_000_000_000 if big else 1_500_000_000)
            meas[lab] = m
        except Exception as e:
            if lab in FROZEN:
                raise
            errors[lab] = 'timing: ' + repr(e)[:180]
    control = {'python': paired(anchor.runner(False), anchor.runner(False), 1_000_000_000)}
    if anchor.nat:
        control['native'] = paired(anchor.runner(True), anchor.runner(True), 1_000_000_000)

    def ratios(lab):
        if lab == 'ML-DSA-44':
            return Fraction(1), Fraction(1), Fraction(1)
        m = meas[lab]
        srcs = [m['python']] + ([m['native']] if 'native' in m else [])
        lo = min(frac(s['ratio_min']) for s in srcs)
        mid = frac((m.get('native') or m['python'])['ratio_median'])
        hi = max(frac(s['ratio_p90']) for s in srcs)
        return lo, mid, hi

    rows, viol = {}, []
    for lab, a in algs.items():
        if lab != 'ML-DSA-44' and lab not in meas:
            continue
        lo, mid, hi = ratios(lab)
        w_ref = STRIPPED_WU + WITNESS_FIXED + cs(a.sig_cap) + a.sig_cap
        w_first = w_ref + cs(a.pk_len) + a.pk_len
        h_w = Fraction(BLOCK_WU, w_first)
        row = {'mechanism': a.mech, 'sig_cap': a.sig_cap, 'pk_bytes': a.pk_len,
               'w_ref': w_ref, 'w_first': w_first,
               'ratio_vs_mldsa': {'lo': float(lo), 'mid': float(mid), 'hi': float(hi)},
               'native_error': a.nat_err}
        if lab in FROZEN:
            h_fr, c_fr = FROZEN[lab]
            charged = max(w_ref, c_fr)
            n = BLOCK_WU // charged
            n_first = BLOCK_WU // max(w_first, c_fr)
            za = z3_violation(charged, lo)
            h_cpu = Fraction(ANCHOR_H) / mid
            row['frozen'] = {
                'H': h_fr, 'floor_wu': c_fr, 'charged_ref_wu': charged, 'ref_checks_per_block': n,
                'anchorA_block_ratio_lo': round(float(n * lo / ANCHOR_H), 4),
                'anchorA_block_ratio_mid': round(float(n * mid / ANCHOR_H), 4),
                'anchorA_first_use_block_ratio_lo': round(float(n_first * lo / ANCHOR_H), 4),
                'z3_anchorA_violation_at_lo': za,
                'H_if_weight_semantics': round(float(h_w), 2),
                'H_if_cpu_semantics': round(float(h_cpu), 2),
                'dev_weight_semantics': round(abs(float((h_w - h_fr) / h_fr)), 4),
                'dev_cpu_semantics': round(abs(float((h_cpu - h_fr) / h_fr)), 4),
                'anchorB_honest_block_vs_TA_mid': round(float(h_fr * mid / ANCHOR_H), 4),
            }
            if za == 'sat':
                viol.append(lab)
        else:
            hw = int(h_w)
            row['anchorB_hypothetical'] = {'H_weight': hw,
                                           'honest_block_vs_TA_mid': round(float(hw * mid / ANCHOR_H), 3)}
        c_rep = floor_for_ratio(hi)
        charged_rep = max(w_ref, c_rep)
        row['anchorA_repair'] = {'floor_wu_at_p90': c_rep, 'charged_ref_wu': charged_rep,
                                 'z3_violation_at_p90': z3_violation(charged_rep, hi)}
        if lab in T1330_FLOOR:
            row['turn1330_floor'] = T1330_FLOOR[lab]
        rows[lab] = row
    ml_rep = rows['ML-DSA-44']['anchorA_repair']['charged_ref_wu']
    for row in rows.values():
        row['anchorA_repair']['factor_vs_mldsa_ref'] = round(ml_rep / row['anchorA_repair']['charged_ref_wu'], 4)

    srun, sinfo = schnorr_runner()
    anchor_c = {'info': sinfo}
    if srun:
        p = paired(anchor.runner(False), srun, 2_000_000_000)
        sinfo['paired_vs_mldsa_python'] = p
        r_s = frac(p['ratio_median'])
        scale = Fraction(BIP342_CHECKS) * r_s / ANCHOR_H
        anchor_c['T_C_over_T_A'] = round(float(scale), 3)
        anchor_c['rows'] = {}
        for lab, row in rows.items():
            lo, mid, hi = ratios(lab)
            c_c = floor_for_ratio(hi, scale)
            ent = {'floor_wu_anchorC': c_c, 'charged_ref_wu': max(row['w_ref'], c_c),
                   'z3_violation_at_p90': z3_violation(max(row['w_ref'], c_c), hi, scale)}
            if lab in FROZEN:
                n = row['frozen']['ref_checks_per_block']
                ent['frozen_ref_block_vs_T_C'] = round(float(n * mid / ANCHOR_H / scale), 4)
                ent['frozen_honest_block_vs_T_C'] = round(float(FROZEN[lab][0] * mid / ANCHOR_H / scale), 4)
            else:
                hw = row['anchorB_hypothetical']['H_weight']
                ent['weight_honest_block_vs_T_C'] = round(float(hw * mid / ANCHOR_H / scale), 4)
            anchor_c['rows'][lab] = ent

    assert all(r['anchorA_repair']['z3_violation_at_p90'] == 'unsat' for r in rows.values())
    assert rows['ML-DSA-44']['frozen']['z3_anchorA_violation_at_lo'] == 'unsat'
    others = [lab for lab in FROZEN if lab != 'ML-DSA-44']
    weight_dev = max(rows[lab]['frozen']['dev_weight_semantics'] for lab in FROZEN)
    cpu_dev = min(rows[lab]['frozen']['dev_cpu_semantics'] for lab in others)
    worst_b = max(FROZEN, key=lambda lab: rows[lab]['frozen']['anchorB_honest_block_vs_TA_mid'])
    findings = {
        'anchorA_frozen_violations_at_lo': viol,
        'H_semantics': 'weight' if weight_dev < cpu_dev else 'cpu_or_ambiguous',
        'max_dev_weight_semantics': weight_dev,
        'min_dev_cpu_semantics_non_anchor': cpu_dev,
        'anchorB_worst_frozen_honest_block': [worst_b, rows[worst_b]['frozen']['anchorB_honest_block_vs_TA_mid']],
        'anchorB_hypothetical_worst': max(
            ([lab, r['anchorB_hypothetical']['honest_block_vs_TA_mid']] for lab, r in rows.items() if 'anchorB_hypothetical' in r),
            key=lambda t: t[1], default=None),
    }
    try:
        version = oqs.oqs_version()
    except Exception:
        version = None
    out = {'audit': 'Red-Team R621-F1 SIT-BIP-0002 floor anchor audit', 'status': 'PASS',
           'liboqs': version, 'native_lib': lib_path, 'pinned_core': core,
           'mechanisms': chosen, 'errors': errors, 'negatives': neg,
           'anchor_self_control': control, 'measurements': meas, 'rows': rows,
           'anchor_C_bip342': anchor_c, 'findings': findings,
           'scope': 'x86 RunPod, one pinned core, liboqs verify via Python API and direct ctypes; '
                    'input weights follow the Turn 58 / R6.21 model; no ARM64; consensus unchanged.'}
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    fp, sl = rows['Falcon-padded-512'], rows['SLH-DSA-SHA2-128s']
    print('PASS: R621-F1 anchor-A frozen violations=%s; Falcon-padded frozen block %.2fx T_A (lo, ratio %.3f), '
          'SLH %.2fx (lo, ratio %.2f); H fits weight semantics (max dev %.1f%%) vs CPU (min dev %.1f%%); '
          'per-alg honest block worst %s %.2fx T_A; repaired floors Falcon-padded %d / SLH %d WU; anchor C %s' % (
              ','.join(viol) or 'none',
              fp['frozen']['anchorA_block_ratio_lo'], fp['ratio_vs_mldsa']['lo'],
              sl['frozen']['anchorA_block_ratio_lo'], sl['ratio_vs_mldsa']['lo'],
              100 * weight_dev, 100 * cpu_dev, worst_b,
              rows[worst_b]['frozen']['anchorB_honest_block_vs_TA_mid'],
              fp['anchorA_repair']['floor_wu_at_p90'], sl['anchorA_repair']['floor_wu_at_p90'],
              ('T_C/T_A=%s' % anchor_c.get('T_C_over_T_A')) if srun else 'unavailable'))
    for a in algs.values():
        a.close()


if __name__ == '__main__':
    main()

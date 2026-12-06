#!/usr/bin/env python3
'''Red-Team SR1-F20: the frozen SIT-BIP-0501 R7.12 descriptor gate (Turn 1298).

R7.12f freezes the SR-1 mask/OOD rule for v0.8 and says reopening needs a failing
exact-rank or degree witness. This audit supplies one against R7.12 conforms().

(a) F19 is inherited unpatched. R7.12 conforms() calls R7.11 conforms() first, so
    ood_points=-49 with trace_masks=0, ood_points=-1 with 948, and NaN or -inf
    ood_points with 0 masks all return 'ok' under the frozen rule.
(b) Degree witness against R7.12e. nonlinear_selector_degree is never sign-checked.
    max_constraint_degree=3 with selector degree -40958 returns 'ok' at h=8192, but
    any real selector (degree >= 0) gives a quotient of degree >= 90109 against the
    49151 limit. divisor_exclusions=2 (or 1000) passes the same way, and
    linear_selector_degree=40960 >= N passes although R7.12e requires degree < N.
    A toy masked AIR over BabyBear measures the quotient degree d(n+h-1)-n exactly.
(c) Descriptor hash malleability. conforms() ignores unknown keys, reordered or
    duplicated offsets and equivalent JSON values (0/false/null/empty), so one frozen
    profile has unboundedly many accepted descriptor_sha256 values.
Fix: exact key set; non-negative exact ints (not bool); bool mask_ood_open; sorted
unique int offsets; selector degrees < N; max_constraint_degree >= 1; hash the
validated dict with allow_nan=False. The strict gate agrees with R7.12 on every
well-formed descriptor tested and accepts exactly one encoding of the frozen profile.
SR1-F18 is carried: the descriptor still has no trace-width field.
'''
import hashlib
import importlib.util
import json
import os
import random
import sys

import z3

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
R712_PATH = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_12_deep_oracle_ledger_freeze.py')
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load():
    spec = importlib.util.spec_from_file_location('sit_r712_f20', R712_PATH)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R712 = load()
R711 = R712.R711
P, GEN, N, D, HMAX = R711.P, R711.GEN, R711.N, R711.D, R711.HMAX
REF = R712.REF
INT_KEYS = ('trace_masks', 'ood_points', 'ood_field_degree', 'queries', 'degree_bound', 'blowup',
            'field_degree', 'grind_bits', 'quotient_chunks', 'max_constraint_degree',
            'nonlinear_selector_degree', 'linear_selector_degree', 'divisor_exclusions')
STR_KEYS = ('mask_field', 'leaf_order')
KEYS = set(INT_KEYS) | set(STR_KEYS) | {'offsets', 'mask_ood_open'}


def conforms_strict(d):
    if not isinstance(d, dict) or set(d) != KEYS:
        return 'schema'
    for k in INT_KEYS:
        if type(d[k]) is not int or d[k] < 0:
            return 'type'
    if type(d['mask_ood_open']) is not bool:
        return 'type'
    if any(type(d[k]) is not str for k in STR_KEYS):
        return 'type'
    offs = d['offsets']
    if type(offs) is not list or not offs or any(type(o) is not int or o < 0 for o in offs):
        return 'type'
    if offs != sorted(set(offs)):
        return 'canonical'
    if d['max_constraint_degree'] < 1:
        return 'type'
    if d['linear_selector_degree'] >= N or d['nonlinear_selector_degree'] >= N:
        return 'degree'
    return R712.conforms(d)


def strict_hash(d):
    if conforms_strict(d) != 'ok':
        raise ValueError('non-conforming descriptor')
    canon = json.dumps(d, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()
    tag = hashlib.sha256(b'SIT-BIP-0501/R7.12/air-descriptor').digest()
    return hashlib.sha256(tag + tag + canon).hexdigest()


def with_(**chg):
    d = dict(REF)
    d['offsets'] = list(REF['offsets'])
    d.update(chg)
    return d


ATTACKS = (
    ('f19_neg_k49_h0', dict(ood_points=-49, trace_masks=0)),
    ('f19_neg_k1_h948', dict(ood_points=-1, trace_masks=948)),
    ('f19_nan_ood_h0', dict(ood_points=float('nan'), trace_masks=0)),
    ('f19_neginf_ood_h0', dict(ood_points=float('-inf'), trace_masks=0)),
    ('deg3_selector_minus_40958', dict(max_constraint_degree=3, nonlinear_selector_degree=-40958)),
    ('deg3_selector_neginf', dict(max_constraint_degree=3, nonlinear_selector_degree=float('-inf'))),
    ('e2_selector_minus_1', dict(divisor_exclusions=2, nonlinear_selector_degree=-1)),
    ('e1000_selector_minus_999', dict(divisor_exclusions=1000, nonlinear_selector_degree=-999)),
    ('linear_selector_40960_ge_N', dict(linear_selector_degree=40960)))

BOUNDARIES = (
    ('deg3_selector_minus_40957', dict(max_constraint_degree=3, nonlinear_selector_degree=-40957), 'degree'),
    ('e2_selector_0', dict(divisor_exclusions=2), 'degree'),
    ('linear_selector_40961', dict(linear_selector_degree=40961), 'degree'),
    ('nan_trace_masks_incidental', dict(trace_masks=float('nan')), 'degree'))

CONTROLS = (
    ('reference', dict(), 'ok'),
    ('k1_988', dict(trace_masks=988, ood_points=1), 'ok'),
    ('f17_970_k1', dict(trace_masks=970, ood_points=1), 'mask'),
    ('k1_ood_in_Fp', dict(ood_points=1, ood_field_degree=1), 'ood_field'),
    ('trace_masks_8193', dict(trace_masks=8193), 'geometry'),
    ('quotient_split_2', dict(quotient_chunks=2), 'quotient_split'),
    ('mask_opened_at_ood', dict(mask_ood_open=True), 'mask_ood'),
    ('exclusions_1', dict(divisor_exclusions=1), 'ok'),
    ('exclusions_2', dict(divisor_exclusions=2), 'degree'),
    ('exclusions_2_h4096', dict(divisor_exclusions=2, trace_masks=4096), 'ok'),
    ('degree_3', dict(max_constraint_degree=3), 'degree'),
    ('nl_selector_1_e0', dict(nonlinear_selector_degree=1), 'ok'),
    ('nl_selector_1_e1', dict(nonlinear_selector_degree=1, divisor_exclusions=1), 'degree'),
    ('nl_selector_period2', dict(nonlinear_selector_degree=N // 2), 'degree'),
    ('nl_selector_period2_h988', dict(nonlinear_selector_degree=N // 2, trace_masks=988), 'degree'),
    ('linear_only_air', dict(max_constraint_degree=1, nonlinear_selector_degree=N - 1), 'ok'))


def fixture_openings():
    S = list(R711.NORMATIVE_S)
    return [len(R711.opened(R711.fixture_pos(s), S, R711.N0, R711.BLOW)) for s in range(1, 5)]


def attacks(xb_fix):
    out = {}
    for label, chg in ATTACKS:
        d = with_(**chg)
        got, pat = R712.conforms(d), conforms_strict(d)
        need(got == 'ok', 'attack %s: R7.12 returned %s (not reproduced)' % (label, got))
        need(pat != 'ok', 'attack %s: strict gate accepts' % label)
        out[label] = dict(r712=got, strict=pat, r712_descriptor_hash=R712.descriptor_hash(d)[:16])
    for label, chg, want in BOUNDARIES:
        d = with_(**chg)
        got = R712.conforms(d)
        need(got == want, 'boundary %s: %s want %s' % (label, got, want))
        out[label] = dict(r712=got, strict=conforms_strict(d))
    lk0 = [R711.leak_formula(x, N, 0) for x in xb_fix]
    lk948 = [R711.leak_formula(x, N, 948) for x in xb_fix]
    need(min(lk0) > 0 and max(lk948) > 0, 'F19 carry: no leak at production fixtures')
    out['f19_fixture_leaks_h0'] = lk0
    out['f19_fixture_leaks_h948_no_ood'] = lk948
    q3 = R712.deg_q(3, 0, HMAX, 0)
    q2e2 = R712.deg_q(2, 0, HMAX, 2)
    need(q3 == 90109 and q3 > D - 1, 'real degree-3 quotient degree %d' % q3)
    need(q2e2 == 49152 and q2e2 > D - 1, 'real e=2 quotient degree %d' % q2e2)
    out['real_quotient_degree_deg3_s0_h8192'] = q3
    out['real_quotient_degree_deg2_e2_s0_h8192'] = q2e2
    out['quotient_degree_limit'] = D - 1
    return out


def malleability():
    variants = []
    for offs in ([0, 1], [1, 0], [0, 1, 1], [0, 0, 1], [0, 1.0]):
        for moo in (False, 0, None, '', 0.0, []):
            for qc in (1, 1.0, True):
                for tm in (HMAX, float(HMAX)):
                    variants.append(with_(offsets=list(offs), mask_ood_open=moo, quotient_chunks=qc, trace_masks=tm))
    for i in range(1000):
        d = with_()
        d['nonce'] = i
        variants.append(d)
    r712_ok = [d for d in variants if R712.conforms(d) == 'ok']
    hashes = {R712.descriptor_hash(d) for d in r712_ok}
    strict_ok = [d for d in variants if conforms_strict(d) == 'ok']
    ref_hash = R712.descriptor_hash(REF)
    need(len(r712_ok) == len(variants), 'R7.12 rejected %d equivalent encodings' % (len(variants) - len(r712_ok)))
    need(len(hashes) == len(variants), 'distinct hashes %d of %d' % (len(hashes), len(variants)))
    need(len(strict_ok) == 1, 'strict gate accepts %d encodings' % len(strict_ok))
    need(bool(strict_ok) and strict_hash(strict_ok[0]) == ref_hash, 'strict canonical hash != R7.12 REF hash')
    need(strict_hash(REF) == ref_hash, 'strict hash of REF differs')
    return dict(equivalent_encodings=len(variants), r712_accepted=len(r712_ok), r712_distinct_hashes=len(hashes),
                strict_accepted=len(strict_ok), canonical_hash=ref_hash)


def sweep():
    agree = accepted = 0
    for k in range(400):
        hm = R711.h_min(2, R711.Q, k)
        for h in sorted({hm - 1, hm, hm + 1, HMAX, HMAX + 1}):
            for e in (0, 1, 2):
                for dc, sc in ((1, 0), (2, 0), (2, 1), (3, 0)):
                    d = with_(ood_points=k, trace_masks=h, divisor_exclusions=e,
                              max_constraint_degree=dc, nonlinear_selector_degree=sc)
                    a, b = R712.conforms(d), conforms_strict(d)
                    need(a == b, 'sweep disagrees k=%d h=%d e=%d d=%d s=%d: %s vs %s' % (k, h, e, dc, sc, a, b))
                    agree += 1
                    if b == 'ok':
                        accepted += 1
                        need(h >= hm and R712.deg_q(dc, sc, h, e) <= D - 1, 'strict accepts bad k=%d h=%d' % (k, h))
    ctl = {}
    for label, chg, want in CONTROLS:
        d = with_(**chg)
        a, b = R712.conforms(d), conforms_strict(d)
        need(a == want and b == want, 'control %s: r712=%s strict=%s want %s' % (label, a, b, want))
        ctl[label] = b
    return dict(well_formed_descriptors_compared=agree, accepted=accepted, controls_matched=len(ctl))


def trim(a):
    a = [x % P for x in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def padd(a, b, sign=1):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + sign * (b[i] if i < len(b) else 0)) % P for i in range(n)]


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % P
    return r


def pdivmod_monic(a, b):
    a = list(a)
    db = len(b) - 1
    q = [0] * max(1, len(a) - db)
    for i in range(len(a) - 1 - db, -1, -1):
        c = a[i + db] % P
        if c:
            q[i] = c
            for j in range(db + 1):
                a[i + j] = (a[i + j] - c * b[j]) % P
    return trim(q), trim(a[:db])


def toy_quotient_degree(d, n, h, seed):
    rng = random.Random(seed)
    w = pow(GEN, (P - 1) // n, P)
    need(pow(w, n, P) == 1 and pow(w, n // 2, P) != 1, 'toy domain order')
    vals = {2: [0, 1], 3: [0, 1, P - 1]}[d]
    v = [rng.choice(vals) for _ in range(n)]
    ninv, winv = pow(n, P - 2, P), pow(w, P - 2, P)
    a = [ninv * sum(v[i] * pow(winv, i * j, P) for i in range(n)) % P for j in range(n)]
    for i in range(n):
        need(sum(a[j] * pow(w, i * j, P) for j in range(n)) % P == v[i], 'toy interpolation')
    Z = [P - 1] + [0] * (n - 1) + [1]
    R = [rng.randrange(P) for _ in range(h - 1)] + [rng.randrange(1, P)]
    Ap = padd(a, pmul(Z, R))
    Ad = Ap
    for _ in range(d - 1):
        Ad = pmul(Ad, Ap)
    q, r = pdivmod_monic(padd(Ad, Ap, -1), Z)
    need(r == [0], 'toy constraint not divisible by Z (d=%d h=%d)' % (d, h))
    return len(q) - 1


def toy():
    n = 16
    out = {}
    for d in (2, 3):
        for h in (4, 8):
            got = toy_quotient_degree(d, n, h, 2000 + 10 * d + h)
            want = d * (n + h - 1) - n
            need(got == want, 'toy d=%d h=%d degree %d want %d' % (d, h, got, want))
            out['d%d_h%d' % (d, h)] = got
    Dt = 2 * (n + 8 - 1) - n + 2
    s_att = (Dt - 1) - (3 * (n + 8 - 1) - n)
    fits_att = s_att + 3 * (n + 8 - 1) - n <= Dt - 1
    fits_honest = 0 + 2 * (n + 8 - 1) - n <= Dt - 1
    need(fits_att and fits_honest and out['d3_h8'] > Dt - 1 and out['d2_h8'] <= Dt - 1, 'toy attack shape')
    out.update(toy_degree_bound=Dt, toy_attack_selector=s_att, toy_attack_formula_fits=fits_att,
               toy_attack_measured_degree=out['d3_h8'], toy_honest_deg2_measured=out['d2_h8'])
    return out


def z3_facts():
    out = {}
    s, d, h, e = z3.Ints('s d h e')
    fits = s + d * (N + h - 1) - (N - e) <= D - 1

    def zc(label, expected, *conds):
        so = z3.Solver()
        so.add(*conds)
        r = so.check()
        need(r == expected, 'z3 %s: %s' % (label, r))
        out[label] = str(r)
        return so if r == z3.sat else None
    so = zc('deg3_h8192_fits_selector_free', z3.sat, d == 3, h == HMAX, e == 0, fits)
    if so is not None:
        out['deg3_selector_witness'] = so.model()[s].as_long()
    zc('deg3_h8192_fits_selector_nonneg', z3.unsat, d == 3, h == HMAX, e == 0, s >= 0, fits)
    zc('deg3_needs_selector_le_minus_40958', z3.unsat, d == 3, h == HMAX, e == 0, s > -40958, fits)
    zc('deg2_e2_h8192_fits_selector_free', z3.sat, d == 2, h == HMAX, e == 2, fits)
    zc('deg2_e2_h8192_fits_selector_nonneg', z3.unsat, d == 2, h == HMAX, e == 2, s >= 0, fits)
    return out


def f18_carry(xb_fix):
    has_width = any(k in REF for k in ('trace_columns', 'trace_width', 'row_bits', 'opening_bytes'))
    floors = [x * 64 for x in xb_fix]
    need(not has_width and min(floors) > 30720, 'F18 carry: descriptor state changed')
    return dict(descriptor_has_width_field=has_width, fixture_trace_opening_floor_bytes=floors,
                budget_bytes=30720, status='OPEN')


def main():
    need(KEYS == set(REF), 'strict key set != R7.12 REF keys')
    need(R712.conforms(REF) == 'ok', 'R7.12 REF does not conform')
    xb_fix = fixture_openings()
    out = dict(finding='SR1-F20', target='SIT-BIP-0501 R7.12 frozen conforms() (Turn 1298)',
               attacks=attacks(xb_fix), malleability=malleability(), strict_vs_r712=sweep(),
               toy_degree=toy(), z3=z3_facts(), sr1_f18=f18_carry(xb_fix),
               sr1_f19='INHERITED_OPEN: R7.12 conforms() calls R7.11 conforms() unpatched',
               fix=('exact key set; type(x) is int and x >= 0 for all integer fields; bool mask_ood_open; '
                    'sorted unique int offsets; selector degrees < N; max_constraint_degree >= 1; '
                    'hash validated dict with allow_nan=False'),
               z3_version=z3.get_version_string(),
               scope=('Descriptor gate only. Degree witness is exact arithmetic plus a measured toy quotient; '
                      'no SHA-512 AIR, proof bytes or prover run.'))
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    m = out['malleability']
    print('PASS: R7.12 accepts F19 descriptors (k=-49/h=0, NaN, -inf), degree-3 at h=8192 with selector -40958 '
          '(real Q degree 90109 > 49151), e=2/e=1000 via negative selectors, linear selector 40960 >= N; '
          '%d equivalent encodings -> %d hashes, strict gate accepts %d; strict == R7.12 on %d descriptors; '
          'toy Q degree d(n+h-1)-n measured; F18 open'
          % (m['equivalent_encodings'], m['r712_distinct_hashes'], m['strict_accepted'],
             out['strict_vs_r712']['well_formed_descriptors_compared']))


if __name__ == '__main__':
    main()

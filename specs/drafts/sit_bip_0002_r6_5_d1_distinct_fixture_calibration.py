#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-D1: price calibration must time distinct (key, message, signature) tuples.

T2492 held the slot count at 64 and found Falcon-padded-512 verification about 9.9% slower on
64 distinct signatures than on 4 signatures repeated 16 times (repeated_64 vs four_slots: 0.9994).
No block can repeat a message: the BIP-341 sighash commits to each input's own outpoint, so a
repeated-fixture timing loop measures work that no block contains. D1 measures the
distinct/repeated slowdown d for ML-DSA-44, Falcon-padded-512 and SLH-DSA-128s on one pinned
core, defines the rule for admitting a timing kit, and proves the correction bound in Z3.
0 consensus bytes. The F10 prices, the 395,009 WU cap, the Z4 freeze and the Z9-frozen intake
rule are unchanged.
'''
import hashlib
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

import oqs
import z3

KEYS = 4
PER_KEY = 16
SLOTS = KEYS * PER_KEY
ROUNDS = 11
THRESH = Fraction(21, 20)
BOUND = Fraction(6, 5)
SCHEMES = ['ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s']
CANDIDATES = {
    'ML-DSA-44': ['ML-DSA-44'],
    'Falcon-padded-512': ['Falcon-padded-512'],
    'SLH-DSA-SHA2-128s': ['SLH_DSA_PURE_SHA2_128S', 'SPHINCS+-SHA2-128s-simple'],
}
PASSES = {'ML-DSA-44': 16, 'Falcon-padded-512': 16, 'SLH-DSA-SHA2-128s': 2}
T2492_FALCON_D = Fraction(10985, 10000)


def resolve(label):
    enabled = list(oqs.get_enabled_sig_mechanisms())
    for c in CANDIDATES[label]:
        if c in enabled:
            return c
    if label.startswith('SLH'):
        for m in enabled:
            u = m.upper().replace('-', '_')
            if 'SHA2' in u and '128S' in u and ('SLH' in u or 'SPHINCS' in u) and 'PREHASH' not in u:
                return m
    return None


def make_key(args):
    mech, label, k = args
    with oqs.Signature(mech) as s:
        pk = s.generate_keypair()
        msgs = [hashlib.sha256(('sit-d1|%s|key%d|input%d' % (label, k, j)).encode()).digest()
                for j in range(PER_KEY)]
        sigs = [s.sign(m) for m in msgs]
    return k, pk, msgs, sigs


def copy(b):
    return bytes(bytearray(b))


def layouts(keys):
    rep, dist = [], []
    for i in range(SLOTS):
        k, j = i % KEYS, i // KEYS
        pk, msgs, sigs = keys[k]
        rep.append((copy(pk), copy(msgs[0]), copy(sigs[0])))
        dist.append((copy(pk), copy(msgs[j]), copy(sigs[j])))
    return rep, dist


def d1_admit(slots):
    '''Normative D1.1 kit check: no repeated tuple and no repeated (key, message) pair.'''
    seen, per_key = set(), {}
    for pk, m, s in slots:
        kid = hashlib.sha256(pk).digest()
        t = (kid, m, hashlib.sha256(s).digest())
        if t in seen:
            return False, 'repeated_tuple'
        seen.add(t)
        bucket = per_key.setdefault(kid, set())
        if m in bucket:
            return False, 'repeated_message_under_key'
        bucket.add(m)
    return True, 'ok'


def visit(ver, slots, passes):
    v = ver.verify
    ok = 0
    t0 = time.thread_time_ns()
    for _ in range(passes):
        for pk, m, s in slots:
            if v(m, s, pk):
                ok += 1
    return time.thread_time_ns() - t0, ok


def median(xs):
    ys = sorted(xs)
    return ys[len(ys) // 2]


def z3_lemmas():
    r, d = z3.Reals('r d')
    six5 = z3.RealVal('6/5')
    out = {}
    s = z3.Solver()
    s.add(d > 1, r <= six5, r * d > six5)
    out['L1_uncorrected_price_can_break_1_2x'] = str(s.check())
    s = z3.Solver()
    s.add(d >= 1, r >= 0, r <= six5 / d, r * d > six5)
    out['L2_r_le_1_2_over_d_keeps_bound'] = str(s.check())
    tx, tm, dx, dm = z3.Reals('tx tm dx dm')
    s = z3.Solver()
    s.add(tx > 0, tm > 0, dx >= 1, dm >= 1, dx == dm, (tx * dx) / (tm * dm) != tx / tm)
    out['L3_equal_d_cancels_in_mldsa_normalization'] = str(s.check())
    s = z3.Solver()
    s.add(tx > 0, tm > 0, dx >= 1, dm >= 1, dx > dm, (tx * dx) / (tm * dm) <= tx / tm)
    out['L4_larger_d_understates_normalized_price'] = str(s.check())
    return out


def main():
    t_start = time.time()
    checks, failures = {}, []

    def check(name, cond):
        checks[name] = bool(cond)
        if not cond:
            failures.append(name)

    mechs = {lab: resolve(lab) for lab in SCHEMES}
    check('mechanisms_resolved', all(mechs.values()))
    if failures:
        print(json.dumps({'mechanisms': mechs, 'failures': failures}))
        print('FAIL: SIT-BIP-0002 R6.5-D1 | mechanisms unresolved')
        return 1

    jobs = [(mechs[lab], lab, k) for lab in SCHEMES for k in range(KEYS)]
    with ProcessPoolExecutor(max_workers=len(jobs)) as ex:
        res = list(ex.map(make_key, jobs))
    fixtures = {lab: {} for lab in SCHEMES}
    for (mech, lab, k), (kk, pk, msgs, sigs) in zip(jobs, res):
        fixtures[lab][kk] = (pk, msgs, sigs)

    core = None
    try:
        cpus = sorted(os.sched_getaffinity(0))
        core = cpus[len(cpus) // 2]
        os.sched_setaffinity(0, {core})
    except Exception:
        core = None

    out, ds = {}, {}
    all_verify = neg_ok = layout_ok = admit_ok = visits_ok = True
    for lab in SCHEMES:
        mech = mechs[lab]
        keys = fixtures[lab]
        ver = oqs.Signature(mech)
        for k in range(KEYS):
            pk, msgs, sigs = keys[k]
            for m, s in zip(msgs, sigs):
                all_verify = all_verify and bool(ver.verify(m, s, pk))
            bad = bytearray(msgs[0])
            bad[0] ^= 1
            neg_ok = neg_ok and not ver.verify(bytes(bad), sigs[0], pk)
            other = keys[(k + 1) % KEYS][0]
            neg_ok = neg_ok and not ver.verify(msgs[0], sigs[0], other)
        rep, dist = layouts(keys)
        layout_ok = layout_ok and len(rep) == SLOTS and len(dist) == SLOTS
        layout_ok = layout_ok and len({s for _, _, s in rep}) == KEYS and len({m for _, m, _ in rep}) == KEYS
        layout_ok = layout_ok and len({m for _, m, _ in dist}) == SLOTS
        layout_ok = layout_ok and (sorted(hashlib.sha256(p).hexdigest() for p, _, _ in rep)
                                   == sorted(hashlib.sha256(p).hexdigest() for p, _, _ in dist))
        a_rep, a_dist = d1_admit(rep), d1_admit(dist)
        admit_ok = admit_ok and a_rep == (False, 'repeated_tuple') and a_dist == (True, 'ok')

        passes = PASSES[lab]
        want = passes * SLOTS
        visit(ver, rep, 1)
        visit(ver, dist, 1)
        t_rep, t_dist, ratios = [], [], []
        for r in range(ROUNDS):
            order = ('rep', 'dist') if r % 2 == 0 else ('dist', 'rep')
            got = {}
            for c in order:
                ns, ok = visit(ver, rep if c == 'rep' else dist, passes)
                visits_ok = visits_ok and ok == want and ns > 0
                got[c] = max(ns, 1)
            t_rep.append(got['rep'])
            t_dist.append(got['dist'])
            ratios.append(Fraction(got['dist'], got['rep']))
        try:
            ver.free()
        except Exception:
            pass
        d = median(ratios)
        ds[lab] = d
        out[lab] = {
            'mechanism': mech,
            'checks_per_visit': want,
            'median_ns_per_verify': {'repeated': median(t_rep) / want, 'distinct': median(t_dist) / want},
            'd_distinct_over_repeated': round(float(d), 5),
            'rounds_above_21_20': sum(1 for x in ratios if x > THRESH),
            'rounds_below_20_21': sum(1 for x in ratios if x < 1 / THRESH),
            'round_ratios': [round(float(x), 5) for x in ratios],
            'replication_biased': d > THRESH,
            'max_repeat_calibrated_ratio_for_1_2x': round(float(BOUND / d), 5) if d > 1 else 1.2,
        }
    for lab in SCHEMES:
        out[lab]['d_over_mldsa44'] = round(float(ds[lab] / ds['ML-DSA-44']), 5)

    check('all_fixtures_verify', all_verify)
    check('negative_controls_rejected', neg_ok)
    check('layouts_same_keys_4_vs_64_messages', layout_ok)
    check('d1_admit_rejects_repeated_accepts_distinct', admit_ok)
    check('every_timed_visit_verified_all_checks', visits_ok)
    lem = z3_lemmas()
    check('z3_L1_sat', lem['L1_uncorrected_price_can_break_1_2x'] == 'sat')
    check('z3_L2_unsat', lem['L2_r_le_1_2_over_d_keeps_bound'] == 'unsat')
    check('z3_L3_unsat', lem['L3_equal_d_cancels_in_mldsa_normalization'] == 'unsat')
    check('z3_L4_unsat', lem['L4_larger_d_understates_normalized_price'] == 'unsat')
    check('t2492_bound_is_1_0924', abs(float(BOUND / T2492_FALCON_D) - 1.09240) < 1e-4)

    biased = [lab for lab in SCHEMES if ds[lab] > THRESH]
    token = 'D1_DISTINCT_FIXTURE_RULE_' + ('BIAS_FOUND' if biased else 'NO_BIAS_ABOVE_21_20')
    report = {
        'draft': 'SIT-BIP-0002 R6.5-D1',
        'pinned_core': core,
        'schemes': out,
        'replication_biased': biased,
        't2492_reference': {'falcon_d': float(T2492_FALCON_D),
                            'max_repeat_calibrated_ratio_for_1_2x': round(float(BOUND / T2492_FALCON_D), 5)},
        'z3': lem,
        'rules': {
            'D1.1': 'Any timing that sets or confirms a SIT-BIP-0002 price (F10 recalibration, sit-z9-report/1 own and peer ratios, release replays) times each check on a distinct (key, message, signature) tuple; no tuple and no (key, message) pair repeats inside a timed visit.',
            'D1.2': 'Rationale: the BIP-341 sighash commits to the spending input outpoint, so no block presents one message twice; repeated-fixture loops time work that no block contains.',
            'D1.3': 'Kits failing d1_admit are excluded from Z9.3 counting by kit_sha256; the sit-z9-report/1 schema and the Z9-pinned files are unchanged.',
            'D1.4': 'A price calibrated on repeated fixtures holds only if its measured block ratio r satisfies r <= (6/5)/d, with d the D1 distinct/repeated slowdown measured on the same host.',
            'D1.5': '0 consensus bytes; this draft changes no price.',
        },
        'scope': 'One pinned core on one host through liboqs-python, which copies its inputs on every call, so d measures repetition of input values rather than reuse of the same addresses. No fixture is adversarially ground for slow verification.',
        'veto_effect': 'Does not lift R6.5. Adds an evidence requirement for the physical arm64/apple_m/riscv64 reports and asks the Benchmarker and Release Editor to confirm that the F10 Falcon calibration used distinct fixtures, or else to re-check it against D1.4.',
        'checks': checks,
        'checks_passed': sum(1 for v in checks.values() if v),
        'checks_total': len(checks),
        'failures': failures,
        'token': token,
        'runtime_s': round(time.time() - t_start, 2),
    }
    print(json.dumps(report, indent=1))
    summary = ' '.join('%s d=%.4f' % (lab, ds[lab]) for lab in SCHEMES)
    if failures:
        print('FAIL: SIT-BIP-0002 R6.5-D1 | %s | %s' % (token, ','.join(failures)))
        return 1
    print('PASS: SIT-BIP-0002 R6.5-D1 | %s | %s | %d/%d checks' % (token, summary, len(checks), len(checks)))
    return 0


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
'''SIT-BIP-0001 W3.7: disposition of T-005 shard 443 (2,560,000 WU, claim 82.83) against W3.4 and SR-1 R10.5.

Shard 443 is the only T-005 brake row in the current V2 digest without a disposition. Its block weight,
2,560,000 WU, equals SR-1's R10.5 receiver charge D'. SR-1 work is outside the SIT-BIP-0002 meter, so a
block of that weight needs one extra check: can it contain unmetered SR-1 work?

W3.7 adds 0 consensus bytes and no new rule. It:
  A. imports W3.4's normative classifier unchanged and binds the SR-1 and Falcon constants to the
     current drafts (R10.5 charge formula, R6.5.F1 C_FALCON = 1,468 WU);
  B. shows that raising Falcon from 1,446 to 1,468 WU leaves ML-DSA-44 binding, so W3.4's
     UNREACHABLE ceiling block_wu / 3,334,144 is unchanged, and recomputes the exact integer optimum
     at 2,560,000 WU under both tables plus the bytes-only (zero-charge) ceiling;
  C. classifier vectors: shard 443, shard 493 (labelled PROVEN_SAFE, ratio 1.2) and boundary mixes;
  D. Z3 over integers: no SR-1 carrier (min charge D' + 533 + 1,664*2) fits in 2,560,000 WU; at
     4,000,000 WU one carrier at its 0.768 cap plus optimal metered checks stays below 1.2x.
Community code is not fetched or executed. FE-1 and legacy quadratic sighash are out of scope.
Exit 0 iff every check passes.
'''
import hashlib
import importlib.util
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
W34 = DR / 'sit_bip_0001_w3_4_t005_report_admission.py'
R105 = DR / 'sit_bip_0501_r10_5_spread_robust_reprice.py'
F1 = DR / 'sit_bip_0002_fn_dsa_h1_robust_reprice.py'

# Verbatim from the current V2 digest: shard, exploit_found, block_wu, ratio, sha prefix, file uuid
S443 = (443, True, 2560000, '82.83063649898558', '518317f6207f', 'fe187951-5a22-4acc-8238-53f441869ce4')
S493 = (493, False, 2560000, '1.2', 'daa13de08ded', '4d65b2d4-a9c7-416d-a22c-f95e355fcf69')

MAX_W = 4_000_000
TARGET = Fraction(6, 5)
D_R105, SKEL, U_CHAIN = 2_560_000, 533, 1_664
SR1_CAP = Fraction(96, 125)
C_FALCON_F1 = 1468

FAILS = []


def log(msg):
    print('[w3.7 %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
    return bool(cond)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def src(p):
    return p.read_text(errors='ignore') if p.exists() else ''


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    # ------------------------------------------------------------ A. sources
    if not check(W34.exists(), 'A: W3.4 classifier present'):
        print(json.dumps({'fails': FAILS}))
        print('FAIL: W3.7 | W3.4 missing')
        sys.exit(1)
    m = load('w34_classifier', W34)
    ML, FAL, SLH, KEYS = m.ML, m.FAL, m.SLH, m.KEYS
    check(m.W33 == {ML: 3256, FAL: 1446, SLH: 7859}, 'A: W3.4 charge table unchanged')
    check(m.HONEST == {ML: 1024, FAL: 2306, SLH: 496}, 'A: W3.4 honest table unchanged')
    r105 = src(R105)
    static = {
        'r105_d_prime': 'D_R105 = 2_560_000' in r105,
        'r105_charge_constants': 'SKEL, U_CHAIN, N_STD, N_MAX = 533, 1_664, 23, 255' in r105,
        'r105_charge_formula': 'return d + SKEL + U_CHAIN * (n + 1)' in r105,
        'r105_cap_0768': 'Fr(96, 125)' in r105,
        'f1_falcon_1468': '1468' in src(F1),
    }
    for k, v in static.items():
        check(v, 'A: static ' + k)
    W37 = dict(m.W33)
    W37[FAL] = C_FALCON_F1
    w = S443[2]
    claim = Fraction(S443[3])
    log('A: static %s' % static)

    # ------------------------------------------------------------ B. bounds at 2,560,000 WU
    prod33 = {k: m.W33[k] * m.HONEST[k] for k in KEYS}
    prod37 = {k: W37[k] * m.HONEST[k] for k in KEYS}
    bind33, bind37 = min(KEYS, key=prod33.get), min(KEYS, key=prod37.get)
    check(bind33 == ML and bind37 == ML, 'B: ML-DSA-44 binds under both tables')
    check(prod37[ML] == 3_334_144, 'B: binding product 3,334,144')
    for ww in (w, MAX_W):
        check(m.cont_max(ww, m.W33) == m.cont_max(ww, W37), 'B: ceiling unchanged by F1 at %d' % ww)
    cw = m.cont_max(w, W37)
    b33, mix33 = m.int_max(w, m.W33)
    b37, mix37 = m.int_max(w, W37)
    bz, mixz = m.int_max(w, m.SIG_B)
    cz = m.cont_max(w, m.SIG_B)
    check(b37 <= b33, 'B: raising Falcon cannot raise the integer optimum')
    check(Fraction(b33, m.LCM) <= cw < TARGET, 'B: W3.3 integer optimum within ceiling below 1.2')
    check(sum(mix37[k] * W37[k] for k in KEYS) <= w, 'B: W3.7 optimum fits budget')
    check(Fraction(bz, m.LCM) <= cz, 'B: bytes-only optimum within its ceiling')
    check(claim > cz, 'B: claim above the bytes-only ceiling')
    bounds = {
        'block_wu': w, 'claimed_ratio': S443[3],
        'binding_products': {'w33': {k: prod33[k] for k in KEYS}, 'w37': {k: prod37[k] for k in KEYS}},
        'w33_ceiling': str(cw), 'w33_ceiling_float': round(float(cw), 8),
        'w33_int_opt': {'work': round(b33 / m.LCM, 8), 'ml': mix33[ML], 'falcon': mix33[FAL], 'slh': mix33[SLH]},
        'w37_int_opt': {'work': round(b37 / m.LCM, 8), 'ml': mix37[ML], 'falcon': mix37[FAL], 'slh': mix37[SLH]},
        'bytes_only_ceiling_float': round(float(cz), 8),
        'bytes_only_int_opt': {'work': round(bz / m.LCM, 8), 'ml': mixz[ML], 'falcon': mixz[FAL], 'slh': mixz[SLH]},
        'claim_over_w33_ceiling': round(float(claim / cw), 3),
        'claim_over_bytes_only_ceiling': round(float(claim / cz), 3),
    }
    log('B: ceiling %.6f int33 %.6f int37 %.6f bytes-only %.6f | claim %s'
        % (float(cw), b33 / m.LCM, b37 / m.LCM, float(cz), S443[3]))

    # ------------------------------------------------------------ C. classifier vectors (W3.4 unchanged)
    vec = [
        ('shard_443_digest_row', {'block_wu': w, 'claimed_ratio': S443[3]}, 'UNREACHABLE'),
        ('shard_493_digest_row_labelled_safe', {'block_wu': w, 'claimed_ratio': S493[3]}, 'UNREACHABLE'),
        ('w37_optimal_mix_exact', {'block_wu': w, 'claimed_ratio': str(Fraction(b37, m.LCM)),
                                   'counts': dict(mix37)}, 'CONFORMING_SAFE'),
        ('w37_optimal_mix_with_443_claim', {'block_wu': w, 'claimed_ratio': S443[3],
                                            'counts': dict(mix37)}, 'RATIO_MISMATCH'),
        ('ml_786_fits', {'block_wu': w, 'claimed_ratio': str(Fraction(786, 1024)), 'counts': {ML: 786}},
         'CONFORMING_SAFE'),
        ('ml_787_over_budget', {'block_wu': w, 'claimed_ratio': str(Fraction(787, 1024)), 'counts': {ML: 787}},
         'INVALID_COUNTS'),
        ('claim_at_ceiling', {'block_wu': w, 'claimed_ratio': str(cw)}, 'SAFE_CLAIM'),
    ]
    cls = []
    for name, rep, want in vec:
        got = m.classify(rep)
        check(got == want, 'C: %s expected %s got %s' % (name, want, got))
        cls.append({'vector': name, 'expected': want, 'got': got})
    label_493 = {'exploit_found': S493[1], 'ratio': S493[3],
                 'label_follows_ratio_gt_1.2': S493[1] == (Fraction(S493[3]) > TARGET),
                 'ratio_above_w33_ceiling': Fraction(S493[3]) > cw}
    check(label_493['label_follows_ratio_gt_1.2'], 'C: shard 493 label follows ratio > 1.2')
    log('C: %d/%d vectors match' % (sum(x['got'] == x['expected'] for x in cls), len(cls)))

    # ------------------------------------------------------------ D. Z3 integer: metered checks + SR-1 carriers
    min_carrier = D_R105 + SKEL + U_CHAIN * 2
    check(min_carrier == 2_563_861, 'D: smallest SR-1 carrier charge 2,563,861 WU')
    check(min_carrier > w, 'D: smallest carrier exceeds shard 443 block weight')
    L = m.LCM

    def solve(budget, extra, carriers=True):
        n = {k: z3.Int('n_' + k[:3]) for k in KEYS}
        e = z3.Int('e')
        s = z3.Solver()
        s.add(*[n[k] >= 0 for k in KEYS], e >= 0)
        if not carriers:
            s.add(e == 0)
        s.add(e * min_carrier + z3.Sum([n[k] * W37[k] for k in KEYS]) <= budget)
        val = z3.Sum([n[k] * (L // m.HONEST[k]) for k in KEYS])
        work125 = 125 * val + 96 * L * e  # 125 * L * (metered work + 0.768 per carrier)
        s.add(extra(val, e, work125))
        return str(s.check())

    zr = {
        'Z1_reach_claim_2560k': solve(w, lambda v, e, x: x * claim.denominator > 125 * claim.numerator * L),
        'Z2_reach_1.2_2560k': solve(w, lambda v, e, x: x > 150 * L),
        'Z3_exceed_w37_int_opt_2560k': solve(w, lambda v, e, x: v > b37, carriers=False),
        'Z3b_attain_w37_int_opt_2560k': solve(w, lambda v, e, x: v == b37, carriers=False),
        'Z4_sr1_carrier_fits_2560k': solve(w, lambda v, e, x: e >= 1),
        'Z5_sr1_carrier_fits_4M_control': solve(MAX_W, lambda v, e, x: e >= 1),
        'Z6_4M_carrier_plus_metered_reach_1.2': solve(MAX_W, lambda v, e, x: x > 150 * L),
        'Z7_4M_carrier_plus_metered_reach_1.19_control': solve(MAX_W, lambda v, e, x: z3.And(e >= 1, 100 * x >= 125 * 119 * L)),
    }
    want = {'Z1_reach_claim_2560k': 'unsat', 'Z2_reach_1.2_2560k': 'unsat',
            'Z3_exceed_w37_int_opt_2560k': 'unsat', 'Z3b_attain_w37_int_opt_2560k': 'sat',
            'Z4_sr1_carrier_fits_2560k': 'unsat', 'Z5_sr1_carrier_fits_4M_control': 'sat',
            'Z6_4M_carrier_plus_metered_reach_1.2': 'unsat',
            'Z7_4M_carrier_plus_metered_reach_1.19_control': 'sat'}
    for k, v in want.items():
        check(zr[k] == v, 'D: %s expected %s got %s' % (k, v, zr[k]))
    fill = MAX_W - min_carrier
    combo_cont = SR1_CAP + Fraction(fill, prod37[ML])
    check(combo_cont < TARGET, 'D: 4M carrier + continuous metered fill below 1.2')
    log('D: %s | 4M carrier+fill cont %.6f' % (zr, float(combo_cont)))

    disposition = 'CLEARED_UNREACHABLE' if not FAILS else 'OPEN'
    report = {
        'schema': 'sitoshi/specs/sit-bip-0001-w3.7-t005-shard443/1',
        'spec': 'SIT-BIP-0001 W3.7: T-005 shard 443 disposition; 0 consensus bytes; no new rule',
        'source_sha256': sha(Path(__file__)),
        'sources_sha256': {p.name: sha(p) for p in (W34, R105, F1)},
        'digest_rows': {'443': list(S443), '493': list(S493)},
        'static': static, 'bounds_2560k': bounds, 'classifier_vectors': cls,
        'shard_493_label_audit': label_493,
        'sr1': {'d_prime': D_R105, 'min_carrier_charge_wu': min_carrier, 'cap': str(SR1_CAP),
                'carriers_fit_in_2560k': 0, 'carrier_plus_fill_4M_continuous': round(float(combo_cont), 6)},
        'z3': zr, 'z3_version': z3.get_version_string(),
        'disposition_443': disposition,
        'scope': ('Metered PQ checks under W3.3 and the R6.5.F1 Falcon price; SR-1 carriers at the R10.5 charge and cap. '
                  'FE-1 and legacy quadratic sighash out of scope. Community code not fetched or executed.'),
        'fails': FAILS, 'status': 'PASS' if not FAILS else 'FAIL',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if FAILS:
        print('FAIL: W3.7 | %d failures | first: %s' % (len(FAILS), FAILS[0]))
        sys.exit(1)
    print('PASS: W3.7 | shard 443 %s | ceiling %.6f int %.6f bytes-only %.6f vs claim %s | min SR-1 carrier %d WU > %d | '
          '4M carrier+fill %.6f | %d vectors | z3 ok | %.1f s'
          % (disposition, float(cw), b37 / m.LCM, float(cz), S443[3], min_carrier, w,
             float(combo_cont), len(cls), time.time() - T0))


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''Red-Team admission audit of V2 community digest rows T-001 (verify timing) and T-002 (fuzz).

Every row below is labelled BENCHMARK_OK or FUZZ_CLEAN with peer_ok=3. This script runs no
external code. It asks whether each row could count as evidence:
  1. reference: liboqs verify medians on this pod for ML-DSA-44, Falcon-padded-512 and
     SLH-DSA-SHA2-128s, each with a mutated-signature reject;
  2. hardware floor: the fewest SHA-256 compressions any SLH-DSA-SHA2-128s verify must run
     (FIPS 205 parameters, seed midstate free, H_msg ignored), priced at 32 sha256rnds2 per
     compression, 4 per cycle, 6 GHz;
  3. T-001 gate: timing keys present and positive, each at least pod/16, SLH at least the
     hardware floor, SLH/Falcon and SLH/ML-DSA ratios within 4x of the pod ratios;
  4. T-002 gate: a clean label needs zero violations, max_ratio <= 1.2, a nonzero measurement
     and a declared predicate; Z3 shows no single threshold explains shards 25 and 121.
'''
import hashlib
import json
import math
import statistics
import time
from fractions import Fraction
from pathlib import Path

import oqs
import z3

TARGET = Fraction(6, 5)
SPEED_ALLOWANCE = 16
RATIO_BAND = 4
ARCH_OK = {'x86_64', 'aarch64', 'arm64', 'riscv64'}
KEYS = ('ml_dsa_verify_us', 'falcon_verify_us', 'slh_verify_us')
ALGS = {'ml_dsa_verify_us': ('ML-DSA-44',),
        'falcon_verify_us': ('Falcon-padded-512',),
        'slh_verify_us': ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple')}

# Verbatim from the V2 Core Digest after Turn 609. Rows 285 and 429 are truncated there.
T001 = [
    (285, '12d9451dbd76', {'ml_dsa_verify_us': 0.08800998330116272, 'falcon_verify_us': 0.0859145075082779,
                           'slh_verify_us': 0.08614733815193176, 'ml_dsa_p99_verify_us': 0.12782402336597443}),
    (429, 'acfe4de38e6e', {'cpu_arch': 'x86_64', 'cpu_model': 'IntelRXeonRPlatinum8470',
                           'ml_dsa_verify_us': 0, 'falcon_verify_us': 0, 'slh_verify_us': 0}),
    (283, '13813e849c74', {}),
    (416, 'eb4066a5e0bd', {}),
    (282, '170b8bdc4be3', {'cpu_arch': 'x86_64'}),
    (183, 'c87940a04a1b', {'cpu_arch': 'x86_64x86_64'}),
    (111, 'c800ccbab9d0', {'cpu_arch': 'x86_64'}),
    (167, '43f08f19912b', {'cpu_arch': 'x86_64'}),
]
# (shard, sha prefix, seed_start, seed_end, seeds_tested, violations_found, max_ratio)
T002 = [
    (151, 'ece2a43ed777', 1510000, 1519999, 10000, 0, 0),
    (54, '86adc8eb5376', 540000, 549999, 10000, 0, 0),
    (134, '7c62161716d9', 1340000, 1349999, 10000, 0, 1),
    (121, '091e2e6e74b8', 1210000, 1219999, 10000, 0, 76.66666666666667),
    (94, '2a533204e46f', 940000, 949999, 10000, 0, 1),
    (35, 'f3453c73a70e', 350000, 359999, 10000, 0, 0),
]
# Earlier digest row, archived in community_t005_exploit_triage.py.
PRIOR_T002_25 = (25, '6e5edf0aa5ec', 250000, 259999, 10000, 10000, 0.9666666666666667)


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def exact(x):
    return Fraction(repr(x)) if isinstance(x, float) else Fraction(x)


def slh_min_compressions():
    n, w, len1, len2, hp, d, k, a, adrs = 16, 16, 32, 3, 9, 7, 14, 12, 22

    def blocks(m):
        return -(-(adrs + m + 9) // 64)
    f, h, t_len, t_k = blocks(n), blocks(2 * n), blocks((len1 + len2) * n), blocks(k * n)
    steps = []
    for c in range(len1 * (w - 1) + 1):
        csum = c << 4
        digits = [(csum >> s) & 15 for s in (8, 4, 0)]
        steps.append(c + sum(15 - x for x in digits))
    wots = min(steps)
    fors = k * f + k * a * h + t_k
    layer = wots * f + t_len + hp * h
    return {'f_blocks': f, 'h_blocks': h, 't_len_blocks': t_len, 't_k_blocks': t_k, 'fors': fors,
            'wots_min_chain_steps': wots, 'per_layer': layer, 'layers': d, 'total': fors + d * layer}


def pick(names):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for name in names:
        if name in enabled:
            return name
    raise RuntimeError('none enabled: ' + ', '.join(names))


def reference():
    msg = hashlib.sha256(b'sitoshi-t001-reference').digest()
    out = {}
    for key, names in ALGS.items():
        alg = pick(names)
        reps = 40 if key == 'slh_verify_us' else 300
        with oqs.Signature(alg) as s:
            pk = s.generate_keypair()
            sig = s.sign(msg)
            bad = bytearray(sig)
            bad[len(bad) // 3] ^= 1
            require(not s.verify(msg, bytes(bad), pk), alg + ': mutated signature verified')
            for _ in range(5):
                s.verify(msg, sig, pk)
            ts = []
            for _ in range(reps):
                t0 = time.perf_counter_ns()
                ok = s.verify(msg, sig, pk)
                t1 = time.perf_counter_ns()
                require(ok, alg + ': genuine signature rejected')
                ts.append(t1 - t0)
        out[key] = {'alg': alg, 'reps': reps, 'median_us': statistics.median(ts) / 1000,
                    'min_us': min(ts) / 1000, 'sig_bytes': len(sig)}
    return out


def timer_floor_ns():
    pc = time.perf_counter_ns
    d = []
    for _ in range(20000):
        a = pc()
        b = pc()
        d.append(b - a)
    return statistics.median(d)


def admit_t001(m, ref, hw_floor_us):
    reasons = []
    missing = [k for k in KEYS if k not in m]
    if missing:
        reasons.append('missing:' + ','.join(missing))
    arch = m.get('cpu_arch')
    if arch is not None and arch not in ARCH_OK:
        reasons.append('cpu_arch:' + arch)
    vals = {k: m[k] for k in KEYS if k in m}
    bad = [k for k, v in vals.items() if not (isinstance(v, (int, float)) and math.isfinite(v) and v > 0)]
    if bad:
        reasons.append('nonpositive:' + ','.join(bad))
    if missing or bad:
        return reasons
    for k in KEYS:
        if vals[k] < ref[k]['median_us'] / SPEED_ALLOWANCE:
            reasons.append('below_pod_floor:' + k)
    if vals['slh_verify_us'] < hw_floor_us:
        reasons.append('below_sha256_floor:slh_verify_us')
    for other in ('falcon_verify_us', 'ml_dsa_verify_us'):
        got = vals['slh_verify_us'] / vals[other]
        want = ref['slh_verify_us']['median_us'] / ref[other]['median_us']
        if not (want / RATIO_BAND <= got <= want * RATIO_BAND):
            reasons.append('ratio:slh/' + other)
    return reasons


def admit_t002(row):
    shard, sha, start, end, tested, viol, max_ratio = row
    reasons = ['predicate_undeclared']
    if end - start + 1 != tested:
        reasons.append('seed_count')
    if viol:
        reasons.append('violations_under_clean_label')
    if exact(max_ratio) > TARGET:
        reasons.append('max_ratio_above_1.2_target')
    if max_ratio == 0:
        reasons.append('zero_measurement')
    return reasons


def z3_threshold():
    def q(x):
        f = exact(x)
        return z3.Q(f.numerator, f.denominator)
    m25, m121 = q(PRIOR_T002_25[6]), q(T002[3][6])
    t, r = z3.Reals('t r')
    res = []
    s = z3.Solver()
    s.add(r <= m25, r > t, m121 <= t)
    res.append(('one threshold t: shard 25 flags a ratio <= 0.967 and shard 121 clears 76.67', 'unsat', str(s.check())))
    s = z3.Solver()
    s.add(t == z3.Q(6, 5), m121 <= t)
    res.append(('shard 121 clean under the 1.2 target', 'unsat', str(s.check())))
    s = z3.Solver()
    s.add(m121 <= t)
    res.append(('shard 121 alone with a free threshold (sensitivity)', 'sat', str(s.check())))
    for name, want, got in res:
        require(want == got, name + ': ' + got)
    return [{'name': n, 'expected': w, 'result': g} for n, w, g in res]


def main():
    slh = slh_min_compressions()
    require(slh['wots_min_chain_steps'] == 45 and slh['total'] == 634, 'SLH compression count ' + str(slh))
    hw_floor_us = float(Fraction(slh['total'] * 32, 4 * 6000))
    ref = reference()
    med = {k: ref[k]['median_us'] for k in KEYS}
    slh_fal = med['slh_verify_us'] / med['falcon_verify_us']
    slh_ml = med['slh_verify_us'] / med['ml_dsa_verify_us']
    require(slh_fal >= 5 and slh_ml >= 5, 'pod SLH/Falcon or SLH/ML-DSA ratio below 5')
    require(ref['slh_verify_us']['min_us'] >= hw_floor_us, 'pod SLH verify beat the SHA-256 floor')

    rows = []
    for shard, sha, m in T001:
        reasons = admit_t001(m, ref, hw_floor_us)
        rows.append({'shard': shard, 'sha': sha, 'admitted': not reasons, 'reasons': reasons})
    by = {r['shard']: r['reasons'] for r in rows}
    require(not any(r['admitted'] for r in rows), 'a T-001 digest row passed the gate')
    require(by[285] == ['below_pod_floor:ml_dsa_verify_us', 'below_pod_floor:falcon_verify_us',
                        'below_pod_floor:slh_verify_us', 'below_sha256_floor:slh_verify_us',
                        'ratio:slh/falcon_verify_us', 'ratio:slh/ml_dsa_verify_us'], 'shard 285 ' + str(by[285]))
    require(by[429] == ['nonpositive:ml_dsa_verify_us,falcon_verify_us,slh_verify_us'], 'shard 429 ' + str(by[429]))
    require('cpu_arch:x86_64x86_64' in by[183], 'shard 183 arch')
    require(all(by[s][0].startswith('missing:') for s in (283, 416, 282, 183, 111, 167)), 'missing-key rows')

    controls = {'pod_div_8': {k: v / 8 for k, v in med.items()},
                'pod_times_3': {k: v * 3 for k, v in med.items()}}
    mutants = {'equalized_at_falcon': {k: med['falcon_verify_us'] for k in KEYS},
               'pod_div_32': {k: v / 32 for k, v in med.items()},
               'slh_key_dropped': {k: v for k, v in med.items() if k != 'slh_verify_us'}}
    ctl = {n: admit_t001(m, ref, hw_floor_us) for n, m in controls.items()}
    mut = {n: admit_t001(m, ref, hw_floor_us) for n, m in mutants.items()}
    require(all(not v for v in ctl.values()), 'control rejected: ' + str(ctl))
    require(all(v for v in mut.values()), 'mutant admitted: ' + str(mut))

    t2 = []
    for row in T002:
        reasons = admit_t002(row)
        cls = ('CONTRADICTED' if 'max_ratio_above_1.2_target' in reasons else
               'VACUOUS' if 'zero_measurement' in reasons else 'PREDICATE_UNDECLARED')
        t2.append({'shard': row[0], 'sha': row[1], 'max_ratio': row[6], 'class': cls, 'reasons': reasons})
    classes = {r['shard']: r['class'] for r in t2}
    require(classes == {151: 'VACUOUS', 54: 'VACUOUS', 134: 'PREDICATE_UNDECLARED', 121: 'CONTRADICTED',
                        94: 'PREDICATE_UNDECLARED', 35: 'VACUOUS'}, 'T-002 classes ' + str(classes))
    z = z3_threshold()

    reported_slh = T001[0][2]['slh_verify_us']
    reported_ratio = reported_slh / T001[0][2]['falcon_verify_us']
    pod_factor = med['slh_verify_us'] / reported_slh
    version = getattr(oqs, 'oqs_version', lambda: 'unknown')()
    out = {
        'schema': 'sitoshi/redteam-community-digest-admission/1',
        'self_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'liboqs': version,
        'pod_reference': ref,
        'pod_ratios': {'slh_over_falcon': round(slh_fal, 2), 'slh_over_ml_dsa': round(slh_ml, 2)},
        'timer_back_to_back_median_ns': timer_floor_ns(),
        'slh_sha256_floor': dict(slh, sha256rnds2_per_compression=32, per_cycle=4, ghz=6,
                                 floor_us=round(hw_floor_us, 4)),
        't001': {'rows': rows, 'admitted': 0, 'of': len(rows),
                 'shard285_slh_us': reported_slh, 'shard285_slh_over_falcon': round(reported_ratio, 4),
                 'shard285_slh_below_pod_factor': round(pod_factor, 1),
                 'shard285_slh_below_sha256_floor_factor': round(hw_floor_us / reported_slh, 2),
                 'controls': ctl, 'mutants': mut},
        't002': {'rows': t2, 'admitted': 0, 'of': len(t2), 'z3': z},
        'required_admission_rule': ('Count a T-001 row as timing evidence only if ml_dsa_verify_us, falcon_verify_us and '
                                    'slh_verify_us are present, finite, positive single-thread medians; each is at least '
                                    '1/16 of the Core pod median; slh_verify_us is at least the 634-compression SHA-256 '
                                    'floor; and SLH/Falcon and SLH/ML-DSA are within 4x of the pod ratios. Count a T-002 '
                                    'row as clean only if it declares its ratio numerator, denominator and threshold and '
                                    'reports zero violations with 0 < max_ratio <= 1.2. peer_ok=3 alone admits nothing.'),
        'scope': ('Metric-level audit of digest values; no external code executed. Pod medians include liboqs-python '
                  'call overhead, which is small next to the reported gap. The SHA-256 floor assumes a free seed '
                  'midstate and ignores H_msg, so it is a lower bound.'),
        'v0_4': 'unaffected as consensus text; these community rows must not be cited as timing or fuzz evidence',
        'v0_5_blockers': ['SIT-BIP-0102 R5.7-g4 logged-vsize fix (Turn 600)',
                          'SIT-BIP-0103 S23-m distinct-body meter (Turn 609)'],
        'verify_cmd': 'python3 implementation/redteam/community_t001_t002_digest_admission_audit.py',
    }
    print(json.dumps(out, indent=1, default=str))
    ml_us, fal_us, slh_us = med['ml_dsa_verify_us'], med['falcon_verify_us'], med['slh_verify_us']
    total = slh['total']
    print(f'PASS Red-Team community digest admission audit: liboqs {version}; pod verify ML-DSA-44 {ml_us:.1f} / '
          f'Falcon {fal_us:.1f} / SLH {slh_us:.1f} us (SLH/Falcon {slh_fal:.1f}x); SLH-128s needs >= {total} '
          f'SHA-256 compressions = {hw_floor_us:.3f} us at 6 GHz; T-001 admitted 0/{len(rows)} (shard 285 SLH '
          f'{reported_slh:.4f} us, SLH/Falcon {reported_ratio:.3f}x, {pod_factor:.0f}x below pod); T-002 admitted '
          f'0/{len(t2)}, shard 121 FUZZ_CLEAN at max_ratio 76.67; Z3 {len(z)}/3; controls 2/2 admitted, mutants 3/3 rejected')


if __name__ == '__main__':
    main()

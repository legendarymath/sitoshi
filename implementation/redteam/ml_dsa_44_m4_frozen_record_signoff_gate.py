#!/usr/bin/env python3
# Red-Team ML-DSA-M4: sign-off gate for the frozen SIT-BIP-0002 R6.5.M5 charge record
# (Falcon 1,471 / FE-1 1,641 / ML-DSA-44 3,834 / SLH-DSA-128s 7,976 WU).
# ML-DSA-M3 (T2098, rerun inside M5 at T2105) priced ML at 3,568 and 3,575 WU and SLH at 7,891 and 7,916 WU
# against the old 3,256/7,859 record, so MLM3-F1/F2 were blocking. M5 froze 3,834/7,976.
# Questions:
#   1. Do fresh native runs of ML-DSA-M3 (unchanged source) price at or below the frozen record?
#   2. Does a fresh run of the Architect's Python-timed R6.5.M3 harness, which produced the 3,834 sample,
#      price at or below it again? 3,834 is the ceiling of one sample (k = 1.169245) and covers k <= ~1.169337,
#      so one rerun above that shows the frozen value is a sample maximum, not a bound.
#   3. Do the exact ceilings and Z3 lemmas behind M5's handoff hold?
# Exit 0 iff this gate's own arithmetic and Z3 lemmas are consistent (harness well posed).
# MLM4_SIGNOFF_ML3834_SLH7976_FROZEN_RECORD_HOLDS releases the Red-Team ML-DSA item.
# MLM4_REPRICE_ML_<C>_SLH_<C> is a blocking reprice demand; MLM4_INCOMPLETE means a rerun gave no usable receipt.
# 0 consensus bytes.
import hashlib
import importlib.util
import json
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

T0 = time.time()
NL = chr(10)
ROOT = Path(__file__).resolve().parents[2]
M2P = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_m2_smt_loaded_mldsa_slh_ratio.py'
M3AP = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_m3_slh_contended_reprice.py'
MLM3P = ROOT / 'implementation' / 'redteam' / 'ml_dsa_44_m3_native_selfload_charge_gate.py'
M5P = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_m5_mldsa_record_handoff.py'
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3834, 'SLH': 7976}
OLD = {'FA': 1471, 'FE': 1641, 'ML': 3256, 'SLH': 7859}
M4_K = {'ML': [1.169245, 1.157179], 'SLH': [1.177911, 1.177911]}
M4_PRICE = {'ML': [3834, 3793], 'SLH': [7976, 7976]}
MLM3_ARCH = [{'turn': 2098, 'ml_hi95_k': 1.0913515, 'ml': 3568, 'slh': 7891},
             {'turn': 2105, 'ml_hi95_k': 1.0933007, 'ml': 3575, 'slh': 7916}]
N_NATIVE = 2
T005 = [(441, 2990000, 398835038.799), (354, 3200000, 1100.831), (443, 2560000, 82.831),
        (414, 1280000, 51507796.337), (524, 40145, 4181.492)]
MLM3_KEYS = ('pooled_k', 'pricing', 'worst', 'verdict', 'fails')
M3A_KEYS = ('record_in', 'checks', 'fails', 'rule')
ARMS = ('V', 'M', 'K')
ALGS = ('ML', 'SLH')
FAILS, BLOCK, checks = [], [], {}


def log(msg):
    sys.stderr.write('[rt-mlm4 %7.2fs] %s%s' % (time.time() - T0, msg, NL))
    sys.stderr.flush()


def need(name, ok):
    checks[name] = bool(ok)
    if not ok:
        FAILS.append(name)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()[:16]


spec = importlib.util.spec_from_file_location('r65m2_for_mlm4', str(M2P))
m2 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m2)
W = {'ML': m2.W_ML, 'SLH': m2.W_SLH}


def kmax(c, w):
    return 1 + (Fr(c) * m2.ALPHA / w - 1) / m2.SPREAD


def works(kml, kslh):
    return dict(m2.WK, ML=m2.W_ML * m2.factor(kml), SLH=m2.W_SLH * m2.factor(kslh))


def ceiling(d, ch):
    v = {a: Fr(d, ch[a] * m2.H[a]) for a in ('FA', 'ML', 'SLH')}
    b = max(v, key=v.get)
    return b, v[b]


def receipt_in(text, keys):
    dec, best, off = json.JSONDecoder(), None, 0
    for line in text.splitlines(True):
        if line.startswith('{'):
            try:
                obj, _ = dec.raw_decode(text, off)
                if isinstance(obj, dict) and all(k in obj for k in keys):
                    best = obj
            except ValueError:
                pass
        off += len(line)
    return best


def run(path):
    t = time.time()
    try:
        p = subprocess.run([sys.executable, str(path)], cwd=str(ROOT), capture_output=True, text=True, timeout=900)
        return p.returncode, p.stdout, p.stderr, round(time.time() - t, 1)
    except subprocess.TimeoutExpired:
        return -9, '', 'timeout', round(time.time() - t, 1)


def main():
    srcs = (M2P, M3AP, MLM3P, M5P)
    need('A0_sources_present', all(p.exists() for p in srcs))
    out = {'gate': 'Red-Team ML-DSA-M4',
           'record_under_test': {'falcon_512': 1471, 'fe1_0xc4': 1641, 'ml_dsa_44': 3834, 'slh_dsa_128s': 7976},
           'record_before_m5': {'falcon_512': 1471, 'fe1_0xc4': 1641, 'ml_dsa_44': 3256, 'slh_dsa_128s': 7859},
           'rule': 'price(k) = ceil((2306/H)*(1+1.05*(k-1))/alpha), alpha = 3459/5e6; a run blocks if its price exceeds the frozen charge',
           'sources_sha256_16': {p.name: sha(p) for p in srcs}}

    # A. static arithmetic on archived samples
    need('A1_m2_constants', (m2.C_FA, m2.C_FE, m2.C_ML, m2.C_SLH) == (1471, 1641, 3256, 7859)
         and m2.H == {'FA': 2306, 'ML': 1024, 'SLH': 496})
    need('A2_m4_samples_price', [m2.creq(k, W['ML']) for k in M4_K['ML']] == M4_PRICE['ML']
         and [m2.creq(k, W['SLH']) for k in M4_K['SLH']] == M4_PRICE['SLH'])
    need('A3_mlm3_archive_ml_prices', [m2.creq(a['ml_hi95_k'], W['ML']) for a in MLM3_ARCH] == [a['ml'] for a in MLM3_ARCH])
    need('A4_frozen_is_max_of_sources',
         FROZEN['ML'] == max([3256] + M4_PRICE['ML'] + [a['ml'] for a in MLM3_ARCH])
         and FROZEN['SLH'] == max([7859] + M4_PRICE['SLH'] + [a['slh'] for a in MLM3_ARCH]))
    km = {a: kmax(FROZEN[a], W[a]) for a in ALGS}
    need('A5_frozen_covers_m4_worst_sample', all(Fr(max(M4_K[a])) <= km[a] for a in ALGS))
    out['k_covered_by_frozen'] = {a: round(float(km[a]), 7) for a in ALGS}
    out['k_margin_over_m4_sample'] = {a: round(float(km[a] - Fr(max(M4_K[a]))), 7) for a in ALGS}
    log('A: covered k %s | margin over M4 sample %s' % (out['k_covered_by_frozen'], out['k_margin_over_m4_sample']))

    # B. exact ceilings behind the M5 handoff
    b4, v4 = ceiling(4000000, FROZEN)
    b4o, v4o = ceiling(4000000, OLD)
    b25, v25 = ceiling(2560000, FROZEN)
    need('B1_4M_falcon_binds_1.179201', b4 == 'FA' and round(float(v4), 6) == 1.179201)
    need('B2_4M_old_ml_bound_1.199708', b4o == 'ML' and round(float(v4o), 6) == 1.199708)
    need('B3_2560k_falcon_0.754689', b25 == 'FA' and round(float(v25), 6) == 0.754689)
    need('B4_ml_only_block_1228_to_1043', 4000000 // OLD['ML'] == 1228 and 4000000 // FROZEN['ML'] == 1043)
    need('B5_4M_ceiling_below_1.2', v4 < Fr(6, 5))
    out['ceilings'] = {'4M_frozen': [b4, round(float(v4), 6)], '4M_old': [b4o, round(float(v4o), 6)],
                       '2560k_frozen': [b25, round(float(v25), 6)],
                       'charge_x_H': {a: FROZEN[a] * m2.H[a] for a in ('FA', 'ML', 'SLH')}}
    out['t005_bytes_only_signature_ceiling_info'] = [
        {'shard': s, 'block_wu': d, 'claim': c, 'ceiling': round(float(ceiling(d, FROZEN)[1]), 6),
         'claim_above_ceiling': c > float(ceiling(d, FROZEN)[1])} for s, d, c in T005]
    log('B: ceilings %s' % json.dumps(out['ceilings']))

    # C. static Z3 at the M4 worst sample
    wk4 = works(max(M4_K['ML']), max(M4_K['SLH']))
    z = {'Z1_frozen_at_m4_worst': m2.z3_joint(FROZEN, wk4),
         'Z2_ml_3833_at_m4_worst': m2.z3_joint(dict(FROZEN, ML=3833), wk4),
         'Z3_slh_7975_at_m4_worst': m2.z3_joint(dict(FROZEN, SLH=7975), wk4),
         'Z4_old_record_at_m4_worst': m2.z3_joint(OLD, wk4)}
    need('C1_z3_static', z == {'Z1_frozen_at_m4_worst': 'unsat', 'Z2_ml_3833_at_m4_worst': 'sat',
                              'Z3_slh_7975_at_m4_worst': 'sat', 'Z4_old_record_at_m4_worst': 'sat'})
    out['z3_static'] = z
    log('C: z3 %s' % z)

    # D. fresh native ML-DSA-M3 runs, unchanged source
    natives = []
    for i in range(N_NATIVE):
        rc, so, se, secs = run(MLM3P)
        r = receipt_in(so, MLM3_KEYS)
        rec = {'run': i, 'rc': rc, 'seconds': secs}
        if r is None:
            rec['stdout_tail'] = so[-400:]
            rec['stderr_tail'] = se[-400:]
        else:
            pool = r['pooled_k']
            kh = {a: max(pool[a][x][2] for x in ARMS) for a in ALGS}
            arm = {a: max(ARMS, key=lambda x: pool[a][x][2]) for a in ALGS}
            rec.update({'verdict': r['verdict'], 'fails': r['fails'], 'k_hi95': kh, 'worst_arm': arm,
                        'pooled_ml': pool['ML'], 'pooled_slh': pool['SLH'],
                        'indep_c_req_hi95': {a: m2.creq(kh[a], W[a]) for a in ALGS},
                        'mlm3_c_req_hi95': {a: r['pricing'][a]['c_req_hi95'] for a in ALGS}})
        natives.append(rec)
        log('D: native run %d rc %s %.1fs | %s | k_hi95 %s | indep %s | mlm3 %s' % (
            i, rc, secs, rec.get('verdict'), rec.get('k_hi95'), rec.get('indep_c_req_hi95'), rec.get('mlm3_c_req_hi95')))
    out['native_runs'] = natives
    good = [r for r in natives if r['rc'] == 0 and 'k_hi95' in r and r['fails'] == []]
    if len(good) < N_NATIVE:
        BLOCK.append('MLM4-I1 only %d of %d native ML-DSA-M3 runs gave a passing receipt' % (len(good), N_NATIVE))
    need('D1_native_indep_price_matches_mlm3', all(r['indep_c_req_hi95'] == r['mlm3_c_req_hi95'] for r in good))
    for r in good:
        for a in ALGS:
            if r['indep_c_req_hi95'][a] > FROZEN[a]:
                BLOCK.append('MLM4-F1 native run %d prices %s at %d WU > frozen %d' % (r['run'], a, r['indep_c_req_hi95'][a], FROZEN[a]))

    # E. fresh Architect R6.5.M3 run (Python per-verify timing, the source of the 3,834 sample)
    rc, so, se, secs = run(M3AP)
    r = receipt_in(so, M3A_KEYS)
    py = {'rc': rc, 'seconds': secs}
    if r is not None and r.get('k_star'):
        ks = r['k_star']
        py.update({'verdict': r.get('verdict'), 'fails': r.get('fails'), 'k_star': ks,
                   'k_star_source': r.get('k_star_source'), 'm3_price': r.get('price_of_record'),
                   'indep_price': {'ML': max(3256, m2.creq(ks['ML'], W['ML'])), 'SLH': max(7859, m2.creq(ks['SLH'], W['SLH']))}})
    else:
        py['stdout_tail'] = so[-400:]
        py['stderr_tail'] = se[-400:]
    out['python_m3_run'] = py
    log('E: python M3 rc %s %.1fs | %s | k* %s src %s | indep %s' % (
        rc, secs, py.get('verdict'), py.get('k_star'), py.get('k_star_source'), py.get('indep_price')))
    py_ok = rc == 0 and 'indep_price' in py and py.get('fails') == []
    if not py_ok:
        BLOCK.append('MLM4-I2 Architect R6.5.M3 rerun gave no passing receipt')
    else:
        mp = py['m3_price'] or {}
        need('E1_python_indep_price_matches_m3', py['indep_price']['ML'] == mp.get('ml_dsa_44')
             and py['indep_price']['SLH'] == mp.get('slh_dsa_128s'))
        for a in ALGS:
            if py['indep_price'][a] > FROZEN[a]:
                BLOCK.append('MLM4-F2 Python M3 rerun prices %s at %d WU > frozen %d (frozen value is a sample maximum)' % (
                    a, py['indep_price'][a], FROZEN[a]))

    # F. Z3 at the worst k over every source
    kml = [Fr(k) for k in M4_K['ML']] + [Fr(a['ml_hi95_k']) for a in MLM3_ARCH] + [Fr(x['k_hi95']['ML']) for x in good]
    ksl = [Fr(k) for k in M4_K['SLH']] + [Fr(x['k_hi95']['SLH']) for x in good]
    if py_ok:
        kml.append(Fr(py['k_star']['ML']))
        ksl.append(Fr(py['k_star']['SLH']))
    wml, wsl = max(kml), max(ksl)
    req = {'ML': max(FROZEN['ML'], m2.creq(wml, W['ML'])), 'SLH': max(FROZEN['SLH'], m2.creq(wsl, W['SLH']))}
    wkw = works(wml, wsl)
    zf = m2.z3_joint(FROZEN, wkw)
    exp = 'unsat' if (req['ML'] == FROZEN['ML'] and req['SLH'] == FROZEN['SLH']) else 'sat'
    need('F1_z3_frozen_at_worst_agrees_with_exact', zf == exp)
    zr = m2.z3_joint(dict(FROZEN, ML=req['ML'], SLH=req['SLH']), wkw)
    need('F2_z3_required_record_unsat', zr == 'unsat')
    out['worst_k'] = {'ML': round(float(wml), 7), 'SLH': round(float(wsl), 7)}
    out['k_margin_at_worst'] = {'ML': round(float(km['ML'] - wml), 7), 'SLH': round(float(km['SLH'] - wsl), 7)}
    out['required_record'] = {'falcon_512': 1471, 'fe1_0xc4': 1641, 'ml_dsa_44': req['ML'], 'slh_dsa_128s': req['SLH']}
    out['z3_final'] = {'Z5_frozen_at_worst': zf, 'Z5_expected': exp, 'Z6_required_at_worst': zr}

    if not BLOCK:
        verdict = 'MLM4_SIGNOFF_ML3834_SLH7976_FROZEN_RECORD_HOLDS'
    elif req['ML'] > FROZEN['ML'] or req['SLH'] > FROZEN['SLH']:
        verdict = 'MLM4_REPRICE_ML_%d_SLH_%d' % (req['ML'], req['SLH'])
    else:
        verdict = 'MLM4_INCOMPLETE'
    out.update({'checks': checks, 'fails': FAILS, 'blocking': BLOCK, 'verdict': verdict,
                'scope': ['x86-64 RunPod host; other agents uncontrolled in every arm',
                          'native arms: ML-DSA-M3 unchanged (Falcon, ML-DSA, SHAKE128 siblings); Python arm: Architect R6.5.M3 unchanged',
                          'Falcon 1,471 and FE-1 1,641 stay priced by F6/S3; consumer SMT parts remain with T-118M',
                          'T-005 rows are bytes-only signature ceilings, informational; W3.4 classifier dispositions are not re-run here',
                          '0 consensus bytes'],
                'runtime_s': round(time.time() - T0, 1)})
    print(json.dumps(out, indent=1, default=str))
    print('%s: ML-DSA-M4 | %s | native c_req %s | python %s | worst k %s | covered k %s | z3 %s/%s | blocking %s | %.1f s' % (
        'PASS' if not FAILS else 'FAIL', verdict, [x.get('indep_c_req_hi95') for x in natives], py.get('indep_price'),
        out['worst_k'], out['k_covered_by_frozen'], zf, zr, BLOCK, out['runtime_s']))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())

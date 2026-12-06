#!/usr/bin/env python3
# Red-Team ML-DSA-M5: predictive bound for the SIT-BIP-0002 R6.5 ML-DSA-44 / SLH-DSA-128s charges.
# M4 (T2112) found the frozen ML charge, 3,834 WU, is the rounded-up price of one Python-timed sample
# (k = 1.169245). It covers k <= 1.1693379. The T2112 Python rerun gave k = 1.171849 (3,843 WU): 1 of 3
# archived Python runs already exceeds the frozen coverage. With n exchangeable runs, the chance that the
# next run exceeds the sample maximum is 1/(n+1), so a sample-maximum freeze reopens on about 1 run in 4.
# M5 ends that loop. It reruns the Python R6.5.M3 harness N_PY times and native ML-DSA-M3 N_NATIVE times,
# pools every Python sample, and prices the one-sided 99% Student-t prediction bound for the NEXT run:
#   k_p99 = mean + t(0.99, n-1) * s * sqrt(1 + 1/n)
#   C = max(frozen, ceil((2306/H) * (1 + 1.05 * (max(k_p99, sample max) - 1)) / alpha))
# Z3 checks the demanded record at that bound, that 1 WU less fails, and that Falcon still binds the ceilings.
# MLM5_SIGNOFF_ML3834_SLH7976_PREDICTIVE_BOUND_HOLDS : frozen record already covers the bound (item released).
# MLM5_FREEZE_DEMAND_ML_<C>_SLH_<C>_P99 : one-shot blocking reprice; afterwards reopen only if k > k_trig(C).
# MLM5_INCOMPLETE : fewer than 2 fresh Python runs gave a passing receipt.
# Exit 0 iff this gate's own arithmetic and Z3 lemmas are consistent. 0 consensus bytes.
import hashlib
import importlib.util
import json
import math
import statistics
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
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3834, 'SLH': 7976}
PY_ARCH = {'ML': [(2100, 1.169245), (2100, 1.157179), (2112, 1.171849)],
           'SLH': [(2087, 1.177911)]}
NATIVE_ARCH = {'ML': [(2098, 1.0913515), (2105, 1.0933007), (2112, 1.0943183), (2112, 1.0929075)],
               'SLH': [(2112, 1.1689751), (2112, 1.1693139)]}
N_PY = 3
N_NATIVE = 1
Q = 0.99
T99 = {1: 31.821, 2: 6.965, 3: 4.541, 4: 3.747, 5: 3.365, 6: 3.143, 7: 2.998, 8: 2.896, 9: 2.821, 10: 2.764}
MLM3_KEYS = ('pooled_k', 'pricing', 'worst', 'verdict', 'fails')
M3A_KEYS = ('record_in', 'checks', 'fails', 'rule')
ARMS = ('V', 'M', 'K')
ALGS = ('ML', 'SLH')
FAILS, BLOCK, checks = [], [], {}


def log(msg):
    sys.stderr.write('[rt-mlm5 %7.2fs] %s%s' % (time.time() - T0, msg, NL))
    sys.stderr.flush()


def need(name, ok):
    checks[name] = bool(ok)
    if not ok:
        FAILS.append(name)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()[:16]


spec = importlib.util.spec_from_file_location('r65m2_for_mlm5', str(M2P))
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


def up7(x):
    return Fr(math.ceil(round(x * 10 ** 7, 3)), 10 ** 7)


def tq(df):
    try:
        from scipy.stats import t as st
        return float(st.ppf(Q, df)), 'scipy'
    except Exception:
        return T99[df], 'table'


def pred(xs):
    n = len(xs)
    m = statistics.fmean(xs)
    s = statistics.stdev(xs)
    t, src = tq(n - 1)
    kp = m + t * s * math.sqrt(1 + 1 / n)
    return {'n': n, 'mean': round(m, 7), 'sd': round(s, 7), 't': round(t, 4), 't_src': src,
            'k_p99': round(kp, 7), 'sample_max': max(xs),
            'p_next_above_max_distribution_free': round(1 / (n + 1), 4)}, up7(max(kp, max(xs)))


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
    srcs = (M2P, M3AP, MLM3P)
    need('A0_sources_present', all(p.exists() for p in srcs))
    out = {'gate': 'Red-Team ML-DSA-M5',
           'record_under_test': {'falcon_512': 1471, 'fe1_0xc4': 1641, 'ml_dsa_44': 3834, 'slh_dsa_128s': 7976},
           'rule': 'k_p99 = mean + t(0.99,n-1)*s*sqrt(1+1/n) over pooled Python R6.5.M3 hi95 samples; C = max(frozen, creq(max(k_p99, sample max)))',
           'sources_sha256_16': {p.name: sha(p) for p in srcs}}

    # A. static arithmetic on the archive
    need('A1_m2_constants', (m2.C_FA, m2.C_FE) == (1471, 1641) and m2.H == {'FA': 2306, 'ML': 1024, 'SLH': 496})
    need('A2_py_archive_prices', [m2.creq(k, W['ML']) for _, k in PY_ARCH['ML']] == [3834, 3793, 3843]
         and m2.creq(PY_ARCH['SLH'][0][1], W['SLH']) == 7976)
    km = {a: kmax(FROZEN[a], W[a]) for a in ALGS}
    need('A3_frozen_ml_covers_k_1.1693379', round(float(km['ML']), 7) == 1.1693379)
    exc = [k for _, k in PY_ARCH['ML'] if Fr(k) > km['ML']]
    need('A4_one_of_three_archived_python_ml_runs_exceeds_frozen', exc == [1.171849])
    need('A5_t_quantiles_match_table', all(abs(tq(d)[0] - T99[d]) < 0.002 for d in (2, 5, 8)))
    out['k_covered_by_frozen'] = {a: round(float(km[a]), 7) for a in ALGS}
    out['archive_exceedance'] = {'python_ml_runs': len(PY_ARCH['ML']), 'above_frozen_coverage': len(exc),
                                 'p_next_above_max_n3': 0.25}
    log('A: covered k %s | archived python ML above coverage %d/3' % (out['k_covered_by_frozen'], len(exc)))

    # B. fresh Python R6.5.M3 runs (unchanged Architect harness)
    py_runs = []
    for i in range(N_PY):
        rc, so, se, secs = run(M3AP)
        r = receipt_in(so, M3A_KEYS)
        rec = {'run': i, 'rc': rc, 'seconds': secs}
        if r is not None and r.get('worst_hi95_by_arm'):
            wh = r['worst_hi95_by_arm']
            live = {a: float(max(wh[a].values())) for a in ALGS}
            rec.update({'verdict': r.get('verdict'), 'fails': r.get('fails'), 'live_hi95': live,
                        'worst_arm': {a: max(wh[a], key=wh[a].get) for a in ALGS},
                        'price_live': {a: m2.creq(live[a], W[a]) for a in ALGS}})
        else:
            rec['stdout_tail'] = so[-400:]
            rec['stderr_tail'] = se[-400:]
        py_runs.append(rec)
        log('B: python run %d rc %s %.1fs | %s | live hi95 %s | price %s' % (
            i, rc, secs, rec.get('verdict'), rec.get('live_hi95'), rec.get('price_live')))
    out['python_runs'] = py_runs
    good_py = [r for r in py_runs if r['rc'] == 0 and 'live_hi95' in r and r.get('fails') == []]

    # C. fresh native ML-DSA-M3 run(s) (unchanged Red-Team harness)
    nat_runs = []
    for i in range(N_NATIVE):
        rc, so, se, secs = run(MLM3P)
        r = receipt_in(so, MLM3_KEYS)
        rec = {'run': i, 'rc': rc, 'seconds': secs}
        if r is not None:
            pool = r['pooled_k']
            kh = {a: max(pool[a][x][2] for x in ARMS) for a in ALGS}
            rec.update({'verdict': r['verdict'], 'fails': r['fails'], 'k_hi95': kh,
                        'indep_c_req_hi95': {a: m2.creq(kh[a], W[a]) for a in ALGS},
                        'mlm3_c_req_hi95': {a: r['pricing'][a]['c_req_hi95'] for a in ALGS}})
        else:
            rec['stdout_tail'] = so[-400:]
            rec['stderr_tail'] = se[-400:]
        nat_runs.append(rec)
        log('C: native run %d rc %s %.1fs | %s | k_hi95 %s | price %s' % (
            i, rc, secs, rec.get('verdict'), rec.get('k_hi95'), rec.get('indep_c_req_hi95')))
    out['native_runs'] = nat_runs
    good_nat = [r for r in nat_runs if r['rc'] == 0 and 'k_hi95' in r and r['fails'] == []]
    need('C1_native_indep_price_matches_mlm3', all(r['indep_c_req_hi95'] == r['mlm3_c_req_hi95'] for r in good_nat))

    if len(good_py) < 2:
        BLOCK.append('MLM5-I1 only %d of %d fresh Python R6.5.M3 runs gave a passing receipt' % (len(good_py), N_PY))
        out.update({'checks': checks, 'fails': FAILS, 'blocking': BLOCK, 'verdict': 'MLM5_INCOMPLETE',
                    'runtime_s': round(time.time() - T0, 1)})
        print(json.dumps(out, indent=1, default=str))
        print('%s: ML-DSA-M5 | MLM5_INCOMPLETE | blocking %s' % ('PASS' if not FAILS else 'FAIL', BLOCK))
        return 0 if not FAILS else 1

    # D. pooled predictive bound
    samples = {a: [k for _, k in PY_ARCH[a]] + [r['live_hi95'][a] for r in good_py] for a in ALGS}
    nsamp = {a: [k for _, k in NATIVE_ARCH[a]] + [float(r['k_hi95'][a]) for r in good_nat] for a in ALGS}
    preds, kb = {}, {}
    for a in ALGS:
        preds[a], kb[a] = pred(samples[a])
    robust = {a: max(FROZEN[a], m2.creq(kb[a], W[a])) for a in ALGS}
    above = {a: [k for k in samples[a] if Fr(k) > km[a]] for a in ALGS}
    need('D1_bound_covers_every_sample', all(Fr(k) <= kb[a] for a in ALGS for k in samples[a] + nsamp[a]))
    out['python_samples'] = samples
    out['native_samples'] = nsamp
    out['prediction'] = preds
    out['k_bound'] = {a: float(kb[a]) for a in ALGS}
    out['samples_above_frozen_coverage'] = {a: len(above[a]) for a in ALGS}
    log('D: pred %s | bound %s | robust %s' % (json.dumps(preds), out['k_bound'], robust))

    # E. Z3 and ceilings for the demanded record
    rec_new = dict(FROZEN, ML=robust['ML'], SLH=robust['SLH'])
    wk = works(kb['ML'], kb['SLH'])
    z = {'Z1_demanded_at_bound': m2.z3_joint(rec_new, wk), 'Z3_frozen_at_bound': m2.z3_joint(FROZEN, wk)}
    need('E1_demanded_record_unsat_at_bound', z['Z1_demanded_at_bound'] == 'unsat')
    for a in ALGS:
        if robust[a] > FROZEN[a]:
            key = 'Z2_%s_minus_1_alone' % a
            z[key] = m2.z3_joint({a: robust[a] - 1}, {a: wk[a]})
            need('E2_%s_tight' % a, z[key] == 'sat')
    same = all(robust[a] == FROZEN[a] for a in ALGS)
    need('E3_frozen_at_bound_matches_exact', z['Z3_frozen_at_bound'] == ('unsat' if same else 'sat'))
    b4, v4 = ceiling(4000000, rec_new)
    b25, v25 = ceiling(2560000, rec_new)
    need('E4_falcon_binds_4M_1.179201', b4 == 'FA' and round(float(v4), 6) == 1.179201)
    need('E5_falcon_binds_2560k_0.754689', b25 == 'FA' and round(float(v25), 6) == 0.754689)
    need('E6_4M_ceiling_below_1.2', v4 < Fr(6, 5))
    trig = {a: kmax(robust[a], W[a]) for a in ALGS}
    need('E7_trigger_covers_bound', all(kb[a] <= trig[a] for a in ALGS))
    nat_ml_price = max(m2.creq(k, W['ML']) for k in nsamp['ML'])
    out['z3'] = z
    out['demanded_record'] = {'falcon_512': 1471, 'fe1_0xc4': 1641, 'ml_dsa_44': robust['ML'], 'slh_dsa_128s': robust['SLH']}
    out['reopen_trigger_k'] = {a: round(float(trig[a]), 7) for a in ALGS}
    out['ceilings'] = {'4M': [b4, round(float(v4), 6)], '2560k': [b25, round(float(v25), 6)],
                       'charge_x_H': {a: rec_new[a] * m2.H[a] for a in ('FA', 'ML', 'SLH')}}
    out['ml_only_block_checks'] = {'frozen': 4000000 // FROZEN['ML'], 'demanded': 4000000 // robust['ML']}
    out['ml_charge_over_native_max_price'] = {'native_max_price': nat_ml_price, 'demanded': robust['ML'],
                                              'excess_wu': robust['ML'] - nat_ml_price,
                                              'excess_pct': round(100.0 * (robust['ML'] - nat_ml_price) / nat_ml_price, 3)}

    if same:
        verdict = 'MLM5_SIGNOFF_ML3834_SLH7976_PREDICTIVE_BOUND_HOLDS'
    else:
        verdict = 'MLM5_FREEZE_DEMAND_ML_%d_SLH_%d_P99' % (robust['ML'], robust['SLH'])
        for a in ALGS:
            if robust[a] > FROZEN[a]:
                BLOCK.append('MLM5-F1 %s 99%% prediction bound k=%.7f prices %d WU > frozen %d' % (
                    a, float(kb[a]), robust[a], FROZEN[a]))
    out.update({'checks': checks, 'fails': FAILS, 'blocking': BLOCK, 'verdict': verdict,
                'scope': ['x86-64 RunPod host; other agents uncontrolled in every run',
                          'Python arm: Architect R6.5.M3 unchanged; native arm: Red-Team ML-DSA-M3 unchanged',
                          'prediction bound assumes exchangeable, roughly normal run-level hi95 values; distribution-free 1/(n+1) also reported',
                          'Falcon 1,471 and FE-1 1,641 stay priced by F6/S3',
                          '0 consensus bytes'],
                'runtime_s': round(time.time() - T0, 1)})
    print(json.dumps(out, indent=1, default=str))
    print('%s: ML-DSA-M5 | %s | n %s | k_p99 %s | bound %s | demanded %s | trig %s | 4M %s | z3 %s | blocking %s | %.1f s' % (
        'PASS' if not FAILS else 'FAIL', verdict, {a: preds[a]['n'] for a in ALGS},
        {a: preds[a]['k_p99'] for a in ALGS}, out['k_bound'], robust, out['reopen_trigger_k'],
        out['ceilings']['4M'], z, BLOCK, out['runtime_s']))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())

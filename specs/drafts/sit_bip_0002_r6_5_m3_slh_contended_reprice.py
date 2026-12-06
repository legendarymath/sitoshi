#!/usr/bin/env python3
# SIT-BIP-0002 R6.5.M3: price SLH-DSA-128s (and re-check ML-DSA-44) for a busy sibling hyperthread.
# One constant changes, with 0 new witness bytes: C_SLH := max(7,859 witness-byte weight, contended cost).
# R6.5.M2 (T2087) measured k_hi95 = 1.177911 for the SLH/Falcon verify-time ratio with a SHA3 sibling.
# The 7,859 WU charge covers k only up to 1.16135, so M2 recorded a BREACH.
# M3 reruns M2's worker unchanged against four sibling loads: SHA3 (S), SHA-256 (H), SLH-DSA verifies (L)
# and ML-DSA verifies (M). It prices each algorithm with the F5 spread rule that priced Falcon:
#   C = max(floor, ceil((2306/H)*(1+1.05*(k*-1))/alpha)), where k* = worst hi95 over live arms and M2's archive.
# Z3 then checks the joint record (Falcon 1471, FE-1 1641, ML, SLH) against the measured works.
import os, sys, json, time, hashlib, importlib.util
import multiprocessing as mp
from fractions import Fraction as Fr
from math import isfinite
import numpy as np

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
M2_PATH = os.path.join(HERE, 'sit_bip_0002_r6_5_m2_smt_loaded_mldsa_slh_ratio.py')
_spec = importlib.util.spec_from_file_location('r65m2', M2_PATH)
m2 = importlib.util.module_from_spec(_spec)
sys.modules['r65m2'] = m2
_spec.loader.exec_module(m2)

ARCH_SLH_HI95 = Fr(1177911, 1000000)
ARCH_ML_HI95 = Fr(942333, 1000000)
SLH_FIELD = 7856 + 3
ARMS = ['A', 'S', 'H', 'L', 'M', 'A', 'M', 'L', 'H', 'S', 'A']
IDX = {a: [i for i, x in enumerate(ARMS) if x == a] for a in sorted(set(ARMS))}
LOADED = ['S', 'H', 'L', 'M']
N_LOAD = {'SLH': 8, 'ML': 32}
K_CAP = Fr(3, 2)

def log(msg):
    sys.stderr.write('[0002-m3 %7.2fs] %s%s' % (time.time() - T0, msg, chr(10)))
    sys.stderr.flush()

def k_trig(c, w):
    return 1 + (Fr(c) * m2.ALPHA / w - 1) / m2.SPREAD

def price(k, w, floor):
    return max(floor, m2.creq(k, w))

def works(k_ml, k_slh):
    return dict(m2.WK, ML=m2.W_ML * m2.factor(k_ml), SLH=m2.W_SLH * m2.factor(k_slh))

checks = {}
checks['S1_m2_record_1471_1641_3256_7859'] = (m2.C_FA, m2.C_FE, m2.C_ML, m2.C_SLH) == (1471, 1641, 3256, 7859)
checks['S2_slh_field_is_7859'] = SLH_FIELD == m2.C_SLH
checks['S3_arch_slh_prices_7976'] = m2.creq(ARCH_SLH_HI95, m2.W_SLH) == 7976
checks['S4_arch_ml_prices_floor_3256'] = price(ARCH_ML_HI95, m2.W_ML, m2.C_ML) == 3256
KT_7859 = k_trig(7859, m2.W_SLH)
KT_7976 = k_trig(7976, m2.W_SLH)
checks['S5_arch_breaches_7859'] = ARCH_SLH_HI95 > KT_7859
checks['S6_trigger_7976_tight'] = (m2.creq(KT_7976, m2.W_SLH) == 7976 and
                                   m2.creq(KT_7976 + Fr(1, 10 ** 9), m2.W_SLH) == 7977)
checks['S7_arch_within_7976'] = ARCH_SLH_HI95 <= KT_7976
checks['S8_z3_old_record_breaks_at_arch'] = m2.z3_joint(m2.CH, works(ARCH_ML_HI95, ARCH_SLH_HI95)) == 'sat'
checks['S9_z3_7976_holds_at_arch'] = m2.z3_joint(dict(m2.CH, SLH=7976), works(ARCH_ML_HI95, ARCH_SLH_HI95)) == 'unsat'

receipt = {
    'rule': 'C_alg = max(floor_alg, ceil((2306/H_alg)*(1+1.05*(k*-1))/alpha)); k* = max(live hi95 over S/H/L/M arms and cores, M2 archived hi95); floor_SLH = 7,859 witness bytes, floor_ML = 3,256',
    'record_in': {'falcon_512': m2.C_FA, 'fe1_0xc4': m2.C_FE, 'ml_dsa_44': m2.C_ML, 'slh_dsa_128s': m2.C_SLH},
    'k_trigger': {'SLH_7859': float(KT_7859), 'SLH_7976': float(KT_7976)},
    'archived_m2_hi95': {'SLH': float(ARCH_SLH_HI95), 'ML': float(ARCH_ML_HI95)},
}

def done():
    fails = [k for k, v in checks.items() if not v]
    receipt['checks'] = checks
    receipt['fails'] = fails
    if fails:
        receipt['verdict'] = 'R65M3_FAIL'
    receipt['sources_sha256'] = {'specs/drafts/sit_bip_0002_r6_5_m2_smt_loaded_mldsa_slh_ratio.py': hashlib.sha256(open(M2_PATH, 'rb').read()).hexdigest()}
    receipt['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(receipt, indent=1, default=str))
    print(('PASS' if not fails else 'FAIL') + ': R6.5.M3 | ' + str(receipt.get('verdict')) + ' | price ' + json.dumps(receipt.get('price_of_record')) + ' | k* ' + json.dumps(receipt.get('k_star')) + ' | worst ' + json.dumps(receipt.get('worst_hi95_by_arm')) + ' | z3 ' + json.dumps(receipt.get('z3')) + ' | failed ' + str(fails) + ' | ' + str(receipt['runtime_s']) + ' s')
    sys.exit(1 if fails else 0)

def loader(cpu, kind, fx, ready, stop, q_out):
    n = 0
    try:
        os.sched_setaffinity(0, {cpu})
        if kind in ('L', 'M'):
            import oqs
            L = fx['LOAD_' + ('SLH' if kind == 'L' else 'ML')]
            v = oqs.Signature(L['name'])
            m, s, p = L['msg'], L['sig'], L['pk']
            ready.set()
            while not stop.is_set():
                for i in range(len(p)):
                    v.verify(m[i], s[i], p[i])
                n += len(p)
        else:
            h = hashlib.sha3_256 if kind == 'S' else hashlib.sha256
            blob = bytes([0x5a]) * 1024
            ready.set()
            while not stop.is_set():
                for _ in range(256):
                    blob = h(blob).digest() * 32
                n += 256
        q_out.put((cpu, n))
    except Exception as e:
        ready.set()
        q_out.put((cpu, 'err ' + repr(e)))

def main():
    import oqs
    enabled = set(oqs.get_enabled_sig_mechanisms())
    names = {'FA': m2.pick(enabled, m2.FA_NAMES), 'ML': m2.pick(enabled, m2.ML_NAMES), 'SLH': m2.pick(enabled, m2.SLH_NAMES)}
    receipt['algorithms'] = names
    checks['L0_algs_enabled'] = all(names.values())
    log('static ' + json.dumps(checks) + ' | k_trig 7859 %.6f 7976 %.6f' % (float(KT_7859), float(KT_7976)))
    if not checks['L0_algs_enabled']:
        return done()
    t = time.time()
    fx = {a: m2.make(oqs, names[a], m2.NK[a], 'r65m3-' + a) for a in m2.ALGS}
    fx['LOAD_SLH'] = m2.make(oqs, names['SLH'], N_LOAD['SLH'], 'r65m3-load-slh')
    fx['LOAD_ML'] = m2.make(oqs, names['ML'], N_LOAD['ML'], 'r65m3-load-ml')
    ctrl = {a: m2.controls(oqs, fx[a]) for a in m2.ALGS}
    for key in ('LOAD_SLH', 'LOAD_ML'):
        ctrl[key] = m2.controls(oqs, fx[key])
    checks['L1_fixtures_verify'] = all(c[0] for c in ctrl.values())
    checks['L2_tampered_rejected'] = all(c[1] for c in ctrl.values())
    log('fixtures %.1fs | ctrl %s' % (time.time() - t, json.dumps(ctrl)))
    pairs, navail = m2.smt_pairs()
    receipt['logical_cpus'] = navail
    pairs = pairs[:m2.MAX_PAIRS]
    receipt['pairs_used'] = pairs
    checks['L3_smt_pairs_found'] = len(pairs) >= 1
    if not pairs or not checks['L1_fixtures_verify']:
        return done()
    ctx = mp.get_context('fork')
    res, loads, errs = [], [], []
    for ai, arm in enumerate(ARMS):
        ta = time.time()
        stop = ctx.Event()
        lq = ctx.Queue()
        lps = []
        if arm != 'A':
            for c, s in pairs:
                ev = ctx.Event()
                p = ctx.Process(target=loader, args=(s, arm, fx, ev, stop, lq), daemon=True)
                p.start()
                lps.append((p, ev))
            for p, ev in lps:
                ev.wait(60)
            time.sleep(0.5)
        wq = ctx.Queue()
        ws = [ctx.Process(target=m2.worker, args=(c, fx, wq), daemon=True) for c, _ in pairs]
        for w in ws:
            w.start()
        got = {}
        for _ in ws:
            cpu, st, out = wq.get(timeout=600)
            if st == 'ok':
                got[cpu] = out
            else:
                errs.append([arm, cpu, out])
        for w in ws:
            w.join(10)
        stop.set()
        rates = []
        for _ in lps:
            try:
                rates.append(lq.get(timeout=60))
            except Exception:
                rates.append(None)
        for p, _ in lps:
            p.join(5)
            if p.is_alive():
                p.terminate()
        res.append(got)
        loads.append({'arm': arm, 'loader_counts': rates})
        log('arm %d %s | workers %d/%d | loader counts %s | %.1fs' % (ai, arm, len(got), len(pairs), rates, time.time() - ta))
    receipt['loads'] = loads
    receipt['errors'] = errs
    checks['L4_no_worker_errors'] = (not errs) and all(len(g) == len(pairs) for g in res)
    cpus = [c for c, _ in pairs if all(c in g for g in res)]
    checks['L5_cores_analyzed'] = len(cpus) >= 1
    if not cpus:
        return done()
    rng = np.random.default_rng(20881)
    per = {}
    for c in cpus:
        rec = {}
        fa_idle = float(np.median(m2.absv(res, IDX['A'], c, 'FA')))
        rec['FA_idle_ns'] = round(fa_idle, 1)
        for alg in ('ML', 'SLH'):
            base = m2.ratios(res, IDX['A'], c, alg)
            rec[alg + '_idle_ratio_to_falcon'] = round(float(np.median(base)), 6)
            for arm in LOADED:
                k, lo, hi = m2.boot_k(base, m2.ratios(res, IDX[arm], c, alg), rng)
                rec[alg + '_k_' + arm] = [round(k, 6), round(lo, 6), round(hi, 6)]
        for arm in LOADED:
            rec['FA_abs_slowdown_' + arm] = round(float(np.median(m2.absv(res, IDX[arm], c, 'FA'))) / fa_idle, 6)
        per[c] = rec
    receipt['per_core'] = per
    flat = []
    for rec in per.values():
        for v in rec.values():
            flat.extend(v if isinstance(v, list) else [v])
    checks['L6_all_finite_positive'] = all(isfinite(x) and x > 0 for x in flat)
    worst = {alg: {arm: max(per[c][alg + '_k_' + arm][2] for c in cpus) for arm in LOADED} for alg in ('ML', 'SLH')}
    pts = {alg: {arm: max(per[c][alg + '_k_' + arm][0] for c in cpus) for arm in LOADED} for alg in ('ML', 'SLH')}
    receipt['worst_hi95_by_arm'] = worst
    receipt['worst_point_by_arm'] = pts
    live = {alg: Fr(max(worst[alg].values())) for alg in worst}
    k_star = {'SLH': max(live['SLH'], ARCH_SLH_HI95), 'ML': max(live['ML'], ARCH_ML_HI95)}
    receipt['k_star'] = {a: float(v) for a, v in k_star.items()}
    receipt['k_star_source'] = {a: ('live' if live[a] >= (ARCH_SLH_HI95 if a == 'SLH' else ARCH_ML_HI95) else 'm2_archive') for a in live}
    capped = any(v > K_CAP for v in k_star.values())
    c_slh = price(k_star['SLH'], m2.W_SLH, m2.C_SLH)
    c_ml = price(k_star['ML'], m2.W_ML, m2.C_ML)
    rec_new = dict(m2.CH, ML=c_ml, SLH=c_slh)
    wk = works(k_star['ML'], k_star['SLH'])
    Z = {'Z1_new_record_at_kstar': m2.z3_joint(rec_new, wk),
         'Z2_old_record_at_kstar': m2.z3_joint(m2.CH, wk)}
    if c_slh > m2.C_SLH:
        Z['Z3_slh_only_at_c_minus_1'] = m2.z3_joint({'SLH': c_slh - 1}, {'SLH': wk['SLH']})
    if c_ml > m2.C_ML:
        Z['Z4_ml_only_at_c_minus_1'] = m2.z3_joint({'ML': c_ml - 1}, {'ML': wk['ML']})
    receipt['z3'] = Z
    checks['P1_new_record_unsat'] = Z['Z1_new_record_at_kstar'] == 'unsat'
    checks['P2_slh_trigger_covers_kstar'] = k_star['SLH'] <= k_trig(c_slh, m2.W_SLH)
    checks['P3_slh_tight'] = (c_slh == m2.C_SLH) or Z.get('Z3_slh_only_at_c_minus_1') == 'sat'
    checks['P4_ml_tight'] = (c_ml == m2.C_ML) or Z.get('Z4_ml_only_at_c_minus_1') == 'sat'
    checks['P5_slh_at_least_archived_7976'] = c_slh >= 7976
    receipt['price_of_record'] = {'falcon_512': m2.C_FA, 'fe1_0xc4': m2.C_FE, 'ml_dsa_44': c_ml, 'slh_dsa_128s': c_slh}
    receipt['slh_reopen_trigger_k'] = float(k_trig(c_slh, m2.W_SLH))
    receipt['ml_reopen_trigger_k'] = float(k_trig(c_ml, m2.W_ML))
    receipt['slh_block_density'] = {'at_7859': m2.BLOCK // 7859, 'at_new': m2.BLOCK // c_slh}
    receipt['slh_surcharge_wu_per_check'] = c_slh - SLH_FIELD
    receipt['ml_handoff'] = ('ML-DSA-44 charge rises to %d; W3.4 ML-binding ceilings and SR-1 carrier charge must be recomputed' % c_ml) if c_ml > m2.C_ML else 'none: ML-DSA-44 stays 3,256'
    tag = 'R65M3_SLH_%s_%d_ML_%s_%d' % ('REPRICED' if c_slh > m2.C_SLH else 'HOLDS', c_slh, 'REPRICED' if c_ml > m2.C_ML else 'HOLDS', c_ml)
    receipt['verdict'] = ('R65M3_UNRESOLVED_K_ABOVE_CAP_' + tag) if capped else tag
    receipt['scope'] = [
        'x86-64 pod only; up to 8 physical cores, each measured with its own sibling idle or loaded',
        'loads: S = SHA3-256 loop, H = SHA-256 loop, L = SLH-DSA verifies (8 keys), M = ML-DSA verifies (32 keys)',
        'k is the loaded/idle change in alg/Falcon verify time; Falcon grinding stays priced by F6 at 1,471 WU',
        'liboqs-python per-call overhead dilutes Falcon and ML-DSA timings more than SLH-DSA timings',
        'consensus delta: the C_SLH constant only (W3.3-a becomes max(6,721, 7,859, contended cost)); no witness bytes added']
    done()

if __name__ == '__main__':
    main()

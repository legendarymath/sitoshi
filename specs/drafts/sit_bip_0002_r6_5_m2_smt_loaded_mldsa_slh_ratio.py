#!/usr/bin/env python3
# SIT-BIP-0002 R6.5.M2: does SMT sibling load erase ML-DSA-44's 3,256 WU charge headroom?
# 0 consensus bytes. Exact-rational + Z3 static section, then a live liboqs panel on paired hyperthreads.
# Work unit = one Falcon-512 verify under the same load (R6.5 normalization: LIM = 4e6*alpha = 1.2*2306).
# Per-item rule: (2306/H_alg) * (1 + 1.05*(k-1)) <= C_alg*alpha, with k = loaded/idle change in the
# alg/Falcon verify-time ratio. Verdicts are evidence for Red-Team; no charge is changed here.
import os, sys, json, time, hashlib
import multiprocessing as mp
from fractions import Fraction as Fr
from math import ceil, isfinite
import numpy as np
import z3

T0 = time.time()
ALPHA = Fr(3459, 5000000)
BLOCK = 4000000
LIM = BLOCK * ALPHA
H = {'FA': 2306, 'ML': 1024, 'SLH': 496}
D_MAX = Fr(163978, 10000000)
SPREAD = Fr(105, 100)
FE_ANCHOR = 1602
C_FA, C_FE, C_ML, C_SLH, C_SLH_COST = 1471, 1641, 3256, 7859, 6721
FA_NAMES = ['Falcon-padded-512', 'Falcon-512']
ML_NAMES = ['ML-DSA-44']
SLH_NAMES = ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']
ALGS = ['FA', 'ML', 'SLH']
NK = {'FA': 8, 'ML': 8, 'SLH': 4}
NLOAD = 96
ROUNDS = 100
BATCH = {'FA': 256, 'ML': 128, 'SLH': 24}
MAX_PAIRS = 8
ARMS = ['A', 'V', 'S', 'A', 'V']
IDX = {'A': [0, 3], 'V': [1, 4], 'S': [2]}
RANK = {'COVERED': 0, 'UNRESOLVED': 1, 'BREACH': 2}

def log(msg):
    sys.stderr.write('[0002-m2 %7.2fs] %s%s' % (time.time() - T0, msg, chr(10)))
    sys.stderr.flush()

def unit(a):
    return Fr(H['FA'], H[a])

def slack(c, w):
    return c * ALPHA / w - 1

def gmix(c):
    return c * ALPHA - 1

def pct(x):
    return round(float(x) * 100, 5)

W_FA = 1 + SPREAD * D_MAX
W_FE = FE_ANCHOR * ALPHA + Fr(3, 2) * gmix(C_FA)
W_ML = unit('ML')
W_SLH = unit('SLH')

checks = {}
checks['S1_lim_is_1p2_falcon_H'] = LIM == Fr(6, 5) * H['FA']
checks['S2_H_ml_unique_1024'] = [h for h in range(900, 1200) if ceil(Fr(20000000, 6 * h)) == C_ML] == [1024]
checks['S3_H_slh_gives_6721'] = ceil(Fr(20000000, 6 * H['SLH'])) == C_SLH_COST
checks['S4_H_fa_gives_1446'] = ceil(Fr(20000000, 6 * H['FA'])) == 1446
checks['S5_ml_item_covered_3256'] = W_ML <= C_ML * ALPHA
checks['S6_ml_item_breaks_3255'] = W_ML > 3255 * ALPHA
checks['S7_slh_item_covered_6721'] = W_SLH <= C_SLH_COST * ALPHA
checks['S8_falcon_item_covered_1471'] = W_FA <= C_FA * ALPHA
checks['S9_fe_item_covered_1641'] = W_FE <= C_FE * ALPHA
SL = {'ML_3256': slack(C_ML, W_ML), 'SLH_7859': slack(C_SLH, W_SLH), 'SLH_6721': slack(C_SLH_COST, W_SLH),
      'FA_1471': slack(C_FA, W_FA), 'FE_1641': slack(C_FE, W_FE)}
checks['S10_ml_tighter_than_falcon'] = SL['ML_3256'] < SL['FA_1471']

def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)

def z3_joint(charges, works):
    s = z3.Solver()
    w_o = z3.Real('w_o')
    n = {a: z3.Int('n_' + a) for a in charges}
    s.add(w_o >= 0)
    for a in n:
        s.add(n[a] >= 0)
    s.add(z3.Sum([z3.ToReal(n[a]) * charges[a] for a in n]) + w_o <= BLOCK)
    s.add(z3.Sum([z3.ToReal(n[a]) * q(works[a]) for a in n]) + w_o * q(ALPHA) > q(LIM))
    return str(s.check())

CH = {'FA': C_FA, 'FE': C_FE, 'ML': C_ML, 'SLH': C_SLH}
WK = {'FA': W_FA, 'FE': W_FE, 'ML': W_ML, 'SLH': W_SLH}
Z = {'Z1_joint_record_idle': z3_joint(CH, WK),
     'Z2_joint_slh_6721_idle': z3_joint(dict(CH, SLH=C_SLH_COST), WK),
     'Z3_joint_ml_3255_idle': z3_joint(dict(CH, ML=3255), WK)}
checks['Z_static_as_expected'] = (Z['Z1_joint_record_idle'] == 'unsat' and Z['Z2_joint_slh_6721_idle'] == 'unsat'
                                  and Z['Z3_joint_ml_3255_idle'] == 'sat')

receipt = {
    'rule': 'work(alg) = (2306/H_alg)*(1+1.05*(k-1)) <= C_alg*alpha; alpha = 3459/5e6; k = loaded/idle change in t_alg/t_falcon',
    'charges_of_record': {'falcon_512': C_FA, 'fe1_0xc4': C_FE, 'ml_dsa_44': C_ML, 'slh_dsa_128s_floor_w33': C_SLH, 'slh_dsa_128s_cost_rule': C_SLH_COST},
    'work_units_falcon_verifies': {'FA_ground_dmax': float(W_FA), 'FE': float(W_FE), 'ML': float(W_ML), 'SLH': float(W_SLH)},
    'slack_pct': {k: pct(v) for k, v in SL.items()},
    'z3': Z,
}

def done():
    fails = [k for k, v in checks.items() if not v]
    receipt['checks'] = checks
    receipt['fails'] = fails
    if fails:
        receipt['verdict'] = 'R65M2_FAIL'
    receipt['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(receipt, indent=1, default=str))
    w = receipt.get('worst', {})
    print(('PASS' if not fails else 'FAIL') + ': R6.5.M2 | ' + str(receipt.get('verdict')) + ' | slack ML ' + str(pct(SL['ML_3256'])) + '% SLH ' + str(pct(SL['SLH_7859'])) + '% | verdicts ' + json.dumps(receipt.get('verdicts')) + ' | worst ' + json.dumps(w) + ' | c_req ' + json.dumps(receipt.get('c_req_if_spread_rule_applied')) + ' | z3 ' + json.dumps(receipt.get('z3')) + ' | failed ' + str(fails) + ' | ' + str(receipt['runtime_s']) + ' s')
    sys.exit(1 if fails else 0)

def cpu_list(txt):
    out = []
    for part in txt.strip().split(','):
        if not part:
            continue
        if '-' in part:
            lo, hi = part.split('-')
            out.extend(range(int(lo), int(hi) + 1))
        else:
            out.append(int(part))
    return out

def smt_pairs():
    avail = sorted(os.sched_getaffinity(0))
    aset = set(avail)
    seen = set()
    pairs = []
    for c in avail:
        if c in seen:
            continue
        try:
            with open('/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list' % c) as f:
                sib = [s for s in cpu_list(f.read()) if s != c]
        except OSError:
            continue
        if len(sib) == 1 and sib[0] in aset and sib[0] not in seen:
            pairs.append((c, sib[0]))
            seen.update((c, sib[0]))
    return pairs, len(avail)

def pick(enabled, names):
    for n in names:
        if n in enabled:
            return n
    return None

def make(oqs, name, n, tag):
    d = {'name': name, 'pk': [], 'msg': [], 'sig': []}
    for i in range(n):
        s = oqs.Signature(name)
        pk = s.generate_keypair()
        m = hashlib.sha256((tag + '-' + str(i)).encode()).digest()
        d['pk'].append(pk)
        d['msg'].append(m)
        d['sig'].append(s.sign(m))
        try:
            s.free()
        except Exception:
            pass
    return d

def controls(oqs, d):
    v = oqs.Signature(d['name'])
    valid = all(v.verify(d['msg'][i], d['sig'][i], d['pk'][i]) for i in range(len(d['pk'])))
    rejected = True
    for i in range(len(d['pk'])):
        bad = bytearray(d['sig'][i])
        bad[len(bad) // 2] ^= 1
        try:
            ok = v.verify(d['msg'][i], bytes(bad), d['pk'][i])
        except Exception:
            ok = False
        rejected = rejected and not ok
    return valid, rejected

def worker(cpu, fx, q_out):
    try:
        os.sched_setaffinity(0, {cpu})
        import oqs
        vs = {a: oqs.Signature(fx[a]['name']) for a in ALGS}
        for a in ALGS:
            d = fx[a]
            for i in range(len(d['pk'])):
                if not vs[a].verify(d['msg'][i], d['sig'][i], d['pk'][i]):
                    raise RuntimeError('fixture rejected in worker: ' + a)
        out = {a: [] for a in ALGS}
        for r in range(ROUNDS):
            order = ALGS[r % 3:] + ALGS[:r % 3]
            for a in order:
                d = fx[a]
                v = vs[a]
                m, s, p = d['msg'], d['sig'], d['pk']
                k = len(p)
                b = BATCH[a]
                t = time.perf_counter_ns()
                for i in range(b):
                    j = i % k
                    v.verify(m[j], s[j], p[j])
                out[a].append((time.perf_counter_ns() - t) / b)
        q_out.put((cpu, 'ok', out))
    except Exception as e:
        q_out.put((cpu, 'err', repr(e)))

def loader(cpu, kind, fx, ready, stop, q_out):
    n = 0
    try:
        os.sched_setaffinity(0, {cpu})
        if kind == 'V':
            import oqs
            v = oqs.Signature(fx['FA']['name'])
            L = fx['LOAD']
            m, s, p = L['msg'], L['sig'], L['pk']
            ready.set()
            while not stop.is_set():
                for i in range(len(p)):
                    v.verify(m[i], s[i], p[i])
                n += len(p)
        else:
            blob = bytes([0x5a]) * 1024
            ready.set()
            while not stop.is_set():
                for _ in range(256):
                    blob = hashlib.sha3_256(blob).digest() * 32
                n += 256
        q_out.put((cpu, n))
    except Exception as e:
        ready.set()
        q_out.put((cpu, 'err ' + repr(e)))

def ratios(res, idxs, c, alg):
    out = []
    for i in idxs:
        o = res[i][c]
        out.extend(o[alg][r] / o['FA'][r] for r in range(len(o['FA'])))
    return out

def absv(res, idxs, c, alg):
    out = []
    for i in idxs:
        out.extend(res[i][c][alg])
    return out

def boot_k(a, b, rng, n=2000):
    a = np.asarray(a, dtype=float)
    b = np.asarray(b, dtype=float)
    k = float(np.median(b) / np.median(a))
    ia = rng.integers(0, len(a), (n, len(a)))
    ib = rng.integers(0, len(b), (n, len(b)))
    ks = np.median(b[ib], axis=1) / np.median(a[ia], axis=1)
    return k, float(np.percentile(ks, 2.5)), float(np.percentile(ks, 97.5))

def verdict(los, his, s):
    thr = 1 + float(s)
    if max(los) > thr:
        return 'BREACH'
    if max(his) <= thr:
        return 'COVERED'
    return 'UNRESOLVED'

def factor(k):
    k = Fr(k)
    return 1 + SPREAD * (k - 1) if k > 1 else Fr(1)

def creq(k, w):
    return ceil(factor(k) * w / ALPHA)

def main():
    import oqs
    enabled = set(oqs.get_enabled_sig_mechanisms())
    names = {'FA': pick(enabled, FA_NAMES), 'ML': pick(enabled, ML_NAMES), 'SLH': pick(enabled, SLH_NAMES)}
    receipt['algorithms'] = names
    checks['L0_algs_enabled'] = all(names.values())
    log('static ' + json.dumps(checks) + ' | slack% ' + json.dumps(receipt['slack_pct']) + ' | z3 ' + json.dumps(Z) + ' | algs ' + json.dumps(names))
    if not checks['L0_algs_enabled']:
        done()
    t = time.time()
    fx = {a: make(oqs, names[a], NK[a], 'r65m2-' + a) for a in ALGS}
    fx['LOAD'] = make(oqs, names['FA'], NLOAD, 'r65m2-load')
    ctrl = {a: controls(oqs, fx[a]) for a in ALGS}
    checks['L1_fixtures_verify'] = all(c[0] for c in ctrl.values())
    checks['L2_tampered_rejected'] = all(c[1] for c in ctrl.values())
    receipt['sig_bytes'] = {a: len(fx[a]['sig'][0]) for a in ALGS}
    log('fixtures %.1fs | ctrl %s | sig bytes %s' % (time.time() - t, json.dumps(ctrl), json.dumps(receipt['sig_bytes'])))
    pairs, navail = smt_pairs()
    receipt['logical_cpus'] = navail
    receipt['full_smt_pairs'] = len(pairs)
    pairs = pairs[:MAX_PAIRS]
    receipt['pairs_used'] = pairs
    checks['L3_smt_pairs_found'] = len(pairs) >= 1
    if not pairs or not checks['L1_fixtures_verify']:
        done()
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
        ws = [ctx.Process(target=worker, args=(c, fx, wq), daemon=True) for c, _ in pairs]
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
                rates.append(lq.get(timeout=30))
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
        done()
    rng = np.random.default_rng(20811)
    per = {}
    for c in cpus:
        rec = {}
        for alg in ('ML', 'SLH'):
            base = ratios(res, IDX['A'], c, alg)
            rec[alg + '_idle_ratio_to_falcon'] = round(float(np.median(base)), 6)
            for arm in ('V', 'S'):
                k, lo, hi = boot_k(base, ratios(res, IDX[arm], c, alg), rng)
                rec[alg + '_k_' + arm] = [round(k, 6), round(lo, 6), round(hi, 6)]
        fa_idle = float(np.median(absv(res, IDX['A'], c, 'FA')))
        rec['FA_idle_ns'] = round(fa_idle, 1)
        for arm in ('V', 'S'):
            rec['FA_abs_slowdown_' + arm] = round(float(np.median(absv(res, IDX[arm], c, 'FA'))) / fa_idle, 6)
        per[c] = rec
    receipt['per_core'] = per
    flat = []
    for rec in per.values():
        for v in rec.values():
            flat.extend(v if isinstance(v, list) else [v])
    checks['L6_all_finite_positive'] = all(isfinite(x) and x > 0 for x in flat)
    thr = {'ML': SL['ML_3256'], 'SLH': SL['SLH_7859']}
    ver = {}
    worst = {}
    for alg in ('ML', 'SLH'):
        worst[alg] = {'k_point_max': 0.0, 'k_hi95_max': 0.0}
        for arm in ('V', 'S'):
            los = [per[c][alg + '_k_' + arm][1] for c in cpus]
            his = [per[c][alg + '_k_' + arm][2] for c in cpus]
            pts = [per[c][alg + '_k_' + arm][0] for c in cpus]
            ver[alg + '_' + arm] = verdict(los, his, thr[alg])
            if alg == 'SLH':
                ver['SLH_cost6721_' + arm] = verdict(los, his, SL['SLH_6721'])
            worst[alg]['k_point_max'] = max(worst[alg]['k_point_max'], max(pts))
            worst[alg]['k_hi95_max'] = max(worst[alg]['k_hi95_max'], max(his))
    receipt['verdicts'] = ver
    receipt['worst'] = worst
    receipt['c_req_if_spread_rule_applied'] = {
        'ML_at_point': creq(worst['ML']['k_point_max'], W_ML), 'ML_at_hi95': creq(worst['ML']['k_hi95_max'], W_ML),
        'SLH_at_hi95': creq(worst['SLH']['k_hi95_max'], W_SLH), 'ML_record': C_ML, 'SLH_record': C_SLH}
    wk_live = dict(WK, ML=W_ML * factor(worst['ML']['k_hi95_max']), SLH=W_SLH * factor(worst['SLH']['k_hi95_max']))
    Z['Z4_joint_record_at_measured_hi95'] = z3_joint(CH, wk_live)
    receipt['z3'] = Z
    v_ml = max((ver['ML_V'], ver['ML_S']), key=lambda s: RANK[s])
    v_slh = max((ver['SLH_V'], ver['SLH_S']), key=lambda s: RANK[s])
    receipt['verdict'] = 'R65M2_ML_%s_SLH_%s' % (v_ml, v_slh)
    receipt['scope'] = [
        'x86-64 pod only; up to 8 distinct physical cores, each measured with its own sibling idle or loaded',
        'V arm: sibling verifies Falcon signatures from 96 keys; S arm: sibling runs a SHA3-256 loop',
        'unit is a plain Falcon verify under the same load; Falcon grinding is priced separately by F6 (1,471 WU)',
        'liboqs-python per-call overhead dilutes k toward 1; idle harness ratios are reported against archived 2306/H',
        'C_req values are what the F5 spread rule would give; no charge is changed by this file (Directive 9)']
    done()

if __name__ == '__main__':
    main()

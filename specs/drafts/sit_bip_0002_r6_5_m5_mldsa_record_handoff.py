#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5.M5: freeze the ML-DSA-44 charge of record and hand it to W3.4, W3.7 and SR-1.

M4 (Turn 2100) passed and froze SLH-DSA-128s at 7,976 WU. The same receipt repriced ML-DSA-44 from 3,256
to 3,834 WU: M3's two reruns measured ML-DSA/Falcon k* = 1.169245 and 1.157179 under a busy sibling
hyperthread, pricing 3,834 and 3,793 WU. M4's ml_handoff says W3.4's ML-binding ceilings and the SR-1
carrier result must be recomputed. Red-Team ML-DSA-M3 (Turn 2098) measures the same quantity a second,
independent way: native C timing with an ML-DSA self-load arm.

M5 adds no witness bytes and no new rule. It
  A. pins M2's record and reprices M4's archived k* values with M2's rule (must give 3,834 and 3,793);
  B. runs Red-Team's ML-DSA-M3 unchanged (one retry if the harness fails), parses its receipt and
     reprices its worst pooled hi95 for ML and SLH independently;
  C. freezes C_ML = max(3,256, M4 prices, ML-DSA-M3 price) and C_SLH = max(7,976, ML-DSA-M3 SLH price);
     Z3 must show the frozen record holds at the worst k from either source, that 1 WU less fails, and
     that the M2 record (3,256/7,859) fails;
  D. applies the new table with W3.4's unchanged helpers: binding product, continuous ceilings at every
     T-005 brake weight, the exact integer optimum at 2,560,000 WU, SR-1 carrier fit, and a Z3 integer check
     that one SR-1 carrier plus metered checks stays below 1.2x at 4,000,000 WU;
  E. lists files that still carry the 3,256 literal, for the Release Editor.
Exit 0 iff every check passes.
'''
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
M2P = HERE / 'sit_bip_0002_r6_5_m2_smt_loaded_mldsa_slh_ratio.py'
M4P = HERE / 'sit_bip_0002_r6_5_m4_slh_record_freeze.py'
W34P = HERE / 'sit_bip_0001_w3_4_t005_report_admission.py'
MLM3P = ROOT / 'implementation' / 'redteam' / 'ml_dsa_44_m3_native_selfload_charge_gate.py'
NL = chr(10)

# M4 receipt, Turn 2100 stdout: two M3 reruns
M4_ARCH = [{'run': 0, 'k': {'SLH': '1.177911', 'ML': '1.169245'}, 'price': {'slh': 7976, 'ml': 3834}},
           {'run': 1, 'k': {'SLH': '1.177911', 'ML': '1.157179'}, 'price': {'slh': 7976, 'ml': 3793}}]
M4_FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3834, 'SLH': 7976}
SLH_FLOOR = 7976
# T-005 brake rows in the current V2 digest: shard -> (block_wu, claimed ratio)
T005 = {354: (3200000, '1100.8310750959613'), 443: (2560000, '82.83063649898558'),
        414: (1280000, '51507796.33698228'), 524: (40145, '4181.492353233337'), 396: (750000, '62.5')}
MAX_W = 4000000
TARGET = Fr(6, 5)
D_R105, SKEL, U_CHAIN = 2560000, 533, 1664
SR1_CAP = Fr(96, 125)
W37_FAL = 1468
REF_INPUT_WU = 2658
checks = {}


def log(msg):
    sys.stderr.write('[0002-m5 %7.2fs] %s%s' % (time.time() - T0, msg, NL))
    sys.stderr.flush()


def need(name, cond):
    checks[name] = bool(cond)
    return bool(cond)


def load(name, p):
    spec = importlib.util.spec_from_file_location(name, str(p))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def parse_mlm3(out):
    dec = json.JSONDecoder()
    best = None
    for i, ch in enumerate(out):
        if ch != '{' or (i > 0 and out[i - 1] != NL):
            continue
        try:
            obj, _end = dec.raw_decode(out, i)
        except ValueError:
            continue
        if isinstance(obj, dict) and all(k in obj for k in ('audit', 'pricing', 'worst', 'verdict', 'fails')):
            best = obj
    return best


def run_mlm3():
    t = time.time()
    try:
        p = subprocess.run([sys.executable, str(MLM3P)], cwd=str(ROOT), capture_output=True, text=True, timeout=900)
        rc, out, err = p.returncode, p.stdout or '', p.stderr or ''
    except subprocess.TimeoutExpired as e:
        rc = 'timeout'
        out = e.stdout.decode('utf-8', 'replace') if isinstance(e.stdout, bytes) else (e.stdout or '')
        err = e.stderr.decode('utf-8', 'replace') if isinstance(e.stderr, bytes) else (e.stderr or '')
    summ = next((ln for ln in out.splitlines() if ln.startswith(('PASS: ML-DSA-M3', 'FAIL: ML-DSA-M3'))), None)
    return {'rc': rc, 'seconds': round(time.time() - t, 1), 'receipt': parse_mlm3(out) if out else None,
            'summary': summ, 'stdout_tail': out[-500:], 'stderr_tail': err[-500:]}


def sr1_solve(w34, table, budget, min_carrier, pred):
    keys, hon, lcm = w34.KEYS, w34.HONEST, w34.LCM
    n = {k: z3.Int('n%d' % i) for i, k in enumerate(keys)}
    e = z3.Int('e')
    s = z3.Solver()
    s.add(*[n[k] >= 0 for k in keys], e >= 0)
    s.add(e * min_carrier + z3.Sum([n[k] * table[k] for k in keys]) <= budget)
    val = z3.Sum([n[k] * (lcm // hon[k]) for k in keys])
    work125 = 125 * val + 96 * lcm * e
    s.add(pred(val, e, work125, lcm))
    return str(s.check())


def finish(receipt, verdict=None):
    fails = [k for k, v in checks.items() if not v]
    receipt['checks'] = checks
    receipt['fails'] = fails
    receipt['verdict'] = verdict if (verdict and not fails) else 'R65M5_FAIL'
    receipt['runtime_s'] = round(time.time() - T0, 1)
    print(json.dumps(receipt, indent=1, default=str))
    print(('PASS' if not fails else 'FAIL') + ': R6.5.M5 | ' + receipt['verdict'] + ' | '
          + json.dumps(receipt.get('headline', {}), default=str) + ' | failed ' + str(fails)
          + ' | ' + str(receipt['runtime_s']) + ' s')
    return 1 if fails else 0


def main():
    receipt = {'spec': 'SIT-BIP-0002 R6.5.M5: ML-DSA-44 charge of record and W3.4/W3.7/SR-1 handoff; 0 witness bytes',
               'rule': 'C_ML := max(3,256, price(k*_ML) over the M4 archive and live ML-DSA-M3); C_SLH := max(7,859, 7,976, price(k*_SLH) over both); price(k) = ceil((2306/H)*(1+1.05*(k-1))/alpha)'}
    srcs = [M2P, M4P, W34P, MLM3P]
    receipt['sources_sha256'] = {p.name: sha(p) for p in srcs}
    if not need('A0_sources_present', all(p.exists() for p in srcs)):
        return finish(receipt)
    m2 = load('r65m2_m5', M2P)
    w34 = load('w34_m5', W34P)

    # ---------------------------------------------------------------- A. archive
    need('A1_m2_record_in', (m2.C_FA, m2.C_FE, m2.C_ML, m2.C_SLH) == (1471, 1641, 3256, 7859))
    arch = []
    for r in M4_ARCH:
        ks, km = Fr(r['k']['SLH']), Fr(r['k']['ML'])
        arch.append({'run': r['run'], 'slh': max(m2.C_SLH, SLH_FLOOR, m2.creq(ks, m2.W_SLH)),
                     'ml': max(m2.C_ML, m2.creq(km, m2.W_ML))})
    need('A2_m4_archive_reprices_3834_3793',
         all(a['slh'] == r['price']['slh'] and a['ml'] == r['price']['ml'] for a, r in zip(arch, M4_ARCH)))
    m4src = M4P.read_text(errors='ignore')
    need('A3_m4_source_floor_and_handoff', 'SLH_FLOOR_M3 = 7976' in m4src and 'ml_handoff' in m4src)
    mlsrc = MLM3P.read_text(errors='ignore')
    need('A4_mlm3_pins_m2_record', 'C_ML, C_SLH = 3256, 7859' in mlsrc and 'SPREAD = F(105, 100)' in mlsrc)
    receipt['m4_archive'] = {'k': [r['k'] for r in M4_ARCH], 'reprice': arch}
    log('A: archive reprice %s | checks %s' % (arch, {k: v for k, v in checks.items()}))

    # ---------------------------------------------------------------- B. live Red-Team ML-DSA-M3
    attempts, live = [], None
    for i in range(2):
        a = run_mlm3()
        rc_ = a['receipt']
        ok = (a['rc'] == 0 and rc_ is not None and rc_.get('fails') == []
              and str(a['summary'] or '').startswith('PASS: ML-DSA-M3'))
        rec = {'attempt': i, 'rc': a['rc'], 'seconds': a['seconds'], 'ok': ok,
               'verdict': rc_.get('verdict') if rc_ else None, 'summary': a['summary']}
        if not ok:
            rec['stdout_tail'] = a['stdout_tail']
            rec['stderr_tail'] = a['stderr_tail']
        attempts.append(rec)
        log('B: attempt %d rc %s ok %s %.1fs | %s' % (i, a['rc'], ok, a['seconds'], (a['summary'] or '')[:300]))
        if ok:
            live = rc_
            break
    receipt['mlm3_attempts'] = attempts
    if not need('L1_mlm3_receipt_pass', live is not None):
        return finish(receipt)
    wst, pr = live['worst'], live['pricing']
    k_ml_live, k_slh_live = wst['ML']['pooled_hi95_max'], wst['SLH']['pooled_hi95_max']
    ind_ml, ind_slh = m2.creq(k_ml_live, m2.W_ML), m2.creq(k_slh_live, m2.W_SLH)
    need('L2_indep_price_matches_mlm3', ind_ml == pr['ML']['c_req_hi95'] and ind_slh == pr['SLH']['c_req_hi95'])
    receipt['mlm3'] = {'verdict': live.get('verdict'), 'pooled_k': live.get('pooled_k'), 'worst': wst,
                       'pricing': pr, 'indep_price': {'ml': ind_ml, 'slh': ind_slh},
                       'findings': [f.get('id') + (' BLOCKING' if f.get('blocking') else '') for f in live.get('findings', [])]}

    # ---------------------------------------------------------------- C. freeze
    k_ml = max([Fr(r['k']['ML']) for r in M4_ARCH] + [Fr(k_ml_live)])
    k_slh = max([Fr(r['k']['SLH']) for r in M4_ARCH] + [Fr(k_slh_live)])
    c_ml = max([m2.C_ML] + [a['ml'] for a in arch] + [ind_ml])
    c_slh = max([m2.C_SLH, SLH_FLOOR] + [a['slh'] for a in arch] + [ind_slh])
    need('P0_frozen_is_price_of_worst_k', c_ml == max(m2.C_ML, m2.creq(k_ml, m2.W_ML))
         and c_slh == max(m2.C_SLH, SLH_FLOOR, m2.creq(k_slh, m2.W_SLH)))
    need('P0b_ml_at_least_m4_3834', c_ml >= 3834)
    wk = dict(m2.WK, ML=m2.W_ML * m2.factor(k_ml), SLH=m2.W_SLH * m2.factor(k_slh))
    frozen = dict(m2.CH, ML=c_ml, SLH=c_slh)
    Z = {'Z1_frozen_at_worst_k': m2.z3_joint(frozen, wk),
         'Z2_m2_record_at_worst_k': m2.z3_joint(m2.CH, wk),
         'Z3_ml_only_c_minus_1': m2.z3_joint({'ML': c_ml - 1}, {'ML': wk['ML']}),
         'Z4_slh_only_c_minus_1': m2.z3_joint({'SLH': c_slh - 1}, {'SLH': wk['SLH']}),
         'Z5_m4_record_at_worst_k_info': m2.z3_joint(M4_FROZEN, wk)}
    need('P1_frozen_unsat', Z['Z1_frozen_at_worst_k'] == 'unsat')
    need('P2_m2_record_breaks', Z['Z2_m2_record_at_worst_k'] == 'sat')
    need('P3_ml_tight', Z['Z3_ml_only_c_minus_1'] == 'sat')
    need('P4_slh_tight', Z['Z4_slh_only_c_minus_1'] == 'sat')
    k_src = {'ML': 'mlm3_live' if Fr(k_ml_live) >= max(Fr(r['k']['ML']) for r in M4_ARCH) else 'm4_archive',
             'SLH': 'mlm3_live' if Fr(k_slh_live) > Fr('1.177911') else 'm4_archive'}
    receipt['frozen_record'] = {'falcon_512': m2.C_FA, 'fe1_0xc4': m2.C_FE, 'ml_dsa_44': c_ml, 'slh_dsa_128s': c_slh}
    receipt['worst_k'] = {'ML': float(k_ml), 'SLH': float(k_slh), 'source': k_src}
    receipt['z3'] = Z
    log('C: frozen %s | worst k %s | z3 %s' % (receipt['frozen_record'], receipt['worst_k'], Z))

    # ---------------------------------------------------------------- D. W3.4 / W3.7 / SR-1 handoff
    ML, FAL, SLH, KEYS, H = w34.ML, w34.FAL, w34.SLH, w34.KEYS, w34.HONEST
    need('H0_w34_tables_unchanged', w34.W33 == {ML: 3256, FAL: 1446, SLH: 7859} and H == {ML: 1024, FAL: 2306, SLH: 496})
    W37 = dict(w34.W33)
    W37[FAL] = W37_FAL
    WPRE = dict(w34.W33)
    WPRE[FAL] = 1471
    WNEW = {ML: c_ml, FAL: 1471, SLH: c_slh}
    prods = {nm: {k: t[k] * H[k] for k in KEYS} for nm, t in (('w37', W37), ('record_pre_m5', WPRE), ('m5', WNEW))}
    bind = {nm: min(KEYS, key=p.get) for nm, p in prods.items()}
    rows = []
    for shard, (w, claim) in sorted(T005.items()):
        c_old, c_new = w34.cont_max(w, W37), w34.cont_max(w, WNEW)
        rows.append({'shard': shard, 'block_wu': w, 'claim': claim, 'ceiling_w37': round(float(c_old), 8),
                     'ceiling_m5': round(float(c_new), 8), 'not_higher': c_new <= c_old,
                     'excluded': Fr(claim) > c_new})
    need('H1_t005_ceilings_never_rise', all(r['not_higher'] for r in rows))
    need('H2_t005_claims_excluded_5_of_5', sum(r['excluded'] for r in rows) == len(T005))
    c4_old, c4_new = w34.cont_max(MAX_W, W37), w34.cont_max(MAX_W, WNEW)
    need('H3_4M_ceiling_below_1p2', c4_new < TARGET and c4_new <= c4_old)
    b37, mix37 = w34.int_max(D_R105, W37)
    bnew, mixnew = w34.int_max(D_R105, WNEW)
    need('H4_int_opt_2560k_not_higher', bnew <= b37 and sum(mixnew[k] * WNEW[k] for k in KEYS) <= D_R105)
    min_carrier = D_R105 + SKEL + U_CHAIN * 2
    need('H5_min_sr1_carrier_2563861_gt_2560000', min_carrier == 2563861 and min_carrier > D_R105)
    pmin_old, pmin_new = min(prods['w37'].values()), min(prods['m5'].values())
    combo_old = SR1_CAP + Fr(MAX_W - min_carrier, pmin_old)
    combo_new = SR1_CAP + Fr(MAX_W - min_carrier, pmin_new)
    need('H6_sr1_carrier_plus_fill_below_1p2', combo_new < TARGET and combo_new <= combo_old)
    ZS = {'S1_4M_carrier_plus_metered_reach_1.2': sr1_solve(w34, WNEW, MAX_W, min_carrier, lambda v, e, x, L: x > 150 * L),
          'S2_4M_carrier_plus_metered_reach_1.19_control': sr1_solve(w34, WNEW, MAX_W, min_carrier,
                                                                      lambda v, e, x, L: z3.And(e >= 1, 100 * x >= 125 * 119 * L)),
          'S3_carrier_fits_2560k': sr1_solve(w34, WNEW, D_R105, min_carrier, lambda v, e, x, L: e >= 1)}
    need('H7_z3_sr1', ZS['S1_4M_carrier_plus_metered_reach_1.2'] == 'unsat'
         and ZS['S2_4M_carrier_plus_metered_reach_1.19_control'] == 'sat' and ZS['S3_carrier_fits_2560k'] == 'unsat')
    receipt['handoff'] = {
        'tables': {'w37': {k: W37[k] for k in KEYS}, 'record_pre_m5': {k: WPRE[k] for k in KEYS}, 'm5': {k: WNEW[k] for k in KEYS}},
        'binding_products': prods, 'binding_scheme': bind,
        't005_rows': rows,
        'ceiling_4M': {'w37': round(float(c4_old), 8), 'm5': round(float(c4_new), 8)},
        'int_opt_2560k': {'w37': round(b37 / w34.LCM, 8), 'm5': round(bnew / w34.LCM, 8), 'm5_mix': mixnew},
        'sr1': {'min_carrier_wu': min_carrier, 'carrier_plus_fill_4M_w37': round(float(combo_old), 6),
                'carrier_plus_fill_4M_m5': round(float(combo_new), 6), 'z3': ZS},
        'ml_only_block_checks': {'at_3256': MAX_W // 3256, 'at_frozen': MAX_W // c_ml},
        'sit_bip_0301_reference_input': {'weight_wu': REF_INPUT_WU, 'charge_wu': c_ml, 'charge_minus_weight_wu': c_ml - REF_INPUT_WU}}
    log('D: bind %s | 4M %.6f->%.6f | sr1 %.6f->%.6f | z3 %s' % (bind, float(c4_old), float(c4_new), float(combo_old), float(combo_new), ZS))

    # ---------------------------------------------------------------- E. stale literals
    stale = []
    if c_ml != 3256:
        pat = re.compile('(?<![0-9A-Za-z,.])3,?256(?![0-9A-Za-z])')
        skip = {M2P.name, M4P.name, MLM3P.name, Path(__file__).name}
        for base in ('specs/drafts', 'specs/proposals', 'implementation'):
            d = ROOT / base
            if not d.exists():
                continue
            for p in d.rglob('*'):
                if p.is_file() and p.suffix in ('.py', '.typ', '.json', '.md') and p.name not in skip:
                    try:
                        if pat.search(p.read_text(encoding='utf-8', errors='ignore')):
                            stale.append(str(p.relative_to(ROOT)))
                    except Exception:
                        pass
    stale.sort()
    receipt['stale_3256_literal_files'] = {'count': len(stale), 'first_25': stale[:25]}
    receipt['scope'] = ['x86-64 pod; ML-DSA-M3 source unchanged (sha recorded); M4 k* values archived from Turn 2100 stdout',
                        'Falcon stays 1,471 WU (F6/S3) and FE-1 1,641 WU; W3.4 classifier helpers imported unchanged',
                        'consumer SMT microarchitectures remain with T-118M / T-119S', '0 witness bytes; one constant (C_ML)']
    receipt['headline'] = {'frozen': receipt['frozen_record'], 'worst_k': receipt['worst_k'],
                           'mlm3': live.get('verdict'), 'bind': bind['m5'],
                           'ceiling_4M': receipt['handoff']['ceiling_4M'], 'sr1_combo': round(float(combo_new), 6),
                           'stale_3256': len(stale)}
    return finish(receipt, 'R65M5_ML_FROZEN_%d_SLH_%d' % (c_ml, c_slh))


if __name__ == '__main__':
    sys.exit(main())

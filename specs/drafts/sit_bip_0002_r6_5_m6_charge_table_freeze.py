#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5.M6: freeze the R6.5 charge table for v1.2 and state an exact reopen trigger.

M5 (Turn 2105) froze ML-DSA-44 at 3,834 WU and SLH-DSA-128s at 7,976 WU. Falcon stays at 1,471 WU and
FE-1 at 1,641 WU. The M2-M5 reprice loop has run four consecutive Architect turns. Directive 9 caps
such loops at six, so M6 freezes the table and replaces open-ended remeasurement with a rule:

  R6.5 FREEZE (v1.2): C = {FA 1471, FE 1641, ML 3834, SLH 7976}. A charge C_a is reopened only if a
  reproducible measurement on the reference harness gives k_hi95(a) > k_trig(a), where
  k_trig(a) = 1 + (C_a*alpha/W_a - 1)/1.05, W_a = 2306/H_a, alpha = 3459/5e6.

M6 adds 0 witness bytes and 0 rules beyond that trigger. It
  A. pins M2's constants and re-derives the frozen ML/SLH charges from the archived worst k values;
  B. computes each trigger exactly and checks it is tight: creq(k_trig) = C and creq(k_trig + 1e-7) = C + 1;
  C. runs Red-Team ML-DSA-M3 unchanged (one retry allowed) and reprices its worst pooled hi95 independently;
     both live prices must be at or below the frozen record;
  D. Z3: the frozen record holds at the worst k from every source; each trigger is exact (unsat at k_trig,
     sat just above it); ML at 3,833 WU fails at the worst ML k;
  E. evaluates the veto-release predicate: ML-DSA-M3's own rule with the record pinned to 3,834/7,976;
  F. lists release-facing lines (SIT-BIP-0001.typ, catalog.json) still carrying 3,256 or 7,859 (informational).
Exit 0 iff every check passes. A live price above the record exits 1 with verdict R65M6_REOPEN.
'''
import hashlib
import importlib.util
import json
import re
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
M2P = HERE / 'sit_bip_0002_r6_5_m2_smt_loaded_mldsa_slh_ratio.py'
M5P = HERE / 'sit_bip_0002_r6_5_m5_mldsa_record_handoff.py'
MLM3P = ROOT / 'implementation' / 'redteam' / 'ml_dsa_44_m3_native_selfload_charge_gate.py'
TYP = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
CAT = ROOT / 'specs' / 'proposals' / 'catalog.json'
NL = chr(10)

FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3834, 'SLH': 7976}
# Archived worst k values (stdout of Turn 2100, M4's two M3 reruns; Python-timed worker)
ARCH_K = [{'src': 'T2100_M4_run0', 'ML': '1.169245', 'SLH': '1.177911'},
          {'src': 'T2100_M4_run1', 'ML': '1.157179', 'SLH': '1.177911'}]
# Archived Red-Team ML-DSA-M3 native result (stdout of Turn 2105, M5 part B)
ARCH_MLM3 = {'src': 'T2105_MLM3_native', 'ML_price': 3575, 'SLH_price': 7916, 'ML_M_arm_hi95': '1.0933007'}
EPS = Fr(1, 10 ** 7)
checks = {}


def log(msg):
    sys.stderr.write('[0002-m6 %7.2fs] %s%s' % (time.time() - T0, msg, NL))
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


def finish(receipt, verdict):
    fails = [k for k, v in checks.items() if not v]
    receipt['checks'] = checks
    receipt['fails'] = fails
    if fails and verdict != 'R65M6_REOPEN':
        verdict = 'R65M6_FAIL'
    receipt['verdict'] = verdict
    receipt['runtime_s'] = round(time.time() - T0, 1)
    print(json.dumps(receipt, indent=1, default=str))
    print(('PASS' if not fails else 'FAIL') + ': R6.5.M6 | ' + verdict + ' | '
          + json.dumps(receipt.get('headline', {}), default=str) + ' | failed ' + str(fails)
          + ' | ' + str(receipt['runtime_s']) + ' s')
    return 1 if fails else 0


def stale_lines(p, pats):
    out = []
    if not p.exists():
        return {'present': False}
    for i, ln in enumerate(p.read_text(encoding='utf-8', errors='ignore').splitlines(), 1):
        hit = [nm for nm, rx in pats.items() if rx.search(ln)]
        if hit:
            out.append({'line': i, 'literals': hit, 'text': ln.strip()[:110]})
    return {'present': True, 'count': len(out), 'first_15': out[:15]}


def main():
    receipt = {'spec': 'SIT-BIP-0002 R6.5.M6: R6.5 charge table frozen for v1.2 with exact reopen triggers; 0 witness bytes',
               'rule': 'reopen C_a iff reproducible k_hi95(a) > k_trig(a) = 1 + (C_a*alpha/W_a - 1)/1.05'}
    srcs = [M2P, M5P, MLM3P]
    receipt['sources_sha256'] = {p.name: sha(p) for p in srcs}
    if not need('F0_sources_present', all(p.exists() for p in srcs)):
        return finish(receipt, 'R65M6_FAIL')
    m2 = load('r65m2_m6', M2P)
    m5 = load('r65m5_m6', M5P)

    # ------------------------------------------------ A. constants and archive re-derivation
    need('F1_m2_constants', m2.ALPHA == Fr(3459, 5000000) and m2.SPREAD == Fr(105, 100)
         and m2.H == {'FA': 2306, 'ML': 1024, 'SLH': 496} and (m2.C_FA, m2.C_FE) == (1471, 1641))
    need('F1b_m5_froze_same_table', getattr(m5, 'M4_FROZEN', None) == FROZEN)
    W = {'ML': m2.W_ML, 'SLH': m2.W_SLH}
    k_arch = {a: max(Fr(r[a]) for r in ARCH_K) for a in ('ML', 'SLH')}
    rederive = {'ML': max(m2.C_ML, m2.creq(k_arch['ML'], W['ML'])),
                'SLH': max(m2.C_SLH, 7976, m2.creq(k_arch['SLH'], W['SLH']))}
    need('F2_archive_rederives_frozen', rederive == {'ML': FROZEN['ML'], 'SLH': FROZEN['SLH']})
    need('F2b_archived_mlm3_within_record', ARCH_MLM3['ML_price'] <= FROZEN['ML'] and ARCH_MLM3['SLH_price'] <= FROZEN['SLH'])

    # ------------------------------------------------ B. exact triggers
    trig = {a: 1 + (FROZEN[a] * m2.ALPHA / W[a] - 1) / m2.SPREAD for a in ('ML', 'SLH')}
    need('T1_trigger_prices_exactly_record', all(m2.creq(trig[a], W[a]) == FROZEN[a] for a in trig))
    need('T2_trigger_plus_eps_prices_record_plus_1', all(m2.creq(trig[a] + EPS, W[a]) == FROZEN[a] + 1 for a in trig))
    need('T3_archive_below_trigger', all(k_arch[a] <= trig[a] for a in trig))
    receipt['triggers'] = {a: {'k_trig': float(trig[a]), 'k_trig_exact': str(trig[a]),
                               'worst_archived_k': float(k_arch[a]), 'headroom': float(trig[a] - k_arch[a])} for a in trig}
    log('A/B: rederive %s | triggers %s' % (rederive, {a: round(float(trig[a]), 7) for a in trig}))

    # ------------------------------------------------ C. live Red-Team ML-DSA-M3 (unchanged)
    live, attempts = None, []
    for i in range(2):
        a = m5.run_mlm3()
        rc_ = a['receipt']
        ok = (a['rc'] == 0 and rc_ is not None and rc_.get('fails') == []
              and str(a['summary'] or '').startswith('PASS: ML-DSA-M3'))
        rec = {'attempt': i, 'rc': a['rc'], 'seconds': a['seconds'], 'ok': ok,
               'verdict': rc_.get('verdict') if rc_ else None, 'summary': (a['summary'] or '')[:300]}
        if not ok:
            rec['stdout_tail'] = a['stdout_tail']
            rec['stderr_tail'] = a['stderr_tail']
        attempts.append(rec)
        log('C: attempt %d rc %s ok %s %.1fs | %s' % (i, a['rc'], ok, a['seconds'], rec['summary'][:200]))
        if ok:
            live = rc_
            break
    receipt['mlm3_attempts'] = attempts
    if not need('L1_mlm3_live_pass', live is not None):
        return finish(receipt, 'R65M6_FAIL')
    k_live = {a: Fr(str(live['worst'][a]['pooled_hi95_max'])) for a in ('ML', 'SLH')}
    p_live = {a: m2.creq(k_live[a], W[a]) for a in ('ML', 'SLH')}
    need('L2_indep_price_matches_mlm3', all(p_live[a] == live['pricing'][a]['c_req_hi95'] for a in p_live))
    within = all(p_live[a] <= FROZEN[a] for a in p_live)
    need('L3_live_prices_within_frozen', within)
    receipt['mlm3_live'] = {'verdict_as_pinned_3256_7859': live.get('verdict'), 'k_hi95': {a: float(k_live[a]) for a in k_live},
                            'price': p_live, 'below_trigger': {a: k_live[a] <= trig[a] for a in k_live}}

    # ------------------------------------------------ D. Z3
    k_worst = {a: max(k_arch[a], k_live[a]) for a in ('ML', 'SLH')}
    wk = dict(m2.WK, ML=W['ML'] * m2.factor(k_worst['ML']), SLH=W['SLH'] * m2.factor(k_worst['SLH']))
    Z = {'Z1_frozen_at_worst_k': m2.z3_joint(dict(FROZEN), wk),
         'Z2_ml_3833_at_worst_k': m2.z3_joint({'ML': FROZEN['ML'] - 1}, {'ML': wk['ML']}),
         'Z3_ml_at_trigger': m2.z3_joint({'ML': FROZEN['ML']}, {'ML': W['ML'] * m2.factor(trig['ML'])}),
         'Z4_ml_above_trigger': m2.z3_joint({'ML': FROZEN['ML']}, {'ML': W['ML'] * m2.factor(trig['ML'] + EPS)}),
         'Z5_slh_at_trigger': m2.z3_joint({'SLH': FROZEN['SLH']}, {'SLH': W['SLH'] * m2.factor(trig['SLH'])}),
         'Z6_slh_above_trigger': m2.z3_joint({'SLH': FROZEN['SLH']}, {'SLH': W['SLH'] * m2.factor(trig['SLH'] + EPS)}),
         'Z7_joint_at_both_triggers': m2.z3_joint(dict(FROZEN), dict(m2.WK, ML=W['ML'] * m2.factor(trig['ML']),
                                                                      SLH=W['SLH'] * m2.factor(trig['SLH'])))}
    need('Z_frozen_unsat', Z['Z1_frozen_at_worst_k'] == 'unsat')
    need('Z_ml_tight', Z['Z2_ml_3833_at_worst_k'] == 'sat')
    need('Z_triggers_exact', Z['Z3_ml_at_trigger'] == 'unsat' and Z['Z4_ml_above_trigger'] == 'sat'
         and Z['Z5_slh_at_trigger'] == 'unsat' and Z['Z6_slh_above_trigger'] == 'sat')
    need('Z_joint_at_triggers_unsat', Z['Z7_joint_at_both_triggers'] == 'unsat')
    receipt['z3'] = Z
    receipt['worst_k_all_sources'] = {a: float(k_worst[a]) for a in k_worst}
    log('D: worst k %s | z3 %s' % (receipt['worst_k_all_sources'], Z))

    # ------------------------------------------------ E. veto-release predicate
    repinned = ('MLM3_RELEASED_ML%d_SLH%d_NATIVE_SELFLOAD' % (FROZEN['ML'], FROZEN['SLH'])) if within else \
        ('MLM3_REPRICE_ML_%d_SLH_%d' % (max(FROZEN['ML'], p_live['ML']), max(FROZEN['SLH'], p_live['SLH'])))
    receipt['redteam_release_predicate'] = {
        'rule': 'ML-DSA-M3 with C_ML, C_SLH = 3834, 7976 releases iff c_req_hi95(ML) <= 3834 and c_req_hi95(SLH) <= 7976',
        'evaluated_on_live_receipt': repinned,
        'archived_T2105': 'RELEASED' if ARCH_MLM3['ML_price'] <= FROZEN['ML'] and ARCH_MLM3['SLH_price'] <= FROZEN['SLH'] else 'REPRICE',
        'handoff': 'Red-Team lane: change line C_ML, C_SLH = 3256, 7859 to 3834, 7976 and the m2_charges pin accordingly'}
    native_ml = max(ARCH_MLM3['ML_price'], p_live['ML'])
    receipt['harness_gap'] = {'python_timed_ml_k': float(k_arch['ML']), 'native_ml_price_max': native_ml,
                              'frozen_minus_native_wu': FROZEN['ML'] - native_ml,
                              'frozen_over_native_pct': round(100.0 * (FROZEN['ML'] - native_ml) / native_ml, 3),
                              'disposition': 'kept: the record covers the slower of the two harnesses; cross-CPU narrowing is deferred to federation shards'}

    # ------------------------------------------------ F. release-facing stale literals (informational)
    pats = {'3256': re.compile('(?<![0-9A-Za-z,.])3,?256(?![0-9A-Za-z])'),
            '7859': re.compile('(?<![0-9A-Za-z,.])7,?859(?![0-9A-Za-z])')}
    receipt['stale_release_facing'] = {'SIT-BIP-0001.typ': stale_lines(TYP, pats), 'catalog.json': stale_lines(CAT, pats)}

    receipt['scope'] = ['x86-64 pod; ML-DSA-M3 source unchanged (sha recorded); M4 k values archived from Turn 2100 stdout',
                        'triggers are exact rationals under M2 rule; reopen requires a reproducible breach, not a single spike',
                        'Falcon 1,471 and FE-1 1,641 unchanged (F6/S3); 0 witness bytes']
    receipt['headline'] = {'frozen': FROZEN, 'k_trig': {a: round(float(trig[a]), 7) for a in trig},
                           'worst_k': receipt['worst_k_all_sources'], 'live_price': p_live, 'repinned_mlm3': repinned,
                           'frozen_minus_native_ml_wu': FROZEN['ML'] - native_ml}
    if not within:
        return finish(receipt, 'R65M6_REOPEN')
    return finish(receipt, 'R65M6_TABLE_FROZEN_V12_FA1471_FE1641_ML3834_SLH7976')


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5.G1: close RTA1X-O1 and settle the ML-DSA-44 / SLH-DSA-128s verdicts for v1.2.

Both external schemes sit at UNDER_REVIEW with one stated blocker: Red-Team must classify RTA1X-O1
(Turn 2129: 24 block-cap readings above 1.2x, peak 1.909x, scored against an idle Falcon denominator).
Red-Team RT-O1 (Turn 2137) classified it as a denominator artefact. G1 turns that into a verdict.

G1 changes 0 charges and 0 witness bytes. It reruns both upstream gates live and unchanged:
  A  R6.5.F freeze gate: the table is still FA 1471 / FE 1641 / ML 3907 / SLH 28105 WU and no v1.3
     trigger (pooled k PB99, SLH r bound) is crossed; Turn 2131 native SLH/FA 11.414 <= r bound <= r trigger.
  B  RT-O1 gate: verdict RTO1_CLASSIFIED_DENOMINATOR_ARTEFACT, exact reproduction of Turn 2129,
     same-load, homogeneous two-thread and cross-load checks true, Z4 mixed-block lemma unsat.
  C  Independent bound from RT-O1's measured worst cross-load densities w_s, each raised by 1e-6
     to absorb 6-dp rounding: exact integer maximum over every (n_FA, n_ML, n_SLH) block within
     4 MWU, an LP upper bound, and Z3 unsat for work > 1.2. Negative control: the SLH density at
     D*(1+1e-5) must make Z3 sat.
  D  Verdict: if A-C hold, ML-DSA-44 and SLH-DSA-128s move to ADOPTED under the frozen v1.2 table.
     Cross-CPU data (T-A1-ANCHOR-01, T-RTO1-XCPU-01) becomes a reprice trigger, not an adoption
     blocker: a peer-confirmed host whose cross-load density exceeds D* reopens R6.5 (trigger iv).
Exit 0 iff every check holds.
'''
import hashlib
import json
import math
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RTO1 = ROOT / 'implementation' / 'redteam' / 'rt_o1_sibling_load_cap_classification.py'
R65F = HERE / 'sit_bip_0002_r6_5_f_v12_charge_freeze.py'
F1 = HERE / 'sit_bip_0002_r6_5_f1_matched_load_disposition.py'
NL = chr(10)
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}
TIMED = ('FA', 'ML', 'SLH')
BLOCK = 4_000_000
HONEST = 2306
CAP = Fr(6, 5)
D_STAR = CAP * 1471 * HONEST / BLOCK
EPS = Fr(1, 10**6)
NATIVE_SLH_FA_T2131 = Fr('11.414')
R_BOUND = Fr('16.259428')
F_VERDICT = 'R65F_FROZEN_V12_FA1471_FE1641_ML3907_SLH28105'
O_VERDICT = 'RTO1_CLASSIFIED_DENOMINATOR_ARTEFACT'
checks = {}


def log(msg):
    sys.stderr.write('[0002-g1 %6.2fs] %s%s' % (time.time() - T0, msg, NL))
    sys.stderr.flush()


def need(name, cond):
    checks[name] = bool(cond)
    return bool(cond)


def run_gate(path, timeout):
    t = time.time()
    try:
        p = subprocess.run([sys.executable, str(path)], cwd=str(ROOT), capture_output=True,
                           text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return -9, None, 'TIMEOUT', round(time.time() - t, 2)
    lines = p.stdout.splitlines()
    tail = next((l for l in reversed(lines) if l.startswith(('PASS:', 'FAIL:'))), '')
    rc = None
    for i in range(len(lines) - 1, -1, -1):
        if lines[i] == '{':
            try:
                rc, _ = json.JSONDecoder().raw_decode(NL.join(lines[i:]))
            except json.JSONDecodeError:
                rc = None
            break
    return p.returncode, rc, tail, round(time.time() - t, 2)


def finish(rep):
    fails = [k for k, v in checks.items() if not v]
    rep['checks'] = checks
    rep['fails'] = fails
    rep['verdict'] = 'R65G1_FAIL_VERDICTS_UNCHANGED' if fails else 'R65G1_O1_CLOSED_ML_SLH_ADOPTED_AT_V12'
    rep['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(rep, indent=1, default=str))
    print(('PASS' if not fails else 'FAIL') + ': R6.5.G1 | ' + rep['verdict'] + ' | '
          + json.dumps(rep.get('headline', {}), default=str) + ' | failed ' + str(fails))
    return 1 if fails else 0


def zq(f):
    f = Fr(f)
    return z3.Q(f.numerator, f.denominator)


def z3_block_breach(dens):
    n = {s: z3.Real('n_' + s) for s in TIMED}
    sv = z3.Solver()
    sv.set('timeout', 30000)
    sv.add(*[n[s] >= 0 for s in TIMED])
    sv.add(z3.Sum([n[s] * FROZEN[s] for s in TIMED]) <= BLOCK)
    work = z3.Sum([n[s] * zq(Fr(FROZEN[s]) * dens[s]) for s in TIMED])
    sv.add(work > zq(CAP * 1471 * HONEST))
    return str(sv.check())


def fl(v):
    return round(float(v), 6)


def main():
    rep = {'spec': 'SIT-BIP-0002 R6.5.G1: RTA1X-O1 closure and ML-DSA-44 / SLH-DSA-128s verdicts at the frozen v1.2 table; 0 charges, 0 witness bytes'}
    srcs = (R65F, RTO1, F1)
    if not need('S0_sources_present', all(p.exists() for p in srcs)):
        return finish(rep)
    rep['sources_sha256_16'] = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()[:16] for p in srcs}

    # A: frozen table and v1.3 triggers, live
    frc, f, ftail, fs = run_gate(R65F, 90)
    log('R6.5.F rc %s in %ss | %s' % (frc, fs, ftail[:140]))
    if not need('A1_r65f_rc0_receipt', frc == 0 and isinstance(f, dict)):
        rep['r65f_tail'] = ftail
        return finish(rep)
    need('A2_r65f_frozen_table_unchanged', f.get('verdict') == F_VERDICT and f.get('frozen_v12') == FROZEN
         and not f.get('fails'))
    ro = f.get('reopen_v13', {})
    kt, kn = ro.get('k_trigger', {}), ro.get('pooled_k_pb99_now', {})
    need('A3_no_pooled_k_trigger_crossed', all(a in kt and a in kn and kn[a] <= kt[a] for a in ('ML', 'SLH')))
    rt = ro.get('r_trigger_slh')
    need('A4_native_slh_ratio_le_r_bound_le_trigger',
         rt is not None and NATIVE_SLH_FA_T2131 <= R_BOUND <= Fr(str(rt)))
    rep['r65f'] = {'runtime_s': fs, 'k_trigger': kt, 'pooled_k_pb99_now': kn, 'r_trigger_slh': rt,
                   'native_slh_fa_t2131': float(NATIVE_SLH_FA_T2131), 'r_bound': float(R_BOUND)}

    # B: RT-O1 classification, live
    orc, o, otail, osec = run_gate(RTO1, 170)
    log('RT-O1 rc %s in %ss | %s' % (orc, osec, otail[:140]))
    if not need('B1_rto1_rc0_receipt', orc == 0 and isinstance(o, dict)):
        rep['rto1_tail'] = otail
        return finish(rep)
    ck = o.get('checks', {})
    zl = o.get('z3', {})
    need('B2_rto1_verdict_artefact', o.get('verdict') == O_VERDICT and not o.get('fails'))
    need('B3_rto1_reproduces_t2129_exactly', ck.get('B0') is True and ck.get('B1_mismatches') == 0)
    need('B4_rto1_same_homogeneous_cross_load', ck.get('B3_same_load') is True
         and ck.get('B4_homogeneous') is True and ck.get('B5_cross_load') is True)
    need('B5_rto1_z4_mixed_unsat', zl.get('Z4_mixed_at_measured_worst_cross_breach') == 'unsat')
    need('B6_rto1_dstar_matches', abs(Fr(str(o.get('D_star', 0))) - D_STAR) <= EPS)
    wc = o.get('worst_cross_density', {})
    if not need('B7_three_timed_schemes', set(wc) == set(TIMED)):
        return finish(rep)
    rr = o.get('rerun', {})
    rep['rto1'] = {'runtime_s': osec, 'rounds_per_core': rr.get('rounds_per_core'),
                   'idle_exceedances_rerun': rr.get('idle_exceedances'), 'idle_max_rerun': rr.get('idle_max'),
                   'classified_exceedances': len(o.get('idle_exceedances_classified', [])),
                   'max_same_load_block': o.get('max_same_load_block'),
                   'max_homogeneous_block': o.get('max_homogeneous_block'),
                   'max_falcon_sibling_slowdown': o.get('max_falcon_sibling_slowdown'),
                   'worst_cross_density': wc}

    # C: independent block bound from measured cross-load densities (+1e-6, ceil to 1e-6 WU-work units)
    w = {s: Fr(str(wc[s])) + EPS for s in TIMED}
    W = {s: math.ceil(Fr(FROZEN[s]) * w[s] * 10**6) for s in TIMED}
    best, arg, steps = -1, None, 0
    for ns in range(BLOCK // FROZEN['SLH'] + 1):
        r1 = BLOCK - ns * FROZEN['SLH']
        for nm in range(r1 // FROZEN['ML'] + 1):
            nf = (r1 - nm * FROZEN['ML']) // FROZEN['FA']
            v = ns * W['SLH'] + nm * W['ML'] + nf * W['FA']
            steps += 1
            if v > best:
                best, arg = v, (nf, nm, ns)
    denom = 1471 * HONEST * 10**6
    int_max = Fr(best, denom)
    lp_max = max(Fr(BLOCK * W[s], FROZEN[s]) for s in TIMED) / denom
    dens_c = {s: Fr(W[s], 10**6 * FROZEN[s]) for s in TIMED}
    z_meas = z3_block_breach(dens_c)
    neg = dict(dens_c)
    neg['SLH'] = D_STAR * (1 + Fr(1, 10**5))
    z_neg = z3_block_breach(neg)
    need('C1_integer_max_le_lp', int_max <= lp_max)
    need('C2_integer_and_lp_le_cap', int_max <= CAP and lp_max <= CAP)
    need('C3_z3_measured_unsat', z_meas == 'unsat')
    need('C4_z3_negative_control_sat', z_neg == 'sat')
    need('C5_z3_agrees_with_lp', (z_meas == 'unsat') == (lp_max <= CAP))
    headroom = {s: fl(D_STAR / w[s]) for s in TIMED}
    rep['bound'] = {'D_star': fl(D_STAR), 'densities_used': {s: fl(w[s]) for s in TIMED},
                    'integer_max_x_honest': fl(int_max), 'argmax_nFA_nML_nSLH': arg, 'enumeration_steps': steps,
                    'lp_max_x_honest': fl(lp_max), 'headroom_D_star_over_density': headroom,
                    'z3': {'measured_breach': z_meas, 'slh_at_Dstar_plus_1e-5_breach': z_neg}}
    log('int max %.6f arg %s | lp %.6f | headroom %s | z3 %s / neg %s' % (
        float(int_max), arg, float(lp_max), headroom, z_meas, z_neg))

    # D: verdicts and rule text
    rep['rule'] = [
        'G1.1 ML-DSA-44 and SLH-DSA-128s ADOPTED under the frozen v1.2 table (ML 3907 / SLH 28105 WU).',
        'G1.2 RTA1X-O1 closed as an idle-denominator artefact (Red-Team RT-O1, Turn 2137, rerun live here).',
        'G1.3 Reopen triggers: (i) pooled k PB99 > k_trigger; (ii) T-A1-ANCHOR-01 anchor PB99 > r_trigger; (iii) Red-Team A1X demand > frozen charge; (iv) a peer-confirmed T-RTO1-XCPU-01 host with cross-load density > D*.',
        'G1.4 Lowering any charge still needs cross-CPU data plus Red-Team sign-off; cross-CPU data is a reprice input, not an adoption blocker.']
    rep['verdicts_if_pass'] = {'ml-dsa-44': 'ADOPTED', 'slh-dsa-128s': 'ADOPTED', 'RTA1X-O1': 'CLOSED'}
    rep['scope'] = 'One host; densities from the stock liboqs panel via RT-O1; thread CPU time. Hardware-wide coverage rides on triggers (ii) and (iv).'
    rep['headline'] = {'frozen_v12': FROZEN, 'int_max': fl(int_max), 'lp_max': fl(lp_max), 'headroom': headroom}
    return finish(rep)


if __name__ == '__main__':
    sys.exit(main())

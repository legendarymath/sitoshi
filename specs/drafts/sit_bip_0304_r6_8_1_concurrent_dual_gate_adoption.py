#!/usr/bin/env python3
'''SIT-BIP-0304 R6.8.1: adopt FE-1 (tapleaf 0xc4) at C_FE = 1,636 WU when both Red-Team release gates pass in one run.

Why R6.8.1: R6.8 (T2054) ran FE1-G2 (98.5 s at T2048) and R6.6 (48.0 s at T2021) back to back, and the pod exec
timed out before verify finished, so R6.8 never landed. Both gates time CPU work, but the pod is already shared with
four other agents' timing jobs, so sequencing them inside one script never isolated them. R6.8.1 launches both at
once on disjoint CPU affinity sets (R6.5.8 pins to the top core of its own set; H3 measures same-core ratios).
Expected wall time is about max(98.5, 48.0) s.

Rule text (0 new consensus bytes beyond the C_FE literal already set by R6.7.1-b)
  R6.8.1-a  C_FE = 1602 + ceil(1.5*G_MIX/ALPHA_PUB) = 1,636 WU, with G_MIX = 1468*ALPHA_PUB - 1 (R6.7.1-a/b, unchanged).
  R6.8.1-b  FE-1 is ADOPTED only if, in one run with no pinned source changing:
            FE1-G2 (Red-Team, unchanged) prints FE1_G2_RELEASED_REDTEAM_SIGNS_OFF_AT_1636 with c_req <= 1636 and
            d_max <= G_MIX; and R6.6 (unchanged; runs Red-Team R666 -> ledger v6 -> F10) prints
            ADOPT_FE1_REDTEAM_RELEASED with every live U <= B_ALLOW.
  R6.8.1-c  Ledger v6 stays byte-identical; its 1,602 is the port-budget anchor (Red-Team FE1-G3 D3). This receipt
            is the C_FE 1,636 record promised by R6.7.1-d.
  R6.8.1-d  Reopen if port s > 51,092 ps, x86 U > 145,706 ps, or an unchanged H3 binding delta > G_MIX.
Exit 0 iff every check passes.
'''
import fnmatch
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import threading
import time
from fractions import Fraction as F
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
SELF = Path(__file__).name
G2 = 'implementation/redteam/fe1_g2_r6510_reprice_signoff_gate.py'
R66 = 'specs/drafts/sit_bip_0304_r6_6_redteam_release_adoption.py'
R671 = 'specs/drafts/sit_bip_0304_r6_7_1_trigger_priced_fe1_charge.py'
R6510 = 'specs/drafts/sit_bip_0304_r6_5_10_fe1_trigger_price_submission.py'
PINNED = [G2, R66, R671, R6510,
          'implementation/redteam/fe1_r666_receipt_deadlock_release_decision.py',
          'implementation/redteam/sit_bip_0304_r663_f10_port_trigger_closure_gate.py',
          'implementation/redteam/fe1_g1_fips_grind_vs_u_mix_audit.py',
          'implementation/redteam/fn_dsa_512_h3_consistent_keccak_vartime_model_audit.py',
          'specs/drafts/sit_bip_0002_fn_dsa_f3_low_block_withdrawal.py',
          'specs/drafts/sit_bip_0304_adoption_closure_ledger.py',
          'specs/drafts/sit_bip_0304_r6_5_6_mixed_block_freeze.py',
          'specs/drafts/sit_bip_0304_r6_5_8_reentrant_s1_decoder.py']
G2_GLOB = 'sit_bip_0304_r6_5_10*.py'
C_FE = 1636
C_FE_ANCHOR = 1602
C_FALCON = 1468
BLOCK = 4000000
B_ALLOW = 145706
HEAD = F(3, 2)
G2_RELEASE = 'FE1_G2_RELEASED_REDTEAM_SIGNS_OFF_AT_%d' % C_FE
R66_RELEASE = 'ADOPT_FE1_REDTEAM_RELEASED'
CHILD_TIMEOUT = 215


def log(m):
    print('[0304-r6.8.1 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def load_r671():
    spec = importlib.util.spec_from_file_location('r671_mod', str(ROOT / R671))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def first_json(so):
    i = so.find('{')
    if i < 0:
        return None
    try:
        o, _ = json.JSONDecoder().raw_decode(so[i:])
        return o if isinstance(o, dict) else None
    except ValueError:
        return None


def tag(so, name):
    tl = [ln for ln in so.splitlines() if ln.startswith(('PASS: ' + name, 'FAIL: ' + name))]
    return tl[-1] if tl else ''


def rv(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def run_concurrently(jobs):
    # jobs: list of (name, rel, cpu_set or None). Affinity is set in the parent around each Popen so the child
    # (and its whole subtree) inherits it; no preexec_fn, no threads at fork time.
    orig = os.sched_getaffinity(0)
    procs = {}
    try:
        for name, rel, cpus in jobs:
            if cpus:
                os.sched_setaffinity(0, cpus)
            procs[name] = (subprocess.Popen([sys.executable, str(ROOT / rel)], cwd=str(ROOT), stdout=subprocess.PIPE,
                                            stderr=subprocess.PIPE, text=True), time.time())
    finally:
        os.sched_setaffinity(0, orig)
    res = {}

    def reap(name):
        p, t0 = procs[name]
        try:
            so, se = p.communicate(timeout=CHILD_TIMEOUT)
            rc = p.returncode
        except subprocess.TimeoutExpired:
            p.kill()
            so, se = p.communicate()
            rc = None
        res[name] = {'rc': rc, 'so': so or '', 'se': se or '', 'secs': round(time.time() - t0, 2)}
    ths = [threading.Thread(target=reap, args=(n,)) for n in procs]
    for t in ths:
        t.start()
    for t in ths:
        t.join()
    return res


def main():
    checks = {}
    missing = [p for p in PINNED if not (ROOT / p).exists()]
    if missing:
        print('FAIL: 0304-R6.8.1 | missing %s' % missing)
        return 1
    sha0 = {p: sha(p) for p in PINNED}

    # ---- S static / exact
    m = load_r671()
    c = m.pin_constants()
    pins_ok = all(v is not None for v in c.values())
    checks['S1_constants_pinned'] = pins_ok
    if not pins_ok:
        print(json.dumps({'constants': {k: str(v) for k, v in c.items()}}, indent=1))
        print('FAIL: 0304-R6.8.1 | constants not pinned')
        return 1
    alpha, star = c['ALPHA'], c['STAR']
    g_mix = C_FALCON * alpha - 1
    c_rule = C_FE_ANCHOR + m.ceil_frac(HEAD * g_mix / alpha)
    anchor_ps = c['ANCHOR_NS'] * 1000
    env_fu = F(c['B_ALLOW_PS'] + c['E_PS'] + 2 * c['S_FROZEN_PS']) / anchor_ps
    u1602 = C_FE_ANCHOR * alpha - star
    checks['S2_alpha_gmix_exact'] = alpha == F(3459, 5000000) and g_mix == F(77812, 5000000)
    checks['S3_rule_gives_1636_minimal'] = (c_rule == C_FE and m.C_FE_R671 == C_FE
                                            and (C_FE - 1 - C_FE_ANCHOR) * alpha < HEAD * g_mix)
    checks['S4_anchor_1602_b_allow_pinned'] = c['C_FE'] == C_FE_ANCHOR and c['B_ALLOW_PS'] == B_ALLOW
    checks['S5_self_outside_g2_glob_and_draft_present'] = (not fnmatch.fnmatch(SELF, G2_GLOB)) and (ROOT / R6510).exists()
    checks['S6_port_envelope_le_u1602'] = env_fu <= u1602
    log('static %s | C_FE rule %d | G_MIX %.5f%% | env %.5f%% <= U(1602) %.5f%%' % (
        {k: v for k, v in checks.items()}, c_rule, 100 * float(g_mix), 100 * float(env_fu), 100 * float(u1602)))

    # ---- L live: both Red-Team gates, unchanged, concurrently on disjoint CPU sets
    avail = sorted(os.sched_getaffinity(0))
    if len(avail) >= 2:
        half = len(avail) // 2
        g2_cpus, r66_cpus = set(avail[:half]), set(avail[half:])
        mode = 'CONCURRENT_DISJOINT'
        res = run_concurrently([('g2', G2, g2_cpus), ('r66', R66, r66_cpus)])
    else:
        g2_cpus = r66_cpus = None
        mode = 'SEQUENTIAL_SINGLE_CPU'
        res = run_concurrently([('g2', G2, None)])
        res.update(run_concurrently([('r66', R66, None)]))
    checks['L0_affinity_disjoint_or_sequential'] = (mode == 'SEQUENTIAL_SINGLE_CPU'
                                                   or (g2_cpus and r66_cpus and not (g2_cpus & r66_cpus)))
    g, r = res['g2'], res['r66']
    G, R = first_json(g['so']) or {}, first_json(r['so']) or {}
    g_tag, r_tag = tag(g['so'], 'FE1-G2'), tag(r['so'], '0304-R6.6')
    log('mode %s | g2 cpus %s..%s | r66 cpus %s..%s' % (mode, min(g2_cpus) if g2_cpus else '-', max(g2_cpus) if g2_cpus else '-',
                                                       min(r66_cpus) if r66_cpus else '-', max(r66_cpus) if r66_cpus else '-'))
    log('FE1-G2 rc %s %.1fs | %s' % (g['rc'], g['secs'], g_tag[:260]))
    log('R6.6 rc %s %.1fs | %s' % (r['rc'], r['secs'], r_tag[:260]))

    price = G.get('price') or {}
    bd = G.get('binding_delta') or {}
    try:
        c_req = int(price['c_req'])
        d_max = F(repr(float(bd['d_max'])))
    except Exception as e:
        log('G2 parse error %r' % (e,))
        c_req, d_max = None, None
    checks['L1_g2_rc0_pass'] = g['rc'] == 0 and g_tag.startswith('PASS: FE1-G2') and G.get('fails') == []
    checks['L2_g2_released_at_1636'] = G.get('verdict') == G2_RELEASE and G.get('c_fe_under_review') == C_FE
    checks['L3_g2_c_req_le_1636'] = c_req is not None and c_req <= C_FE
    checks['L4_g2_d_max_le_g_mix'] = d_max is not None and d_max <= g_mix
    live_u = [int(u) for u in (R.get('live_u_ps') or [])]
    checks['L5_r66_rc0_pass'] = r['rc'] == 0 and r_tag.startswith('PASS: 0304-R6.6') and R.get('failed') == []
    checks['L6_r66_adopt_released'] = R.get('verdict') == R66_RELEASE
    checks['L7_live_u_le_b_allow'] = bool(live_u) and max(live_u) <= B_ALLOW
    sha1 = {p: sha(p) for p in PINNED}
    changed = [p for p in PINNED if sha0[p] != sha1[p]]
    checks['L8_no_pinned_source_changed'] = not changed

    # ---- Z integer mixed blocks (R6.7.1 model) + port envelope
    def z3_block(c_fe, fe_work, use_stock=True):
        nfe, nf, nm, ns, bx = z3.Ints('nfe nf nm ns bx')
        s = z3.Solver()
        s.add(nfe >= 0, nf >= 0, nm >= 0, ns >= 0, bx >= 0)
        if not use_stock:
            s.add(nf == 0, nm == 0, ns == 0)
        s.add(c_fe * nfe + 3 * bx + C_FALCON * nf + m.STOCK['ML'][0] * nm + m.STOCK['SLH'][0] * ns <= BLOCK)
        work = (z3.ToReal(nfe) * rv(fe_work) + z3.ToReal(bx) * rv(3 * alpha) + z3.ToReal(nf) * rv(1 + g_mix)
                + z3.ToReal(nm) * rv(m.STOCK['ML'][1]) + z3.ToReal(ns) * rv(m.STOCK['SLH'][1]))
        s.add(work > rv(m.LIM))
        return str(s.check())

    fe_trig = star + u1602 + HEAD * g_mix
    u, d = z3.Real('u'), z3.Real('d')
    sp = z3.Solver()
    sp.add(u >= 0, u <= rv(env_fu), d >= 0, d <= rv(HEAD * g_mix), rv(star) + u + d > rv(C_FE * alpha))
    z = {'Z1_any_block_1636_trigger_headroom': z3_block(C_FE, fe_trig),
         'Z2_fe_only_1635_trigger_headroom': z3_block(C_FE - 1, fe_trig, use_stock=False),
         'Z4_port_envelope_plus_1p5_gmix_over_1636': str(sp.check())}
    z_exp = {'Z1_any_block_1636_trigger_headroom': 'unsat', 'Z2_fe_only_1635_trigger_headroom': 'sat',
             'Z4_port_envelope_plus_1p5_gmix_over_1636': 'unsat'}
    if d_max is not None:
        z['Z3_any_block_1636_live_d_max'] = z3_block(C_FE, star + env_fu + HEAD * d_max)
        z_exp['Z3_any_block_1636_live_d_max'] = 'unsat'
    checks['Z_as_expected'] = d_max is not None and z == z_exp
    log('z3 %s' % json.dumps(z))

    fails = [k for k, v in checks.items() if not v]
    verdict = 'R681_ADOPT_FE1_AT_1636_BOTH_REDTEAM_GATES_RELEASED' if not fails else 'R681_FE1_NOT_ADOPTED'
    out = {
        'rule': 'SIT-BIP-0304 R6.8.1', 'consensus_change': 'C_FE %d -> %d WU (R6.7.1-b literal)' % (C_FE_ANCHOR, C_FE),
        'mode': mode, 'cpus': {'g2': len(g2_cpus) if g2_cpus else None, 'r66': len(r66_cpus) if r66_cpus else None},
        'exact': {'alpha': str(alpha), 'g_mix': str(g_mix), 'g_fe_prime': str(HEAD * g_mix),
                  'env_fu': float(env_fu), 'u_mix_1602_fu': float(u1602),
                  'd_tol_g2_rule_at_1636_pct': round(100 * float((C_FE * alpha - star - env_fu) / HEAD), 5)},
        'fe1_g2': {'rc': g['rc'], 'secs': g['secs'], 'verdict': G.get('verdict'), 'c_req': c_req,
                   'd_max_pct': round(100 * float(d_max), 5) if d_max is not None else None,
                   'c_fe_under_review': G.get('c_fe_under_review'), 'tag': g_tag[:400],
                   'stderr_tail': g['se'][-600:] if fails else None},
        'r6_6': {'rc': r['rc'], 'secs': r['secs'], 'verdict': R.get('verdict'), 'live_u_ps': live_u,
                 'tag': r_tag[:400], 'stderr_tail': r['se'][-600:] if fails else None},
        'sha256': sha1, 'changed_during_run': changed,
        'z3': z, 'z3_expected': z_exp, 'z3_version': z3.get_version_string(),
        'reopen_triggers': {'port_s_ps_gt': c['S_FROZEN_PS'], 'x86_u_ps_gt': B_ALLOW, 'h3_delta_gt_g_mix_pct': round(100 * float(g_mix), 5)},
        'scope': ['x86-64 pod only; ARM64/RISC-V Keccak ratio is bounty T-047',
                  'gates share the pod with other agents; disjoint affinity only within this run',
                  'ledger v6 unchanged; 1,602 remains the port-budget anchor'],
        'checks': checks, 'fails': fails, 'verdict': verdict, 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1, default=str))
    print('%s: 0304-R6.8.1 | %s | C_FE %d -> %d | %s | G2 rc %s %s c_req %s d_max %s | R6.6 rc %s %s U max %s | z3 ok %s | failed %s | %.1f s' % (
        'PASS' if not fails else 'FAIL', verdict, C_FE_ANCHOR, C_FE, mode, g['rc'], G.get('verdict'), c_req,
        ('%.4f%%' % (100 * float(d_max))) if d_max is not None else None, r['rc'], R.get('verdict'),
        max(live_u) if live_u else None, checks['Z_as_expected'], fails, time.time() - T0))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

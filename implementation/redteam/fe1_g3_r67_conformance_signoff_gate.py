#!/usr/bin/env python3
'''Red-Team FE1-G3: release gate for Architect's R6.7 (T2042): FE-1 C_FE 1,602 -> 1,625 WU.

Why G3 replaces G2 (T2043).
  D2: G2 only looks for specs/drafts/sit_bip_0304_r6_5_10*.py. Architect shipped the reprice as
      sit_bip_0304_r6_7_fe1_grind_priced_charge.py, so G2 would print AWAITING forever (the R666 pattern).
  Standard: G2 demanded C_FE >= ceil((STAR + envelope + 1.5*d_max)/ALPHA) = 1,631. Red-Team released stock
      Falcon at 1,468 (S1, T2034) on the drift rule d_max < (slack + d_min)/2, not on 1.5x. G3 applies the
      S1 rule to FE-1, plus a conformance bound with no measured input: R6.7-d makes any variable-time
      HashToPoint build with delta > G_MIX = 1468*ALPHA - 1 = 1.5562% FU non-conforming, so FE-1 is sound for
      every conforming build iff U_mix(C) - U_mix(1602) >= G_MIX.
  D3 (non-blocking): R6.7 pins R6.5.6's literal C_FE = 1602 (its r656_cfe check). Editing R6.5.6 to the new
      price would fail R6.7 and then G3. The charge of record is R6.7's c_fe_new; R6.5.6 stays the 1602 anchor.

Release rules (exit 0 only on RELEASED):
  R1 R6.7 runs unchanged: rc 0, PASS, R67_FE1_REPRICE_*, no fails; its literals equal the ledger/R6.5.6 pins.
  R2 C = R6.7 c_fe_new >= c_conf = ceil((STAR + U_mix(1602) + G_MIX)/ALPHA), recomputed here.
  R3 H3 unchanged x3: every binding delta, live and archived, <= G_MIX.
  R4 S1 drift rule on FE-1 at C: d_max < (tol(C) + d_min)/2 with tol(C) = U_mix(C) - U_mix(1602).
  R5 S1 drift rule on stock Falcon with the corrected slack G_MIX: d_max < (G_MIX + d_min)/2.
  R6 Z3: no integer block of FE-1@C (budget + G_MIX), Falcon@1468 (1 + G_MIX), ML-DSA-44, SLH-DSA and plain
     witness bytes does more than LIM (unsat); an FE-1-only block at C-1 breaches (sat) when C == c_conf.
Recorded, not gating: G2's 1.5x rule at C; Architect's 2,722 Falcon + 1 ML erratum witness.
Scope: x86-64 server core; ARM64/RISC-V delta is bounty T-047; consensus CPU only; 0 consensus bytes.
'''
import hashlib
import json
import re
import subprocess
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
H3 = 'implementation/redteam/fn_dsa_512_h3_consistent_keccak_vartime_model_audit.py'
R67 = 'specs/drafts/sit_bip_0304_r6_7_fe1_grind_priced_charge.py'
G2 = 'implementation/redteam/fe1_g2_r6510_reprice_signoff_gate.py'
LEDGER = 'specs/drafts/sit_bip_0304_adoption_closure_ledger.py'
R656 = 'specs/drafts/sit_bip_0304_r6_5_6_mixed_block_freeze.py'
H3_RUNS = 3
HEAD = F(3, 2)
MAX_WU = 4_000_000
C_FALCON = 1468
C_FE_BUDGET = 1602
FAL_H = 2306
STOCK = {'ML': (3256, F(FAL_H, 1024)), 'SLH': (7859, F(FAL_H, 496))}
ARCHIVED_BINDING = {'T2031_H3': '0.013299405411924895', 'T2034_S1_run0': '0.013261812563026571',
                    'T2034_S1_run1': '0.013218729765276747', 'T2034_S1_run2': '0.013269989806574399',
                    'T2035_G2_pct_rounded': '0.013219', 'T2040_F3_pct_rounded': '0.013285',
                    'T2041_G1_live_max_rounded': '0.0131842', 'T2042_R67_unrolled_pct_rounded': '0.013242',
                    'T2043_G2_live_max_rounded': '0.0133067'}
IMPL_TO_NATIVE = {'liboqs_keccak_vartime_h2p': 'liboqs_in_verify', 'openssl_shake': 'openssl',
                  'portable_unrolled_O2_core_style': 'unrolled_O2', 'rolled_reference_O2_h2': 'rolled_O2_h2'}
FAILS = []


def log(*a):
    print('[rt-fe1-g3 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


def need(c, m):
    if not c:
        FAILS.append(m)
        log('FAIL', m)
    return bool(c)


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def fr(x):
    return F(x) if isinstance(x, str) else F(repr(float(x)))


def run(p, timeout=600):
    t = time.time()
    try:
        cp = subprocess.run([sys.executable, str(ROOT / p)], cwd=str(ROOT), capture_output=True, text=True,
                            timeout=timeout)
        rc, so = cp.returncode, cp.stdout or ''
    except subprocess.TimeoutExpired:
        rc, so = -9, ''
    return rc, so, round(time.time() - t, 2)


def tag_line(so):
    tl = [l for l in so.splitlines() if l.startswith('PASS:') or l.startswith('FAIL:')]
    return tl[-1] if tl else ''


def first_json(so):
    i = so.find('{')
    if i < 0:
        return None
    try:
        obj, _ = json.JSONDecoder().raw_decode(so[i:])
        return obj if isinstance(obj, dict) else None
    except Exception:
        return None


def lit_int(src, name):
    m = re.search(r'^%s\s*=\s*([0-9_]+)' % name, src, re.M)
    return int(m.group(1).replace('_', '')) if m else None


def read(p):
    f = ROOT / p
    return f.read_text(errors='replace') if f.exists() else ''


def pin_constants():
    led, src = read(LEDGER), read(R656)
    c = {k: lit_int(led, k) for k in ('BUDGET_PS', 'E_PS', 'B_STAR_PS', 'B_ALLOW_PS', 'S_FROZEN_PS')}
    m_star = re.search(r'^STAR\s*=\s*F\((\d+),\s*(\d+)\)', src, re.M)
    m_alpha = re.search(r'^ALPHA_PUB\s*=\s*F\((\d+),\s*(\d+)\)', src, re.M)
    m_anchor = re.search(r"^ANCHOR\s*=\s*F\('([0-9.]+)'\)", src, re.M)
    c['STAR'] = F(int(m_star.group(1)), int(m_star.group(2))) if m_star else None
    c['ALPHA'] = F(int(m_alpha.group(1)), int(m_alpha.group(2))) if m_alpha else None
    c['ANCHOR_NS'] = F(m_anchor.group(1)) if m_anchor else None
    return c


def ceil_c(need_fu, alpha):
    return -((-need_fu.numerator * alpha.denominator) // (need_fu.denominator * alpha.numerator))


def zr(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def block(alpha, c_fe, w_fe, d_fal, fe_only=False):
    '''sat iff some integer block <= 4M WU does more than LIM Falcon-verify units of work.'''
    nfe, nf, nm, ns, bx = z3.Ints('nfe nf nm ns bx')
    s = z3.Solver()
    s.add(nfe >= 0, nf >= 0, nm >= 0, ns >= 0, bx >= 0)
    if fe_only:
        s.add(nf == 0, nm == 0, ns == 0)
    s.add(c_fe * nfe + 3 * bx + C_FALCON * nf + STOCK['ML'][0] * nm + STOCK['SLH'][0] * ns <= MAX_WU)
    work = (z3.ToReal(nfe) * zr(w_fe) + z3.ToReal(bx) * zr(3 * alpha) + z3.ToReal(nf) * zr(1 + d_fal)
            + z3.ToReal(nm) * zr(STOCK['ML'][1]) + z3.ToReal(ns) * zr(STOCK['SLH'][1]))
    s.add(work > zr(MAX_WU * alpha))
    return str(s.check())


def main():
    out = {'audit': 'Red-Team FE1-G3: sign-off gate for R6.7 (FE-1 C_FE reprice under FIPS b_max=10 grinding)',
           'file_sha256': {k: sha(p) for k, p in (('H3', H3), ('R67', R67), ('G2', G2), ('LEDGER', LEDGER),
                                                   ('R656', R656))}}
    c = pin_constants()
    log('pinned', {k: str(v) for k, v in c.items()})
    if not need(all(v is not None for v in c.values()), 'A constant missing: %s' % [k for k, v in c.items() if v is None]):
        print(json.dumps({'fails': FAILS}, indent=1))
        print('FAIL: FE1-G3 | constants not pinned | %s' % FAILS)
        return 1
    STAR, ALPHA = c['STAR'], c['ALPHA']
    anchor_ps = c['ANCHOR_NS'] * 1000
    LIM = MAX_WU * ALPHA
    need(LIM == F(6, 5) * FAL_H, 'A LIM %s != 1.2*FAL_H' % LIM)
    budget = C_FE_BUDGET * ALPHA - STAR
    env_ps = c['B_ALLOW_PS'] + c['E_PS'] + 2 * c['S_FROZEN_PS']
    need(F(env_ps) / anchor_ps <= budget, 'A envelope %d ps exceeds U_mix(1602)' % env_ps)
    G_MIX = C_FALCON * ALPHA - 1
    need(G_MIX == F(77812, 5000000), 'A G_MIX %s' % G_MIX)
    slack_f1 = F(6, 5) * FAL_H / (MAX_WU // C_FALCON) - 1
    need(slack_f1 == F(18, 1135), 'A slack_f1 %s' % slack_f1)

    # R1 static: R6.7 literals equal the pins
    src = read(R67)
    need(bool(src), 'R1 R6.7 source missing')
    m_a = re.search(r'^ALPHA_PUB\s*=\s*F\((\d+),\s*(\d+)\)', src, re.M)
    m_s = re.search(r'^STAR\s*=\s*F\((\d+),\s*(\d+)\)', src, re.M)
    m_n = re.search(r"^ANCHOR_NS\s*=\s*F\('([0-9.]+)'\)", src, re.M)
    m_b = re.search(r'^BUDGET_PS, E_PS, B_STAR_PS, B_ALLOW_PS, S_FROZEN_PS\s*=\s*([0-9, ]+)$', src, re.M)
    led_vals = [c[k] for k in ('BUDGET_PS', 'E_PS', 'B_STAR_PS', 'B_ALLOW_PS', 'S_FROZEN_PS')]
    r67_pins = {
        'alpha': bool(m_a) and F(int(m_a.group(1)), int(m_a.group(2))) == ALPHA,
        'star': bool(m_s) and F(int(m_s.group(1)), int(m_s.group(2))) == STAR,
        'anchor': bool(m_n) and F(m_n.group(1)) == c['ANCHOR_NS'],
        'ledger_literals': bool(m_b) and [int(x) for x in m_b.group(1).split(',')] == led_vals,
        'falcon_1468': re.search(r'^C_FALCON\s*=\s*1468\b', src, re.M) is not None,
    }
    need(all(r67_pins.values()), 'R1 R6.7 literals differ from pins: %s' % [k for k, v in r67_pins.items() if not v])
    d3 = ("'r656_cfe'" in src) and ('C_FE, C_PREV, K_FE, L0, ENC = 1602' in src)

    # R1 dynamic: R6.7 unchanged
    rc, so, dt = run(R67, 900)
    js = first_json(so) or {}
    tl = tag_line(so)
    c_arch = (js.get('price') or {}).get('c_fe_new')
    r1 = (rc == 0 and tl.startswith('PASS:') and str(js.get('verdict', '')).startswith('R67_FE1_REPRICE_')
          and js.get('fails') == [] and isinstance(c_arch, int)
          and (js.get('budget_ps') or {}).get('u_mix_1602') == c['BUDGET_PS'] and all(r67_pins.values()))
    log('R6.7 rc %d %.1fs | C_FE %s | %s' % (rc, dt, c_arch, tl[:180]))
    if not need(isinstance(c_arch, int), 'R1 R6.7 c_fe_new unparsed (rc %d)' % rc):
        print(json.dumps({'fails': FAILS, 'r67_tag': tl[:300]}, indent=1))
        print('FAIL: FE1-G3 | FE1_G3_HELD_GATE_INTEGRITY | R6.7 price unparsed | %s' % FAILS)
        return 1

    def tol(C):
        return C * ALPHA - STAR - budget
    c_conf = ceil_c(STAR + budget + G_MIX, ALPHA)
    need(tol(c_conf) >= G_MIX > tol(c_conf - 1), 'R2 c_conf %d not minimal' % c_conf)
    r2 = c_arch >= c_conf

    # R3 H3 x3 unchanged
    runs, live, unr_ks, model0 = [], [], [], None
    for i in range(H3_RUNS):
        rc, so, dt = run(H3)
        hj = first_json(so) or {}
        M, N = hj.get('model') or {}, (hj.get('native') or {}).get('keccak_ns') or {}
        ok = (rc == 0 and not hj.get('fails') and str(hj.get('verdict', '')).startswith('H3_1468_COVERS')
              and M.get('frozen_1468_covers') is True)
        need(ok, 'R3 H3 run %d rc %d verdict %s fails %s' % (i, rc, hj.get('verdict'), hj.get('fails')))
        row = {'rc': rc, 'verdict': hj.get('verdict'), 'runtime_s': dt}
        if ok:
            xe, base, E = fr(M['extra_blocks']), fr(M['base_ns']), fr(M['E_B'])
            need(xe > 0 and base > 0 and E > 0, 'R3 H3 run %d model not well posed' % i)
            rows = {}
            for name, nk in IMPL_TO_NATIVE.items():
                k = fr(N[nk])
                d = xe * k / (base + E * k)
                d_h3 = fr((M.get('impl_rows') or {}).get(name, {}).get('delta', -1))
                need(d_h3 > 0 and abs(d - d_h3) <= F(1, 10 ** 9) * d, 'R3 run %d %s delta mismatch' % (i, name))
                rows[name] = (k, d)
            lib_ub = fr(M.get('delta_liboqs_ub_3se', 0))
            b = max(rows['portable_unrolled_O2_core_style'][1], lib_ub)
            live.append(b)
            unr_ks.append(rows['portable_unrolled_O2_core_style'][0])
            if model0 is None:
                model0 = (xe, base, E)
            row.update({'binding': float(b), 'unrolled_k_ns': float(rows['portable_unrolled_O2_core_style'][0])})
            log('H3 run %d %.1fs | unrolled k %.1f ns | binding %.5f%%' % (i, dt, row['unrolled_k_ns'], 100 * float(b)))
        runs.append(row)
    if not live:
        print(json.dumps({'fails': FAILS, 'runs': runs}, indent=1, default=str))
        print('FAIL: FE1-G3 | FE1_G3_HELD_GATE_INTEGRITY | no usable H3 run | %s' % FAILS)
        return 1
    d_min, d_live_max = min(live), max(live)
    d_max = max([d_live_max] + [F(v) for v in ARCHIVED_BINDING.values()])
    r3 = d_max <= G_MIX
    thr_fe = (tol(c_arch) + d_min) / 2
    r4 = d_max < thr_fe
    thr_fal = (G_MIX + d_min) / 2
    r5 = d_max < thr_fal
    xe, base, E = model0

    def kmax(t):
        return t * base / (xe - E * t)
    k_fe, k_mix, k_unr = kmax(tol(c_arch)), kmax(G_MIX), max(unr_ks)
    log('C %d c_conf %d | tol(C) %.4f%% G_MIX %.4f%% | d_min %.5f%% d_max %.5f%% | thr FE-1 %.4f%% Falcon %.4f%% | '
        'k_max FE-1 %.1f mix %.1f unrolled %.1f ns' % (
            c_arch, c_conf, 100 * float(tol(c_arch)), 100 * float(G_MIX), 100 * float(d_min), 100 * float(d_max),
            100 * float(thr_fe), 100 * float(thr_fal), float(k_fe), float(k_mix), float(k_unr)))

    # R6 Z3
    w_fe = STAR + budget + G_MIX
    zz = {'Z1_mixed_breach_at_c': block(ALPHA, c_arch, w_fe, G_MIX)}
    zexp = {'Z1_mixed_breach_at_c': 'unsat'}
    if c_arch == c_conf:
        zz['Z2_fe1_only_breach_at_c_minus_1'] = block(ALPHA, c_arch - 1, w_fe, F(0), True)
        zexp['Z2_fe1_only_breach_at_c_minus_1'] = 'sat'
    r6 = all(zz[k] == v for k, v in zexp.items())
    log('z3', zz)

    # recorded, not gating
    rec_g2 = block(ALPHA, c_arch, STAR + budget + HEAD * d_max, F(0), True)
    c_g2 = ceil_c(STAR + budget + HEAD * d_max, ALPHA)
    w_wit = 2722 * C_FALCON + STOCK['ML'][0]
    r_wit = (2722 * (1 + slack_f1) + STOCK['ML'][1]) / (LIM / F(6, 5))
    g2src = read(G2)
    g2_glob = 'sit_bip_0304_r6_5_10*.py'
    g2_drafts = sorted(p.name for p in (ROOT / 'specs' / 'drafts').glob(g2_glob))

    rules = {'R1_r67_unchanged_pass': r1, 'R2_c_ge_conformance_min': r2, 'R3_measured_deltas_conform': r3,
             'R4_s1_drift_rule_fe1': r4, 'R5_s1_drift_rule_falcon_g_mix': r5, 'R6_z3': r6}
    held = [k for k, v in rules.items() if not v]
    if FAILS:
        verdict = 'FE1_G3_HELD_GATE_INTEGRITY'
    elif held:
        verdict = 'FE1_G3_HELD_ON_' + '_'.join(k.split('_')[0] for k in held)
    else:
        verdict = 'FE1_G3_RELEASED_REDTEAM_SIGNS_OFF_AT_%d' % c_arch

    def f(x):
        return float(x) if isinstance(x, F) else x
    out.update({
        'constants': {k: str(v) for k, v in c.items()},
        'r67': {'rc': rc, 'tag': tl[:300], 'verdict': js.get('verdict'), 'c_fe_new': c_arch, 'pins': r67_pins},
        'price': {'c_arch': c_arch, 'c_conf': c_conf, 'tol_c_fu': f(tol(c_arch)), 'tol_c_minus_1_fu': f(tol(c_arch - 1)),
                  'g_mix_fu': f(G_MIX), 'u_mix_1602_fu': f(budget), 'envelope_ps': env_ps},
        'h3_runs': runs,
        'binding_delta': {'live_min': f(d_min), 'live_max': f(d_live_max), 'd_max': f(d_max), 'archive': ARCHIVED_BINDING},
        'drift': {'thr_fe1_at_c': f(thr_fe), 'thr_falcon_g_mix': f(thr_fal), 'margin_fe1_bp': round(1e4 * float(thr_fe - d_max), 2)},
        'k_max_ns': {'fe1_at_c': f(k_fe), 'conformance_g_mix': f(k_mix), 'unrolled_live_max': f(k_unr)},
        'rules': rules, 'held_on': held, 'z3': zz, 'z3_expected': zexp,
        'recorded_not_gating': {
            'g2_1p5x_rule': {'c_required': c_g2, 'fe1_only_breach_at_c_with_1p5_dmax': rec_g2,
                             'note': 'G2 1.5x rule is stricter than S1 rule that released stock Falcon; superseded by G3.'},
            'architect_erratum_witness': {'falcon': 2722, 'ml': 1, 'wu': w_wit, 'ratio': f(r_wit),
                                          'confirmed': w_wit <= MAX_WU and r_wit > F(6, 5)}},
        'findings': {
            'FE1-G3-D2': {'blocking': False, 'g2_glob': g2_glob, 'g2_glob_in_source': g2_glob in g2src,
                          'matching_drafts': g2_drafts,
                          'note': 'G2 never sees R6.7 and would stay AWAITING; G3 is the FE-1 release gate.'},
            'FE1-G3-D3': {'blocking': False, 'r67_pins_r656_1602': d3,
                          'note': 'Keep R6.5.6 at 1602 as the budget anchor; the charge of record is R6.7 c_fe_new.'}},
        'verdict': verdict,
        'scope': ['x86-64 server core; ARM64/RISC-V Keccak-to-verify ratio is bounty T-047',
                  'variable-time HashToPoint builds with delta > G_MIX are non-conforming (R6.7-d)',
                  'consensus verification CPU only', '0 consensus bytes, no new rule beyond R6.7'],
        'fails': FAILS, 'z3_version': z3.get_version_string(), 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    ok = verdict.startswith('FE1_G3_RELEASED') and not FAILS
    print('%s: FE1-G3 | %s | C %d c_conf %d (G2 1.5x %d) | tol %.4f%% vs G_MIX %.4f%% | d_max %.4f%% d_min %.4f%% thr %.4f%% | '
          'k_max FE-1 %.1f mix %.1f unrolled %.1f ns | z3 %s | held %s | failed %s | %.1f s' % (
              'PASS' if ok else 'FAIL', verdict, c_arch, c_conf, c_g2, 100 * float(tol(c_arch)), 100 * float(G_MIX),
              100 * float(d_max), 100 * float(d_min), 100 * float(thr_fe), float(k_fe), float(k_mix), float(k_unr),
              r6, held, FAILS, time.time() - T0))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())

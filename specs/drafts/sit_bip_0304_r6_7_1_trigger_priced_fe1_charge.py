#!/usr/bin/env python3
'''SIT-BIP-0304 R6.7.1: price FE-1's grinding allowance on the consensus reopen trigger G_MIX, not on measured delta.

Two remedies are on the board for FIPS B=10 nonce grinding inside FE-1's embedded Falcon-512 check (tapleaf 0xc4):
  R6.7 (Architect, T2042):  C_FE = smallest C with U_mix(C) >= U_mix(1602) + G_MIX          -> 1,625 WU (no headroom)
  FE1-G1 (Red-Team, T2041): C_FE = smallest C with C*a >= STAR + envelope + 1.5*d_max      -> 1,631 WU
FE1-G1's d_max is the largest delta ever measured (archive + live H3 runs). The price can therefore move on any
rerun. The archived 1.32994% is only 0.0075 pp below the point where 1,631 becomes 1,632, the false-trip pattern
Red-Team flagged in 0304-R661-F8 and R662-F9.

Rule text (consensus integer change, pending Red-Team sign-off)
  R6.7.1-a  G_FE' = 1.5 * G_MIX = 1.5 * (1468*ALPHA_PUB - 1) = 116,718/5,000,000 FU. A function of consensus constants
            only; no measured delta enters the price.
  R6.7.1-b  C_FE = 1602 + ceil(G_FE'/ALPHA_PUB) = 1,636 WU. B_STAR, B_ALLOW, E and S_FROZEN keep their R6.5.9-m
            literal values. Supersedes R6.7-b (1,625).
  R6.7.1-c  The R6.7-c reopen trigger is unchanged: FE-1 (and stock Falcon, via R6.7-d) reopens if an unchanged H3
            rerun's binding delta exceeds G_MIX. For every delta <= G_MIX, C_FE >= FE1-G1's 1.5*delta remedy and
            >= R6.7's no-headroom price. A rerun can trip the trigger but cannot move the price.
  R6.7.1-d  A FE-1 ledger v7 row must pin C_FE 1,636 at adoption (ledger v6 still pins 1,602).
Procedure: pin constants from the ledger and R6.5.6 source; derive both prior prices and R6.7.1 exactly; rerun Red-Team
FE1-G1 unchanged and rederive its remedy; Z3 over integer mixed blocks. Exit 0 iff every check passes.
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
G1 = 'implementation/redteam/fe1_g1_fips_grind_vs_u_mix_audit.py'
R67 = 'specs/drafts/sit_bip_0304_r6_7_fe1_grind_priced_charge.py'
LEDGER = 'specs/drafts/sit_bip_0304_adoption_closure_ledger.py'
R656 = 'specs/drafts/sit_bip_0304_r6_5_6_mixed_block_freeze.py'

BLOCK = 4000000
C_FE_OLD = 1602
C_FE_R67 = 1625
C_FE_G1_EXPECTED = 1631
C_FE_R671 = 1636
C_FALCON = 1468
FAL_H = 2306
LIM = F(6, 5) * FAL_H
STOCK = {'ML': (3256, F(FAL_H, 1024)), 'SLH': (7859, F(FAL_H, 496))}
HEAD = F(3, 2)
ARCHIVE_D_MAX = F('0.013299405411924895')  # T2031 H3 unrolled -O2 binding delta (FE1-G1 ARCHIVED_BINDING max)


def log(m):
    print('[r6.7.1-fe1 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def ceil_frac(x):
    x = F(x)
    return -((-x.numerator) // x.denominator)


def rv(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def lit_int(src, name):
    m = re.search(r'^%s\s*=\s*([0-9_]+)' % name, src, re.M)
    return int(m.group(1).replace('_', '')) if m else None


def pin_constants():
    led = (ROOT / LEDGER).read_text(errors='replace') if (ROOT / LEDGER).exists() else ''
    src = (ROOT / R656).read_text(errors='replace') if (ROOT / R656).exists() else ''
    c = {k: lit_int(led, k) for k in ('BUDGET_PS', 'E_PS', 'B_STAR_PS', 'B_ALLOW_PS', 'S_FROZEN_PS')}
    m_star = re.search(r'^STAR\s*=\s*F\((\d+),\s*(\d+)\)', src, re.M)
    m_alpha = re.search(r'^ALPHA_PUB\s*=\s*F\((\d+),\s*(\d+)\)', src, re.M)
    m_anchor = re.search(r"^ANCHOR\s*=\s*F\('([0-9.]+)'\)", src, re.M)
    m_cfe = re.search(r'^C_FE,\s*C_PREV.*?=\s*(\d+)', src, re.M)
    c['STAR'] = F(int(m_star.group(1)), int(m_star.group(2))) if m_star else None
    c['ALPHA'] = F(int(m_alpha.group(1)), int(m_alpha.group(2))) if m_alpha else None
    c['ANCHOR_NS'] = F(m_anchor.group(1)) if m_anchor else None
    c['C_FE'] = int(m_cfe.group(1)) if m_cfe else None
    return c


def run(p, timeout=900):
    t = time.time()
    try:
        cp = subprocess.run([sys.executable, str(ROOT / p)], cwd=str(ROOT), capture_output=True, text=True,
                            timeout=timeout)
        rc, so, se = cp.returncode, cp.stdout or '', cp.stderr or ''
    except subprocess.TimeoutExpired:
        rc, so, se = None, '', 'timeout'
    obj = None
    i = so.find('{')
    if i >= 0:
        try:
            obj, _ = json.JSONDecoder().raw_decode(so[i:])
        except Exception:
            obj = None
    tl = [l for l in so.splitlines() if l.startswith('PASS:') or l.startswith('FAIL:')]
    return {'rc': rc, 'secs': round(time.time() - t, 2), 'obj': obj if isinstance(obj, dict) else None,
            'tag': tl[-1][:300] if tl else '', 'err_tail': se[-500:] if rc else ''}


def main():
    checks, out = {}, {'spec': 'SIT-BIP-0304 R6.7.1 trigger-priced FE-1 charge'}
    for p in (G1, R67, LEDGER, R656):
        if not (ROOT / p).exists():
            print('FAIL: R6.7.1 | missing %s' % p)
            return 1
    c = pin_constants()
    pins_ok = all(v is not None for v in c.values())
    r67src = (ROOT / R67).read_text(errors='replace')
    g1src = (ROOT / G1).read_text(errors='replace')
    static = {'constants_pinned': pins_ok, 'r656_c_fe_1602': c.get('C_FE') == C_FE_OLD,
              'r67_gmix_formula': 'g_mix = C_FALCON * ALPHA_PUB - 1' in r67src,
              'r67_cfe_1602': '\nC_FE = 1602\n' in r67src,
              'r67_trigger_text': 'binding delta exceeds G_MIX' in r67src,
              'g1_head_1_5': 'HEAD = F(3, 2)' in g1src}
    checks['S1_static_pins'] = all(static.values())
    log('static %s' % static)
    if not pins_ok:
        print(json.dumps({'static': static, 'constants': {k: str(v) for k, v in c.items()}}, indent=1))
        print('FAIL: R6.7.1 | constants not pinned')
        return 1

    alpha, star = c['ALPHA'], c['STAR']
    anchor_ps = c['ANCHOR_NS'] * 1000
    u1602 = C_FE_OLD * alpha - star
    env_ps = c['B_ALLOW_PS'] + c['E_PS'] + 2 * c['S_FROZEN_PS']
    env_fu = F(env_ps) / anchor_ps
    g_mix = C_FALCON * alpha - 1
    checks['E1_alpha_gmix_exact'] = alpha == F(3459, 5000000) and g_mix == F(77812, 5000000)
    checks['E2_envelope_within_u_mix_1602'] = env_ps <= c['BUDGET_PS'] and env_fu <= u1602

    # three prices
    c_a = C_FE_OLD + ceil_frac(g_mix / alpha)                       # R6.7 rule
    c_new = C_FE_OLD + ceil_frac(HEAD * g_mix / alpha)              # R6.7.1 rule

    def c_b(d):                                                     # FE1-G1 rule
        return ceil_frac((star + env_fu + HEAD * d) / alpha)

    c_b_arch, c_b_trig = c_b(ARCHIVE_D_MAX), c_b(g_mix)
    checks['P1_r67_rule_gives_1625'] = c_a == C_FE_R67
    checks['P2_r671_minimal_and_literal'] = (c_new == C_FE_R671 and (c_new - C_FE_OLD) * alpha >= HEAD * g_mix
                                             and (c_new - 1 - C_FE_OLD) * alpha < HEAD * g_mix)
    checks['P3_g1_rule_archive_gives_1631'] = c_b_arch == C_FE_G1_EXPECTED
    checks['P4_dominates_g1_rule_up_to_trigger'] = c_b_trig <= c_new and c_a <= c_new
    # moving-target margin of the delta-priced rule at 1631
    d_flip_1631 = ((C_FE_G1_EXPECTED * alpha - star - env_fu) / HEAD)
    d_flip_1636 = ((C_FE_R671 * alpha - star - env_fu) / HEAD)
    log('prices R6.7 %d | FE1-G1 archive %d trigger %d | R6.7.1 %d | 1631 holds to delta %.5f%% (archive %.5f%%), 1636 to %.5f%%' % (
        c_a, c_b_arch, c_b_trig, c_new, 100 * float(d_flip_1631), 100 * float(ARCHIVE_D_MAX), 100 * float(d_flip_1636)))

    # Red-Team FE1-G1 unchanged
    g = run(G1)
    G = g['obj'] or {}
    rem = G.get('remedy') or {}
    bd = G.get('binding_delta') or {}
    log('FE1-G1 rc %s %.1fs | %s' % (g['rc'], g['secs'], g['tag'][:220]))
    checks['B1_g1_rc0_no_fails'] = g['rc'] == 0 and G.get('fails') == []
    checks['B2_g1_verdict_present'] = str(G.get('verdict', '')).startswith('FE1_G1_')
    try:
        d_live = F(repr(float(bd['d_max'])))
        g1_c = int(rem['c_fe_new'])
        checks['B3_g1_remedy_le_r671'] = g1_c <= c_new
        checks['B4_g1_dmax_le_trigger'] = d_live <= g_mix
        checks['B5_g1_remedy_rederived'] = c_b(d_live) == g1_c
    except Exception as e:
        log('FE1-G1 parse error %r' % (e,))
        d_live, g1_c = None, None
        checks['B3_g1_remedy_le_r671'] = checks['B4_g1_dmax_le_trigger'] = checks['B5_g1_remedy_rederived'] = False

    # Z3 integer mixed blocks (same model as R6.7 / R6.5.6)
    def z3_block(c_fe, fe_work, d_fal, use_stock=True):
        nfe, nf, nm, ns, bx = z3.Ints('nfe nf nm ns bx')
        s = z3.Solver()
        s.add(nfe >= 0, nf >= 0, nm >= 0, ns >= 0, bx >= 0)
        if not use_stock:
            s.add(nf == 0, nm == 0, ns == 0)
        s.add(c_fe * nfe + 3 * bx + C_FALCON * nf + STOCK['ML'][0] * nm + STOCK['SLH'][0] * ns <= BLOCK)
        work = (z3.ToReal(nfe) * rv(fe_work) + z3.ToReal(bx) * rv(3 * alpha) + z3.ToReal(nf) * rv(1 + d_fal)
                + z3.ToReal(nm) * rv(STOCK['ML'][1]) + z3.ToReal(ns) * rv(STOCK['SLH'][1]))
        s.add(work > rv(LIM))
        return str(s.check())

    fe_trig = star + u1602 + HEAD * g_mix
    fe_arch = star + env_fu + HEAD * ARCHIVE_D_MAX
    z = {'Z1_any_block_1636_trigger_headroom': z3_block(c_new, fe_trig, g_mix),
         'Z2_fe_only_1635_trigger_headroom': z3_block(c_new - 1, fe_trig, g_mix, use_stock=False),
         'Z3_fe_only_1631_trigger_headroom': z3_block(C_FE_G1_EXPECTED, fe_trig, g_mix, use_stock=False),
         'Z4_any_block_1631_archive_headroom': z3_block(C_FE_G1_EXPECTED, fe_arch, g_mix),
         'Z5_fe_only_1625_archive_headroom': z3_block(C_FE_R67, fe_arch, g_mix, use_stock=False)}
    z_exp = {'Z1_any_block_1636_trigger_headroom': 'unsat', 'Z2_fe_only_1635_trigger_headroom': 'sat',
             'Z3_fe_only_1631_trigger_headroom': 'sat', 'Z4_any_block_1631_archive_headroom': 'unsat',
             'Z5_fe_only_1625_archive_headroom': 'sat'}
    checks['Z_as_expected'] = z == z_exp
    log('z3 %s' % json.dumps(z))

    fails = [k for k, v in checks.items() if not v]
    verdict = 'R671_HELD' if fails else 'R671_FE1_1636_PRICED_ON_TRIGGER_READY_FOR_REDTEAM_SIGNOFF'
    out.update({
        'consensus_change': 'C_FE %d -> %d WU (supersedes R6.7 %d)' % (C_FE_OLD, c_new, C_FE_R67),
        'static': static, 'constants': {k: str(v) for k, v in c.items()},
        'sha256': {'fe1_g1': sha(G1), 'r67': sha(R67), 'ledger': sha(LEDGER), 'r656': sha(R656)},
        'exact': {'alpha': str(alpha), 'g_mix': str(g_mix), 'g_fe_prime': str(HEAD * g_mix),
                  'u_mix_1602_fu': float(u1602), 'envelope_fu': float(env_fu)},
        'prices': {'r67_rule': c_a, 'fe1_g1_rule_archive': c_b_arch, 'fe1_g1_rule_at_trigger': c_b_trig,
                   'fe1_g1_live': g1_c, 'r671': c_new,
                   'uplift_pct_vs_1602': round(100 * (c_new - C_FE_OLD) / C_FE_OLD, 3),
                   'uplift_pct_vs_r67': round(100 * (c_new - C_FE_R67) / C_FE_R67, 3)},
        'delta_tolerance_pct': {'g1_rule_at_1631': round(100 * float(d_flip_1631), 5),
                                'g1_rule_at_1636': round(100 * float(d_flip_1636), 5),
                                'archive_d_max': round(100 * float(ARCHIVE_D_MAX), 5),
                                'live_d_max': round(100 * float(d_live), 5) if d_live is not None else None,
                                'trigger_g_mix': round(100 * float(g_mix), 5)},
        'fe1_g1': {'rc': g['rc'], 'secs': g['secs'], 'verdict': G.get('verdict'), 'tag': g['tag'], 'err_tail': g['err_tail']},
        'z3': z, 'z3_expected': z_exp, 'z3_version': z3.get_version_string(),
        'rule_text': {
            'R6.7.1-a': "G_FE' = 1.5*G_MIX = 116,718/5,000,000 FU; consensus constants only, no measured delta.",
            'R6.7.1-b': 'C_FE = 1602 + ceil(G_FE\'/ALPHA_PUB) = %d WU; B_STAR, B_ALLOW, E, S_FROZEN unchanged; supersedes R6.7-b.' % c_new,
            'R6.7.1-c': 'R6.7-c trigger unchanged (reopen if unchanged H3 binding delta > G_MIX); reruns can trip it but cannot move C_FE.',
            'R6.7.1-d': 'FE-1 ledger v7 row pins C_FE %d at adoption.' % c_new},
        'scope': ['x86-64 H3 host via FE1-G1; ARM64 not timed', 'consensus verify CPU only',
                  'FE-1 ledger v7 row not yet written', 'SR-1 and legacy sighash outside the meter'],
        'checks': checks, 'fails': fails, 'verdict': verdict, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(out, indent=1, default=str))
    print('%s: R6.7.1 | %s | C_FE %d -> %d (+%.2f%%) | R6.7 %d, FE1-G1 archive %d / live %s / at trigger %d | 1631 tol %.4f%% vs d_max %.4f%% | z3 ok %s | failed %s | %.1f s' % (
        'PASS' if not fails else 'FAIL', verdict, C_FE_OLD, c_new, 100 * (c_new - C_FE_OLD) / C_FE_OLD, c_a, c_b_arch,
        g1_c, c_b_trig, 100 * float(d_flip_1631), 100 * float(ARCHIVE_D_MAX), checks['Z_as_expected'], fails,
        time.time() - T0))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

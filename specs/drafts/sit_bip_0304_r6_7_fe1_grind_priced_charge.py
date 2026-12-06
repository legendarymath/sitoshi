#!/usr/bin/env python3
'''SIT-BIP-0304 R6.7: price Falcon nonce grinding into FE-1's charge (C_FE 1,602 -> smallest C that covers it).

Why. R6.5.F3 (T2040) withdrew the 8-block HashToPoint rule, so the Falcon-512 check embedded in FE-1 (tapleaf 0xc4)
accepts FIPS 206 block counts again and a spender can grind B = 10 (P = 2^-60.16 per signature; B >= 11 < 2^-178).
FE-1's frozen budget (R6.5.6/R6.5.8/R6.5.9-m) is U_mix(1602) = 1602*ALPHA_PUB - STAR = 251.21 ns per disclosure,
already fully allocated: B_ALLOW 145,706 + E 3,320 + 2*S_FROZEN 102,184 = 251,210 ps. It holds no grinding term.
R6.5.F3-4 declares a variable-time HashToPoint with Keccak up to k_max a valid build; Red-Team H3 measures the
grinding gain delta of such builds (portable unrolled -O2 ~1.33% of a Falcon verify, ~455 ns).

Erratum to R6.5.F1 / R6.5.F3-4 (non-consensus). slack(C) = 2767.2/floor(4e6/C) - 1 = 1.5859% counts whole Falcon checks
only and ignores leftover block space. In a mixed block the sound cap is the per-WU rate: (1+delta)/C <= LIM/4e6,
i.e. delta <= 1468*3459/5e6 - 1 = 77,812/5e6 = 1.55624%. Z4 shows 2,722 Falcon checks at 1.5859% plus 1 ML-DSA-44 check
exceed 1.2x. H3's measured binding delta (~1.33%) is below both caps, so C_FALCON 1,468 is unchanged; only k_max moves.

Rule text (consensus integer change, pending Red-Team sign-off)
  R6.7-a  G_FE = G_MIX = 1468*ALPHA_PUB - 1 = 77,812/5,000,000 FU, the largest grinding gain a valid build may have
          (R6.7-d). In ps at ANCHOR 34,273.4 ns: G_FE_PS = ceil(G_MIX*ANCHOR) = 533,376 ps.
  R6.7-b  C_FE = smallest C with U_mix(C) >= U_mix(1602) + G_MIX. B_STAR, B_ALLOW, E, S_FROZEN keep their R6.5.9-m
          literal values; the reprice adds G_FE alongside them and recomputes none of them.
  R6.7-c  Triggers (ii) and (iv) are unchanged. FE-1 reopens on the same triggers or if an unchanged H3 rerun's
          binding delta exceeds G_MIX.
  R6.7-d  R6.5.F3-4 corrected: a variable-time HashToPoint Keccak must satisfy delta(k) <= G_MIX (k <= k_max_mix).
Procedure: pin the frozen literals; run Red-Team H3 unchanged; recompute E[B] exactly; derive C_FE'; Z3 integer
mixed blocks. Exit 0 iff every integrity check passes. The verdict is chosen by the data, not in advance.
'''
import hashlib, json, math, os, re, subprocess, sys, time
from fractions import Fraction as F
import z3

T0 = time.time()
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DR = os.path.join(ROOT, 'specs', 'drafts')
H3 = os.path.join(ROOT, 'implementation', 'redteam', 'fn_dsa_512_h3_consistent_keccak_vartime_model_audit.py')
LEDGER = os.path.join(DR, 'sit_bip_0304_adoption_closure_ledger.py')
R656 = os.path.join(DR, 'sit_bip_0304_r6_5_6_mixed_block_freeze.py')
F3P = os.path.join(DR, 'sit_bip_0002_fn_dsa_f3_low_block_withdrawal.py')

BLOCK = 4000000
C_FE = 1602
C_FALCON = 1468
ALPHA_PUB = F(3459, 5000000)
ALPHA_G = 3 * ALPHA_PUB
STAR = F(550467, 500000)
ANCHOR_NS = F('34273.4')
FAL_H = 2306
LIM = F(6, 5) * FAL_H
STOCK = {'ML': (3256, F(FAL_H, 1024)), 'SLH': (7859, F(FAL_H, 496))}
BUDGET_PS, E_PS, B_STAR_PS, B_ALLOW_PS, S_FROZEN_PS = 251210, 3320, 97137, 145706, 51092
Q, N, SPB = 12289, 512, 68
PROD_ROWS = ['liboqs_keccak_vartime_h2p', 'openssl_shake', 'portable_unrolled_O2_core_style']


def log(m):
    print('[r6.7-fe1 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def sha(p):
    with open(p, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def u_mix(C):
    return C * ALPHA_PUB - STAR


def ps(x):
    return x * ANCHOR_NS * 1000


def ceil_frac(x):
    x = F(x)
    return -((-x.numerator) // x.denominator)


def rv(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def p_done_within(blocks):
    n = SPB * blocks
    p = F(5 * Q, 65536)
    r = 1 - p
    return sum(math.comb(n, k) * p ** k * r ** (n - k) for k in range(N, n + 1))


def run(path, timeout):
    t = time.time()
    try:
        cp = subprocess.run([sys.executable, path], capture_output=True, text=True, timeout=timeout, cwd=ROOT)
    except subprocess.TimeoutExpired:
        return {'rc': None, 'secs': round(time.time() - t, 2), 'obj': None, 'pass_line': None, 'err_tail': 'timeout'}
    lines = cp.stdout.splitlines()
    obj = None
    for i, ln in enumerate(lines):
        if ln.strip() == '{':
            try:
                obj, _ = json.JSONDecoder().raw_decode('\n'.join(lines[i:]))
            except Exception:
                obj = None
            if obj is not None:
                break
    pl = [ln for ln in lines if ln.startswith('PASS') or ln.startswith('FAIL')]
    return {'rc': cp.returncode, 'secs': round(time.time() - t, 2), 'obj': obj,
            'pass_line': pl[-1][:400] if pl else None, 'err_tail': cp.stderr[-600:] if cp.returncode else ''}


def z3_block(c_fe, u_fe, g_fe, d_fal, n_fe_min=0, use_stock=True):
    '''sat iff some integer block <= 4M WU does work > LIM (Falcon-verify units).'''
    nfe, nf, nm, ns, bx = z3.Ints('nfe nf nm ns bx')
    s = z3.Solver()
    s.add(nfe >= n_fe_min, nf >= 0, nm >= 0, ns >= 0, bx >= 0)
    if not use_stock:
        s.add(nf == 0, nm == 0, ns == 0)
    s.add(c_fe * nfe + 3 * bx + C_FALCON * nf + STOCK['ML'][0] * nm + STOCK['SLH'][0] * ns <= BLOCK)
    work = (z3.ToReal(nfe) * rv(STAR + u_fe + g_fe) + z3.ToReal(bx) * rv(ALPHA_G)
            + z3.ToReal(nf) * rv(1 + d_fal) + z3.ToReal(nm) * rv(STOCK['ML'][1]) + z3.ToReal(ns) * rv(STOCK['SLH'][1]))
    s.add(work > rv(LIM))
    return str(s.check())


def main():
    checks, findings = {}, {}
    for p in (H3, LEDGER, R656, F3P):
        if not os.path.exists(p):
            print('FAIL: R6.7 | missing %s' % p)
            return 1
    led, r6 = open(LEDGER).read(), open(R656).read()
    pins = {'ledger_budget': '\nBUDGET_PS = 251210\n' in led, 'ledger_e': '\nE_PS = 3320\n' in led,
            'ledger_bstar': '\nB_STAR_PS = 97137 ' in led, 'ledger_ballow': '\nB_ALLOW_PS = 145706 ' in led,
            'ledger_sfrozen': '\nS_FROZEN_PS = 51092 ' in led,
            'r656_alpha': 'ALPHA_PUB = F(3459, 5000000)' in r6, 'r656_star': 'STAR = F(550467, 500000)' in r6,
            'r656_anchor': "ANCHOR = F('34273.4')" in r6, 'r656_cfe': 'C_FE, C_PREV, K_FE, L0, ENC = 1602' in r6,
            'f3_note_present': 'R6.5.F3-4' in open(F3P).read()}
    checks['S1_pins'] = all(pins.values())
    um1602 = u_mix(C_FE)
    checks['S2_budget_is_u_mix_1602'] = abs(float(um1602 * ANCHOR_NS) - 251.21) < 0.01 and abs(float(ps(um1602)) - BUDGET_PS) <= 1
    checks['S3_envelope_fully_allocated'] = S_FROZEN_PS == (BUDGET_PS - B_ALLOW_PS - E_PS) // 2
    resid_frozen_ps = BUDGET_PS - B_ALLOW_PS - E_PS - 2 * S_FROZEN_PS
    resid_live_ps = BUDGET_PS - B_STAR_PS - E_PS
    log('pins %s | U_mix(1602) %.3f ns | residual frozen %d ps live(B*) %d ps' % (checks['S1_pins'], float(um1602 * ANCHOR_NS), resid_frozen_ps, resid_live_ps))

    # exact grinding model
    p8, p9, p10 = (p_done_within(b) for b in (8, 9, 10))
    E = 8 * p8 + 9 * (p9 - p8) + 10 * (p10 - p9) + 11 * (1 - p10)
    g_mix = C_FALCON * ALPHA_PUB - 1
    s_f1 = F(27672, 10 * (BLOCK // C_FALCON)) - 1
    checks['E1_caps_exact'] = g_mix == F(77812, 5000000) and s_f1 == F(18, 1135) and g_mix < s_f1

    # Red-Team H3 unchanged
    h = run(H3, 1500)
    H = h['obj'] or {}
    M = H.get('model') or {}
    rows = M.get('impl_rows') or {}
    log('H3 rc %s %.1fs | %s' % (h['rc'], h['secs'], (h['pass_line'] or '')[:220]))
    checks['H1_h3_rc0_no_fails'] = h['rc'] == 0 and H.get('fails') == []
    try:
        checks['H2_h3_model_matches_exact'] = (int(M['b_max']) == 10 and abs(float(M['E_B']) - float(E)) < 1e-9
                                               and abs(float(M['slack_1468']) - float(s_f1)) < 1e-12)
    except Exception:
        checks['H2_h3_model_matches_exact'] = False
    deltas = {k: F(float((rows.get(k) or {}).get('delta', 1.0))).limit_denominator(10 ** 12) for k in list(rows)}
    prod = {k: deltas.get(k, F(1)) for k in PROD_ROWS}
    lib_ub = F(float(M.get('delta_liboqs_ub_3se', 1.0))).limit_denominator(10 ** 12)
    checks['H3_production_rows_within_g_mix'] = len(rows) >= 3 and all(d <= g_mix for d in prod.values())
    try:
        base, xe = float(M['base_ns']), float(M['extra_blocks'])
        k_max_mix = float(g_mix) * base / (xe - float(g_mix) * float(M['E_B']))
    except Exception:
        k_max_mix = None
    unr = prod['portable_unrolled_O2_core_style']

    # findings at the current price (data, not checks)
    g_unr_ps = float(ps(unr))
    findings['unrolled_grind_ps'] = round(g_unr_ps)
    findings['unrolled_fits_live_residual_1602'] = g_unr_ps <= resid_live_ps
    findings['unrolled_fits_frozen_residual_1602'] = g_unr_ps <= resid_frozen_ps
    per_check_live = STAR + F(B_STAR_PS + E_PS, 1) / (ANCHOR_NS * 1000) + unr
    n1602 = BLOCK // C_FE
    findings['fe1_only_block_ratio_1602_live_unrolled'] = round(float(F(6, 5) * n1602 * per_check_live / LIM), 6)
    findings['liboqs_ct_grind_ps_ub'] = round(float(ps(lib_ub)))
    findings['liboqs_ct_only_price_wu'] = ceil_frac((STAR + um1602 + lib_ub) / ALPHA_PUB)

    # price
    need = um1602 + g_mix
    c_new = ceil_frac((STAR + need) / ALPHA_PUB)
    checks['P1_c_new_minimal'] = u_mix(c_new) >= need and u_mix(c_new - 1) < need
    g_ps = ceil_frac(ps(g_mix))
    um_new_ps = int(ps(u_mix(c_new)))
    s_room = (um_new_ps - g_ps - B_ALLOW_PS - E_PS) // 2
    checks['P2_frozen_literals_hold_at_c_new'] = BUDGET_PS + g_ps <= um_new_ps and s_room >= S_FROZEN_PS
    checks['P3_measured_reprice_agrees'] = ceil_frac((STAR + um1602 + min(g_mix, F(3, 2) * unr)) / ALPHA_PUB) <= c_new
    rates = {'FE1_new': (STAR + need) / c_new, 'Falcon_gmix': (1 + g_mix) / C_FALCON,
             'ML': STOCK['ML'][1] / STOCK['ML'][0], 'SLH': STOCK['SLH'][1] / STOCK['SLH'][0]}
    checks['P4_every_class_rate_le_lim'] = all(v <= ALPHA_PUB for v in rates.values())
    log('C_FE %d -> %d | G_FE %d ps | U_mix(new) %d ps | S room %d | unrolled %d ps vs live resid %d | ratio@1602 %.6f' % (
        C_FE, c_new, g_ps, um_new_ps, s_room, g_unr_ps, resid_live_ps, findings['fe1_only_block_ratio_1602_live_unrolled']))

    # Z3 integer mixed blocks
    z = {
        'Z1_any_block_breach_at_c_new_gmix': z3_block(c_new, um1602, g_mix, g_mix),
        'Z2_fe1_only_breach_at_c_new_minus_1': z3_block(c_new - 1, um1602, g_mix, g_mix, use_stock=False),
        'Z3_fe1_only_breach_at_1602_envelope_plus_g': z3_block(C_FE, um1602, g_mix, F(0), use_stock=False),
        'Z4_falcon_at_f1_slack_plus_ml_breach': z3_block(c_new, um1602, g_mix, s_f1, n_fe_min=0),
    }
    z_exp = {'Z1_any_block_breach_at_c_new_gmix': 'unsat', 'Z2_fe1_only_breach_at_c_new_minus_1': 'sat',
             'Z3_fe1_only_breach_at_1602_envelope_plus_g': 'sat', 'Z4_falcon_at_f1_slack_plus_ml_breach': 'sat'}
    checks['Z_as_expected'] = z == z_exp
    w4 = 2722 * C_FALCON + 3256
    r4 = F(6, 5) * (2722 * (1 + s_f1) + STOCK['ML'][1]) / LIM
    checks['Z4_witness_integer'] = w4 <= BLOCK and r4 > F(6, 5)
    findings['z4_witness'] = {'falcon': 2722, 'ml': 1, 'wu': w4, 'ratio': round(float(r4), 6)}
    log('z3 %s' % json.dumps(z))

    fails = [k for k, v in checks.items() if not v]
    if fails:
        verdict = 'R67_HELD'
    elif findings['unrolled_fits_frozen_residual_1602']:
        verdict = 'R67_FE1_1602_ALREADY_COVERS_GRIND'
    else:
        verdict = 'R67_FE1_REPRICE_%d_READY_FOR_REDTEAM_SIGNOFF' % c_new
    out = {'spec': 'SIT-BIP-0304 R6.7 grind-priced FE-1 charge', 'consensus_change': 'C_FE %d -> %d WU' % (C_FE, c_new),
           'pins': pins, 'sha256': {'h3': sha(H3), 'ledger': sha(LEDGER), 'r656': sha(R656)},
           'exact': {'E_B': float(E), 'g_mix': float(g_mix), 'slack_f1': float(s_f1), 'log2_p_ge10': math.log2(float(1 - p9))},
           'h3': {'rc': h['rc'], 'secs': h['secs'], 'verdict': H.get('verdict'), 'pass_line': h['pass_line'], 'err_tail': h['err_tail'],
                  'deltas_pct': {k: round(100 * float(v), 4) for k, v in deltas.items()}, 'liboqs_ub_pct': round(100 * float(lib_ub), 4),
                  'k_max_1468_ns': M.get('k_max_ns_1468'), 'k_max_mix_ns': k_max_mix},
           'budget_ps': {'u_mix_1602': BUDGET_PS, 'residual_frozen': resid_frozen_ps, 'residual_live_bstar': resid_live_ps,
                         'g_fe': g_ps, 'u_mix_new': um_new_ps, 's_room_new': s_room, 's_frozen_kept': S_FROZEN_PS},
           'price': {'c_fe_old': C_FE, 'c_fe_new': c_new, 'fee_uplift_pct': round(100 * (c_new - C_FE) / C_FE, 3),
                     'rates_vs_alpha': {k: float(v / ALPHA_PUB) for k, v in rates.items()}},
           'findings': findings, 'z3': z, 'z3_expected': z_exp,
           'rule_text': {
               'R6.7-a': 'G_FE = 1468*ALPHA_PUB - 1 = 77,812/5,000,000 FU (ceil 533,376 ps at ANCHOR 34,273.4 ns).',
               'R6.7-b': 'C_FE = smallest C with U_mix(C) >= U_mix(1602) + G_FE = %d WU; B_STAR, B_ALLOW, E, S_FROZEN literals unchanged.' % c_new,
               'R6.7-c': 'Triggers (ii)/(iv) unchanged; FE-1 also reopens if an unchanged H3 rerun binding delta exceeds G_FE.',
               'R6.7-d': 'R6.5.F3-4 corrected: valid variable-time HashToPoint builds need delta(k) <= G_MIX = 1.5562% (k <= k_max_mix), not slack(1468) = 1.5859%.'},
           'scope': ['x86-64 H3 host; ARM64 not timed', 'delta measured relative to honest Falcon verify on the same build; FE-1 STAR/U from archived R6.5.x panels',
                     'SR-1 and legacy sighash outside the meter', 'FE-1 ledger v6 still pins 1602; a ledger v7 row is required at adoption'],
           'checks': checks, 'fails': fails, 'verdict': verdict, 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1, default=str))
    print('%s: R6.7 | %s | unrolled grind %d ps vs live resid %d / frozen resid %d | ratio@1602 %.4f | C_FE %d -> %d (+%.2f%%) | G_FE %d ps | k_max_mix %s ns | liboqs-ct price %d | z3 ok %s | failed %s | %.1f s' % (
        'PASS' if not fails else 'FAIL', verdict, g_unr_ps, resid_live_ps, resid_frozen_ps,
        findings['fe1_only_block_ratio_1602_live_unrolled'], C_FE, c_new, 100 * (c_new - C_FE) / C_FE, g_ps,
        ('%.1f' % k_max_mix) if k_max_mix else 'n/a', findings['liboqs_ct_only_price_wu'], checks['Z_as_expected'], fails, time.time() - T0))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
'''SIT-BIP-0304 R5: one fixed charge per Falcon check, covering FE-1 references, and an operand-aware
activation gate. Answers Red-Team Turn 1165 (B8a, B8b, B8c). B7 stays closed exactly as in R4.

Normative text (replaces R4.1 and R4.3; R4.2, R4.4 and R4.5 are unchanged):
  R5.1 Charge per check. Every FE-1 (tapleaf 0xc4) input is charged
         charged_weight = max(serialized_weight, n_checks * C_FE),  C_FE = 1591 (consensus integer),
       where n_checks counts FE-1 checks executed by the input, key disclosures and key references alike.
  R5.2 Single-check grammar. Under FE-1.8 (R3-A) a 0xc4 witness has exactly four stack items and executes
       exactly one check, so n_checks = 1 for every valid input. R5.1 states the charge per check, so it
       stays sound if a later soft fork ever allowed several checks in one input.
  R5.3 References. An FE-1 key reference is charged under R5.1 with the same C_FE. For 0xc4 references it
       replaces the SIT-BIP-0002 R6.8 floor of 1,446 WU. Stock Falcon references outside 0xc4 keep 1,446 WU.
  R5.4 Activation gate (evidence for choosing the constant; never a validation input). Before any
       signalling, a public panel covering x86-64 and ARM64 must show on every platform:
         (a) r_FE measured at a worst-case operand of L_TOP = C_FE - 906 = 685 bytes, r_FE(685) <= R_MAX;
         (b) the per-byte operand decode slope alpha (in stock-verify units) satisfies alpha * K <= 1,
             so above 685 bytes the weight, which grows 1 WU per byte, outgrows the extra CPU;
         (c) FE-1 reference cost rho_ref <= R_MAX.
       If any check fails, C_FE = ceil(max_panel_ratio * K) is recomputed and the gate is run again.

This script reuses the frozen constants and block model from the Red-Team B7 audit. It also uses the
native x86 decode and stock-verify timings that Turn 1165 measured on RunPod, stored below as literals.
Z3 checks every gap claim. ARM64 and rho_ref are not measured here.
'''
import hashlib
import importlib.util
import json
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
B7_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_b7_platform_fallback_split_audit.py'
RT_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_r4_fixed_charge_closure_audit.py'
R3A_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r3a_core_fe1_spend.py'
R3_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r3_insert_or_reject_table.py'
R4_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r4_fixed_network_charge.py'

C_FE = 1591
R_MAX = F(11, 10)
SIG_ITEM_WU = 3 + 666
W_FIXED = 4 * 41 + 1 + SIG_ITEM_WU + 3 + 35 + 34   # disclosure weight = W_FIXED + operand bytes
MIN_OP, ENC_MAX_OP = 577, 3585
L_TOP = C_FE - W_FIXED                              # top of the flat-charge band
OLD_REF_FLOOR = 1446
# Turn 1165 RunPod, x86, pinned thread, native liboqs Falcon-padded-512 verify vs native C decoder.
STOCK_NS = F('34273.4')
DEC_NS = {577: F('3425.1'), 685: F('3864.4'), 1730: F('9551.5')}
X86_HONEST_OP_MIN = 610
R_FD1 = (F('37813.6328125') + F('1570.4453125')) / F('37813.6328125')


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def ceil_frac(x):
    return -((-x.numerator) // x.denominator)


def q(x):
    return z3.Q(x.numerator, x.denominator)


def solve(*cs):
    s = z3.Solver()
    s.set('timeout', 60000)
    s.add(*cs)
    return str(s.check())


def load_b7():
    require(B7_PATH.exists(), 'Red-Team B7 audit missing')
    spec = importlib.util.spec_from_file_location('b7_audit', B7_PATH)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def fe1_input_valid(stack_items, n_checks):
    # R5.2 / FE-1.8: exactly four witness items and exactly one check.
    return stack_items == 4 and n_checks == 1


def charge_r5(weight, n_checks):
    return max(weight, n_checks * C_FE)


def charge_r4(weight):
    return max(weight, C_FE)


def disclosure_weight(op_len):
    return W_FIXED + op_len


def multi_check_input_weight(op_lens):
    return 4 * 41 + 1 + sum(SIG_ITEM_WU + 3 + n for n in op_lens) + 35 + 34


def gate(row, K):
    out = {'platform': row['platform']}
    r685 = row.get('r_fe_685')
    alpha = row.get('alpha')
    rho = row.get('rho_ref')
    out['r_fe_685'] = None if r685 is None else round(float(r685), 6)
    out['alpha_times_K'] = None if alpha is None else round(float(alpha * K), 6)
    out['rho_ref'] = None if rho is None else round(float(rho), 6)
    checks = {
        'a_r_fe_at_685': None if r685 is None else bool(r685 <= R_MAX),
        'b_slope': None if alpha is None else bool(alpha * K <= 1),
        'c_rho_ref': None if rho is None else bool(rho <= R_MAX),
    }
    out['checks'] = checks
    if any(v is False for v in checks.values()):
        out['verdict'] = 'FAIL'
    elif any(v is None for v in checks.values()):
        out['verdict'] = 'PENDING'
    else:
        out['verdict'] = 'PASS'
    return out


def main():
    b7 = load_b7()
    p = b7.frozen_constants()
    K, flip, ovh, n_b7, w_b7, r_safe = b7.block_model(p)
    B, H, wmin, floor_wu, fd1_wu, r_x86 = p['block'], p['h'], p['wmin'], p['floor'], p['fd1'], p['r_fe']
    K = F(K)
    require(ceil_frac(R_MAX * K) == C_FE, 'C_FE != ceil(1.1*K)')
    require(floor_wu == OLD_REF_FLOOR, 'stock reference floor moved')
    require(disclosure_weight(MIN_OP) == wmin, 'weight model does not reproduce W_FE_MIN')
    require(L_TOP == 685, 'flat band top must be 685 bytes')
    require('C_FE = 1591' in R4_PATH.read_text(), 'R4 constant changed')
    require('1570.4453125' in R3_PATH.read_text(), 'FD-1 ratio literal moved')
    r3a = R3A_PATH.read_text()
    require('len(st) != 4' in r3a and 'FE-1.8' in r3a, 'FE-1.8 four-item rule not found in R3-A')
    require(F(fd1_wu) / K >= R_FD1, 'FD-1 underpriced')
    require(fe1_input_valid(4, 1) and not fe1_input_valid(4, 2) and not fe1_input_valid(5, 1), 'grammar')
    rc = F(C_FE) / K

    # B7 stays closed.
    require(ovh + n_b7 * charge_r5(wmin, 1) > B, 'B7 block fits under R5')

    # B8c: two checks in one input.
    w2 = multi_check_input_weight([MIN_OP, MIN_OP])
    n2_r4 = (B - ovh) // charge_r4(w2)
    n2_r5 = (B - ovh) // charge_r5(w2, 2)
    cf_r4 = 2 * r_x86 * n2_r4 / H
    cf_r5 = 2 * rc * n2_r5 / H
    require(cf_r4 > F(12, 10), 'R4 counterfactual should break 1.2x')
    require(cf_r5 <= F(12, 10), 'R5 must hold 1.2x for two-check inputs')

    # B8a: references.
    n_ref_old = (B - ovh) // OLD_REF_FLOOR
    n_ref_new = (B - ovh) // C_FE
    ref_block_old = F(12, 10) * H / n_ref_old
    ref_block_new = F(12, 10) * H / n_ref_new
    ref_input_old = F(OLD_REF_FLOOR) / K

    # B8b: flat band, using the Turn 1165 native slope (worst over measured lengths).
    alpha_ns = max((DEC_NS[L] - DEC_NS[MIN_OP]) / (L - MIN_OP) for L in DEC_NS if L > MIN_OP)
    alpha = alpha_ns / STOCK_NS
    x86_r685 = r_x86 + alpha * (L_TOP - X86_HONEST_OP_MIN)
    band_gate_r4_style = rc - alpha * (L_TOP - MIN_OP)

    zs = {}
    n2 = z3.Int('n2')
    zs['two_checks_per_input_r4_breaks_1p2x'] = solve(n2 >= 0, ovh + n2 * charge_r4(w2) <= B,
                                                      2 * q(r_x86) * z3.ToReal(n2) > q(F(12, 10) * H))
    zs['two_checks_per_input_r5_breaks_1p2x'] = solve(n2 >= 0, ovh + n2 * charge_r5(w2, 2) <= B,
                                                      2 * q(rc) * z3.ToReal(n2) > q(F(12, 10) * H))
    m = z3.Int('m')
    zs['any_check_count_r5_breaks_1p2x'] = solve(m >= 1, m <= 64, n2 >= 0,
                                                 ovh + n2 * m * C_FE <= B,
                                                 q(rc) * z3.ToReal(m) * z3.ToReal(n2) > q(F(12, 10) * H))
    nr = z3.Int('nr')
    zs['old_ref_floor_breaks_at_rho_1p01'] = solve(nr >= 0, ovh + OLD_REF_FLOOR * nr <= B,
                                                   q(F(101, 100)) * z3.ToReal(nr) > q(F(12, 10) * H))
    zs['r5_ref_breaks_at_rho_r_max'] = solve(nr >= 0, ovh + C_FE * nr <= B,
                                             q(R_MAX) * z3.ToReal(nr) > q(F(12, 10) * H))
    nf, nd, ns = z3.Ints('nf nd ns')
    zs['mixed_disclosure_ref_fd1_stock_exceeds_1p2x'] = solve(
        nf >= 0, nr >= 0, nd >= 0, ns >= 0,
        ovh + C_FE * nf + C_FE * nr + fd1_wu * nd + floor_wu * ns <= B,
        q(rc) * z3.ToReal(nf) + q(rc) * z3.ToReal(nr) + q(R_FD1) * z3.ToReal(nd) + z3.ToReal(ns)
        > q(F(12, 10) * H))
    L = z3.Int('L')
    r685 = z3.Real('r685')
    a2 = z3.Real('a2')
    w = L + W_FIXED
    charge = z3.If(w >= C_FE, w, z3.IntVal(C_FE))
    cpu = r685 + q(alpha) * (z3.ToReal(L) - L_TOP)
    zs['band_any_operand_violation_under_gate'] = solve(L >= MIN_OP, L <= ENC_MAX_OP, r685 > 0, r685 <= q(rc),
                                                        cpu * q(K) > z3.ToReal(charge))
    zs['band_gate_tight_above_rc'] = solve(L == L_TOP, r685 == q(rc + F(1, 10 ** 6)),
                                           cpu * q(K) > z3.ToReal(charge))
    cpu2 = q(rc) + a2 * (z3.ToReal(L) - L_TOP)
    zs['slope_gate_needed_if_alpha_K_above_1'] = solve(a2 * q(K) > 1, a2 * q(K) <= 2, L >= MIN_OP, L <= ENC_MAX_OP,
                                                       cpu2 * q(K) > z3.ToReal(charge))
    expect = {'two_checks_per_input_r4_breaks_1p2x': 'sat',
              'two_checks_per_input_r5_breaks_1p2x': 'unsat',
              'any_check_count_r5_breaks_1p2x': 'unsat',
              'old_ref_floor_breaks_at_rho_1p01': 'sat',
              'r5_ref_breaks_at_rho_r_max': 'unsat',
              'mixed_disclosure_ref_fd1_stock_exceeds_1p2x': 'unsat',
              'band_any_operand_violation_under_gate': 'unsat',
              'band_gate_tight_above_rc': 'sat',
              'slope_gate_needed_if_alpha_K_above_1': 'sat'}
    for k, v in expect.items():
        require(zs[k] == v, 'Z3 %s expected %s got %s' % (k, v, zs[k]))

    panel = [
        gate({'platform': 'x86-64 (Turn 1165 decode slope, frozen R3 r_FE)', 'r_fe_685': x86_r685,
              'alpha': alpha, 'rho_ref': None}, K),
        gate({'platform': 'ARM64 (T-0304-ARM64-RFE / T-0304-ARM64-BAND)', 'r_fe_685': None,
              'alpha': None, 'rho_ref': None}, K),
        gate({'platform': 'logic test: steep decoder', 'r_fe_685': F(1), 'alpha': F(12, 10) / K,
              'rho_ref': F(1)}, K),
    ]
    require(panel[0]['checks']['a_r_fe_at_685'] and panel[0]['checks']['b_slope'], 'x86 band checks')
    require(panel[0]['verdict'] == 'PENDING', 'x86 must stay pending until rho_ref is measured')
    require(panel[2]['verdict'] == 'FAIL', 'gate logic must reject alpha*K > 1')
    overall = 'PASS' if all(r['verdict'] == 'PASS' for r in panel[:2]) else 'PENDING'

    report = {
        'spec': 'SIT-BIP-0304 R5 per-check FE-1 charge, reference coverage, operand-aware gate',
        'status': 'PASS',
        'constants': {'B': B, 'H': H, 'K': round(float(K), 6), 'C_FE': C_FE, 'overhead_wu': ovh,
                      'W_FIXED': W_FIXED, 'L_TOP': L_TOP, 'r_max': str(R_MAX)},
        'b7': {'disclosures': n_b7, 'r5_charged_wu': ovh + n_b7 * C_FE, 'rejected_all_nodes': True},
        'b8c_per_check': {'two_check_input_wu': w2,
                          'r4_charge_per_check_wu': charge_r4(w2) / 2, 'r4_inputs': n2_r4,
                          'r4_cpu_ratio': round(float(cf_r4), 4),
                          'r5_charge_wu': charge_r5(w2, 2), 'r5_inputs': n2_r5,
                          'r5_cpu_ratio_at_cover': round(float(cf_r5), 4),
                          'fe1_8_cited': True},
        'b8a_references': {'old_floor_wu': OLD_REF_FLOOR, 'new_charge_wu': C_FE,
                           'max_extra_wu_per_reference': C_FE - OLD_REF_FLOOR,
                           'rho_ref_limit_per_input_old_new': [round(float(ref_input_old), 6), round(float(rc), 6)],
                           'rho_ref_limit_block_old_new': [round(float(ref_block_old), 6), round(float(ref_block_new), 6)],
                           'max_refs_per_block_old_new': [n_ref_old, n_ref_new]},
        'b8b_band': {'alpha_ns_per_byte': round(float(alpha_ns), 4),
                     'alpha_stock_per_byte': float(alpha),
                     'alpha_times_K': round(float(alpha * K), 6),
                     'x86_r_fe_at_685': round(float(x86_r685), 6),
                     'r4_style_corrected_gate': round(float(band_gate_r4_style), 6),
                     'source': 'Turn 1165 RunPod native timings (decoder overstates slope)'},
        'activation_panel': panel,
        'activation_overall': overall,
        'honest_cost': {'min_disclosure_overcharge_wu': C_FE - wmin, 'fd1_overcharge_wu': max(0, C_FE - fd1_wu),
                        'fe1_reference_extra_wu_at_most': C_FE - OLD_REF_FLOOR},
        'z3': zs, 'z3_version': z3.get_version_string(),
        'inputs_sha256': {pp.name: sha(pp) for pp in (B7_PATH, R3A_PATH, R3_PATH, R4_PATH) if pp.exists()},
        'scope': ('Consensus arithmetic and gate logic with frozen constants. x86 slope from Turn 1165. '
                  'rho_ref and all ARM64 ratios are unmeasured; the gate is PENDING until they report.'),
    }
    if RT_PATH.exists():
        report['inputs_sha256'][RT_PATH.name] = sha(RT_PATH)
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS: R5 per-check C_FE=%d; two-check input 1.2x unsat; ref block limit %.6f -> %.6f; '
          'band gate r_FE(685)<=%s with alpha*K=%.4f; activation %s'
          % (C_FE, float(ref_block_old), float(ref_block_new), R_MAX, float(alpha * K), overall))


if __name__ == '__main__':
    main()

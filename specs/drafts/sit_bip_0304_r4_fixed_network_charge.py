#!/usr/bin/env python3
'''SIT-BIP-0304 R4: one fixed network-wide FE-1 charge constant (closes Red-Team B7 in the spec text).

Problem (B7, Turn 1155): frozen R1-F applies the fallback charge max(weight, ceil(r_FE*K))
automatically on any platform with r_FE > 1,483/K. When each node uses its own r_FE, block
validity depends on the CPU doing the validation.

Normative replacement:
  R4.1 For every FE-1 (tapleaf 0xc4) key-disclosure input,
       charged_weight = max(serialized_weight, C_FE), with C_FE = 1591 (a consensus integer).
       No node-local timing, platform probe or floating-point value enters validation.
  R4.2 (derivation, non-normative) C_FE = ceil(R_MAX * B / (1.2 * H)),
       R_MAX = 11/10, B = 4,000,000 WU, H = 2,306.
  R4.3 Activation gate: parameters are frozen only after a public r_FE panel on x86-64 and
       ARM64 shows max r_FE <= R_MAX. Otherwise C_FE = ceil(max_panel_r * K) is recomputed
       before any signalling. The panel is evidence for choosing the constant. It is never a
       validation input.
  R4.4 A later, higher C_FE rejects only a subset of previously valid blocks, so it deploys only
       as a separately activated soft fork. Lowering C_FE is out of scope.
  R4.5 R4.1 replaces the R1-F sentence that begins 'On any platform measurement'.
This script reuses the Red-Team B7 model (same frozen constants, same adversarial block
overhead). It checks three things: R4 has zero node disagreement, a block stays within 1.2x for
every r_FE <= C_FE/K, and every node rejects the B7 split block.
'''
import hashlib
import importlib.util
import json
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
B7_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_b7_platform_fallback_split_audit.py'
R_MAX = F(11, 10)
C_FE = 1591


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_b7():
    require(B7_PATH.exists(), 'Red-Team B7 audit missing')
    spec = importlib.util.spec_from_file_location('b7_audit', B7_PATH)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def charge_r4(weight, c=C_FE):
    return max(weight, c)


def accepts_r4(n, weight, overhead, block, node_r=None, c=C_FE):
    # node_r is accepted and deliberately ignored: R4 validity has no platform input.
    return overhead + n * charge_r4(weight, c) <= block


def q(x):
    return z3.Q(x.numerator, x.denominator)


def solve(*cs):
    s = z3.Solver()
    s.set('timeout', 60000)
    s.add(*cs)
    return str(s.check())


def z3_suite(b7, p, K, ovh, n_b7, n4, rc, r_all):
    B, H, wmin, floor_wu = p['block'], p['h'], p['wmin'], p['floor']
    Kq = q(K)
    out = {}
    # Contrast: the R1.2 node-local charge splits the chain on the B7 block.
    ca = b7.ceil_frac(p['r_fe'] * K)
    ch_a = wmin if ca <= wmin else max(wmin, ca)
    rb, cb = z3.Real('rb'), z3.Int('cb')
    ch_b = z3.If(cb <= wmin, z3.IntVal(wmin), cb)
    out['r12_node_local_split'] = solve(z3.ToReal(cb) >= rb * Kq, z3.ToReal(cb) - 1 < rb * Kq,
                                        rb > 0, rb <= 4, ovh + n_b7 * ch_a <= B,
                                        ovh + n_b7 * ch_b > B)
    # R4: no FE-1 weight >= W_FE_MIN lets the B7 block in, on any node.
    w = z3.Int('w')
    ch4 = z3.If(w >= C_FE, w, z3.IntVal(C_FE))
    out['b7_block_any_weight_accepted_under_r4'] = solve(w >= wmin, ovh + n_b7 * ch4 <= B)
    # Mixed stock-Falcon + FE-1 block: charges fit in B implies CPU <= 1.2 H at r = C_FE/K.
    ns, nf = z3.Int('ns'), z3.Int('nf')
    out['mixed_block_exceeds_1p2x'] = solve(ns >= 0, nf >= 0, floor_wu * ns + C_FE * nf <= B - ovh,
                                            z3.ToReal(ns) + q(rc) * z3.ToReal(nf) > q(F(12, 10) * H))
    # Any slower-than-worst r up to C_FE/K costs no more CPU per disclosure.
    r = z3.Real('r')
    out['cpu_per_disclosure_monotone_violation'] = solve(r > 0, r <= q(rc), nf >= 0,
                                                         r * z3.ToReal(nf) > q(rc) * z3.ToReal(nf))
    # Soft-fork monotonicity: a higher constant never lowers any input's charge.
    c2 = z3.Int('c2')
    out['higher_constant_lowers_any_charge'] = solve(c2 >= C_FE, w >= 0,
                                                     z3.If(w >= c2, w, c2) < ch4)
    # Tightness: just above r_all, the R4 max block does exceed 1.2x (bound is not slack).
    r_above = r_all + F(1, 10 ** 6)
    out['above_r_all_max_block_exceeds_1p2x'] = solve(nf == n4, C_FE * nf <= B - ovh,
                                                      q(r_above) * z3.ToReal(nf) > q(F(12, 10) * H))
    return out


def activation_gate(panel, K):
    mx = max(panel.values())
    return {'max_r': str(mx), 'passes_r_max': mx <= R_MAX,
            'minimum_constant_for_panel': b7_ceil(mx * K)}


def b7_ceil(x):
    return -((-x.numerator) // x.denominator)


def main():
    b7 = load_b7()
    p = b7.frozen_constants()
    K, flip, ovh, n_b7, w_b7, r_safe = b7.block_model(p)
    B, H, wmin, floor_wu = p['block'], p['h'], p['wmin'], p['floor']
    require(b7_ceil(R_MAX * K) == C_FE, 'C_FE must equal ceil(R_MAX*K)')
    require(floor_wu >= K, 'stock Falcon floor must cover K')
    require(C_FE >= wmin, 'C_FE below minimum disclosure weight')
    rc = F(C_FE) / K
    require(rc >= R_MAX, 'coverage below R_MAX')
    n4 = (B - ovh) // C_FE
    w4 = ovh + n4 * C_FE
    require(w4 <= B < w4 + C_FE, 'n4 is not the maximum')
    r_all = F(12, 10) * H / n4
    require(r_all >= rc, 'block-level ceiling below per-input coverage')
    require(not accepts_r4(n_b7, wmin, ovh, B), 'B7 block must be rejected under R4')
    require(accepts_r4(n4, wmin, ovh, B), 'R4 max block must be accepted')

    x86_r12 = b7.node_view(p['r_fe'], p, K, ovh, n_b7)['accepts']
    r12_split = r4_disagree = cpu_violations = covered = 0
    r4_ref_b7 = accepts_r4(n_b7, wmin, ovh, B, p['r_fe'])
    r4_ref_n4 = accepts_r4(n4, wmin, ovh, B, p['r_fe'])
    for i in range(9500, 12001):
        r = F(i, 10000)
        r12_split += (b7.node_view(r, p, K, ovh, n_b7)['accepts'] != x86_r12)
        r4_disagree += (accepts_r4(n_b7, wmin, ovh, B, r) != r4_ref_b7)
        r4_disagree += (accepts_r4(n4, wmin, ovh, B, r) != r4_ref_n4)
        if r <= rc:
            covered += 1
            cpu_violations += (n4 * r > F(12, 10) * H)
    require(r12_split > 0, 'contrast: R1.2 should split')
    require(r4_disagree == 0, 'R4 must have zero disagreement')
    require(cpu_violations == 0, 'R4 max block breaks 1.2x inside coverage')

    gate_x86 = activation_gate({'x86-64 frozen R3 constant': p['r_fe']}, K)
    gate_hyp = activation_gate({'hypothetical slow ARM64 (logic test only)': F(112, 100)}, K)
    require(gate_x86['passes_r_max'] and gate_x86['minimum_constant_for_panel'] <= C_FE, 'x86 gate')
    require(not gate_hyp['passes_r_max'] and gate_hyp['minimum_constant_for_panel'] > C_FE, 'gate logic')

    zs = z3_suite(b7, p, K, ovh, n_b7, n4, rc, r_all)
    expect = {'r12_node_local_split': 'sat',
              'b7_block_any_weight_accepted_under_r4': 'unsat',
              'mixed_block_exceeds_1p2x': 'unsat',
              'cpu_per_disclosure_monotone_violation': 'unsat',
              'higher_constant_lowers_any_charge': 'unsat',
              'above_r_all_max_block_exceeds_1p2x': 'sat'}
    for k, v in expect.items():
        require(zs[k] == v, 'Z3 %s expected %s got %s' % (k, v, zs[k]))

    report = {
        'spec': 'SIT-BIP-0304 R4 fixed network FE-1 charge (closes B7 in spec text)',
        'status': 'PASS',
        'c_fe_wu': C_FE, 'r_max': str(R_MAX),
        'K_wu_per_stock_check': round(float(K), 6),
        'r_fe_covered_per_input': round(float(rc), 6),
        'r_fe_covered_block_level': round(float(r_all), 6),
        'x86_headroom': round(float(R_MAX / p['r_fe'] - 1), 4),
        'b7_block': {'disclosures': n_b7, 'weight_wu': w_b7,
                     'r4_charged_wu': ovh + n_b7 * C_FE, 'r4_accepted_any_node': False},
        'r4_max_block': {'disclosures': n4, 'charged_wu': w4,
                         'cpu_ratio_at_coverage': round(float(n4 * rc / H), 6)},
        'sweep_r_0p95_to_1p20': {'points': 2501, 'r12_split_points': r12_split,
                                 'r4_disagreements': r4_disagree, 'covered_points': covered,
                                 'r4_cpu_violations_in_coverage': cpu_violations},
        'honest_cost': {'min_disclosure_overcharge_wu': C_FE - wmin,
                        'min_disclosure_overcharge_pct': round(100.0 * (C_FE - wmin) / wmin, 2),
                        'fd1_overcharge_wu': max(0, C_FE - p['fd1']),
                        'max_fe1_per_block_before_after': [n_b7, n4]},
        'activation_gate': {'x86': gate_x86, 'logic_test': gate_hyp,
                            'arm64_panel': 'pending T-0304-ARM64-RFE'},
        'z3': zs, 'z3_version': z3.get_version_string(),
        'inputs_sha256': {'b7_audit': sha(B7_PATH)},
        'scope': ('Consensus arithmetic on the Red-Team B7 block model with frozen constants. '
                  'Coverage of real ARM64 r_FE is an activation condition and is not measured here.'),
    }
    for k, v in report['activation_gate'].items():
        if isinstance(v, dict):
            v['passes_r_max'] = bool(v['passes_r_max'])
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS: R4 C_FE=%d WU; B7 block rejected on every node; 0 disagreements; 1.2x holds for r_FE <= %.5f'
          % (C_FE, float(rc)))


if __name__ == '__main__':
    main()

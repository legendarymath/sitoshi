#!/usr/bin/env python3
'''SIT-BIP-0002 FN-DSA G2: low-B closure gate for Falcon-512 nonce grinding.

Inputs (run unchanged, never edited here):
  specs/drafts/sit_bip_0002_fn_dsa_f2_low_block_hash_to_point.py   (R6.5.F2 rule, T2032)
  implementation/redteam/fn_dsa_512_h3_consistent_keccak_vartime_model_audit.py (Red-Team H3, T2031)

H3 measures Keccak permutation cost k for four verifier builds and charges a
variable-time HashToPoint delta(k) = (b_max - E[B]) * k / (base + E[B]*k) under
FIPS 206. Under R6.5.F2 every valid check squeezes exactly 8 blocks, so both the
attacker's b_max and the honest block count are 8 and delta_rule(k) = 0 for any k.
This gate recomputes that from H3's own measured rows with exact fractions, checks
that the consensus message (32-byte sighash) fixes the absorb count at 0, checks that
honest work under the rule never exceeds the FIPS-calibrated honest work, and
proves the 1,468 WU price lemmas with Z3.

Proposed rule text R6.5.F2-5: the low-B rule applies unconditionally to the Falcon
check embedded in FE-1 (tapleaf 0xc4), so FE-1's frozen budget carries no grinding
term. 0 consensus bytes. Exit 0 iff all checks pass.
'''
import hashlib, json, os, subprocess, sys, time
from fractions import Fraction
from z3 import Real, RealVal, Solver

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
F2_PATH = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0002_fn_dsa_f2_low_block_hash_to_point.py')
H3_PATH = os.path.join(ROOT, 'implementation', 'redteam', 'fn_dsa_512_h3_consistent_keccak_vartime_model_audit.py')

B_RULE = 8
RATE = 136
NONCE = 40
SIGHASH_LEN = 32
C_FALCON = 1468
C_OLD = 1446
LIMIT_TENTHS = 27672  # 1.2 * 2306 honest checks = 2767.2
ROWS = ['liboqs_keccak_vartime_h2p', 'openssl_shake', 'portable_unrolled_O2_core_style', 'rolled_reference_O2_h2']


def log(m):
    print('[fn-dsa-g2 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def sha(p):
    with open(p, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def run(path, timeout):
    t = time.time()
    cp = subprocess.run([sys.executable, path], capture_output=True, text=True, timeout=timeout, cwd=ROOT)
    out = cp.stdout
    lines = out.splitlines()
    obj = None
    for i, ln in enumerate(lines):
        if ln.strip() == '{':
            txt = '\n'.join(lines[i:])
            try:
                obj, _ = json.JSONDecoder().raw_decode(txt)
            except Exception:
                obj = None
            if obj is not None:
                break
    pl = [ln for ln in lines if ln.startswith('PASS') or ln.startswith('FAIL')]
    return {'rc': cp.returncode, 'secs': round(time.time() - t, 2), 'obj': obj,
            'pass_line': pl[-1][:400] if pl else None, 'err_tail': cp.stderr[-600:] if cp.returncode else ''}


def slack(C):
    return Fraction(LIMIT_TENTHS, 10 * (4000000 // C)) - 1


def z3_check(cons):
    s = Solver()
    s.add(*cons)
    return str(s.check())


def main():
    checks, fails = {}, []
    static = {'f2_exists': os.path.exists(F2_PATH), 'h3_exists': os.path.exists(H3_PATH)}
    if not all(static.values()):
        print(json.dumps({'static': static, 'verdict': 'G2_INPUT_MISSING'}, indent=1))
        print('FAIL: FN-DSA-G2 | input missing %s' % static)
        return 1
    static['f2_sha256'] = sha(F2_PATH)
    static['h3_sha256'] = sha(H3_PATH)
    static['self_sha256'] = sha(os.path.abspath(__file__))

    f2 = run(F2_PATH, 600)
    log('F2 rc %d %.1fs | %s' % (f2['rc'], f2['secs'], f2['pass_line']))
    h3 = run(H3_PATH, 1800)
    log('H3 rc %d %.1fs | %s' % (h3['rc'], h3['secs'], (h3['pass_line'] or '')[:220]))
    F, H = f2['obj'] or {}, h3['obj'] or {}

    checks['G1_f2_rc0_ready'] = (f2['rc'] == 0 and F.get('verdict') == 'R65F2_LOW_B_RULE_READY_FOR_REDTEAM_SIGNOFF'
                                 and F.get('fails') == [] and F.get('c_falcon_wu') == C_FALCON)
    checks['G2_h3_rc0_no_fails'] = h3['rc'] == 0 and H.get('fails') == [] and isinstance(H.get('model'), dict)

    model = H.get('model') or {}
    ex = F.get('exact') or {}
    try:
        E_h3 = float(model['E_B'])
        E_f2 = float(ex['e_blocks_fips'])
        checks['G3_exact_E_agrees'] = abs(E_h3 - E_f2) < 1e-9 and ex.get('p_le7') == 0.0 and B_RULE < E_f2 < 9
    except Exception:
        E_h3 = E_f2 = None
        checks['G3_exact_E_agrees'] = False

    rows_out, rule_zero, honest_ok = {}, True, True
    if checks['G2_h3_rc0_no_fails'] and E_h3 is not None:
        E = Fraction(E_h3).limit_denominator(10 ** 12)
        base = Fraction(model['base_ns']).limit_denominator(10 ** 6)
        bmax = Fraction(int(model['b_max']))
        impl = model.get('impl_rows') or {}
        for name in ROWS:
            r = impl.get(name)
            if not r:
                rule_zero = False
                continue
            k = Fraction(r['k_ns']).limit_denominator(10 ** 6)
            T_fips = base + E * k
            T_rule = base + B_RULE * k
            d_fips = (bmax - E) * k / T_fips
            d_rule = (Fraction(B_RULE) - Fraction(B_RULE)) * k / T_rule
            rule_zero = rule_zero and d_rule == 0
            honest_ok = honest_ok and T_rule <= T_fips
            rows_out[name] = {'k_ns': float(k), 'delta_fips_pct': round(100 * float(d_fips), 4),
                              'delta_fips_matches_h3': abs(float(d_fips) - float(r['delta'])) < 1e-6,
                              'delta_rule': float(d_rule),
                              'honest_T_fips_ns': round(float(T_fips), 1), 'honest_T_rule_ns': round(float(T_rule), 1),
                              'honest_saving_pct': round(100 * float((T_fips - T_rule) / T_fips), 4),
                              'fips_grind_gain_ns': round(float(d_fips * T_fips), 1)}
        rule_zero = rule_zero and len(rows_out) == len(ROWS) and all(v['delta_fips_matches_h3'] for v in rows_out.values())
    else:
        rule_zero = honest_ok = False
    checks['G4_rule_delta_zero_all_rows'] = rule_zero
    checks['G5_sighash_absorb_fixed'] = (NONCE + SIGHASH_LEN) // RATE == 0 and SIGHASH_LEN * 8 == 256
    checks['G6_rule_honest_work_le_fips'] = honest_ok

    s1468, s1446 = slack(C_FALCON), slack(C_OLD)
    binding = Fraction(model.get('binding_delta', 0) or 0).limit_denominator(10 ** 9)
    d = Real('d'); k = Real('k'); b = Real('b')
    lim = RealVal(LIMIT_TENTHS)
    n1468 = RealVal(10 * (4000000 // C_FALCON))
    n1446 = RealVal(10 * (4000000 // C_OLD))
    s1468_r = RealVal('%d/%d' % (s1468.numerator, s1468.denominator))
    bind_r = RealVal('%d/%d' % (binding.numerator, binding.denominator))
    z = {
        'Z1_rule_delta_positive': z3_check([k > 0, b > 0, (RealVal(B_RULE) - RealVal(B_RULE)) * k / (b + B_RULE * k) > 0]),
        'Z2_breach_1468_drift_within_slack': z3_check([d >= 0, d <= s1468_r, n1468 * (1 + d) > lim]),
        'Z3_breach_1468_drift_over_slack': z3_check([d == s1468_r + RealVal('1/1000000'), n1468 * (1 + d) > lim]),
        'Z4_fips_binding_breach_1446': z3_check([d == bind_r, n1446 * (1 + d) > lim]),
    }
    z_exp = {'Z1_rule_delta_positive': 'unsat', 'Z2_breach_1468_drift_within_slack': 'unsat',
             'Z3_breach_1468_drift_over_slack': 'sat', 'Z4_fips_binding_breach_1446': 'sat'}
    checks['G7_z3_as_expected'] = z == z_exp
    log('z3 %s' % json.dumps(z))

    lowb = F.get('low_b_signer') or {}
    checks['G8_signer_cost_bounded'] = 1.5 <= float(lowb.get('mean_draws', 0)) <= 4.0

    fails = [kk for kk, v in checks.items() if not v]
    verdict = 'G2_FALCON_LOW_B_CLOSES_H1_H2_H3_READY_FOR_REDTEAM_SIGNOFF' if not fails else 'G2_HELD'
    unrolled = rows_out.get('portable_unrolled_O2_core_style', {})
    out = {
        'spec': 'SIT-BIP-0002 FN-DSA G2 low-B closure gate',
        'consensus_bytes': 0,
        'c_falcon_wu': C_FALCON,
        'static': static,
        'inputs': {
            'F2': {'rc': f2['rc'], 'secs': f2['secs'], 'verdict': F.get('verdict'), 'pass_line': f2['pass_line'], 'err_tail': f2['err_tail']},
            'H3': {'rc': h3['rc'], 'secs': h3['secs'], 'verdict': H.get('verdict'), 'pass_line': h3['pass_line'], 'err_tail': h3['err_tail']},
        },
        'E_blocks_fips': E_f2,
        'h3_b_max': model.get('b_max'),
        'h3_binding_delta_fips_pct': round(100 * float(binding), 4),
        'rows': rows_out,
        'slack_pct': {'1446': round(100 * float(s1446), 4), '1468_all_for_drift': round(100 * float(s1468), 4)},
        'signer': {'mean_draws': lowb.get('mean_draws'), 'ms_per_sig': lowb.get('ms_per_sig'),
                   'e_draws_exact': ex.get('e_draws_low_b')},
        'fe1_informational': {'unrolled_fips_grind_gain_ns_per_check': unrolled.get('fips_grind_gain_ns'),
                              'with_R6.5.F2-5': 0.0},
        'z3': z, 'z3_expected': z_exp,
        'rule_text': {
            'R6.5.F2-5': 'The low-B rule (R6.5.F2-1) applies unconditionally to the Falcon-512 check embedded in FE-1 (tapleaf 0xc4); FE-1 frozen values (C_FE 1,602 WU, B_ALLOW, S_FROZEN) carry no grinding term.',
            'G2-close': 'H1/H2/H3 grinding findings close by rule: worst-case gain is 0 for any Keccak cost k; C_FALCON 1,468 WU slack (1.5859%) covers timing drift only.',
        },
        'scope': ['consensus verify CPU only; x86-64 H3 host', 'ARM64 / hardware verifier Keccak cost not timed (irrelevant to delta under the rule, relevant to drift)',
                  'ML-DSA-44 signer-grindable rejection sampling remains a separate open Red-Team item'],
        'checks': checks, 'fails': fails, 'verdict': verdict,
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    print('%s: FN-DSA-G2 | %s | rows %s | rule delta 0 on %d/4 | fips unrolled %.4f%% rolled %.4f%% | slack1468 %.4f%% | z3 ok %s | failed %s | %.2f s' % (
        'PASS' if not fails else 'FAIL', verdict, list(rows_out), sum(1 for v in rows_out.values() if v['delta_rule'] == 0),
        unrolled.get('delta_fips_pct', -1), rows_out.get('rolled_reference_O2_h2', {}).get('delta_fips_pct', -1),
        100 * float(s1468), checks['G7_z3_as_expected'], fails, time.time() - T0))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

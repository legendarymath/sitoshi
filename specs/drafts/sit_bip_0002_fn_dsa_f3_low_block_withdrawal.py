#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5.F3: withdraw the R6.5.F2 8-block HashToPoint rule from consensus.

Why. Red-Team F2A (T2037) showed that R6.5.F2 rejects ~59% of stock FIPS 206 Falcon-512
signatures that stock verifiers accept: a consensus-split vector per signature, and a
stuck-funds footgun for wallets that self-check with stock liboqs and then delete keys.
Red-Team H3 (T2031) and S1 (T2034) showed the frozen R6.5.F1 price of 1,468 WU already
absorbs worst-case b_max = 10 nonce grinding on every production-class Keccak. The rule
buys nothing the price does not already buy, so it is withdrawn.

Rule text
  R6.5.F3-1  R6.5.F2-1..F2-4 and G2's R6.5.F2-5 (FE-1 0xc4) are withdrawn. A Falcon-512
             check accepts exactly the FIPS 206 valid set, for any HashToPoint block count.
  R6.5.F3-2  Nonce grinding is priced by R6.5.F1 (C_FALCON 1,468 WU, signed off at S1);
             reopen trigger R6.5.F1-3 is unchanged.
  R6.5.F3-3  Signers MAY prefer nonces with B = 8 (wallet policy only; never consensus,
             never standardness).
  R6.5.F3-4  Reference-implementation note (non-consensus): a variable-time HashToPoint
             must use a Keccak no slower per permutation than H3's k_max(1468) on the
             reference host class; the rolled -O2 reference loop is not a valid build.
  F2A / F2B  close by withdrawal: C1 and the wallet self-check need no capped verifier.

Procedure: run F2A and H3 unchanged, recompute the b_max tails exactly, Z3 the price.
0 consensus bytes. Exit 0 iff every check passes.
'''
import hashlib, json, math, os, subprocess, sys, time
from fractions import Fraction
from z3 import Real, RealVal, Solver

T0 = time.time()
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
F2A = os.path.join(ROOT, 'implementation', 'redteam', 'fn_dsa_512_f2a_low_block_rule_split_audit.py')
H3 = os.path.join(ROOT, 'implementation', 'redteam', 'fn_dsa_512_h3_consistent_keccak_vartime_model_audit.py')
F2 = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0002_fn_dsa_f2_low_block_hash_to_point.py')

Q = 12289
ACC = 5 * Q
N = 512
SAMPLES_PER_BLOCK = 68  # 136-byte SHAKE256 rate / 2 bytes per sample
C_FALCON = 1468
C_OLD = 1446
LIMIT_TENTHS = 27672  # 1.2 x 2306 honest checks = 2767.2
ARCH_LOG2_GE10 = -60.158245777851334
ARCH_LOG2_GE11 = -178.23760964699431
PROD_ROWS = ['liboqs_keccak_vartime_h2p', 'openssl_shake', 'portable_unrolled_O2_core_style']


def log(m):
    print('[fn-dsa-f3 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def sha(p):
    with open(p, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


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


def p_done_within(blocks):
    # P(at least 512 of the first 68*blocks samples are accepted), exact
    n = SAMPLES_PER_BLOCK * blocks
    p = Fraction(ACC, 65536)
    r = 1 - p
    return sum(math.comb(n, k) * p ** k * r ** (n - k) for k in range(N, n + 1))


def flog2(fr):
    return math.log2(fr.numerator) - math.log2(fr.denominator)


def slack(C):
    return Fraction(LIMIT_TENTHS, 10 * (4000000 // C)) - 1


def z3c(cons):
    s = Solver()
    s.add(*cons)
    return str(s.check())


def rv(fr):
    return RealVal('%d/%d' % (fr.numerator, fr.denominator))


def main():
    checks = {}
    static = {'f2a_exists': os.path.exists(F2A), 'h3_exists': os.path.exists(H3), 'f2_exists': os.path.exists(F2)}
    if not all(static.values()):
        print(json.dumps({'static': static, 'verdict': 'F3_INPUT_MISSING'}, indent=1))
        print('FAIL: FN-DSA-R6.5.F3 | input missing %s' % static)
        return 1
    static.update({'f2a_sha256': sha(F2A), 'h3_sha256': sha(H3), 'f2_sha256': sha(F2)})

    # A: exact tails (independent of every input script)
    p7, p8, p9, p10 = (p_done_within(b) for b in (7, 8, 9, 10))
    ge10, ge11 = 1 - p9, 1 - p10
    l10, l11 = flog2(ge10), flog2(ge11)
    E = 8 * p8 + 9 * (p9 - p8) + 10 * (p10 - p9) + 11 * ge11  # B>=11 term is a <2^-170 upper pad
    checks['A1_p_le7_zero'] = p7 == 0  # 476 samples < 512
    checks['A2_tails_match_archive'] = abs(l10 - ARCH_LOG2_GE10) < 1e-6 and abs(l11 - ARCH_LOG2_GE11) < 1e-6
    log('exact P8 %.12f log2 P(B>=10) %.4f P(B>=11) %.4f E[B] %.9f' % (float(p8), l10, l11, float(E)))

    # B: Red-Team F2A unchanged -> F2's split is real
    fa = run(F2A, 900)
    A = fa['obj'] or {}
    st = A.get('stock') or {}
    log('F2A rc %s %.1fs | %s' % (fa['rc'], fa['secs'], (fa['pass_line'] or '')[:200]))
    frac = float(st.get('frac_rejected_by_f2', -1))
    checks['B1_f2a_rc0_no_fails'] = fa['rc'] == 0 and A.get('fails') == []
    checks['B2_split_vectors_all_fips_valid'] = (int(st.get('fips_valid_f2_invalid', 0)) > 0
                                                  and st.get('fips_valid_f2_invalid') == (st.get('blocks') or {}).get('9')
                                                  and st.get('liboqs_ok') == st.get('sigs'))
    checks['B3_split_fraction_matches_exact'] = abs(frac - float(1 - p8)) < 0.09
    checks['B4_f2a_held_fold'] = 'F2A_C1_NO_B9_REJECT_VECTORS' in (A.get('open_findings') or [])

    # C: Red-Team H3 unchanged -> 1,468 WU covers FIPS grinding on production Keccaks
    h = run(H3, 1500)
    H = h['obj'] or {}
    M = H.get('model') or {}
    rows = M.get('impl_rows') or {}
    log('H3 rc %s %.1fs | %s' % (h['rc'], h['secs'], (h['pass_line'] or '')[:200]))
    s1468, s1446 = slack(C_FALCON), slack(C_OLD)
    checks['C1_h3_rc0_no_fails'] = h['rc'] == 0 and H.get('fails') == []
    checks['C2_h3_verdict_covers'] = str(H.get('verdict', '')).startswith('H3_1468_COVERS_PORTABLE_KECCAK') and M.get('frozen_1468_covers') is True
    try:
        checks['C3_h3_model_matches_exact'] = int(M['b_max']) == 10 and abs(float(M['E_B']) - float(E)) < 1e-9 \
            and abs(float(M['slack_1468']) - float(s1468)) < 1e-12
    except Exception:
        checks['C3_h3_model_matches_exact'] = False
    prod = {}
    for name in PROD_ROWS:
        r = rows.get(name) or {}
        d = float(r.get('delta', 1.0))
        prod[name] = {'k_ns': r.get('k_ns'), 'delta_pct': round(100 * d, 4),
                      'headroom_x': round(float(s1468) / d, 3) if d > 0 else None, 'covered': d <= float(s1468)}
    rolled = rows.get('rolled_reference_O2_h2') or {}
    kmax = M.get('k_max_ns_1468')
    checks['C4_all_production_rows_covered'] = len(prod) == 3 and all(v['covered'] for v in prod.values())
    checks['C5_kmax_above_unrolled'] = (kmax is not None and float(kmax) >= float((rows.get('portable_unrolled_O2_core_style') or {}).get('k_ns', 1e18)))
    binding = Fraction(float(M.get('binding_delta', 1.0))).limit_denominator(10 ** 12)

    # D: Z3 on the price with H3's live binding delta (FIPS accept set, no low-B rule)
    d = Real('d')
    lim = RealVal(LIMIT_TENTHS)
    n1468, n1446 = RealVal(10 * (4000000 // C_FALCON)), RealVal(10 * (4000000 // C_OLD))
    z = {
        'Z1_fips_binding_breach_1468': z3c([d == rv(binding), n1468 * (1 + d) > lim]),
        'Z2_any_delta_within_slack_breach_1468': z3c([d >= 0, d <= rv(s1468), n1468 * (1 + d) > lim]),
        'Z3_slack_plus_1e-6_breach_1468': z3c([d == rv(s1468) + RealVal('1/1000000'), n1468 * (1 + d) > lim]),
        'Z4_fips_binding_breach_1446': z3c([d == rv(binding), n1446 * (1 + d) > lim]),
    }
    z_exp = {'Z1_fips_binding_breach_1468': 'unsat', 'Z2_any_delta_within_slack_breach_1468': 'unsat',
             'Z3_slack_plus_1e-6_breach_1468': 'sat', 'Z4_fips_binding_breach_1446': 'sat'}
    checks['D1_z3_as_expected'] = z == z_exp
    log('z3 %s' % json.dumps(z))

    fails = [k for k, v in checks.items() if not v]
    verdict = 'F3_F2_WITHDRAWN_FIPS_ACCEPT_SET_PRICED_AT_1468' if not fails else 'F3_HELD'
    out = {
        'spec': 'SIT-BIP-0002 R6.5.F3 withdrawal of the 8-block HashToPoint rule',
        'consensus_bytes': 0, 'c_falcon_wu': C_FALCON, 'static': static,
        'exact': {'p8': float(p8), 'log2_p_ge10': l10, 'log2_p_ge11': l11, 'e_blocks': float(E)},
        'f2a': {'rc': fa['rc'], 'secs': fa['secs'], 'verdict': A.get('verdict'), 'open_findings': A.get('open_findings'),
                'stock_blocks': st.get('blocks'), 'fips_valid_f2_invalid': st.get('fips_valid_f2_invalid'),
                'frac_rejected_by_f2': frac, 'presign_stuck_prob': A.get('presign_stuck_prob'),
                'pass_line': fa['pass_line'], 'err_tail': fa['err_tail']},
        'h3': {'rc': h['rc'], 'secs': h['secs'], 'verdict': H.get('verdict'), 'pass_line': h['pass_line'], 'err_tail': h['err_tail'],
               'binding_delta_pct': round(100 * float(binding), 4), 'slack_1468_pct': round(100 * float(s1468), 4),
               'slack_1446_pct': round(100 * float(s1446), 4), 'k_max_ns_1468': kmax, 'production_rows': prod,
               'rolled_reference_k_ns': rolled.get('k_ns'), 'rolled_reference_delta_pct': round(100 * float(rolled.get('delta', 0)), 4)},
        'z3': z, 'z3_expected': z_exp,
        'rule_text': {
            'R6.5.F3-1': 'R6.5.F2-1..F2-4 and R6.5.F2-5 are withdrawn; a Falcon-512 check accepts exactly the FIPS 206 valid set for any HashToPoint block count.',
            'R6.5.F3-2': 'Nonce grinding is priced by R6.5.F1 (1,468 WU, Red-Team S1); reopen trigger R6.5.F1-3 unchanged.',
            'R6.5.F3-3': 'Signers MAY prefer B = 8 nonces as wallet policy; never consensus or standardness.',
            'R6.5.F3-4': 'Non-consensus implementation note: a variable-time HashToPoint must use a Keccak no slower than k_max(1468) per permutation on the reference host class; the rolled reference loop is not a valid build.',
            'F2A/F2B': 'closed by withdrawal: C1 and the wallet self-check stay on the FIPS accept set.'},
        'scope': ['consensus verify CPU only; x86-64 H3 host', 'ARM64 / hardware-wallet verifier Keccak not timed',
                  'FE-1 (0xc4) embedded Falcon check reverts to FIPS block counts; FE-1 live U panels already sampled stock B in {8,9}; a B=10 FE-1 grind timing is flagged to Red-Team as a non-blocking check'],
        'checks': checks, 'fails': fails, 'verdict': verdict, 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1, default=str))
    un = prod.get('portable_unrolled_O2_core_style', {})
    print('%s: FN-DSA-R6.5.F3 | %s | F2 split %s/%s (%.4f) | binding %.4f%% vs slack1468 %.4f%% | unrolled x%s | k_max %s ns | log2 P(B>=10) %.2f | z3 ok %s | failed %s | %.1f s' % (
        'PASS' if not fails else 'FAIL', verdict, st.get('fips_valid_f2_invalid'), st.get('sigs'), frac,
        100 * float(binding), 100 * float(s1468), un.get('headroom_x'), ('%.1f' % float(kmax)) if kmax else 'n/a',
        l10, checks['D1_z3_as_expected'], fails, time.time() - T0))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

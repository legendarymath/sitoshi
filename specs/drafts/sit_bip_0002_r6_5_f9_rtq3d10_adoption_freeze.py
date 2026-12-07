#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-F9: adopt RT-Q3D.10's raise-only next table verbatim and freeze it.

RT-Q3D.10 (T2367, 14/14 checks, token RTQ3D10_RAISE_REQUIRED) timed the F8 table (sha16 cd92249b744c3a65):
  * Part A, the 10 E2-priced rows via RT-Q3D.8: runs_closed 2/2, open_gates [], no change to any of the 10 rows.
  * Part B, the 2 QRUOV-q31 rows timed natively at max E2 tau: aes ref 3,805 -> 5,216 WU, shake ref 28,379 -> 40,846
    WU, shake first spend 28,379 -> 40,861 WU. Next-table sha16 3b445368b3813547.
R1 (T2364) had separately admitted 3,839 / 28,500 WU for those rows. Measured against R1, RT-Q3D.10's raises are
1.36x and 1.43x. Both exceed R1's 1.25x epoch cap, so R1 sends them to Red-Team for a retime, and RT-Q3D.10 is that
retime. F9 therefore:
  F9_REF   = rowwise max(R1_REF,   RT10_REF)
  F9_FIRST = rowwise max(R1_FIRST, RT10_FIRST)
and requires F9 to hash to RT-Q3D.10's printed table, so Architect edits no row by hand (directive 9).

Amended first-spend rule (needed because Red-Team priced the q31-shake first spend above its reference):
  first_a = max(cs(sig)+sig+cs(pk)+pk, ref_a, timed_need_first_a)

Consequences, all computed here: the q31-aes first spend stays at 23,802 WU, so T2354's 148-payment AES block
still fits. The q31-shake block capacity falls under the T2354-fitted constant-overhead model. The two profiles
have identical witness bytes, so SHAKE is dominated: it stays consensus-valid and priced (no output becomes
unspendable), and wallets should default to AES. Z3 shows F9 >= R1 >= F8 on every row, so every earlier unsat
block-mix proof carries over. 0 consensus bytes. Deterministic; no timing.
'''
import hashlib, json, sys, time
from fractions import Fraction as Fr

B = 4_000_000
QA, QS, M2 = 'QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake', 'MAYO-2'
Q31 = (QA, QS)
PAIRS = (('OV-Ip-pkc', 'OV-Ip-pkc-skc'), ('OV-Is-pkc', 'OV-Is-pkc-skc'))
R1_CAP = Fr(5, 4)
MLDSA44_REF = 3907

SIZES0 = {'OV-Ip': (135, 321300), 'OV-Is': (96, 412160), 'MAYO-2': (239, 2928), 'MAYO-1': (464, 1456),
          'OV-Ip-pkc': (135, 46591), 'OV-Ip-pkc-skc': (135, 46591), 'OV-Is-pkc': (96, 66576),
          'OV-Is-pkc-skc': (96, 66576), 'QRUOV-1q127L3-aes': (200, 24256), 'MAYO-3': (681, 2986),
          'QRUOV-1q31L3-aes': (157, 23641), 'QRUOV-1q31L3-shake': (157, 23641)}

# T2360 F8 (printed).
F8_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436,
          'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629,
          'QRUOV-1q31L3-aes': 3805, 'QRUOV-1q31L3-shake': 28379}
F8_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
            'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460,
            'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 28379}
F8_SHA = 'cd92249b744c3a65fc21742bb062e34fd55e664bc6f8781fd212f070f7ce92e9'

# T2364 R1 (printed).
R1_REF = dict(F8_REF, **{QA: 3839, QS: 28500})
R1_FIRST = dict(F8_FIRST, **{QS: 28500})
R1_SHA = '5f62905586a331e98cc723cf1eb98ff02c224d91fca87566d82bd4071dabf43f'

# T2367 RT-Q3D.10 NEXT_REF / NEXT_FIRST (printed).
RT10_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436,
            'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629,
            'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 40846}
RT10_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
              'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460,
              'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 40861}
RT10_SHA16 = '3b445368b3813547'
RT10_NEED_FIRST = {QS: 40861}   # Part B timed need_first that exceeds max(size, ref)

# T2354 mined boundary blocks priced under F6 firsts: (label, aes, shake, mayo2, charged_WU, fits)
F6_FIRST_Q = {QA: 23802, QS: 28139, M2: 3171}
T2354 = [('aes_last_fit', 148, 0, 108, 3981052, True), ('aes_first_over', 149, 0, 107, 4001683, False),
         ('shake_last_fit', 0, 123, 133, 3998728, True), ('shake_first_over', 0, 124, 132, 4023696, False)]

CHECKS, FAILS = [], []
SIZES = dict(SIZES0)


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def sha(ref, first):
    return hashlib.sha256(json.dumps({'ref': ref, 'first': first}, sort_keys=True,
                                     separators=(',', ':')).encode()).hexdigest()


def wire(a):
    s, p = SIZES[a]
    return cs(s) + s + cs(p) + p


def first_rule(ref, need_first):
    return {a: max(wire(a), ref[a], need_first.get(a, 0)) for a in ref}


def liboqs_sizes():
    try:
        import warnings
        warnings.simplefilter('ignore')
        import oqs
        out = {}
        for a in SIZES0:
            with oqs.Signature(a) as s:
                out[a] = (int(s.details['length_signature']), int(s.details['length_public_key']))
        return out, 'liboqs'
    except Exception as e:
        return dict(SIZES0), 'printed F6 sizes (oqs unavailable: %s)' % type(e).__name__


def z3_fits_a_exceeds_b(pa, pb):
    import z3
    rows = sorted(pa)
    s = z3.Solver()
    ns = [z3.Int('n%d' % i) for i in range(len(rows))]
    for n in ns:
        s.add(n >= 0)
    s.add(z3.Sum([n * pa[a] for n, a in zip(ns, rows)]) <= B)
    s.add(z3.Sum([n * pb[a] for n, a in zip(ns, rows)]) > B)
    return str(s.check())


def finish(rep, T0):
    if FAILS:
        rep['token'] = 'F9_GATE_FAILED'
    rep.update({'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS), 'failures': FAILS,
                'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    if not FAILS:
        print('F9_REF = %r' % rep['F9_REF'])
        print('F9_FIRST = %r' % rep['F9_FIRST'])
    print('%s: SIT-BIP-0002 R6.5-F9 | %s | sha16=%s | shake_cap=%s | %d/%d checks' % (
        'PASS' if not FAILS else 'FAIL', rep.get('token'), str(rep.get('f9_table_sha256', ''))[:16],
        (rep.get('block_model') or {}).get('capacity', {}).get('F9', {}).get('shake'),
        len(CHECKS) - len(FAILS), len(CHECKS)))
    return 0 if not FAILS else 1


def main():
    global SIZES
    T0 = time.time()
    SIZES, src = liboqs_sizes()
    rep = {'gate': 'SIT-BIP-0002 R6.5-F9 (adopt RT-Q3D.10 next table; freeze)', 'sizes_source': src,
           'rule': 'F9 = rowwise max(R1, RT-Q3D.10); first = max(wire, ref, timed need_first); raise-only'}
    if src == 'liboqs':
        ck('liboqs_sizes_match', SIZES == SIZES0, {a: SIZES[a] for a in SIZES if SIZES[a] != SIZES0[a]})

    # Provenance of the three input tables.
    ck('f8_sha_full', sha(F8_REF, F8_FIRST) == F8_SHA, sha(F8_REF, F8_FIRST))
    ck('r1_sha_full', sha(R1_REF, R1_FIRST) == R1_SHA, sha(R1_REF, R1_FIRST))
    rt10_sha = sha(RT10_REF, RT10_FIRST)
    ck('rt10_sha16_matches_t2367', rt10_sha.startswith(RT10_SHA16), rt10_sha)
    ck('f8_first_formula', first_rule(F8_REF, {}) == F8_FIRST)
    ck('r1_first_formula', first_rule(R1_REF, {}) == R1_FIRST)
    if FAILS:
        return finish(rep, T0)

    # F9 = rowwise max; must equal Red-Team's table exactly (no Architect edits).
    f9_ref = {a: max(R1_REF[a], RT10_REF[a]) for a in F8_REF}
    f9_first = {a: max(R1_FIRST[a], RT10_FIRST[a]) for a in F8_REF}
    f9_sha = sha(f9_ref, f9_first)
    ck('f9_equals_rt10_table', f9_ref == RT10_REF and f9_first == RT10_FIRST and f9_sha == rt10_sha)
    ck('chain_f8_le_r1_le_f9', all(F8_REF[a] <= R1_REF[a] <= f9_ref[a] and F8_FIRST[a] <= R1_FIRST[a] <= f9_first[a]
                                   for a in F8_REF))
    ck('ten_e2_rows_equal_f8', all(f9_ref[a] == F8_REF[a] and f9_first[a] == F8_FIRST[a]
                                   for a in F8_REF if a not in Q31))
    ck('pairs_equal', all(f9_ref[a] == f9_ref[b] and f9_first[a] == f9_first[b] for a, b in PAIRS))
    ck('first_rule_reproduces_f9', first_rule(f9_ref, RT10_NEED_FIRST) == f9_first,
       {a: (first_rule(f9_ref, RT10_NEED_FIRST)[a], f9_first[a]) for a in f9_first})
    above = sorted(a for a in f9_first if f9_first[a] > max(wire(a), f9_ref[a]))
    ck('only_shake_first_above_max_wire_ref', above == [QS], above)

    # R1 escalation: both q31 raises exceed the 1.25x epoch cap, so RT-Q3D.10 is the Red-Team retime.
    ratio = {a: Fr(f9_ref[a], R1_REF[a]) for a in Q31}
    ratio_first = Fr(f9_first[QS], R1_FIRST[QS])
    escalated = sorted(a for a in Q31 if ratio[a] > R1_CAP)
    ck('q31_raises_are_r1_escalations', escalated == sorted(Q31), {a: float(r) for a, r in ratio.items()})

    # Block consequences (T2354 constant-overhead model).
    ohs = [ch - (x * F6_FIRST_Q[QA] + s * F6_FIRST_Q[QS] + m * F6_FIRST_Q[M2]) for _, x, s, m, ch, _f in T2354]
    oh = ohs[0]
    ck('t2354_constant_overhead', len(set(ohs)) == 1 and oh == 115888, ohs)
    ck('t2354_fit_flags', all((ch <= B) == f for _, _x, _s, _m, ch, f in T2354))

    def block(first, x, s):
        return oh + x * first[QA] + s * first[QS] + (256 - x - s) * first[M2]

    def max_fill(first, kind):
        return max(k for k in range(257) if block(first, k if kind == 'aes' else 0, k if kind == 'shake' else 0) <= B)

    def splits148(first):
        return sum(1 for k in range(149) if block(first, 148 - k, k) <= B)

    cap = {}
    for name, fst in (('F8', F8_FIRST), ('R1', R1_FIRST), ('F9', f9_first)):
        cap[name] = {'aes': max_fill(fst, 'aes'), 'shake': max_fill(fst, 'shake'), 'splits148': splits148(fst)}
    ck('model_reproduces_t2360_f8_caps', cap['F8'] == {'aes': 148, 'shake': 121, 'splits148': 5}, cap['F8'])
    ck('aes_capacity_unchanged_at_f9', cap['F9']['aes'] == 148, cap['F9'])
    ck('shake_capacity_drops', cap['F9']['shake'] < cap['F8']['shake'], cap)

    # SHAKE is dominated by AES: identical witness bytes, higher charges.
    ck('q31_profiles_identical_bytes', SIZES[QA] == SIZES[QS])
    ck('shake_dominated', f9_ref[QS] > f9_ref[QA] and f9_first[QS] > f9_first[QA])
    ck('shake_spend_fits_one_block', f9_first[QS] <= B and B // f9_first[QS] >= 1, B // f9_first[QS])

    # Z3: monotonicity carries every earlier unsat proof; control shows F9 is strictly tighter than F8.
    try:
        import z3
        z_f9_r1 = z3_fits_a_exceeds_b(f9_ref, R1_REF)
        z_f9_f8 = z3_fits_a_exceeds_b(f9_ref, F8_REF)
        z_f9f_f8f = z3_fits_a_exceeds_b(f9_first, F8_FIRST)
        z_ctrl = z3_fits_a_exceeds_b(F8_REF, f9_ref)
        s = z3.Solver()
        k = z3.Int('k')
        s.add(k >= 0, k <= 256, oh + k * f9_first[QS] + (256 - k) * f9_first[M2] <= B, k >= cap['F9']['shake'] + 1)
        z_cap_over = str(s.check())
        s2 = z3.Solver()
        s2.add(k == cap['F9']['shake'], oh + k * f9_first[QS] + (256 - k) * f9_first[M2] <= B)
        z_cap_fit = str(s2.check())
        zver = z3.get_version_string()
    except Exception as e:
        z_f9_r1 = z_f9_f8 = z_f9f_f8f = z_ctrl = z_cap_over = z_cap_fit = 'error'
        zver = repr(e)
    ck('z3_fits_f9_never_exceeds_r1', z_f9_r1 == 'unsat', z_f9_r1)
    ck('z3_fits_f9_never_exceeds_f8', z_f9_f8 == 'unsat', z_f9_f8)
    ck('z3_first_fits_f9_never_exceeds_f8', z_f9f_f8f == 'unsat', z_f9f_f8f)
    ck('z3_ctrl_f8_mix_exceeds_f9_sat', z_ctrl == 'sat', z_ctrl)
    ck('z3_shake_cap_tight', z_cap_over == 'unsat' and z_cap_fit == 'sat', (z_cap_over, z_cap_fit))

    changed = {a: {'ref': [F8_REF[a], f9_ref[a]], 'first': [F8_FIRST[a], f9_first[a]]}
               for a in F8_REF if (F8_REF[a], F8_FIRST[a]) != (f9_ref[a], f9_first[a])}
    rep.update({
        'changed_vs_f8': changed,
        'r1_escalation_ratio': {a: round(float(r), 4) for a, r in ratio.items()},
        'r1_escalation_ratio_shake_first': round(float(ratio_first), 4),
        'q31_vs_mldsa44_ref': {'q31_aes_ref': f9_ref[QA], 'mldsa44_ref': MLDSA44_REF,
                               'ratio': round(f9_ref[QA] / MLDSA44_REF, 4)},
        'shake_over_aes': {'ref': round(f9_ref[QS] / f9_ref[QA], 4), 'first': round(f9_first[QS] / f9_first[QA], 4)},
        'block_model': {'overhead_WU': oh, 'capacity': cap,
                        'note': 'Linear model fitted to T2354 mined boundaries; F9 capacities are model values, not mined.'},
        'z3': {'f9_vs_r1': z_f9_r1, 'f9_vs_f8': z_f9_f8, 'f9_first_vs_f8_first': z_f9f_f8f, 'ctrl_f8_vs_f9': z_ctrl,
               'shake_cap_over': z_cap_over, 'shake_cap_fit': z_cap_fit, 'version': zver},
        'wallet_guidance': 'q31: default to the AES profile (identical bytes, lower charge). SHAKE stays valid and priced.',
        'F9_REF': f9_ref, 'F9_FIRST': f9_first, 'f9_table_sha256': f9_sha,
        'token': 'F9_RT10_ADOPTED_FROZEN',
        'red_team_handoff': ('F9 == RT-Q3D.10 NEXT (sha above). Seal check: rerun RT-Q3D.10 with F8_REF/F8_FIRST '
                             'replaced by F9 literals; RTQ3D10_F8_SEALED-equivalent on F9 lifts the R6.5 timing veto '
                             'on this host. Prices change later only via Red-Team RAISE tokens or R1 quorum.'),
        'scope': 'Deterministic; no timing. Inputs are printed T2360/T2364/T2367 tables. Raise-only. 0 consensus bytes.'})
    return finish(rep, T0)


if __name__ == '__main__':
    sys.exit(main())

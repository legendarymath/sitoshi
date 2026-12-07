#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-F10: adopt RT-Q3D.11's raise-only SHAKE row with a 1% retime-noise headroom so the
next Red-Team rerun can seal instead of ratcheting.

Inputs (all printed):
  F9 (T2372, sha16 3b445368...) = RT-Q3D.10 NEXT table, loaded from the F9 draft and re-hashed here.
  RT-Q3D.11 (T2375, stress=True, 4 reports, token RTQ3D11_RAISE_REQUIRED) admitted (2nd-highest of >= 3):
     q31-aes   need_ref 5,178  need_first 5,222   -> no raise (F9 5,216 / 23,802)
     q31-shake need_ref 40,884 need_first 40,953  -> raise over F9 40,846 / 40,861
  NEXT12 = F9 with shake 40,884 / 40,953 (RT-Q3D.11's own raise rule, reproduced below).

Problem. RT-Q3D.10 and RT-Q3D.11 used the same native part_b harness, and both raised the SHAKE row. The
second raise was 0.09% (ref) and 0.23% (first). Each retime admits a fresh 2nd-highest sample, so a table
set exactly at the last admitted value fails the next seal check about half the time on noise alone. That
is a micro-loop (directive 9).

Rule H (new, raise-only). A row gets headroom when (a) the previous Red-Team retime with the same harness
raised it, (b) the current retime raises it again, and (c) the current step is <= 2% (a noise-sized step;
larger steps are adopted verbatim or escalated under R1/X1). Its price becomes
    ref'   = ceil(admitted_ref   * (1 + h)),  h = 1/100
    first' = max(wire, ref', ceil(admitted_first * (1 + h)))
h = 1% is at least 4x the largest observed consecutive step. Every other row is NEXT12 verbatim. Prices only
rise, so every earlier unsat block-mix proof carries over (Z3 below).

Seal handoff: rerun RT-Q3D.11 with T2367_CHANGED = {aes: (5216, 23802), shake: (41293, 41363)} and
NEXT_SHA16 = the F10 sha16 printed here. RTQ3D11_NEXT_SEALED (stress phase valid, admitted <= F10, z3
unsat) lifts the R6.5 timing veto on that host. Deterministic; no timing. 0 consensus bytes.
'''
import importlib.util, json, sys, time
from fractions import Fraction as Fr
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
F9_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_f9_rtq3d10_adoption_freeze.py'
B = 4_000_000
QA, QS, M2 = 'QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake', 'MAYO-2'
PAIRS = (('OV-Ip-pkc', 'OV-Ip-pkc-skc'), ('OV-Is-pkc', 'OV-Is-pkc-skc'))
H = Fr(1, 100)
NOISE_TRIGGER = Fr(102, 100)
SEAL_MARGIN_MULT = 4
F9_SHA16 = '3b445368b3813547'

F9_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436,
          'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629,
          'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 40846}
F9_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
            'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460,
            'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 40861}
# T2375 RT-Q3D.11 admitted_q31: [need_ref, need_first]
RT11_ADMITTED = {QA: (5178, 5222), QS: (40884, 40953)}
# T2375 printed NEXT12 (only the shake row differs from F9).
NEXT12_REF_PRINTED = dict(F9_REF, **{QS: 40884})
NEXT12_FIRST_PRINTED = dict(F9_FIRST, **{QS: 40953})
# Rows raised by the previous same-harness retime (RT-Q3D.10, T2367).
RAISED_BY_RT10 = {QA, QS}
# Hand-computed F10 values; the gate must reproduce them exactly.
F10_PIN = {QS: (41293, 41363)}
# T2354 constant-overhead block model (reproduced by F9).
OH = 115888
EXPECT_CAP = {'F9': {'aes': 148, 'shake': 81, 'splits148': 2},
              'NEXT12': {'aes': 148, 'shake': 81, 'splits148': 2},
              'F10': {'aes': 148, 'shake': 80, 'splits148': 2}}

CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def cup(x, h):
    return -((-x * (h.denominator + h.numerator)) // h.denominator)


def load_f9():
    spec = importlib.util.spec_from_file_location('f9_for_f10', str(F9_PATH))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def rt11_next(ref, first, adm):
    # RT-Q3D.11 verdict rule, lines 'need_raise' in rt_q3d11_q31_native_quorum_seal_gate.py
    r, f = dict(ref), dict(first)
    for a, (nr, nf) in adm.items():
        if nr > ref[a] or nf > first[a]:
            r[a] = max(ref[a], nr)
            f[a] = max(first[a], nf, nr)
    return r, f


def headroom_rows(prev_ref, prev_first, nref, nfirst, raised_prev):
    rows, steps = [], {}
    for a in nref:
        if not (nref[a] > prev_ref[a] or nfirst[a] > prev_first[a]):
            continue
        step = max(Fr(nref[a], prev_ref[a]), Fr(nfirst[a], prev_first[a]))
        steps[a] = step
        if a in raised_prev and step <= NOISE_TRIGGER:
            rows.append(a)
    return sorted(rows), steps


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


def block(first, x, s):
    return OH + x * first[QA] + s * first[QS] + (256 - x - s) * first[M2]


def caps(first):
    aes = max(k for k in range(257) if block(first, k, 0) <= B)
    shake = max(k for k in range(257) if block(first, 0, k) <= B)
    splits = sum(1 for k in range(149) if block(first, 148 - k, k) <= B)
    return {'aes': aes, 'shake': shake, 'splits148': splits}


def finish(rep, T0):
    if FAILS:
        rep['token'] = 'F10_GATE_FAILED'
    rep.update({'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS), 'failures': FAILS,
                'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    if not FAILS:
        print('F10_REF = %r' % rep['F10_REF'])
        print('F10_FIRST = %r' % rep['F10_FIRST'])
    print('%s: SIT-BIP-0002 R6.5-F10 | %s | sha16=%s | shake=%s | %d/%d checks' % (
        'PASS' if not FAILS else 'FAIL', rep.get('token'), str(rep.get('f10_table_sha256', ''))[:16],
        rep.get('shake_prices'), len(CHECKS) - len(FAILS), len(CHECKS)))
    return 0 if not FAILS else 1


def main():
    T0 = time.time()
    rep = {'gate': 'SIT-BIP-0002 R6.5-F10 (RT-Q3D.11 raise + rule H retime-noise headroom)',
           'rule_H': 'same-harness consecutive raise with step <= 2%: price = ceil(admitted * 1.01); else verbatim'}
    try:
        f9 = load_f9()
    except Exception as e:
        ck('f9_module_loads', False, repr(e))
        return finish(rep, T0)
    sha = f9.sha

    # Provenance.
    ck('f9_literals_match_module', F9_REF == f9.RT10_REF and F9_FIRST == f9.RT10_FIRST)
    f9_sha = sha(F9_REF, F9_FIRST)
    ck('f9_sha16', f9_sha.startswith(F9_SHA16), f9_sha)
    wire = {a: f9.wire(a) for a in F9_REF}
    ck('q31_wire_23802', wire[QA] == wire[QS] == 23802, (wire[QA], wire[QS]))

    # RT-Q3D.11's own raise rule on F9 reproduces its printed NEXT12.
    n12r, n12f = rt11_next(F9_REF, F9_FIRST, RT11_ADMITTED)
    ck('rt11_rule_reproduces_next12', n12r == NEXT12_REF_PRINTED and n12f == NEXT12_FIRST_PRINTED,
       {a: ((n12r[a], n12f[a]), (NEXT12_REF_PRINTED[a], NEXT12_FIRST_PRINTED[a])) for a in F9_REF
        if (n12r[a], n12f[a]) != (NEXT12_REF_PRINTED[a], NEXT12_FIRST_PRINTED[a])})
    ck('next12_ge_f9', all(n12r[a] >= F9_REF[a] and n12f[a] >= F9_FIRST[a] for a in F9_REF))
    ck('next12_only_shake_changed', sorted(a for a in F9_REF if (n12r[a], n12f[a]) != (F9_REF[a], F9_FIRST[a]))
       == [QS])
    n12_sha = sha(n12r, n12f)
    if FAILS:
        return finish(rep, T0)

    # Rule H.
    rows, steps = headroom_rows(F9_REF, F9_FIRST, n12r, n12f, RAISED_BY_RT10)
    ck('headroom_rows_exactly_shake', rows == [QS], rows)
    ck('shake_step_is_noise_sized', QS in steps and Fr(1) < steps[QS] <= NOISE_TRIGGER,
       {a: float(s) for a, s in steps.items()})
    f10r, f10f = dict(n12r), dict(n12f)
    for a in rows:
        f10r[a] = cup(n12r[a], H)
        f10f[a] = max(wire[a], f10r[a], cup(n12f[a], H))
    ck('f10_pinned_values', all((f10r[a], f10f[a]) == v for a, v in F10_PIN.items()),
       {a: (f10r[a], f10f[a]) for a in F10_PIN})
    ck('f10_ge_next12_ge_f9', all(f10r[a] >= n12r[a] >= F9_REF[a] and f10f[a] >= n12f[a] >= F9_FIRST[a]
                                  for a in F9_REF))
    ck('eleven_rows_equal_f9', all((f10r[a], f10f[a]) == (F9_REF[a], F9_FIRST[a]) for a in F9_REF if a != QS))
    ck('pairs_equal', all(f10r[a] == f10r[b] and f10f[a] == f10f[b] for a, b in PAIRS))
    ck('first_rule_holds', all(f10f[a] >= max(wire[a], f10r[a]) for a in F9_REF))
    over_ref = Fr(f10r[QS], n12r[QS])
    over_first = Fr(f10f[QS], n12f[QS])
    ck('overcharge_le_h_plus_rounding', over_ref <= 1 + H + Fr(1, n12r[QS]) and
       over_first <= 1 + H + Fr(1, n12f[QS]), (float(over_ref), float(over_first)))

    # Seal margin vs observed retime-to-retime steps.
    step_wu = {'ref': n12r[QS] - F9_REF[QS], 'first': n12f[QS] - F9_FIRST[QS]}
    margin = {'ref': f10r[QS] - RT11_ADMITTED[QS][0], 'first': f10f[QS] - RT11_ADMITTED[QS][1]}
    ck('seal_margin_ge_4x_max_step', min(margin.values()) >= SEAL_MARGIN_MULT * max(step_wu.values()),
       (margin, step_wu))
    ck('aes_admitted_already_sealed', RT11_ADMITTED[QA][0] <= f10r[QA] and RT11_ADMITTED[QA][1] <= f10f[QA])

    # Block consequences.
    cap = {'F9': caps(F9_FIRST), 'NEXT12': caps(n12f), 'F10': caps(f10f)}
    ck('model_caps_expected', cap == EXPECT_CAP, cap)
    shake_only = {'F9': B // F9_FIRST[QS], 'NEXT12': B // n12f[QS], 'F10': B // f10f[QS]}
    ck('shake_only_first_caps', shake_only == {'F9': 97, 'NEXT12': 97, 'F10': 96}, shake_only)
    ck('shake_still_dominated_and_spendable', f10r[QS] > f10r[QA] and f10f[QS] > f10f[QA] and f10f[QS] <= B)

    # Z3: monotone carry + strictness control + tight SHAKE cap.
    try:
        import z3
        z = {'f10_vs_next12': z3_fits_a_exceeds_b(f10r, n12r),
             'f10_vs_f9': z3_fits_a_exceeds_b(f10r, F9_REF),
             'f10_first_vs_f9_first': z3_fits_a_exceeds_b(f10f, F9_FIRST),
             'ctrl_next12_vs_f10': z3_fits_a_exceeds_b(n12r, f10r)}
        k = z3.Int('k')
        s = z3.Solver()
        s.add(k >= 0, k <= 256, OH + k * f10f[QS] + (256 - k) * f10f[M2] <= B, k >= cap['F10']['shake'] + 1)
        z['shake_cap_over'] = str(s.check())
        s2 = z3.Solver()
        s2.add(k == cap['F10']['shake'], OH + k * f10f[QS] + (256 - k) * f10f[M2] <= B)
        z['shake_cap_fit'] = str(s2.check())
        z['version'] = z3.get_version_string()
    except Exception as e:
        z = {'error': repr(e)}
    ck('z3_f10_never_exceeds_next12', z.get('f10_vs_next12') == 'unsat', z)
    ck('z3_f10_never_exceeds_f9', z.get('f10_vs_f9') == 'unsat', z)
    ck('z3_first_f10_never_exceeds_f9', z.get('f10_first_vs_f9_first') == 'unsat', z)
    ck('z3_ctrl_next12_mix_exceeds_f10_sat', z.get('ctrl_next12_vs_f10') == 'sat', z)
    ck('z3_shake_cap_tight', z.get('shake_cap_over') == 'unsat' and z.get('shake_cap_fit') == 'sat', z)

    f10_sha = sha(f10r, f10f)
    rep.update({
        'f9_sha256': f9_sha, 'next12_sha256': n12_sha,
        'rt11_steps': {a: round(float(s), 5) for a, s in steps.items()}, 'rt11_step_wu': step_wu,
        'headroom_rows': rows, 'h': str(H), 'noise_trigger': str(NOISE_TRIGGER),
        'shake_prices': {'F9': [F9_REF[QS], F9_FIRST[QS]], 'NEXT12': [n12r[QS], n12f[QS]],
                         'F10': [f10r[QS], f10f[QS]]},
        'overcharge_vs_next12': {'ref': round(float(over_ref), 5), 'first': round(float(over_first), 5)},
        'seal_margin_wu': margin,
        'block_model': {'overhead_WU': OH, 'capacity': cap, 'shake_only_first_spend_cap': shake_only,
                        'note': 'T2354-fitted constant-overhead model; model values, not mined.'},
        'z3': z,
        'wallet_guidance': 'q31: default to AES (identical bytes, 23,802 WU first spend). SHAKE stays valid and priced.',
        'F10_REF': f10r, 'F10_FIRST': f10f, 'f10_table_sha256': f10_sha,
        'token': 'F10_HEADROOM_FROZEN',
        'red_team_handoff': ('Rerun RT-Q3D.11 with T2367_CHANGED = {%r: (%d, %d), %r: (%d, %d)} and NEXT_SHA16 = %r. '
                             'RTQ3D11_NEXT_SEALED lifts the R6.5 timing veto on that host. A raise > 2%% is adopted '
                             'verbatim or escalated (R1/X1); a raise <= 2%% beyond F10 re-applies rule H once.'
                             % (QA, f10r[QA], f10f[QA], QS, f10r[QS], f10f[QS], f10_sha[:16])),
        'scope': 'Deterministic; no timing. Inputs: F9 draft module + T2375 printed admitted values. Raise-only. '
                 '0 consensus bytes. X1 cross-CPU intake unchanged.'})
    return finish(rep, T0)


if __name__ == '__main__':
    sys.exit(main())

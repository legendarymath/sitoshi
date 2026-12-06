#!/usr/bin/env python3
'''Red-Team 0304-R659-F6: FE-1 closure ledger sets trigger (ii) from the frozen 34.975 ns bind, not the worst observed.

T1996's ledger sets the non-x86 slowdown limit to s_max = floor((251,210 - 34,975) / 2) = 108,117 ps. In the
same run its live R6.5.8 rerun measured an fx bind of 55.6 ns, and its own worst build excess is 3.32 ns.
The mixed-block budget holds only if bind + excess + 2*s <= 251,210 ps. At 55,600 + 3,320 ps the largest safe
s is 96,145 ps, so a T-FE1-PORT-01 port slowdown in (96.145, 108.117] ns passes trigger (ii) and still overruns
U_mix(1,602). The frozen limit is sound only while bind + excess <= 34,976 ps.

Checks
  A static: read the ledger's smax expression and flag it if it uses bind_ps alone.
  B live: rerun R6.5.8 N_RUNS times and record U = fx bind + R6.5.8 excess per run (spread of the statistic).
  C Z3, integer ps, B = worst U over archived + live runs, E = worst cross-build excess:
     Z1 frozen s_max overruns at (B, E); Z2 corrected s* = floor((budget-B-E)/2) does not; Z3 s*+1 does;
     Z4 C_FE 1,602 still covers B + E; Z5 frozen s_max is safe whenever B + E <= 34,976.
Exit 1 if R6.5.8 cannot be rerun or loses KEEP, no bind is parsed, or Z3 disagrees with integer arithmetic.
This audit does not challenge the C_FE price. It challenges only the trigger (ii) acceptance threshold.
'''
import json
import re
import subprocess
import sys
import time
from pathlib import Path

import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
LEDGER = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_adoption_closure_ledger.py'
R658 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_5_8_reentrant_s1_decoder.py'
BUDGET_PS = 251210
FROZEN_BIND_PS = 34975
FROZEN_SMAX_PS = (BUDGET_PS - FROZEN_BIND_PS) // 2
ARCHIVED_U_PS = {'T1986 R6.5.8': 34975, 'T1989 R6.5.9 rerun': 15570, 'T1992 F5 bind': 34975,
                 'T1996 ledger L3 rerun': 55600}
ARCHIVED_EXCESS_PS = {'T1992 F5 gcc-O3-h/geo': 723, 'T1993 F5b gcc-O2-h/max': 3320,
                      'T1995 R6.5.9a gcc-O3-h/geo': 2838}
N_RUNS = 4
FAILS = []


def log(m):
    print('[rt-r659-f6 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def need(c, m):
    if not c:
        FAILS.append(m)
        log('FAIL ' + m)
    return bool(c)


def static_check():
    src = LEDGER.read_text(errors='replace') if LEDGER.exists() else ''
    m = re.search(r'smax\s*=\s*\(([^)]*)\)\s*//\s*2', src)
    expr = m.group(1).replace(' ', '') if m else None
    rest = expr.replace('budget_ps', '') if expr else ''
    return {'ledger_exists': LEDGER.exists(), 'smax_expr': expr,
            'uses_frozen_bind_only': expr == 'budget_ps-bind_ps',
            'includes_excess': 'exc' in rest,
            'includes_live_bind': 'b_ps' in rest}


def live_runs():
    runs = []
    for i in range(N_RUNS):
        t = time.monotonic()
        try:
            p = subprocess.run([sys.executable, str(R658)], cwd=str(ROOT), capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired:
            runs.append({'run': i, 'rc': None, 'error': 'timeout'})
            continue
        pl = next((l for l in p.stdout.splitlines() if l.startswith('PASS: R6.5.8')), '')
        m = re.search(r'fx bind ([0-9.]+) \+ excess ([0-9.]+) = ([0-9.]+) ns', pl)
        rec = {'run': i, 'rc': p.returncode, 'keep': 'KEEP_1602_WITH_REENTRANT_DECODER' in pl,
               'secs': round(time.monotonic() - t, 2)}
        if m:
            rec['bind_ps'] = int(round(float(m.group(1)) * 1000))
            rec['r658_excess_ps'] = int(round(float(m.group(2)) * 1000))
            rec['u_ps'] = int(round(float(m.group(3)) * 1000))
        else:
            rec['tail'] = (p.stdout + p.stderr)[-400:]
        log('R6.5.8 run %d: %s' % (i, {k: v for k, v in rec.items() if k != 'tail'}))
        runs.append(rec)
    return runs


def chk(cons):
    so = z3.Solver()
    so.add(*cons)
    return str(so.check())


def lemmas(B, E):
    b, e, s = z3.Int('b'), z3.Int('e'), z3.Int('s')
    star = (BUDGET_PS - B - E) // 2
    over = b + e + 2 * s > BUDGET_PS
    z = {
        'Z1_frozen_smax_overruns': chk([b == B, e == E, s == FROZEN_SMAX_PS, over]),
        'Z2_corrected_smax_overruns': chk([b == B, e == E, s == star, over]),
        'Z3_corrected_smax_plus_1_overruns': chk([b == B, e == E, s == star + 1, over]),
        'Z4_price_1602_overruns': chk([b == B, e == E, b + e > BUDGET_PS]),
        'Z5_frozen_smax_overruns_when_be_le_34976': chk([b >= 0, e >= 0, b + e <= BUDGET_PS - 2 * FROZEN_SMAX_PS,
                                                         s == FROZEN_SMAX_PS, over]),
    }
    exp = {
        'Z1_frozen_smax_overruns': 'sat' if B + E + 2 * FROZEN_SMAX_PS > BUDGET_PS else 'unsat',
        'Z2_corrected_smax_overruns': 'unsat',
        'Z3_corrected_smax_plus_1_overruns': 'sat',
        'Z4_price_1602_overruns': 'sat' if B + E > BUDGET_PS else 'unsat',
        'Z5_frozen_smax_overruns_when_be_le_34976': 'unsat',
    }
    for k, v in exp.items():
        need(z[k] == v, 'Z3 %s = %s, integer arithmetic says %s' % (k, z[k], v))
    return z, star


def main():
    st = static_check()
    log('A static: %s' % st)
    need(st['ledger_exists'], 'closure ledger not found')
    runs = live_runs()
    parsed = [r for r in runs if 'u_ps' in r]
    need(parsed, 'no R6.5.8 run produced a parsable PASS line')
    need(all(r.get('rc') == 0 and r.get('keep') for r in runs), 'an R6.5.8 rerun failed or lost KEEP (trigger iii)')
    live_u = [r['u_ps'] for r in parsed]
    all_u = dict(ARCHIVED_U_PS)
    for r in parsed:
        all_u['live run %d' % r['run']] = r['u_ps']
    worst_u_src = max(all_u, key=all_u.get)
    B = all_u[worst_u_src]
    worst_e_src = max(ARCHIVED_EXCESS_PS, key=ARCHIVED_EXCESS_PS.get)
    E = ARCHIVED_EXCESS_PS[worst_e_src]
    z, star = lemmas(B, E)
    live_only_star = (BUDGET_PS - max(live_u) - E) // 2 if live_u else None
    spread = {'min_ps': min(all_u.values()), 'max_ps': max(all_u.values()),
              'ratio': round(max(all_u.values()) / max(1, min(all_u.values())), 3)}
    if st['uses_frozen_bind_only'] and z['Z1_frozen_smax_overruns'] == 'sat':
        verdict = 'TRIGGER_II_THRESHOLD_OVERSTATED'
    elif z['Z1_frozen_smax_overruns'] == 'unsat':
        verdict = 'TRIGGER_II_THRESHOLD_SOUND'
    else:
        verdict = 'LEDGER_FORMULA_CHANGED_CHECK_BOUNTY_THRESHOLD'
    log('C z3 %s | B %d (%s) E %d (%s) | frozen s_max %d vs safe %d | gap %d ps' % (
        z, B, worst_u_src, E, worst_e_src, FROZEN_SMAX_PS, star, FROZEN_SMAX_PS - star))
    out = {
        'audit': '0304-R659-F6 trigger (ii) threshold vs worst observed FE-1 binding cost',
        'static': st, 'live_runs': runs, 'u_ps_all': all_u, 'u_spread': spread,
        'excess_ps': ARCHIVED_EXCESS_PS, 'worst_u_ps': B, 'worst_u_source': worst_u_src,
        'worst_excess_ps': E, 'worst_excess_source': worst_e_src, 'budget_ps': BUDGET_PS,
        'frozen_smax_ps': FROZEN_SMAX_PS, 'safe_smax_ps': star, 'unsafe_window_ps': [star + 1, FROZEN_SMAX_PS],
        'live_only_safe_smax_ps': live_only_star, 'frozen_sound_iff_b_plus_e_le_ps': BUDGET_PS - 2 * FROZEN_SMAX_PS,
        'price_1602_holds': z['Z4_price_1602_overruns'] == 'unsat',
        'fix': 'smax = (budget_ps - max(frozen, all observed U) - worst build excess) // 2; republish T-FE1-PORT-01 acceptance at that value',
        'z3': z, 'z3_version': z3.get_version_string(), 'verdict': verdict,
        'fails': FAILS, 'status': 'FAIL' if FAILS else 'PASS', 'runtime_s': round(time.monotonic() - T0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: 0304-R659-F6 | ' + ' ; '.join(FAILS))
        sys.exit(1)
    print('PASS: 0304-R659-F6 | ledger smax (%s) | worst U %s %.3f ns + excess %.2f ns | frozen s_max %.3f ns vs safe %.3f ns '
          '(gap %.3f) | live-only safe %s | U spread %.2fx | price 1602 %s | %s | %.1f s' % (
              st['smax_expr'], worst_u_src, B / 1000, E / 1000, FROZEN_SMAX_PS / 1000, star / 1000,
              (FROZEN_SMAX_PS - star) / 1000,
              ('%.3f ns' % (live_only_star / 1000)) if live_only_star is not None else 'n/a',
              spread['ratio'], 'holds' if out['price_1602_holds'] else 'BROKEN', verdict, time.monotonic() - T0))


if __name__ == '__main__':
    main()

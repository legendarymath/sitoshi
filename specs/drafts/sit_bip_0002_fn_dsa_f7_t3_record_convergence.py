#!/usr/bin/env python3
"""SIT-BIP-0002 R6.5.F7 -- Red-Team FN-DSA-T3 converges on the frozen Falcon/FE-1 record.

Red-Team FN-DSA-T3 (Turn 2075) raises FNDSA-T3-F1 (Falcon must leave 1,468 WU)
and FNDSA-T3-F2 (FE-1 must leave 1,636 WU). Both findings test against literals
that R6.5.F5/F6 (T2071-T2072) and R6.10.1 (T2077) already superseded:
Falcon 1,471 WU and FE-1 1,641 WU.

This file adds 0 consensus bytes and changes no price. It checks that:
  * T3's own pricing functions (max(floor, mixed) at 1.05 x d_max; FE-1 rule
    1602 + ceil(1.5*d/alpha) and coupled 1602 + ceil(1.5*G_MIX(c_req)/alpha))
    reproduce the frozen record from T3's archived run values;
  * the F6 reopen trigger (raw delta <= G_MIX(1471)/1.05 = 1.67979%) is exactly
    the condition under which T3's mixed price stays <= 1,471, because
    W0*(1 + c*alpha - 1) = c;
  * a live, unchanged rerun of T3 stays at or under the record on every axis.
If the live rerun exceeds the record, this file fails and the F6 trigger fires.
"""
import hashlib
import json
import subprocess
import sys
import time
from fractions import Fraction as F
from math import ceil
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
T3P = 'implementation/redteam/fn_dsa_512_t3_mixed_model_selfload_reprice_audit.py'
F6P = 'specs/drafts/sit_bip_0002_fn_dsa_f6_contended_schedule_freeze.py'
R6101P = 'specs/drafts/sit_bip_0304_r6_10_1_fe1_1641_record_handoff.py'

BLOCK = 4_000_000
LIM = F(13836, 5)
ALPHA = LIM / BLOCK
assert ALPHA == F(3459, 5000000)
W0 = 1 / ALPHA
SPREAD = F(21, 20)
C_F_PRE = 1446
C_F_REC, C_FE_REC, C_FE_ANCHOR = 1471, 1641, 1602
G_REC = C_F_REC * ALPHA - 1
D_TRIGGER = G_REC / SPREAD
T2_V_MAX = F('0.016187862641596427')
T2057 = {8: F('0.9970790279350639'), 9: F('1.0091603432916643'), 10: F('1.038887113880584')}
F6_DMAX = F('0.0163978')  # T2069 arm S, as printed in F6 (5 s.f.)
# T3 (Turn 2075) printed binding deltas, percent, 5 decimals
T3_ARCH = {'A': [F('1.33003'), F('1.32255')], 'D': [F('1.61299'), F('1.61114')], 'V': [F('1.61236')]}
FAILS = []


def log(*a):
    print('[0002-f7 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


def need(ok, msg):
    if not ok:
        FAILS.append(msg)
    return bool(ok)


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def text(p):
    f = ROOT / p
    return f.read_text(errors='replace') if f.exists() else ''


def c_floor(d):
    c = C_F_PRE
    while (BLOCK // c) * (1 + d) > LIM:
        c += 1
    return c


def c_mixed(d):
    return ceil(W0 * (1 + d))


def s_max_at(c, d_rob):
    n = BLOCK // c
    return min(LIM / (n * (1 + d_rob)) - 1, F(c) / (W0 * (1 + d_rob)) - 1)


def price(d_max):
    d_rob = SPREAD * d_max
    c_req = max(c_floor(d_rob), c_mixed(d_rob))
    g_new = c_req * ALPHA - 1
    return {'d_max': d_max, 'd_rob': d_rob, 'c_floor': c_floor(d_rob), 'c_mixed': c_mixed(d_rob),
            'c_req': c_req,
            'fe_meas': C_FE_ANCHOR + ceil(F(3, 2) * d_rob / ALPHA),
            'fe_coupled': C_FE_ANCHOR + ceil(F(3, 2) * g_new / ALPHA),
            's_max_at_record': s_max_at(C_F_REC, d_rob)}


def rv(x):
    import z3
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def z3_mixed(c, d):
    try:
        import z3
    except Exception:
        return 'z3-missing'
    n, f = z3.Ints('n f')
    s = z3.Solver()
    s.add(n >= 1, f >= 0, n * c + f <= BLOCK)
    s.add(z3.ToReal(n) * rv(W0 * (1 + d)) + z3.ToReal(f) > rv(BLOCK))
    return str(s.check())


def pubp(p):
    return {k: (float(100 * v) if isinstance(v, F) and k.startswith(('d_', 's_')) else v) for k, v in p.items()}


def run_t3():
    try:
        r = subprocess.run([sys.executable, T3P], cwd=str(ROOT), capture_output=True, timeout=230)
    except subprocess.TimeoutExpired:
        return None, 'timeout', ''
    out = r.stdout.decode(errors='replace')
    lines = out.splitlines()
    cut = len(lines)
    for i, ln in enumerate(lines):
        if ln.startswith('PASS:') or ln.startswith('FAIL:'):
            cut = i
    body = '\n'.join(lines[:cut])
    summary = lines[cut] if cut < len(lines) else ''
    try:
        j = json.loads(body[body.index('{'): body.rindex('}') + 1])
    except Exception as e:
        return None, 'rc %s parse %s' % (r.returncode, e), summary
    j['_rc'] = r.returncode
    return j, None, summary


def main():
    t3src, f6src, r6src = text(T3P), text(F6P), text(R6101P)
    static = {
        'S1_f6_pins_1471_1641': need('1471' in f6src and '1641' in f6src, 'F6 missing or not pinning 1471/1641'),
        'S2_r6101_pins_1641': need('1641' in r6src and '1471' in r6src, 'R6.10.1 missing or not pinning 1641/1471'),
        'S3_t3_present_stale_1468_1636': need('C_F, C_F_PRE = 1468, 1446' in t3src and 'C_FE, C_FE_ANCHOR = 1636, 1602' in t3src,
                                              'T3 constants not as audited'),
        'S4_t3_same_spread_rule': need('SPREAD = F(21, 20)' in t3src, 'T3 spread rule differs from F5/F6 1.05'),
    }
    # Identity: mixed price at d_rob = G_REC is exactly the record; floor is slacker.
    static['S5_trigger_identity_mixed'] = need(W0 * (1 + G_REC) == C_F_REC, 'W0*(1+G_MIX(c)) != c')
    static['S6_trigger_floor_slacker'] = need((BLOCK // C_F_REC) * (1 + G_REC) <= LIM, 'floor binds before mixed at trigger')
    static['S7_trigger_pct_167979'] = need(abs(float(100 * D_TRIGGER) - 1.67979) < 1e-4, 'trigger not 1.67979%')

    a = T3_ARCH
    d_arch = max([x / 100 for k in a for x in a[k]] + [T2_V_MAX])
    pa = price(d_arch)
    static['A1_arch_dmax_is_t2_v'] = need(d_arch == T2_V_MAX, 'archived d_max not T2 V arm')
    static['A2_arch_c_req_1471'] = need(pa['c_req'] == C_F_REC, 'archived T3 price != 1471 (%s)' % pa['c_req'])
    static['A3_arch_fe_meas_1639'] = need(pa['fe_meas'] == 1639, 'archived FE rule != 1639 (%s)' % pa['fe_meas'])
    static['A4_arch_fe_coupled_1641'] = need(pa['fe_coupled'] == C_FE_REC, 'archived coupled FE != 1641')
    static['A5_arch_1470_fails'] = need(c_mixed(pa['d_rob']) > 1470 or c_floor(pa['d_rob']) > 1470, '1470 covers archive')
    s_f6 = (1 + G_REC) / (1 + SPREAD * F6_DMAX) - 1
    static['A6_f6_smax_more_conservative'] = need(s_f6 <= pa['s_max_at_record'], 'F6 s_max not the tighter bound')
    static['A7_8blk_passes_f6'] = need(T2057[8] <= 1 + s_f6, '8-block fails F6 allowance')
    static['A8_9blk_still_forbidden'] = need(T2057[9] > 1 + pa['s_max_at_record'], '9-block passes under T3 archive')
    log('static', static, '| arch', pubp(pa), '| F6 s_max %.4f%%' % float(100 * s_f6))

    j, err, summary = run_t3()
    live = {'L1_t3_ran_rc0': need(j is not None and j.get('_rc') == 0, 'T3 live run failed: %s' % err)}
    lp = None
    if j is not None:
        st, pr = j.get('stats', {}), j.get('pricing', {})
        d_live_pct = st.get('d_max_pct')
        live['L2_live_dmax_le_trigger'] = need(d_live_pct is not None and d_live_pct <= float(100 * D_TRIGGER),
                                               'live d_max %s%% > trigger' % d_live_pct)
        live['L3_live_c_req_le_1471'] = need(pr.get('falcon_c_req', 10 ** 9) <= C_F_REC, 'T3 c_req %s > 1471' % pr.get('falcon_c_req'))
        live['L4_live_fe_meas_le_1641'] = need(pr.get('fe1_rule_on_measured_d_rob', 10 ** 9) <= C_FE_REC, 'T3 FE rule > 1641')
        live['L5_live_fe_coupled_le_1641'] = need(pr.get('fe1_rule_coupled_to_g_mix_at_c_req', 10 ** 9) <= C_FE_REC, 'T3 coupled FE > 1641')
        live['L6_live_t3_z2_unsat'] = need(j.get('z3', {}).get('Z2_mixed_creq_drob') == 'unsat', 'T3 Z2 not unsat')
        if d_live_pct is not None:
            lp = price(F(str(d_live_pct)) / 100)
            live['L7_recomputed_matches_t3'] = need(lp['c_req'] == pr.get('falcon_c_req'), 'recomputed c_req differs from T3')
            live['L8_live_8blk_passes_record'] = need(T2057[8] <= 1 + lp['s_max_at_record'], '8-block fails at record under live delta')
    log('live', live, '|', summary[:240])

    z = {'Z1_falcon_1471_live_or_arch': z3_mixed(C_F_REC, (lp or pa)['d_rob']),
         'Z2_falcon_1470_arch': z3_mixed(1470, pa['d_rob']),
         'Z3_falcon_1471_at_trigger': z3_mixed(C_F_REC, G_REC)}
    need(z['Z1_falcon_1471_live_or_arch'] == 'unsat', 'Z1 1471 breached')
    need(z['Z2_falcon_1470_arch'] == 'sat', 'Z2 1470 not breached')
    need(z['Z3_falcon_1471_at_trigger'] == 'unsat', 'Z3 boundary breached')

    disposition = [
        {'id': 'FNDSA-T3-F1', 'status': 'SATISFIED_BY_RECORD',
         'text': 'T3 requires c_req > 1468; its own price is %s WU (live %s), equal to or below the 1,471 WU record of R6.5.F5/F6.' % (
             pa['c_req'], j.get('pricing', {}).get('falcon_c_req') if j else None)},
        {'id': 'FNDSA-T3-F2', 'status': 'SATISFIED_BY_RECORD',
         'text': 'T3 FE-1 rule %s WU and coupled %s WU against the 1,641 WU record of R6.10.1; T3 compares only to 1,636.' % (
             pa['fe_meas'], pa['fe_coupled'])},
        {'id': 'FNDSA-T3-F3', 'status': 'ALREADY_IN_RECORD', 'text': 'F5/F6 priced on max(floor, mixed) with G_MIX, not on the Falcon-only slack.'},
        {'id': 'FE1-T1-F1', 'status': 'HANDOFF', 'text': 'Physical-core split of gate CPU sets stays with Red-Team/Release (T2076 replay).'},
    ]
    out = {'rule': 'SIT-BIP-0002 R6.5.F7', 'consensus_bytes': 0, 'record': {'falcon_wu': C_F_REC, 'fe1_wu': C_FE_REC},
           'trigger_raw_delta_pct': float(100 * D_TRIGGER), 'g_mix_1471_pct': float(100 * G_REC),
           'archived_t3': pubp(pa), 'live_t3': pubp(lp) if lp else None,
           'f6_s_max_pct': float(100 * s_f6), 'static': static, 'live': live, 'z3': z,
           'disposition': disposition,
           'redteam_withdrawal_condition': 'T3 blocking findings compare against 1468/1636; at the 1471/1641 record both are met. Remaining veto items: FE1-G2 rerun at 1641, T-118/T-047 microarchitecture shards.',
           'scope': ['x86-64 pod only', 'T3 run unchanged; its verdict string is informational because it hardcodes 1468/1636',
                     'Directive 9: no price changed; Falcon/FE-1 stay frozen'],
           'sources_sha256': {p: sha(p) for p in (T3P, F6P, R6101P)},
           'fails': FAILS,
           'verdict': 'R65F7_T3_CONVERGES_ON_RECORD_1471_1641' if not FAILS else 'R65F7_RECORD_EXCEEDED_REOPEN',
           'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1, default=str))
    print('%s: R6.5.F7 | %s | arch d_max %.5f%% c_req %d fe %d/%d | live %s | trigger %.5f%% | F6 s_max %.4f%% | z3 %s | failed %s' % (
        'PASS' if not FAILS else 'FAIL', out['verdict'], float(100 * pa['d_max']), pa['c_req'], pa['fe_meas'], pa['fe_coupled'],
        ('d_max %.5f%% c_req %d fe %d/%d' % (float(100 * lp['d_max']), lp['c_req'], lp['fe_meas'], lp['fe_coupled'])) if lp else 'n/a',
        float(100 * D_TRIGGER), float(100 * s_f6), z, FAILS))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
# Red-Team RT-T005-V12 (SIT-BIP-0002 R6.5 frozen v1.2 table + SR-1 + FE-1).
# Checks every T-005 'exploit' report from the V2 digest against the frozen v1.2 charges
# FA 1,471 / FE-1 1,641 / ML-DSA-44 3,907 / SLH-DSA-128s 28,105 WU. Shard 441 (2,990,000 WU,
# claim 398,835,038.8x) had never been checked against a frozen table: FE1-C2 (T2066) covered
# 354/443/414/524/396 only; ML-M4 (T2112) listed 441 as info against the superseded 3,834/7,976 table.
#
# Work model (Falcon units; one honest 4 MWU block = 2,306 units; cap = 1.2 * wt / 4 MWU):
#   FA, ML, SLH: max of the A1X and A3 work tables archived by RT-A1X-close (T2134), +1e-6 rounding.
#   FE-1: FE1-C2 trigger model (1602 a + 1.5 G_MIX), rescaled to the A3 Falcon unit.
#   SR-1 receiver: 0.768 of an honest block, budgeted at the 2,560,000 WU reserve
#   (the consensus charge is 2,563,861 WU, so budgeting the reserve gives the attacker 3,861 extra WU).
# Checks:
#   C0  live rerun of the T2134 closure gate: green, same frozen table, same work numbers
#   L   Z3 (LRA relaxation): no block of any weight <= 4 MWU, any class mix, 0 or 1 SR-1 receiver, exceeds the cap
#   N   negative controls: v1.1 SLH 7,976, receiver 0.769, Falcon 1,470 -> sat; each class tight at c_min
#   S   each report: exact LP maximum <= block cap, claim > LP maximum, Z3 confirms both
#   M   margin sweep over wt in [2,563,861, 4,000,000] with the receiver (linear, so endpoints suffice)
# Exit 0 only if every check holds. Scope: consensus CPU accounting under the archived single-host
# work tables; the community scripts themselves are not executed (peer_ok=0 provenance stays open).
import json, math, subprocess, sys, time
from fractions import Fraction as F
from pathlib import Path
import z3

ROOT = Path(__file__).resolve().parents[2]
T0 = time.time()


def log(m):
    print('[rt-t005-v12 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


LIM, H = 4_000_000, 2306
CAP = F(6, 5) * H / LIM
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}
ARCH = {'a1x': {'FA': '1.017218', 'ML': '0.557899', 'SLH': '15.21632'},
        'a3': {'FA': '1.017218', 'ML': '2.701167', 'SLH': '19.434397'}}
ROUND = F(1, 10 ** 6)
ALPHA = F(3459, 5_000_000)
G_MIX = 1468 * ALPHA - 1
RESERVE, CARRIER = 2_560_000, 2_563_861
RCV_FU = F(768, 1000) * H
REPORTS = [(441, 2990000, '398835038.79913497', 'c8587ce57649', 'digest'),
           (354, 3200000, '1100.8310750959613', 'd5870c21a729', 'digest'),
           (443, 2560000, '82.83063649898558', '518317f6207f', 'digest'),
           (414, 1280000, '51507796.33698228', '505d79ef4d13', 'digest'),
           (524, 40145, '4181.492353233337', 'cb67ece3dc35', 'digest'),
           (396, 750000, '62.5', None, 'FE1-C2 archive')]
GATE = 'implementation/redteam/slh128s_a1x_v12_freeze_closure_gate.py'
FAILS, CHECKS = [], {}


def need(name, ok):
    CHECKS[name] = bool(ok)
    if not ok:
        FAILS.append(name)


def q(x):
    x = F(x)
    return z3.Q(x.numerator, x.denominator)


def works():
    w = {c: max(F(ARCH[m][c]) for m in ARCH) + ROUND for c in ('FA', 'ML', 'SLH')}
    w['FE'] = (1602 * ALPHA + F(3, 2) * G_MIX) * w['FA'] / (1 + G_MIX)
    return w


def live_gate():
    try:
        p = subprocess.run([sys.executable, str(ROOT / GATE)], capture_output=True, text=True,
                           timeout=90, cwd=str(ROOT))
    except Exception as e:
        return None, 'error %s' % e
    lines = p.stdout.splitlines()
    try:
        a = lines.index('{')
        b = lines.index('}', a)
        d = json.loads(chr(10).join(lines[a:b + 1]))
    except Exception as e:
        return None, 'rc %s parse %s' % (p.returncode, e)
    return (d if p.returncode == 0 else None), d.get('verdict')


def lemma(prices, w, rcv_fu=RCV_FU, rcv_wu=RESERVE, receiver=True):
    s = z3.Solver()
    s.set(timeout=30000)
    n = {c: z3.Real('n_' + c) for c in prices}
    r, wt = z3.Real('r'), z3.Real('wt')
    s.add(*[n[c] >= 0 for c in n])
    s.add(r >= 0, r <= (1 if receiver else 0), wt > 0, wt <= LIM)
    s.add(z3.Sum([n[c] * prices[c] for c in n]) + r * rcv_wu <= wt)
    s.add(z3.Sum([n[c] * q(w[c]) for c in n]) + r * q(rcv_fu) > q(CAP) * wt)
    return str(s.check())


def reports(w, dmax):
    rows, ok_cap, ok_claim, ok_z3 = [], True, True, True
    for shard, wt, claim, sha, src in REPORTS:
        cap_n = F(6, 5) * wt / LIM
        cells, lps = [], []
        for r in (0, 1):
            if r and wt < CARRIER:
                continue
            B = wt - r * RESERVE
            lp_n = (r * RCV_FU + B * dmax) / H
            nfa = B // FROZEN['FA']
            wit_n = (r * RCV_FU + nfa * w['FA']) / H
            n = {c: z3.Real('n_' + c) for c in FROZEN}
            base = [n[c] >= 0 for c in n] + [z3.Sum([n[c] * FROZEN[c] for c in n]) <= B]
            work = z3.Sum([n[c] * q(w[c]) for c in n]) + r * q(RCV_FU)
            s = z3.Solver(); s.set(timeout=20000)
            s.add(*base, work > q(cap_n * H)); zc = str(s.check())
            s = z3.Solver(); s.set(timeout=20000)
            s.add(*base, work >= q(F(claim) * H)); zk = str(s.check())
            ok_z3 = ok_z3 and zc == 'unsat' and zk == 'unsat'
            ok_cap = ok_cap and lp_n <= cap_n
            lps.append(lp_n)
            cells.append({'sr1_receiver': r, 'budget_wu': B, 'lp_max_ratio': round(float(lp_n), 7),
                          'falcon_fill_witness': {'FA': nfa, 'ratio': round(float(wit_n), 7)},
                          'lp_margin_to_cap': float(cap_n - lp_n), 'z3_cap': zc, 'z3_claim': zk})
        mx = max(lps)
        excl = F(claim) > mx
        ok_claim = ok_claim and excl
        rows.append({'shard': shard, 'source': src, 'sha12': sha, 'block_wu': wt, 'claim': claim,
                     'cap_ratio': round(float(cap_n), 7), 'max_ratio': round(float(mx), 7),
                     'claim_over_max': float(F(claim) / mx) if mx > 0 else None,
                     'claim_excluded': excl, 'cells': cells})
    return rows, ok_cap, ok_claim, ok_z3


def main():
    w = works()
    live, lv = live_gate()
    need('C0_live_gate_green', live is not None and lv == 'RTA1X_CLOSED_BY_V12_FREEZE')
    need('C0_live_frozen_table', bool(live) and live.get('frozen_v12') == FROZEN)
    ok = bool(live)
    if ok:
        for m in ARCH:
            for c in ARCH[m]:
                ok = ok and abs(float(live['work_falcon_units'][m][c]) - float(ARCH[m][c])) <= 1e-6
    need('C0_live_work_matches_archive', ok)
    log('C0 live verdict %s' % lv)

    cmin = {c: math.ceil(w[c] / CAP) for c in FROZEN}
    need('L0_frozen_covers_cmin', all(FROZEN[c] >= cmin[c] for c in FROZEN))
    z = {'L1_frozen_any_block': lemma(FROZEN, w),
         'L1b_frozen_no_receiver': lemma(FROZEN, w, receiver=False),
         'N1_v11_slh_7976': lemma(dict(FROZEN, SLH=7976), w),
         'N2_receiver_0p769': lemma(FROZEN, w, rcv_fu=F(769, 1000) * H),
         'N3_falcon_1470': lemma(dict(FROZEN, FA=1470), w)}
    for c in FROZEN:
        z['T_%s_at_cmin' % c] = lemma({c: cmin[c]}, w, receiver=False)
        z['T_%s_at_cmin_minus_1' % c] = lemma({c: cmin[c] - 1}, w, receiver=False)
    need('L1_no_block_breaches_cap', z['L1_frozen_any_block'] == 'unsat' and z['L1b_frozen_no_receiver'] == 'unsat')
    need('N_negative_controls_sat', all(z[k] == 'sat' for k in ('N1_v11_slh_7976', 'N2_receiver_0p769', 'N3_falcon_1470')))
    need('T_class_tightness', all(z['T_%s_at_cmin' % c] == 'unsat' and z['T_%s_at_cmin_minus_1' % c] == 'sat' for c in FROZEN))
    log('L/N/T z3 %s | cmin %s' % (z, cmin))

    dens = {c: w[c] / FROZEN[c] for c in FROZEN}
    dmax_c = max(dens, key=lambda c: dens[c])
    dmax = dens[dmax_c]
    rows, ok_cap, ok_claim, ok_z3 = reports(w, dmax)
    need('S1_every_report_lp_max_le_cap', ok_cap)
    need('S2_every_claim_excluded', ok_claim)
    need('S3_z3_confirms_reports', ok_z3)
    log('S reports %s' % [(r['shard'], r['max_ratio'], r['cap_ratio']) for r in rows])

    def margin(wt):
        return F(6, 5) * wt / LIM - (RCV_FU + (wt - RESERVE) * dmax) / H
    m_lo, m_hi = margin(CARRIER), margin(LIM)
    slope0 = F(6, 5) / LIM - dmax / H
    need('M1_receiver_margin_nonneg', m_lo >= 0 and m_hi >= 0)
    need('M2_no_receiver_slope_nonneg', slope0 >= 0)
    log('M margin at %d: %.3e, at 4M: %.3e' % (CARRIER, float(m_lo), float(m_hi)))

    r441 = rows[0]
    findings = [
        'RTT005-V12-F1 closed: shard 441 (2,990,000 WU) can reach at most %.7f of an honest block against a %.7f cap; its claimed ratio %s is %.3ex the maximum.' % (r441['max_ratio'], r441['cap_ratio'], r441['claim'], r441['claim_over_max'] or 0),
        'RTT005-V12-F2 closed: all %d T-005 claims are excluded under the frozen v1.2 table and the SR-1 receiver; only blocks >= %d WU can carry a receiver.' % (len(rows), CARRIER),
        'RTT005-V12-N1 non-blocking: the SR-1 receiver work 0.768 at its 2,560,000 WU reserve sits exactly on the 1.2x density (zero slack); the tightest block margin is %.3e at wt=%d. Any upward revision of the SR-1 r_h bound above 0.768 reopens this gate.' % (float(m_lo), CARRIER),
        'RTT005-V12-N2 non-blocking: highest-density class is %s at %.9f Falcon units/WU vs cap %.9f; the work tables are single-host (cross-CPU via T-A1-ANCHOR-01 / T-RTO1-XCPU-01).' % (dmax_c, float(dmax), float(CAP)),
        'Scope: community scripts not executed; peer_ok=0 provenance remains a federation-side issue, not a consensus-model breach.']
    verdict = 'RTT005_V12_SIX_REPORTS_EXCLUDED' if not FAILS else 'RTT005_V12_OPEN'
    out = {'receipt': 'RT-T005-V12', 'verdict': verdict, 'checks': CHECKS, 'fails': FAILS,
           'frozen_v12': FROZEN, 'work_falcon_units': {c: round(float(w[c]), 7) for c in w},
           'density_fu_per_wu': {c: round(float(dens[c]), 10) for c in dens}, 'cap_fu_per_wu': round(float(CAP), 10),
           'c_min_wu': cmin, 'z3': z, 'reports': rows,
           'margins': {'receiver_at_carrier': float(m_lo), 'receiver_at_4M': float(m_hi), 'no_receiver_slope': float(slope0)},
           'live_gate_verdict': lv, 'findings': findings, 'z3_version': z3.get_version_string(),
           'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1, default=str))
    print('%s: RT-T005-V12 | %s | 441 max %.7f cap %.7f | cmin %s | failed %s' % (
        'PASS' if not FAILS else 'FAIL', verdict, r441['max_ratio'], r441['cap_ratio'], cmin, FAILS))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())

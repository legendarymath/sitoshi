#!/usr/bin/env python3
'''Red-Team 0304-R661-F8: FE-1 trigger (ii) needs a frozen tolerance bound, not a max-of-every-rerun ratchet.

F7 (T2002) showed ledger v2's ratchet was not durable: T2000 recorded U = 92,600 ps, which sets
S_ACCEPT = floor((251,210 - 92,600 - 3,320)/2) = 77,645 ps, but the ledger kept publishing 96,145 ps.
Persisting every rerun maximum would fix durability but create a new problem. U is the T1981 fx binding
uplift plus R6.5.8's paired excess, a difference of two ~3,000 ns medians. Archived values run from 15,570
to 92,600 ps (5.95x). If those swings are run-to-run noise, an every-run max sets a new record with
probability 1/(n+1) on run n+1, so S_ACCEPT keeps falling and a port verdict depends on rerun count.

Checks:
  A  rerun R6.5.8 unchanged N_RUNS times in sequence; record U (ps), fe1r/fx medians, and a Falcon-padded-512
     verify median before and after each run as a same-run host-speed probe.
  B  spread, running-max record count vs the iid expectation H_N, Pearson correlation of U with host speed,
     and Wilks one-sided coverage of the panel maximum at confidence GAMMA.
  C  B* = max(panel, every archived record incl. T2000 92,600, ledger archive). S_FROZEN = floor((251,210-B*-E)/2).
  D  integer Z3: no point b<=B*, e<=E, s<=S_FROZEN overruns; S_FROZEN+1 does; 96,145 ps overruns at B*;
     the 1,602 WU price covers B*+E; S_FROZEN <= 77,645.
  E  ledger status: does the closure ledger archive 92,600 and publish S_ACCEPT <= S_FROZEN?
Exit 0 with a verdict when the audit ran; exit 1 if fewer than N_RUNS-2 reruns parsed or Z3 disagrees.
'''
import ast
import hashlib
import json
import math
import statistics
import subprocess
import sys
import time
from pathlib import Path

import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
R658 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_5_8_reentrant_s1_decoder.py'
LEDGER = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_adoption_closure_ledger.py'
BUDGET_PS = 251210
E_PS = 3320
ARCHIVE_PS = {'T1996 ledger L3 rerun': 55600, 'T2000 F6 live run 0': 92600,
              'T2002 F7 ledger rerun 0 B': 69300, 'T2002 F7 ledger rerun 1 B': 66000}
T2000_S_PS = 77645
BOUNTY_01B_PS = 96145
N_RUNS = 22
GAMMA = 0.90
KEEP = 'KEEP_1602_WITH_REENTRANT_DECODER'
FAILS = []


def log(m):
    print('[rt-r661-f8 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def harness(c, m):
    if not c:
        FAILS.append(m)
        log('HARNESS FAIL ' + m)
    return bool(c)


def lit(src, name):
    try:
        tree = ast.parse(src)
    except SyntaxError:
        return None
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name for t in node.targets):
            try:
                return ast.literal_eval(node.value)
            except Exception:
                return None
    return None


def smax(b, e):
    return (BUDGET_PS - b - e) // 2


def chk(*cons):
    s = z3.Solver()
    s.add(*cons)
    return str(s.check())


def falcon_anchor_ns():
    try:
        import oqs
        alg = 'Falcon-padded-512'
        with oqs.Signature(alg) as signer:
            pk = signer.generate_keypair()
            msg = b'sitoshi-r661-f8-anchor'
            sig = signer.sign(msg)
        with oqs.Signature(alg) as ver:
            for _ in range(8):
                ver.verify(msg, sig, pk)
            ts = []
            for _ in range(96):
                t = time.perf_counter_ns()
                ok = ver.verify(msg, sig, pk)
                ts.append(time.perf_counter_ns() - t)
                if not ok:
                    return None
        return statistics.median(ts)
    except Exception as ex:
        log('falcon anchor unavailable: %r' % (ex,))
        return None


def pearson(xs, ys):
    n = len(xs)
    if n < 3:
        return None
    mx, my = sum(xs) / n, sum(ys) / n
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    if sxx <= 0 or syy <= 0:
        return None
    return sxy / math.sqrt(sxx * syy)


def cv(xs):
    if len(xs) < 2:
        return None
    m = statistics.mean(xs)
    return statistics.pstdev(xs) / m if m else None


def run_r658(k):
    t = time.monotonic()
    a0 = falcon_anchor_ns()
    try:
        p = subprocess.run([sys.executable, str(R658)], cwd=str(ROOT), capture_output=True, text=True, timeout=300)
    except subprocess.TimeoutExpired:
        log('run %d timed out' % k)
        return None
    a1 = falcon_anchor_ns()
    out = p.stdout
    i = out.rfind('PASS: R6.5.8')
    j = out.find('{')
    if p.returncode != 0 or i < 0 or not (0 <= j < i):
        log('run %d rc %d no PASS: %s' % (k, p.returncode, (out + p.stderr)[-300:]))
        return None
    try:
        js = json.loads(out[j:i])
    except ValueError as ex:
        log('run %d JSON: %s' % (k, ex))
        return None
    tv = js.get('timing_vs_fx_ns') or {}
    tr = js.get('t1981_rerun') or {}
    anchors = [a for a in (a0, a1) if a]
    rec = {'run': k, 'secs': round(time.monotonic() - t, 2),
           'u_ps': int(round(float(js['u_bind_ns']) * 1000)),
           'fx_bind_ps': int(round(float(tr.get('fx_worst_bind_ns', 0) or 0) * 1000)),
           'excess_ps': int(round(float(tv.get('excess_added', 0) or 0) * 1000)),
           'fe1r_median_ns': tv.get('fe1r_median'), 'fx_median_ns': tv.get('fx_median'),
           'fx_worst_build': tr.get('fx_worst_build'), 'verdict': js.get('verdict'),
           'falcon_verify_ns': round(statistics.mean(anchors), 1) if anchors else None}
    log('run %d: U %d ps (fx bind %d + excess %d) | fe1r %s ns | falcon %s ns | %s' % (
        k, rec['u_ps'], rec['fx_bind_ps'], rec['excess_ps'], rec['fe1r_median_ns'], rec['falcon_verify_ns'],
        rec['verdict']))
    return rec


def main():
    if not harness(R658.exists(), 'R6.5.8 draft missing: %s' % R658):
        print('FAIL: 0304-R661-F8 | ' + ' ; '.join(FAILS))
        sys.exit(1)
    runs = [r for r in (run_r658(k) for k in range(N_RUNS)) if r]
    harness(len(runs) >= N_RUNS - 2, 'only %d/%d R6.5.8 reruns parsed' % (len(runs), N_RUNS))
    if len(runs) < 3:
        print('FAIL: 0304-R661-F8 | ' + ' ; '.join(FAILS))
        sys.exit(1)

    us = [r['u_ps'] for r in runs]
    keep_all = all(r['verdict'] == KEEP for r in runs)
    records, cur, record_runs = 0, None, []
    for r in runs:
        if cur is None or r['u_ps'] > cur:
            records += 1
            cur = r['u_ps']
            record_runs.append(r['run'])
    h_n = sum(1.0 / k for k in range(1, len(us) + 1))
    beta = (1 - GAMMA) ** (1.0 / len(us))
    fe1r = [float(r['fe1r_median_ns']) for r in runs if r['fe1r_median_ns'] is not None]
    pairs = [(r['u_ps'], r['falcon_verify_ns']) for r in runs if r['falcon_verify_ns']]
    corr = pearson([a for a, _ in pairs], [b for _, b in pairs]) if len(pairs) >= 3 else None
    norm = [a / b for a, b in pairs]
    log('B panel U min %d med %d max %d ps | records %d vs H_N %.2f | corr(U, falcon) %s | cv U %.3f norm %s' % (
        min(us), int(statistics.median(us)), max(us), records, h_n, None if corr is None else round(corr, 3),
        cv(us) or 0, None if not norm else round(cv(norm) or 0, 3)))

    ledger = {'exists': LEDGER.exists()}
    lvals, pub = [], None
    if LEDGER.exists():
        src = LEDGER.read_text(errors='replace')
        pub = lit(src, 'S_ACCEPT_PS')
        larch = lit(src, 'ARCHIVED_U_PS')
        if isinstance(larch, dict):
            for v in larch.values():
                try:
                    lvals.append(int(v))
                except Exception:
                    pass
        ledger.update({'sha256': hashlib.sha256(LEDGER.read_bytes()).hexdigest(),
                       'published_s_accept_ps': pub,
                       'archived_max_ps': max(lvals) if lvals else None,
                       'archive_has_92600': any(v >= 92600 for v in lvals)})

    panel_max = max(us)
    arch_max = max(list(ARCHIVE_PS.values()) + lvals)
    b_star = max(panel_max, arch_max)
    b_src = 'R661 panel run %d' % runs[us.index(panel_max)]['run'] if panel_max > arch_max else 'archive'
    s_frozen = smax(b_star, E_PS)
    over_archive = [r['run'] for r in runs if r['u_ps'] > arch_max]
    ledger_closes_f7 = (isinstance(pub, int) and pub <= s_frozen and bool(ledger.get('archive_has_92600')))
    ledger['closes_f7_at_s_frozen'] = ledger_closes_f7

    b, e, s = z3.Ints('b e s')
    z = {
        'Z1_frozen_envelope_overruns': chk(b >= 0, b <= b_star, e >= 0, e <= E_PS, s >= 0, s <= s_frozen,
                                           b + e + 2 * s > BUDGET_PS),
        'Z2_frozen_plus_1_overruns_at_bstar': chk(b == b_star, e == E_PS, s == s_frozen + 1,
                                                  b + e + 2 * s > BUDGET_PS),
        'Z3_bounty_96145_overruns_at_bstar': chk(b == b_star, e == E_PS, s == BOUNTY_01B_PS,
                                                 b + e + 2 * s > BUDGET_PS),
        'Z4_price_1602_overruns_at_bstar': chk(b == b_star, e == E_PS, b + e > BUDGET_PS),
        'Z5_frozen_above_t2000_77645': chk(s == s_frozen, s > T2000_S_PS),
    }
    exp = {'Z1_frozen_envelope_overruns': 'unsat', 'Z2_frozen_plus_1_overruns_at_bstar': 'sat',
           'Z3_bounty_96145_overruns_at_bstar': 'sat' if b_star + E_PS + 2 * BOUNTY_01B_PS > BUDGET_PS else 'unsat',
           'Z4_price_1602_overruns_at_bstar': 'sat' if b_star + E_PS > BUDGET_PS else 'unsat',
           'Z5_frozen_above_t2000_77645': 'unsat'}
    for k, v in exp.items():
        harness(z[k] == v, 'Z3 %s = %s (expected %s)' % (k, z[k], v))
    log('D z3 %s | B* %d (%s) E %d -> S_FROZEN %d ps' % (z, b_star, b_src, E_PS, s_frozen))

    price_holds = b_star + E_PS <= BUDGET_PS
    if not price_holds:
        verdict = 'PRICE_1602_BROKEN_AT_BSTAR'
    elif ledger_closes_f7:
        verdict = 'F7_CLOSED_LEDGER_WITHIN_FROZEN_BOUND'
    elif panel_max > arch_max:
        verdict = 'NEW_RECORD_S_FROZEN_LOWERED_F7_OPEN'
    else:
        verdict = 'T2000_RECORD_COVERS_PANEL_F7_OPEN'

    out = {
        'audit': '0304-R661-F8 frozen tolerance bound for FE-1 trigger (ii) (SIT-BIP-0304, tapleaf 0xc4)',
        'r658_sha256': hashlib.sha256(R658.read_bytes()).hexdigest(),
        'runs': runs, 'n_parsed': len(runs), 'all_runs_keep_1602': keep_all,
        'panel_u_ps': {'min': min(us), 'median': int(statistics.median(us)), 'max': panel_max,
                       'spread_x': round(panel_max / max(1, min(us)), 3), 'cv': round(cv(us) or 0, 4)},
        'fe1r_median_ns': {'min': min(fe1r) if fe1r else None, 'max': max(fe1r) if fe1r else None,
                           'cv': round(cv(fe1r) or 0, 4) if fe1r else None},
        'u_over_fe1r_median_pct': round(100.0 * statistics.median(us) / 1000.0 / statistics.median(fe1r), 3) if fe1r else None,
        'running_max_records': records, 'record_runs': record_runs, 'iid_expected_records_H_N': round(h_n, 3),
        'host_speed_probe': {'pairs': len(pairs), 'pearson_u_vs_falcon_verify': None if corr is None else round(corr, 4),
                             'cv_u_over_falcon': round(cv(norm) or 0, 4) if norm else None},
        'wilks': {'n': len(us), 'confidence': GAMMA, 'coverage_of_panel_max': round(beta, 4)},
        'archive_ps': ARCHIVE_PS, 'ledger': ledger,
        'b_star_ps': b_star, 'b_star_source': b_src, 'e_ps': E_PS, 's_frozen_ps': s_frozen,
        'panel_runs_above_archive_max_trigger_iv': over_archive,
        'price_1602_holds_at_bstar': price_holds,
        'proposed_rule': {
            'R6.5.9-k (0 consensus bytes)': ('B* and S_FROZEN are source constants. B* = max over every archived conforming '
                                              'x86 U record (T2000 92,600 ps first) and a pre-registered %d-run R6.5.8 panel; '
                                              'S_FROZEN = floor((251,210 - B* - %d)/2) = %d ps. Ledger reruns never recompute '
                                              'S from live data. A later conforming run with U > B* makes the ledger exit 1 '
                                              '(trigger iv) until a committed re-freeze. Port bounties report raw slowdown and '
                                              'are judged against the S_FROZEN in force at judgment time.') % (N_RUNS, E_PS, s_frozen)},
        'verdict': verdict, 'z3': z, 'z3_version': z3.get_version_string(),
        'harness_fails': FAILS, 'runtime_s': round(time.monotonic() - T0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: 0304-R661-F8 | ' + ' ; '.join(FAILS))
        sys.exit(1)
    print('PASS: 0304-R661-F8 | %d/%d reruns | U %d..%d ps | records %d vs H_N %.2f | corr(U,falcon) %s | Wilks %.4f@%.2f | '
          'B* %d (%s) -> S_FROZEN %d ps | ledger pub %s closes F7 %s | price 1602 holds %s | %s | %.1f s' % (
              len(runs), N_RUNS, min(us), panel_max, records, h_n, None if corr is None else round(corr, 3), beta, GAMMA,
              b_star, b_src, s_frozen, pub, ledger_closes_f7, price_holds, verdict, time.monotonic() - T0))


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''SIT-BIP-0413 R8.12: change-carried bootstrap receipt at the restore horizon.

Closes Red-Team 0413-R811-F1 (Turn 1456). After an R8.11 restore H = L + 1024, issuance
resumes at H + 1, and the R8.11a cap needs F_fin >= L + 1, but F_fin <= L. Red-Team proved
that no static (cap, gap) pair is both safe and live, so a post-restore receipt is required.
R8.12 adopts the Red-Team receipt at epoch H and makes the restore transaction's own change
the default carrier (Benchmarker Turn 1459: +0 WU, resume allowed at depth 100, not 99).

Normative rule text (wallet policy; 0 consensus bytes; supersedes the R8.11.1 numbering
used by Turn 1456 for the bootstrap, since Turn 1453 already holds R8.11.1):

R8.12a Restored opened set. After a restore, every epoch e <= H counts as opened, so a
       finalized receipt at H can raise F_fin to H.
R8.12b Bootstrap receipt. The first outgoing transaction after a restore MUST pay one
       output of at least 330 sat to the wallet's own epoch-H address (escape-only under
       R8.11c). If the transaction has change, the change output IS the receipt (+0 WU).
       Only a transaction with no change adds a separate 330-sat output (+172 WU).
       The receipt MUST sit at exactly H. A receipt at H+1 is invisible to a later
       restore (Turn 1456 ablation). Positions in (L, H) are safe but give fewer than
       1024 fresh epochs.
R8.12c Finality. F_fin advances only when the receipt is buried 100 blocks (R8.8). If the
       receipt is reorged out first, the wallet re-issues it to the same epoch-H address.
       A second payment to an escape-only address is harmless.
R8.12d Spending the receipt. The receipt may be spent at any depth. R8.11b scans confirmed
       history including spent outputs (R8.11.1 clarification a), so a later restore still
       sees it. A UTXO-only scan would lose it and reuse every fresh key (ablation below).
'''
import importlib.util
import json
import math
import random
import statistics
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
RT_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0413_r811_f1_restored_issuance_deadlock_audit.py'
START = time.time()
N_HIST = 400
CHANGE_SAT = 399000          # Turn 1459 fixture: 1,000,000 in - 600,000 paid - 1,000 fee
T1459_WU = {'ordinary': 616, 'separate': 788, 'redirect': 616}
MY_POLICIES = ('r812_change', 'r812_rollback_reissue', 'r812_utxo_scan_ablation')
RT_POLICIES = ('r811', 'r8111')


def log(m):
    print('[r8.12 %6.2fs] %s' % (time.time() - START, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import Red-Team R811-F1 audit (unmodified)')
RT = load(RT_PATH, 'rt_r811f1_for_r812')
R = RT.R
CAP, GAP, DUST, DF = RT.CAP, RT.GAP, RT.DUST, RT.DF


def drain(s):
    out = []
    while True:
        e = s.open()
        if e is None:
            return out
        out.append(e)


def replays():
    cases = {
        'never_funded': set(),
        'g1_epoch0': {0},
        'funded_0_3_6_9': {0, 3, 6, 9},
        'funded_every_7_to_497': set(range(0, 498, 7)),
    }
    out = {}
    for name, funded in cases.items():
        L = max(funded) if funded else -1
        H = R.horizon(funded, GAP)
        blocked = RT.restored_signer(H, L).open() is None
        sub = RT.restored_signer(H, L)
        sub.finalize(H, DUST - 1)
        sub_dust_blocked = sub.open() is None
        s = RT.restored_signer(H, L)
        s.finalize(H, CHANGE_SAT)
        opened = drain(s)
        first = opened[0] if opened else None
        out[name] = dict(
            L=L, H=H, r811_blocked=blocked, sub_dust_receipt_blocked=sub_dust_blocked,
            opens=len(opened), first=first, last=opened[-1] if opened else None,
            second_horizon_history=R.horizon(funded | {H}, GAP),
            second_horizon_utxo_only=R.horizon(funded, GAP),
            paid_first_fresh_found_history=(first is not None and first <= R.horizon(funded | {H, first}, GAP)),
            paid_first_fresh_found_utxo_only=(first is not None and first <= R.horizon(funded | {first}, GAP)))
    return out


Z3_EXPECTED = {
    'spent_receipt_history_scan_miss': 'unsat',
    'spent_receipt_utxo_scan_miss': 'sat',
    'window_receipt_exceeds_cap': 'unsat',
    'receipt_below_H_reaches_cap': 'unsat',
    'receipt_at_H_reaches_cap': 'sat',
}


def z3_checks():
    res = {}
    L, b, e, H, H2 = z3.Ints('L b e H H2')
    seen = z3.Bool('seen')

    def second(flag):
        s = z3.Solver()
        s.add(L >= -1, H == L + GAP, b == H, e > H, e - b <= CAP)
        s.add(H2 == z3.If(seen, b + GAP, L + GAP), e > H2, seen == flag)
        return str(s.check())

    res['spent_receipt_history_scan_miss'] = second(True)
    res['spent_receipt_utxo_scan_miss'] = second(False)
    Lc, bc, Hc = z3.Ints('Lc bc Hc')
    fresh = bc + CAP - Hc
    for name, extra in (('window_receipt_exceeds_cap', [bc <= Hc, fresh > CAP]),
                        ('receipt_below_H_reaches_cap', [bc < Hc, fresh >= CAP]),
                        ('receipt_at_H_reaches_cap', [bc == Hc, fresh == CAP])):
        s = z3.Solver()
        s.add(Lc >= -1, Hc == Lc + GAP, bc >= Lc + 1)
        s.add(*extra)
        res[name] = str(s.check())
    return res


def history(seed, policy, q_late, attack):
    rng = random.Random(seed)
    W = RT.World(rng, attack)
    s1 = R.Signer811(CAP)
    st1 = RT.new_stats()
    T1 = rng.randint(60, 150)
    yes = lambda e: True
    for t in range(T1):
        W.step(t, s1, yes, yes, st1, 0)
    TR = T1 + DF
    for t in range(T1, TR):
        W.step(t)
    funded1 = W.led.funded_at(TR)
    fin1 = W.led.finalized_at(TR)
    H1 = R.horizon(funded1, GAP)
    exposed1 = sum(1 for e in W.sigs if e > H1)
    for e in range(s1.nxt):
        if rng.random() < q_late and e not in funded1:
            W.led.add(e, RT.HONEST_V, TR + rng.randint(0, RT.T2 - 1))
    s2 = RT.restored_signer(H1, max(fin1) if fin1 else -1)
    rids = []
    if policy == 'r812_rollback_reissue':
        k = rng.randint(1, DF - 1)
        rids.append(len(W.led.recs))
        W.led.add(H1, CHANGE_SAT, TR, TR + k)
        rids.append(len(W.led.recs))
        W.led.add(H1, CHANGE_SAT, TR + k)
    else:
        rids.append(len(W.led.recs))
        W.led.add(H1, CHANGE_SAT, TR)
    own_lo = s2.nxt
    elig = lambda e: e >= own_lo
    W.unsigned = {e for e, c in W.cnt.items() if c > 0 and elig(e) and e not in W.sigs}
    st2 = RT.new_stats()
    for t in range(TR, TR + RT.T2):
        W.step(t, s2, elig, yes, st2, own_lo)
    TE = TR + RT.T2 + DF
    for t in range(TR + RT.T2, TE):
        W.step(t)
    hidden = set(rids) if policy == 'r812_utxo_scan_ablation' else set()
    funded2 = {e for i, (e, v, tc, tr) in enumerate(W.led.recs)
               if i not in hidden and tc <= TE and (tr is None or TE < tr)}
    H2 = R.horizon(funded2, GAP)
    return dict(inv1=(s1.nxt - 1) <= H1, exposed1=exposed1, req=st2['req'], served=st2['served'],
                first_delay=None if st2['first'] is None else st2['first'] - TR,
                reuse=sum(1 for e in W.sigs if e > H2),
                stranded=sum(1 for e in funded2 if e > H2))


def cell(fn, att, q, pol):
    attack = att == 'rollback'
    a = dict(req=0, served=0, reuse=0, stranded=0, reuse_histories=0, stranded_histories=0,
             inv1_viol=0, exposed1=0)
    delays = []
    for i in range(N_HIST):
        h = fn(RT.SEED + i + (500000 if attack else 0), pol, q, attack)
        for k in ('req', 'served', 'reuse', 'stranded', 'exposed1'):
            a[k] += h[k]
        a['reuse_histories'] += 1 if h['reuse'] else 0
        a['stranded_histories'] += 1 if h['stranded'] else 0
        a['inv1_viol'] += 0 if h['inv1'] else 1
        if h['first_delay'] is not None:
            delays.append(h['first_delay'])
    a['served_fraction'] = round(a['served'] / float(a['req']), 4) if a['req'] else 0.0
    a['median_first_open_delay_steps'] = statistics.median(delays) if delays else None
    return a


def monte_carlo():
    mc = {}
    for att in RT.ATT:
        for q in RT.Q_LATE:
            for pol in RT_POLICIES:
                mc[RT.key(att, q, pol)] = cell(RT.history, att, q, pol)
            for pol in MY_POLICIES:
                mc[RT.key(att, q, pol)] = cell(history, att, q, pol)
            log('  %s q=%.2f done' % (att, q))
    return mc


def economics():
    esc_vb = int(math.ceil(R.ESCAPE_SPEND_WU / 4.0))
    return dict(escape_spend_WU=R.ESCAPE_SPEND_WU, escape_spend_vB=esc_vb,
                separate_receipt_create_WU=T1459_WU['separate'] - T1459_WU['ordinary'],
                change_receipt_create_WU=T1459_WU['redirect'] - T1459_WU['ordinary'],
                separate_receipt_breakeven_sat_per_vB=round(DUST / float(esc_vb), 4),
                change_receipt_escape_cost_at_10_sat_vB_share=round(10 * esc_vb / float(CHANGE_SAT), 4))


def main():
    log('replays')
    rp = replays()
    log('z3 (R8.12 + Red-Team lemmas)')
    z = z3_checks()
    rtz = RT.z3_lemmas()
    log('monte carlo')
    mc = monte_carlo()
    eco = economics()

    def c(a, q, p):
        return mc[RT.key(a, q, p)]

    cells = [(a, q) for a in RT.ATT for q in RT.Q_LATE]
    checks = {
        'replay_r811_blocked': all(v['r811_blocked'] for v in rp.values()),
        'replay_sub_dust_receipt_blocked': all(v['sub_dust_receipt_blocked'] for v in rp.values()),
        'replay_change_receipt_opens_cap': all(v['opens'] == CAP and v['first'] == v['H'] + 1 for v in rp.values()),
        'replay_last_open_within_second_restore': all(v['last'] <= v['second_horizon_history'] for v in rp.values()),
        'replay_utxo_only_scan_loses_receipt': all(v['second_horizon_utxo_only'] == v['H'] < v['last'] for v in rp.values()),
        'replay_paid_fresh_found_history_not_utxo': all(v['paid_first_fresh_found_history'] and not v['paid_first_fresh_found_utxo_only'] for v in rp.values()),
        'z3_match': z == Z3_EXPECTED,
        'rt_z3_reproduced': rtz == RT.Z3_EXPECTED,
        'mc_phase1_invariant': all(x['inv1_viol'] == 0 and x['exposed1'] == 0 for x in mc.values()),
        'mc_change_equals_rt_receipt_served': all(c(a, q, 'r812_change')['served'] == c(a, q, 'r8111')['served']
                                                  and c(a, q, 'r812_change')['req'] == c(a, q, 'r8111')['req'] for a, q in cells),
        'mc_change_zero_reuse_strand': all(c(a, q, 'r812_change')['reuse'] == 0 and c(a, q, 'r812_change')['stranded'] == 0 for a, q in cells),
        'mc_change_served_ge_0p9': all(c(a, q, 'r812_change')['served_fraction'] >= 0.9 for a, q in cells),
        'mc_reissue_zero_reuse_strand': all(c(a, q, 'r812_rollback_reissue')['reuse'] == 0 and c(a, q, 'r812_rollback_reissue')['stranded'] == 0 for a, q in cells),
        'mc_reissue_served_ge_0p85': all(c(a, q, 'r812_rollback_reissue')['served_fraction'] >= 0.85 for a, q in cells),
        'mc_utxo_ablation_breaks': all(c(a, 0.0, 'r812_utxo_scan_ablation')['reuse'] > 0 and c(a, 0.0, 'r812_utxo_scan_ablation')['stranded'] > 0 for a in RT.ATT),
        'mc_r811_q0_zero_served': all(c(a, 0.0, 'r811')['served'] == 0 for a in RT.ATT),
        'econ_change_receipt_0_WU': eco['change_receipt_create_WU'] == 0,
        'econ_separate_receipt_172_WU': eco['separate_receipt_create_WU'] == 172,
        'econ_separate_receipt_uneconomic_at_1_sat_vB': eco['separate_receipt_breakeven_sat_per_vB'] < 1.0,
    }
    ok = all(checks.values())
    served = {p: {a: {('q%.2f' % q): c(a, q, p)['served_fraction'] for q in RT.Q_LATE} for a in RT.ATT}
              for p in RT_POLICIES + MY_POLICIES}
    abl = {a: dict(reuse=c(a, 0.0, 'r812_utxo_scan_ablation')['reuse'], stranded=c(a, 0.0, 'r812_utxo_scan_ablation')['stranded'])
           for a in RT.ATT}
    out = {
        'spec': 'SIT-BIP-0413 R8.12: change-carried bootstrap receipt at epoch H; closes Red-Team 0413-R811-F1; R8 freeze for v0.8',
        'status': 'PASS' if ok else 'FAIL',
        'checks': checks,
        'replays': rp,
        'z3': z, 'z3_expected': Z3_EXPECTED,
        'rt_z3': rtz,
        'served_fraction_post_restore': served,
        'utxo_scan_ablation_q0': abl,
        'monte_carlo': mc,
        'economics': eco,
        'rule': {'a': 'after restore every e <= H counts as opened',
                 'b': 'first outgoing tx pays >= 330 sat to own epoch-H address; change is the receipt when present (+0 WU), else separate output (+172 WU)',
                 'c': 'F_fin advances only at 100-block burial; re-issue to H if reorged out',
                 'd': 'receipt may be spent at any depth; restore scans confirmed history incl. spent outputs',
                 'consensus_bytes': 0},
        'scope': 'Abstract signer/restore model reusing Red-Team World/Ledger and R8.11 Signer811/horizon unmodified; DF=12 steps; 400 histories per cell, same seeds as Turn 1456. Weights from Turn 1459 regtest and Turn 1446 escape leaf. Reorgs deeper than finality out of scope.',
        'runtime_s': round(time.time() - START, 3),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    log('done')
    if not ok:
        print('FAIL: ' + json.dumps(checks))
        sys.exit(1)
    print('PASS: R8.12 closes R811-F1. Replays 4/4: R8.11 blocked, change receipt at H opens %d (H+1..H+%d). '
          'Served honest q0 R8.11/R8.12 change/R8.12 reissue = %.3f/%.3f/%.3f; reuse/strand 0 in all R8.12 cells. '
          'UTXO-only ablation honest reuse %d strand %d. Z3 %s. Receipt +0 WU (change) or +172 WU; separate receipt break-even %.4f sat/vB.' % (
              CAP, CAP, served['r811']['honest']['q0.00'], served['r812_change']['honest']['q0.00'],
              served['r812_rollback_reissue']['honest']['q0.00'], abl['honest']['reuse'], abl['honest']['stranded'],
              z, eco['separate_receipt_breakeven_sat_per_vB']))


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''Red-Team 0413-R811-F1: a wallet restored under SIT-BIP-0413 R8.11 cannot open a fresh
one-time key unless a third party later pays one of its quarantined addresses.

R8.11b/c: a restore stops after G = 1024 consecutive unfunded epochs, H = last examined,
and issuance resumes at H + 1. R8.11a: open e only if e - F_fin <= C = 1024. After a restore
the highest funded epoch found is L, so H = L + 1024 and F_fin <= L. The first fresh epoch
needs (L + 1025) - F_fin <= 1024, which is false. Turn 1448 found the same shape under R8.10
(the first fresh key L+7 needs finalized funding at L+1 or later). The only unlock is a
finalized receipt on a quarantined epoch in (L, H], i.e. a late payer on an old invoice,
and only if F_fin is read to count quarantined epochs as opened.

Lemma: safety needs G >= C (R8.11's own C4/G3 ablation is sat); liveness at resume needs
G <= C - 1. No static (C, G) satisfies both.

Proposed R8.11.1 (wallet policy, 0 consensus bytes):
 (a) F_fin counts every epoch <= H as opened.
 (b) Bootstrap receipt: at restore, the wallet adds one output of >= 330 sat paying its own
     epoch-H address (escape-only) to its restore sweep. Once that output is buried 100 blocks,
     F_fin = H and issuance resumes at H+1, up to H+1024. A second restore sees the receipt at
     H (1,023 misses after L) and scans through H+1024. A receipt at H+1 is invisible
     (1,024 misses) and strands coins.

This audit imports R8.11 unmodified and runs deterministic replays, Z3 lemmas and a two-loss
Monte Carlo over five post-restore policies.
'''
import importlib.util
import json
import random
import statistics
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
R811_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0413_r8_11_single_cap_salted_escape.py'
START = time.time()
SEED = 41308111
DF = 12            # abstract finality depth in steps (R8.11 MC also uses 12)
T2 = 300
N_HIST = 400
REQ_P = 0.35
PAY_P = 0.55
SPEND_P = 0.05
ATTACK_P = 0.08
HONEST_V = 50000
POLICIES = ('r811_strict', 'r811', 'r8111', 'anchor_no_receipt', 'boot_h_plus_1')
Q_LATE = (0.0, 0.25)
ATT = ('honest', 'rollback')
BOOT_OUTPUT_WU = 4 * (8 + 1 + 34)   # value + script length + 34-byte segwit script


def log(m):
    print('[rt-r811f1 %6.2fs] %s' % (time.time() - START, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import R8.11 (unmodified)')
R = load(R811_PATH, 'r811_for_rt_r811f1')
CAP = R.CAP
GAP = R.RESTORE_GAP
DUST = R.DUST


def restored_signer(H, ffin):
    s = R.Signer811(CAP)
    s.nxt = H + 1
    s.Ffin = ffin
    return s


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
        strict = restored_signer(H, L)
        blocked = strict.open() is None
        boot = restored_signer(H, L)
        boot.finalize(H, DUST)
        opened = []
        while True:
            e = boot.open()
            if e is None:
                break
            opened.append(e)
        H2 = R.horizon(funded | {H}, GAP)
        H2x = R.horizon(funded | {H + 1}, GAP)
        out[name] = dict(L=L, H=H, resume=H + 1, ffin_best_case=L, need=(H + 1) - L, cap=CAP,
                         r811_first_open_blocked=blocked,
                         r8111_opens=len(opened),
                         r8111_first=opened[0] if opened else None,
                         r8111_last=opened[-1] if opened else None,
                         r8111_second_horizon=H2,
                         boot_h_plus_1_second_horizon=H2x)
    return out


Z3_EXPECTED = {
    'static_safe_and_live': 'unsat',
    'static_live_only': 'sat',
    'static_live_gap_c_minus_1': 'sat',
    'r811_c1024_g1024_resume_opens': 'unsat',
    'boot_at_H_second_restore_miss': 'unsat',
    'boot_in_window_second_restore_miss': 'unsat',
    'boot_at_H_plus_1_second_restore_miss': 'sat',
    'boot_in_window_resume_blocked': 'unsat',
}


def z3_lemmas():
    res = {}
    C, G, L, F = z3.Ints('C G L F')
    base = [C >= 1, G >= 1, L >= -1, F >= -1, F <= L]
    live = (L + G + 1) - F <= C
    for name, extra in (('static_safe_and_live', [G >= C]),
                        ('static_live_only', []),
                        ('static_live_gap_c_minus_1', [G == C - 1]),
                        ('r811_c1024_g1024_resume_opens', [C == CAP, G == GAP])):
        s = z3.Solver()
        s.add(*base)
        s.add(*extra)
        s.add(live)
        res[name] = str(s.check())

    def boot(window):
        Lb, b, e, H, H2 = z3.Ints('Lb b e H H2')
        s = z3.Solver()
        s.add(Lb >= -1, H == Lb + GAP, e > H, e - b <= CAP)
        s.add(window(Lb, b, H))
        # worst case second restore: nothing funded above Lb except the bootstrap b
        s.add(H2 == z3.If(b - Lb - 1 < GAP, b + GAP, Lb + GAP))
        s.add(e > H2)
        return str(s.check())

    res['boot_at_H_second_restore_miss'] = boot(lambda Lb, b, H: b == H)
    res['boot_in_window_second_restore_miss'] = boot(lambda Lb, b, H: z3.And(b >= Lb + 1, b <= H))
    res['boot_at_H_plus_1_second_restore_miss'] = boot(lambda Lb, b, H: b == H + 1)
    Lw, bw, Hw = z3.Ints('Lw bw Hw')
    s = z3.Solver()
    s.add(Lw >= -1, Hw == Lw + GAP, bw >= Lw + 1, bw <= Hw, (Hw + 1) - bw > CAP)
    res['boot_in_window_resume_blocked'] = str(s.check())
    return res


class Ledger:
    def __init__(self):
        self.recs = []
        self.arr = {}
        self.roll = {}
        self.fin = {}

    def add(self, e, v, tc, tr=None):
        rid = len(self.recs)
        self.recs.append((e, v, tc, tr))
        self.arr.setdefault(tc, []).append(rid)
        if tr is None:
            self.fin.setdefault(tc + DF, []).append(rid)
        else:
            self.roll.setdefault(tr, []).append(rid)

    def funded_at(self, t):
        return {e for e, v, tc, tr in self.recs if tc <= t and (tr is None or t < tr)}

    def finalized_at(self, t):
        return {e for e, v, tc, tr in self.recs if tr is None and tc + DF <= t}


class World:
    def __init__(self, rng, attack):
        self.rng = rng
        self.attack = attack
        self.led = Ledger()
        self.cnt = {}
        self.unsigned = set()
        self.sigs = set()

    def step(self, t, signer=None, eligible=None, counts=None, st=None, own_lo=0):
        led = self.led
        for rid in led.arr.get(t, ()):
            e = led.recs[rid][0]
            self.cnt[e] = self.cnt.get(e, 0) + 1
            if signer is not None and eligible(e) and e not in self.sigs:
                self.unsigned.add(e)
        for rid in led.roll.get(t, ()):
            e = led.recs[rid][0]
            self.cnt[e] -= 1
            if self.cnt[e] == 0:
                self.unsigned.discard(e)
        if signer is None:
            return
        for rid in led.fin.get(t, ()):
            e, v = led.recs[rid][0], led.recs[rid][1]
            if counts(e):
                signer.finalize(e, v)
        rng = self.rng
        if self.attack and signer.nxt > own_lo and rng.random() < ATTACK_P:
            cands = [e for e in range(own_lo, signer.nxt) if self.cnt.get(e, 0) == 0]
            if cands:
                led.add(max(cands), DUST, t + 1, t + 1 + rng.randint(1, DF - 1))
                st['attacks'] += 1
        for e in sorted(self.unsigned):
            if rng.random() < SPEND_P:
                self.sigs.add(e)
                self.unsigned.discard(e)
                st['sigs'] += 1
        if rng.random() < REQ_P:
            st['req'] += 1
            e = signer.open()
            if e is not None:
                st['served'] += 1
                if st['first'] is None:
                    st['first'] = t
                if rng.random() < PAY_P:
                    led.add(e, HONEST_V, t + rng.randint(1, 10))


def new_stats():
    return dict(req=0, served=0, attacks=0, sigs=0, first=None)


def history(seed, policy, q_late, attack):
    rng = random.Random(seed)
    W = World(rng, attack)
    s1 = R.Signer811(CAP)
    st1 = new_stats()
    T1 = rng.randint(60, 150)
    yes = lambda e: True
    for t in range(T1):
        W.step(t, s1, yes, yes, st1, 0)
    TR = T1 + DF
    for t in range(T1, TR):
        W.step(t)
    funded1 = W.led.funded_at(TR)
    fin1 = W.led.finalized_at(TR)
    L1 = max(funded1) if funded1 else -1
    H1 = R.horizon(funded1, GAP)
    exposed1 = sum(1 for e in W.sigs if e > H1)
    for e in range(s1.nxt):
        if rng.random() < q_late and e not in funded1:
            W.led.add(e, HONEST_V, TR + rng.randint(0, T2 - 1))
    s2 = restored_signer(H1, max(fin1) if fin1 else -1)
    if policy == 'r811_strict':
        counts = lambda e: e > H1
    else:
        counts = yes
    if policy == 'r8111':
        W.led.add(H1, DUST, TR)
    elif policy == 'boot_h_plus_1':
        s2.nxt = H1 + 2
        W.led.add(H1 + 1, DUST, TR)
    elif policy == 'anchor_no_receipt':
        s2.Ffin = H1
    own_lo = s2.nxt
    elig = lambda e: e >= own_lo
    W.unsigned = {e for e, c in W.cnt.items() if c > 0 and elig(e) and e not in W.sigs}
    st2 = new_stats()
    for t in range(TR, TR + T2):
        W.step(t, s2, elig, counts, st2, own_lo)
    TE = TR + T2 + DF
    for t in range(TR + T2, TE):
        W.step(t)
    funded2 = W.led.funded_at(TE)
    H2 = R.horizon(funded2, GAP)
    return dict(inv1=(s1.nxt - 1) <= H1, exposed1=exposed1, req=st2['req'], served=st2['served'],
                first_delay=None if st2['first'] is None else st2['first'] - TR,
                reuse=sum(1 for e in W.sigs if e > H2),
                stranded=sum(1 for e in funded2 if e > H2),
                attacks=st1['attacks'] + st2['attacks'])


def key(att, q, pol):
    return '%s|q=%.2f|%s' % (att, q, pol)


def monte_carlo():
    cells = {}
    for att in ATT:
        attack = att == 'rollback'
        for q in Q_LATE:
            for pol in POLICIES:
                agg = dict(histories=N_HIST, req=0, served=0, opened_histories=0, inv1_viol=0, exposed1=0,
                           reuse=0, reuse_histories=0, stranded=0, stranded_histories=0, attacks=0)
                delays = []
                for i in range(N_HIST):
                    h = history(SEED + i + (500000 if attack else 0), pol, q, attack)
                    agg['req'] += h['req']
                    agg['served'] += h['served']
                    agg['inv1_viol'] += 0 if h['inv1'] else 1
                    agg['exposed1'] += h['exposed1']
                    agg['reuse'] += h['reuse']
                    agg['reuse_histories'] += 1 if h['reuse'] else 0
                    agg['stranded'] += h['stranded']
                    agg['stranded_histories'] += 1 if h['stranded'] else 0
                    agg['attacks'] += h['attacks']
                    if h['first_delay'] is not None:
                        agg['opened_histories'] += 1
                        delays.append(h['first_delay'])
                agg['served_fraction'] = round(agg['served'] / float(agg['req']), 4) if agg['req'] else 0.0
                agg['median_first_open_delay_steps'] = statistics.median(delays) if delays else None
                cells[key(att, q, pol)] = agg
            log('  %s q=%.2f done' % (att, q))
    return cells


def main():
    log('replays')
    rp = replays()
    log('z3')
    z = z3_lemmas()
    log('monte carlo')
    mc = monte_carlo()

    def c(a, q, p):
        return mc[key(a, q, p)]

    checks = {
        'replay_r811_blocked_all': all(v['r811_first_open_blocked'] for v in rp.values()),
        'replay_need_cap_plus_1': all(v['need'] == CAP + 1 for v in rp.values()),
        'replay_r8111_opens_cap': all(v['r8111_opens'] == CAP and v['r8111_first'] == v['H'] + 1
                                      and v['r8111_last'] <= v['r8111_second_horizon'] for v in rp.values()),
        'replay_boot_h_plus_1_invisible': all(v['boot_h_plus_1_second_horizon'] == v['H'] for v in rp.values()),
        'z3_match': z == Z3_EXPECTED,
        'mc_phase1_invariant': all(x['inv1_viol'] == 0 and x['exposed1'] == 0 for x in mc.values()),
        'mc_r811_strict_zero_served': all(c(a, q, 'r811_strict')['served'] == 0 for a in ATT for q in Q_LATE),
        'mc_r811_no_late_payer_zero_served': all(c(a, 0.0, 'r811')['served'] == 0 for a in ATT),
        'mc_r811_late_payer_partial': all(0 < c(a, 0.25, 'r811')['served_fraction'] < c(a, 0.25, 'r8111')['served_fraction']
                                          for a in ATT),
        'mc_r8111_served_ge_0p9': all(c(a, q, 'r8111')['served_fraction'] >= 0.9 for a in ATT for q in Q_LATE),
        'mc_safe_policies_zero_reuse_strand': all(c(a, q, p)['reuse'] == 0 and c(a, q, p)['stranded'] == 0
                                                  for a in ATT for q in Q_LATE for p in ('r811_strict', 'r811', 'r8111')),
        'mc_anchor_no_receipt_breaks': all(c(a, 0.0, 'anchor_no_receipt')['reuse'] > 0
                                           and c(a, 0.0, 'anchor_no_receipt')['stranded'] > 0 for a in ATT),
        'mc_boot_h_plus_1_breaks': all(c(a, 0.0, 'boot_h_plus_1')['reuse'] > 0
                                       and c(a, 0.0, 'boot_h_plus_1')['stranded'] > 0 for a in ATT),
    }
    ok = all(checks.values())
    served = {p: {a: {('q%.2f' % q): c(a, q, p)['served_fraction'] for q in Q_LATE} for a in ATT} for p in POLICIES}
    breaks = {p: {a: dict(reuse=c(a, 0.0, p)['reuse'], stranded=c(a, 0.0, p)['stranded'],
                          reuse_histories=c(a, 0.0, p)['reuse_histories'],
                          stranded_histories=c(a, 0.0, p)['stranded_histories']) for a in ATT}
              for p in ('anchor_no_receipt', 'boot_h_plus_1')}
    verdict = ('VETO: 0413-R811-F1. After an R8.11 restore H = L+%d and resume H+1 needs F_fin >= L+1, but F_fin <= L; '
               'replays %d/%d blocked. Z3 %s. Served fraction (honest, no late payer) R8.11 strict/generous/R8.11.1 = '
               '%.3f/%.3f/%.3f; with 25%% late payers generous R8.11 = %.3f. R8.11.1 reuse/strand 0/0 in all cells. '
               'Ablations at q=0 (honest): anchor-without-receipt reuse %d strand %d; receipt at H+1 reuse %d strand %d. '
               'Fix: R8.11.1 bootstrap receipt >= %d sat at epoch H, +%d WU, wait for finality.') % (
        GAP, sum(1 for v in rp.values() if v['r811_first_open_blocked']), len(rp), z,
        served['r811_strict']['honest']['q0.00'], served['r811']['honest']['q0.00'], served['r8111']['honest']['q0.00'],
        served['r811']['honest']['q0.25'],
        breaks['anchor_no_receipt']['honest']['reuse'], breaks['anchor_no_receipt']['honest']['stranded'],
        breaks['boot_h_plus_1']['honest']['reuse'], breaks['boot_h_plus_1']['honest']['stranded'],
        DUST, BOOT_OUTPUT_WU)
    out = {
        'finding': '0413-R811-F1 restored-wallet issuance deadlock',
        'status': 'PASS' if ok else 'FAIL',
        'checks': checks,
        'replays': rp,
        'z3': z,
        'z3_expected': Z3_EXPECTED,
        'served_fraction_post_restore': served,
        'ablation_breaks_q0': breaks,
        'monte_carlo': mc,
        'r8111': {'rule_a': 'F_fin counts every epoch <= H as opened',
                  'rule_b': 'restore sweep adds one output >= 330 sat to own epoch-H (escape-only) address; '
                            'after 100-block burial F_fin = H, issuance resumes at H+1 up to H+1024',
                  'bootstrap_output_WU': BOOT_OUTPUT_WU, 'bootstrap_value_sat': DUST, 'finality_blocks': 100,
                  'consensus_bytes': 0, 'ots_spend_WU': R.OTS_SPEND_WU, 'escape_spend_WU': R.ESCAPE_SPEND_WU},
        'scope': 'Abstract signer/restore model reusing R8.11 Signer811 and horizon unmodified; finality DF=12 steps; '
                 'two device losses; attacker payers roll back dust receipts before finality; late payers pay old '
                 'unfunded invoices after restore with probability q. Reorgs deeper than finality out of scope.',
        'verdict': verdict,
        'weight_units': BOOT_OUTPUT_WU,
        'runtime_s': round(time.time() - START, 3),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    log('done')
    if not ok:
        print('FAIL: ' + json.dumps(checks))
        sys.exit(1)
    print('PASS: ' + verdict)


if __name__ == '__main__':
    main()

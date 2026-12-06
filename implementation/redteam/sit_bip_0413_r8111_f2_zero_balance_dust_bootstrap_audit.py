#!/usr/bin/env python3
'''Red-Team 0413-R8111-F2: the Red-Team RT-R8.11.1 bootstrap fix for R811-F1 (Turn 1456)
fails a zero-balance restore and leaves an uneconomic 330-sat escape-only UTXO per restore.

RT-R8.11.1(b) has the restore sweep add one 330-sat output paying the wallet's own epoch-H
address. (Naming: Architect's Turn-1453 R8.11.1 is a separate R89-F1 clarification.)
 F2a  A restore with no spendable balance has no sweep, hence no bootstrap. R8.7 stateless
      fallback receipts are not epoch receipts and never move F_fin, so the literal rule
      leaves the wallet unable to open any one-time key. A patched wallet must receive a
      fallback coin, wait for finality, spend it through the escape path to build the
      330-sat output, then wait for finality again.
 F2b  Epoch H is quarantined, so the 330-sat output spends only through the escape leaf
      (7,963 WU = 1,990.75 vB). Reclaiming it loses money above 1320/7963 sat/vB, so each
      restore burns 330 sat plus 43 vB of output fee and adds one dead UTXO (ethos rule 0).

Proposed R8.11.2 (wallet policy, 0 consensus bytes; replaces RT-R8.11.1(b), keeps (a)):
 (a) F_fin counts every finalized receipt >= 330 sat on any epoch <= H.
 (b) Band receiving: until issuance resumes, every receive address and change output uses an
     unused quarantined epoch from (L, H], handed out in descending order H, H-1, ..., L+1.
     These spend only through the escape leaf. The first such receipt buried 100 blocks sets
     F_fin = b and opens epochs up to b + 1024; descending order makes it the full window.
 (c) A wallet with a balance may send its restore sweep output (the swept balance itself,
     never a separate dust output) to epoch H.
'''
import importlib.util
import json
import random
import statistics
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
F1_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0413_r811_f1_restored_issuance_deadlock_audit.py'
START = time.time()
SEED = 41308112
N_HIST = 400
T2 = 300
REQ_P = 0.35
PAY_P = 0.55
SPEND_P = 0.05
ATTACK_P = 0.08
HONEST_V = 50000
FEERATES = (Fraction(1, 10), Fraction(1), Fraction(2), Fraction(5), Fraction(10), Fraction(25),
            Fraction(50), Fraction(100))


def log(m):
    print('[rt-r8111f2 %6.2fs] %s' % (time.time() - START, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import Red-Team R811-F1 audit (unmodified)')
F1 = load(F1_PATH, 'rt_r811f1_for_r8111f2')
R = F1.R
CAP, GAP, DUST, DF = F1.CAP, F1.GAP, F1.DUST, F1.DF
ESC_WU = R.ESCAPE_SPEND_WU
OTS_WU = R.OTS_SPEND_WU
BOOT_WU = F1.BOOT_OUTPUT_WU
LIT, PAT, BAND, ASC, ABL = ('rt8111_literal', 'rt8111_patched', 'r8112_band', 'abl_band_ascending',
                            'abl_ffin_on_handout')
POLICIES = (LIT, PAT, BAND, ASC, ABL)
DR = (False, True)
AT = ('honest', 'rollback')


def economics():
    esc_vb = Fraction(ESC_WU, 4)
    boot_vb = Fraction(BOOT_WU, 4)
    be = Fraction(DUST) / esc_vb
    panel = []
    for f in FEERATES:
        net = DUST - f * esc_vb
        panel.append(dict(feerate=float(f), create_cost_sat=float(f * boot_vb), reclaim_net_sat=float(net),
                          stranded=bool(net < 0), loss_if_abandoned_sat=float(DUST + f * boot_vb)))
    return dict(escape_spend_WU=ESC_WU, ots_spend_WU=OTS_WU, escape_vB=float(esc_vb), boot_output_WU=BOOT_WU,
                boot_output_vB=float(boot_vb), breakeven_sat_per_vB=float(be), breakeven_exact=str(be),
                panel=panel)


Z3_EXPECTED = {
    'dust_reclaim_economic_at_ge_1': 'unsat',
    'dust_reclaim_economic_at_ge_0p1': 'sat',
    'zero_balance_literal_opens': 'unsat',
    'band_receipt_resume_blocked': 'unsat',
    'band_receipt_second_restore_miss': 'unsat',
    'handout_without_receipt_miss': 'sat',
}


def z3_checks():
    out = {}
    f = z3.Real('f')
    esc = z3.RealVal(ESC_WU) / 4
    s = z3.Solver()
    s.add(f >= 1, DUST - f * esc >= 0)
    out['dust_reclaim_economic_at_ge_1'] = str(s.check())
    s = z3.Solver()
    s.add(f >= z3.RealVal('1/10'), DUST - f * esc >= 0)
    out['dust_reclaim_economic_at_ge_0p1'] = str(s.check())
    L, F, H, e, b, e2, H2 = z3.Ints('L F H e b e2 H2')
    s = z3.Solver()
    s.add(L >= -1, H == L + GAP, F <= L, e == H + 1, e - F <= CAP)
    out['zero_balance_literal_opens'] = str(s.check())
    s = z3.Solver()
    s.add(L >= -1, H == L + GAP, b >= L + 1, b <= H, H + 1 - b > CAP, b == H)
    out['band_receipt_resume_blocked'] = str(s.check())
    s = z3.Solver()
    s.add(L >= -1, H == L + GAP, b >= L + 1, b <= H, e2 > H, e2 - b <= CAP,
          H2 == z3.If(b - L - 1 < GAP, b + GAP, L + GAP), e2 > H2)
    out['band_receipt_second_restore_miss'] = str(s.check())
    s = z3.Solver()
    s.add(L >= -1, H == L + GAP, b >= L + 1, b <= H, e2 == H + 1, e2 - b <= CAP, H2 == L + GAP, e2 > H2)
    out['handout_without_receipt_miss'] = str(s.check())
    return out


def replays():
    cases = {'never_funded': set(), 'g1_epoch0': {0}, 'funded_0_3_6_9': {0, 3, 6, 9},
             'funded_every_7_to_497': set(range(0, 498, 7))}
    out = {}
    for name, funded in cases.items():
        L = max(funded) if funded else -1
        H = R.horizon(funded, GAP)
        lit_blocked = F1.restored_signer(H, L).open() is None
        res = {}
        for tag, b in (('desc', H), ('asc', L + 1)):
            s = F1.restored_signer(H, L)
            s.finalize(b, HONEST_V)
            opened = []
            while True:
                x = s.open()
                if x is None:
                    break
                opened.append(x)
            H2 = R.horizon(funded | {b}, GAP)
            res[tag] = dict(receipt=b, opens=len(opened), last=opened[-1] if opened else None,
                            second_horizon=H2, covered=(not opened) or opened[-1] <= H2)
        out[name] = dict(L=L, H=H, literal_zero_balance_blocked=lit_blocked, band=res)
    return out


def history(seed, policy, drained, attack):
    rng = random.Random(seed)
    led = F1.Ledger()
    cnt = {}
    sigs = set()
    unsigned = set()
    st = dict(req=0, fresh=0, band=0, fallback=0, dust=0, extra_escape=0, first=None, attacks=0)

    def arrivals(t, elig):
        for rid in led.arr.get(t, ()):
            x = led.recs[rid][0]
            cnt[x] = cnt.get(x, 0) + 1
            if elig(x) and x not in sigs:
                unsigned.add(x)
        for rid in led.roll.get(t, ()):
            x = led.recs[rid][0]
            cnt[x] -= 1
            if cnt[x] == 0:
                unsigned.discard(x)

    def spend():
        for x in sorted(unsigned):
            if rng.random() < SPEND_P:
                sigs.add(x)
                unsigned.discard(x)

    def maybe_attack(t, lo, hi):
        if attack and hi > lo and rng.random() < ATTACK_P:
            cands = [x for x in range(lo, hi) if cnt.get(x, 0) == 0]
            if cands:
                led.add(max(cands), DUST, t + 1, t + 1 + rng.randint(1, DF - 1))
                st['attacks'] += 1

    s1 = R.Signer811(CAP)
    T1 = rng.randint(60, 150)
    always = lambda x: True
    for t in range(T1):
        arrivals(t, always)
        for rid in led.fin.get(t, ()):
            s1.finalize(led.recs[rid][0], led.recs[rid][1])
        maybe_attack(t, 0, s1.nxt)
        spend()
        if drained and t >= T1 - 11:
            continue
        if rng.random() < REQ_P:
            x = s1.open()
            if x is not None and rng.random() < PAY_P:
                led.add(x, HONEST_V, t + rng.randint(1, 10))
    TR = T1 + DF
    never = lambda x: False
    for t in range(T1, TR):
        arrivals(t, never)
    funded1 = led.funded_at(TR)
    fin1 = led.finalized_at(TR)
    if drained:
        sigs |= (led.funded_at(T1) & funded1)
    L1 = max(funded1) if funded1 else -1
    H1 = R.horizon(funded1, GAP)
    balance = funded1 - sigs
    zero = not balance
    s2 = F1.restored_signer(H1, max(fin1) if fin1 else -1)
    own_lo = H1 + 1
    band = list(range(L1 + 1, H1 + 1)) if policy == ASC else list(range(H1, L1, -1))
    bi = 0
    if policy in (LIT, PAT) and not zero:
        led.add(H1, DUST, TR)
        st['dust'] += 1
    if policy in (BAND, ASC) and not zero:
        led.add(band[0], HONEST_V * len(balance), TR)
        bi = 1
    fb_fin = {}
    elig = lambda x: x >= own_lo
    unsigned.clear()
    for t in range(TR, TR + T2):
        arrivals(t, elig)
        for rid in led.fin.get(t, ()):
            s2.finalize(led.recs[rid][0], led.recs[rid][1])
        if policy == PAT and zero and st['dust'] == 0 and fb_fin.get(t):
            led.add(H1, DUST, t + 1)
            st['dust'] += 1
            st['extra_escape'] += 1
        maybe_attack(t, own_lo, s2.nxt)
        spend()
        if rng.random() < REQ_P:
            st['req'] += 1
            paid = rng.random() < PAY_P
            delay = rng.randint(1, 10)
            x = s2.open()
            if x is not None:
                st['fresh'] += 1
                if st['first'] is None:
                    st['first'] = t - TR
                if paid:
                    led.add(x, HONEST_V, t + delay)
            elif policy in (BAND, ASC, ABL) and bi < len(band):
                b = band[bi]
                bi += 1
                st['band'] += 1
                if policy == ABL and b > s2.Ffin:
                    s2.Ffin = b
                if paid:
                    led.add(b, HONEST_V, t + delay)
            else:
                st['fallback'] += 1
                if paid:
                    k = t + delay + DF
                    fb_fin[k] = fb_fin.get(k, 0) + 1
    TE = TR + T2 + DF
    for t in range(TR + T2, TE):
        arrivals(t, elig)
    funded2 = led.funded_at(TE)
    H2 = R.horizon(funded2, GAP)
    return dict(zero=zero, req=st['req'], fresh=st['fresh'], band=st['band'], fallback=st['fallback'],
                dust=st['dust'], extra_escape=st['extra_escape'], first=st['first'],
                reuse=sum(1 for x in sigs if x > H2), stranded=sum(1 for x in funded2 if x > H2),
                attacks=st['attacks'])


def ckey(d, a, p):
    return '%s|%s|%s' % ('drained' if d else 'ordinary', a, p)


def monte_carlo():
    cells = {}
    for d in DR:
        for a in AT:
            for pol in POLICIES:
                agg = dict(histories=N_HIST, zero_hist=0, zero_reached_fresh=0, req=0, fresh=0, band=0,
                           fallback=0, dust=0, extra_escape=0, reuse=0, stranded=0, attacks=0)
                zd = []
                for i in range(N_HIST):
                    sd = SEED + i + (500000 if a == 'rollback' else 0) + (1000000 if d else 0)
                    h = history(sd, pol, d, a == 'rollback')
                    for k in ('req', 'fresh', 'band', 'fallback', 'dust', 'extra_escape', 'reuse', 'stranded',
                              'attacks'):
                        agg[k] += h[k]
                    if h['zero']:
                        agg['zero_hist'] += 1
                        if h['first'] is not None:
                            agg['zero_reached_fresh'] += 1
                            zd.append(h['first'])
                agg['served_fresh_fraction'] = round(agg['fresh'] / float(agg['req']), 4) if agg['req'] else 0.0
                agg['escape_only_fraction'] = (round((agg['band'] + agg['fallback']) / float(agg['req']), 4)
                                               if agg['req'] else 0.0)
                agg['zero_median_first_fresh_steps'] = statistics.median(zd) if zd else None
                cells[ckey(d, a, pol)] = agg
            log('  %s %s done' % ('drained' if d else 'ordinary', a))
    return cells


def main():
    log('economics')
    econ = economics()
    log('z3')
    z = z3_checks()
    f1z = F1.z3_lemmas()
    log('replays')
    rp = replays()
    log('monte carlo')
    mc = monte_carlo()

    def c(d, a, p):
        return mc[ckey(d, a, p)]

    def med_ok(a):
        mb = c(True, a, BAND)['zero_median_first_fresh_steps']
        mp = c(True, a, PAT)['zero_median_first_fresh_steps']
        return mb is not None and mp is not None and mb < mp

    at1 = [x for x in econ['panel'] if x['feerate'] == 1.0][0]
    ten = [x for x in econ['panel'] if x['feerate'] == 10.0][0]
    checks = {
        'f1_z3_reproduced': f1z == F1.Z3_EXPECTED,
        'z3_match': z == Z3_EXPECTED,
        'replay_literal_zero_blocked': all(v['literal_zero_balance_blocked'] for v in rp.values()),
        'replay_desc_opens_cap_covered': all(v['band']['desc']['opens'] == CAP and v['band']['desc']['covered']
                                             for v in rp.values()),
        'replay_asc_opens_one_covered': all(v['band']['asc']['opens'] == 1 and v['band']['asc']['covered']
                                            for v in rp.values()),
        'econ_breakeven_below_1': econ['breakeven_sat_per_vB'] < 1.0,
        'econ_stranded_at_1_sat_vB': at1['stranded'],
        'mc_zero_balance_present': sum(c(True, a, LIT)['zero_hist'] for a in AT) >= 100,
        'mc_literal_zero_never_fresh': all(c(d, a, LIT)['zero_reached_fresh'] == 0 for d in DR for a in AT),
        'mc_band_zero_reaches_fresh': all(c(d, a, BAND)['zero_reached_fresh'] >= 0.9 * c(d, a, BAND)['zero_hist']
                                          for d in DR for a in AT),
        'mc_band_faster_than_patched': all(med_ok(a) for a in AT),
        'mc_band_no_dust': all(c(d, a, BAND)['dust'] == 0 for d in DR for a in AT),
        'mc_rt8111_one_dust_per_funded_restore': all(c(d, a, LIT)['dust'] == N_HIST - c(d, a, LIT)['zero_hist']
                                                     for d in DR for a in AT),
        'mc_safe_zero_reuse_strand': all(c(d, a, p)['reuse'] == 0 and c(d, a, p)['stranded'] == 0
                                         for d in DR for a in AT for p in (LIT, PAT, BAND, ASC)),
        'mc_ablation_ffin_on_handout_breaks': sum(c(d, a, ABL)['reuse'] + c(d, a, ABL)['stranded']
                                                  for d in DR for a in AT) > 0,
        'mc_descending_beats_ascending': (sum(c(True, a, BAND)['fresh'] for a in AT)
                                          > sum(c(True, a, ASC)['fresh'] for a in AT)),
    }
    ok = all(checks.values())
    lit_zero = sum(c(True, a, LIT)['zero_hist'] for a in AT)
    lit_blocked = sum(c(True, a, LIT)['zero_hist'] - c(True, a, LIT)['zero_reached_fresh'] for a in AT)
    band_zero = sum(c(True, a, BAND)['zero_hist'] for a in AT)
    band_reach = sum(c(True, a, BAND)['zero_reached_fresh'] for a in AT)
    abl = sum(c(d, a, ABL)['reuse'] + c(d, a, ABL)['stranded'] for d in DR for a in AT)
    desc = sum(c(True, a, BAND)['fresh'] for a in AT)
    asc = sum(c(True, a, ASC)['fresh'] for a in AT)
    verdict = ('VETO stays (R811-F1 open). Red-Team 0413-R8111-F2 withdraws its own RT-R8.11.1 dust bootstrap. '
               'F2a: zero-balance restores under literal RT-R8.11.1 open no one-time key (%d/%d drained histories '
               'blocked); R8.11.2 band receiving reaches fresh issuance in %d/%d, median %s steps vs %s for a patched '
               'dust bootstrap (honest drained). F2b: the 330-sat epoch-H output costs %.2f vB to reclaim through the '
               'escape leaf, break-even %.4f sat/vB; at 10 sat/vB each restore loses %.0f sat and leaves one dead UTXO; '
               'R8.11.2 creates %d dust outputs. Reuse/strand 0 for literal, patched, R8.11.2 and ascending; ablation '
               'F_fin-on-handout reuse+strand %d. Drained fresh keys: descending band %d vs ascending %d.') % (
        lit_blocked, lit_zero, band_reach, band_zero,
        c(True, 'honest', BAND)['zero_median_first_fresh_steps'], c(True, 'honest', PAT)['zero_median_first_fresh_steps'],
        econ['escape_vB'], econ['breakeven_sat_per_vB'], ten['loss_if_abandoned_sat'],
        sum(c(d, a, BAND)['dust'] for d in DR for a in AT), abl, desc, asc)
    out = {
        'finding': '0413-R8111-F2 zero-balance restore and dust bootstrap in RT-R8.11.1',
        'status': 'PASS' if ok else 'FAIL',
        'checks': checks,
        'economics': econ,
        'z3': z,
        'z3_expected': Z3_EXPECTED,
        'f1_z3_reproduced': f1z,
        'replays': rp,
        'monte_carlo': mc,
        'r8112': {'rule_a': 'F_fin counts every finalized receipt >= 330 sat on any epoch <= H',
                  'rule_b': 'until issuance resumes, receive and change outputs use unused band epochs (L,H] '
                            'in descending order H, H-1, ..., L+1; escape-only; first finalized receipt opens '
                            'up to b+1024',
                  'rule_c': 'a funded restore may send its swept balance (never a separate dust output) to epoch H',
                  'extra_outputs_per_restore': 0, 'consensus_bytes': 0, 'finality_blocks': 100},
        'scope': 'Abstract signer/restore model reusing R8.11 Signer811/horizon and the R811-F1 ledger unmodified; '
                 'finality DF=12 steps; drained cells model an owner who emptied the wallet before device loss; '
                 'rollback attacker pays dust and reorgs it out before finality. Fee economics use Turn 1437 '
                 'escape weight plus the R8.11d salt (7,963 WU). Reorgs deeper than finality are out of scope.',
        'verdict': verdict,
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

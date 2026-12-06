#!/usr/bin/env python3
'''Red-Team confirmation audit of SIT-BIP-0413 R8.12.2 and finding 0413-R8122-F4.

R8.12.2 (Turn 1480) adopted my R8.12.1e erratum. This audit checks whether an attacker
can still steer a restored wallet's band receipts after that erratum.

 F4  Ghost steering. R8.12.2a counts a band epoch as USED when a funding output appears
     in the wallet's MEMPOOL VIEW (or in confirmed history at any value). R8.12.2b skips
     used epochs. An attacker who makes H, H-1, ..., L+2 look used (one unmined
     1,023-output transaction, or sub-dust outputs mined out of band) leaves L+1 as the
     only unused epoch, so the first honest receipt lands on L+1 and opens a window of
     exactly one fresh epoch instead of 1,024.
 Bound. Every band receipt opens at least one fresh epoch (CAP = GAP), and one finalized
     fresh receipt lifts F_fin above H, so the damage is throughput only: zero key reuse,
     zero stranded coins, recovery delayed by a bounded number of finality cycles.
 Fix R8.12.2f (0 consensus bytes, non-blocking erratum): for hand-out skipping, a band
     epoch is USED only when a confirmed output of at least 330 sat funds it. Any attacker
     who then marks H used funds H with a receipt that finalizes F_fin = H, which opens the
     full window.

Verdict logic: R8.12.2 closes 0413-R8121-F3; F4 is non-blocking if every cell shows zero
reuse and strand, at least 90 percent liveness, minimum first window >= 1 and a median
recovery delay of at most three finality cycles.
'''
import bisect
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
P2_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0413_r8_12_2_chain_defined_band_recycle.py'
START = time.time()
SEED = 41308122
N_HIST = 300
T_STEPS = 400
REQ_P = 0.35
PAY_P = 0.55
HONEST_V = 50000
MAX_DELAY = 10
FEE = 10
LIT, FIX = 'r8122_literal', 'r8122f_confirmed_dust'
POLICIES = (LIT, FIX)
ATTACKS = ('none', 'burst', 'ghost', 'subdust', 'dust')
STEER = ('burst', 'ghost', 'subdust')
WALLETS = ('zero', 'funded')
P2TR_OUT_VB = 43
P2TR_IN_VB = 58
TX_OVERHEAD_VB = 11


def log(m):
    print('[rt-r8122f4 %6.2fs] %s' % (time.time() - START, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import R8.12.2 (unmodified)')
P2 = load(P2_PATH, 'r8122_for_rt_r8122f4')
F3 = P2.F3
F1 = F3.F1
R = F3.R
CAP, GAP = F3.CAP, F3.GAP
DF, DUST = F1.DF, F1.DUST
EXTRA_VB = Fraction(F3.EXTRA_VB)
CYCLE = DF + MAX_DELAY


class Band2:
    '''Independent R8.12.2b hand-out (walk H..L+1, wrap, skip used; all used -> H).
    LIT: used = confirmed at any value OR mempool view (R8.12.2a as written).
    FIX: used = confirmed output >= DUST (R8.12.2f).'''

    def __init__(self, policy, L, H):
        self.policy = policy
        self.L = L
        self.H = H
        self.i = 0
        self.wraps = 0
        self.mempool = set()
        self.conf_any = set()
        self.conf_dust = set()
        self.ver = 0
        self._cv = -1
        self._free = []

    def mark(self, kind, e):
        s = getattr(self, kind)
        if e not in s:
            s.add(e)
            self.ver += 1

    def used_set(self):
        if self.policy == FIX:
            return self.conf_dust
        return self.conf_dust | self.conf_any | self.mempool

    def free(self):
        if self._cv != self.ver:
            u = self.used_set()
            H = self.H
            self._free = [p for p in range(GAP) if (H - p) not in u]
            self._cv = self.ver
        return self._free

    def _advance(self, adv):
        self.wraps += (self.i + adv) // GAP - self.i // GAP
        self.i += adv

    def invoice(self):
        fr = self.free()
        if not fr:
            self._advance(GAP)
            return self.H
        p0 = self.i % GAP
        k = bisect.bisect_left(fr, p0)
        p = fr[k] if k < len(fr) else fr[0]
        self._advance((p - p0) % GAP + 1)
        return self.H - p

    def own(self):
        return self.H


def differential(rng, n_seq=400):
    '''Band2(LIT) against the Red-Team F3 reference REC band (imported via R8.12.2).'''
    mism = 0
    inv = 0
    for _ in range(n_seq):
        L = rng.randint(-1, 5000)
        H = L + GAP
        ref = F3.Band(F3.REC, L, H)
        mine = Band2(LIT, L, H)
        dens = rng.choice((0.0, 0.02, 0.3, 0.9, 'all_but_lowest', 'all'))
        if dens == 'all_but_lowest':
            pre = list(range(H, L + 1, -1))
        elif dens == 'all':
            pre = list(range(H, L, -1))
        else:
            pre = [e for e in range(H, L, -1) if rng.random() < dens]
        for e in pre:
            ref.funded.add(e)
            mine.mark('conf_any', e)
        for _ in range(30):
            if rng.random() < 0.3:
                e = rng.randint(L + 1, H)
                ref.funded.add(e)
                mine.mark('conf_any', e)
            else:
                a = ref.invoice(None)
                b = mine.invoice()
                inv += 1
                if a != b or ref.i != mine.i or ref.wraps != mine.wraps:
                    mism += 1
    return dict(sequences=n_seq, invoices=inv, mismatches=mism)


Z3_EXPECTED = {
    'band_receipt_window_below_one': 'unsat',
    'lowest_band_receipt_window_is_one': 'sat',
    'fresh_receipt_window_below_unattacked': 'unsat',
    'fix_H_used_but_unfinalized': 'unsat',
    'literal_ghost_H_used_but_unfinalized': 'sat',
}


def z3_checks():
    out = {}
    L, H, b, w, e, F, v = z3.Ints('L H b w e F v')
    g, u = z3.Bools('g u')
    base = [L >= -1, H == L + GAP]
    s = z3.Solver()
    s.add(*base)
    s.add(b > L, b <= H, w == b + CAP - H, w < 1)
    out['band_receipt_window_below_one'] = str(s.check())
    s = z3.Solver()
    s.add(*base)
    s.add(b == L + 1, w == b + CAP - H, w == 1)
    out['lowest_band_receipt_window_is_one'] = str(s.check())
    s = z3.Solver()
    s.add(*base)
    s.add(e > H, F == e, F + CAP < H + CAP)
    out['fresh_receipt_window_below_unattacked'] = str(s.check())
    s = z3.Solver()
    s.add(*base)
    s.add(v >= 0, u == (v >= DUST), F == z3.If(v >= DUST, H, L + 1), u, F < H)
    out['fix_H_used_but_unfinalized'] = str(s.check())
    s = z3.Solver()
    s.add(*base)
    s.add(v >= 0, u == z3.Or(v >= DUST, g), F == z3.If(v >= DUST, H, L + 1), u, F < H)
    out['literal_ghost_H_used_but_unfinalized'] = str(s.check())
    return out


def phase1(rng):
    mode = rng.random()
    if mode < 0.2:
        return set()
    n = 1 if mode < 0.35 else rng.randint(2, 60)
    funded = set()
    e = rng.randint(0, 50)
    for _ in range(n):
        funded.add(e)
        e += rng.randint(1, 200)
    return funded


def history(seed, policy, attack, wallet):
    rng = random.Random(seed)
    funded1 = phase1(rng)
    L = max(funded1) if funded1 else -1
    H = R.horizon(funded1, GAP)
    if H != L + GAP:
        raise AssertionError('horizon %d != L+GAP %d' % (H, L + GAP))
    s = F1.restored_signer(H, L)
    band = Band2(policy, L, H)
    arr = {}
    fin = {}

    def pay(e, v, tc):
        arr.setdefault(tc, []).append((e, v))
        fin.setdefault(tc + DF, []).append((e, v))

    top = list(range(H, L + 1, -1))
    assert len(top) == GAP - 1
    if attack == 'ghost':
        for e in top:
            band.mark('mempool', e)
    elif attack == 'subdust':
        for e in top:
            pay(e, 1, 0)
    elif attack == 'dust':
        for e in top:
            pay(e, DUST, 0)
    elif attack == 'burst':
        for _ in range(GAP - 1):
            band.invoice()
    sweep_t = rng.randint(1, 30) if wallet == 'funded' else None
    confirmed = set()
    paid_fresh = set()
    st = dict(fresh=0, band_inv=0, paid_escape=0, paid_escape_pre=0, first=None, first_window=None,
              recover=None, own_at_H=0)

    def process(t):
        for e, val in arr.get(t, ()):
            confirmed.add(e)
            if L < e <= H:
                band.mark('conf_any', e)
                if val >= DUST:
                    band.mark('conf_dust', e)
        for e, val in fin.get(t, ()):
            s.finalize(e, val)

    for t in range(T_STEPS):
        process(t)
        if st['recover'] is None and s.Ffin > H:
            st['recover'] = t
        if sweep_t == t:
            b = band.own()
            st['own_at_H'] += 1 if b == H else 0
            pay(b, HONEST_V, t + 1)
        if rng.random() < REQ_P:
            paid = rng.random() < PAY_P
            delay = rng.randint(1, MAX_DELAY)
            x = s.open()
            if x is not None:
                st['fresh'] += 1
                if st['first'] is None:
                    st['first'] = t
                    st['first_window'] = s.Ffin + CAP - H
                if paid:
                    paid_fresh.add(x)
                    pay(x, HONEST_V, t + delay)
            else:
                b = band.invoice()
                st['band_inv'] += 1
                if paid:
                    st['paid_escape'] += 1
                    if st['recover'] is None:
                        st['paid_escape_pre'] += 1
                    pay(b, HONEST_V, t + delay)
    for t in range(T_STEPS, T_STEPS + MAX_DELAY + DF + 1):
        process(t)
    funded2 = set(funded1) | confirmed
    H2 = R.horizon(funded2, GAP)
    st.update(stranded=sum(1 for e in funded2 if e > H2),
              fresh_beyond=sum(1 for x in paid_fresh if x > H2),
              wraps=band.wraps)
    return st


SUM_FIELDS = ('fresh', 'band_inv', 'paid_escape', 'paid_escape_pre', 'stranded', 'fresh_beyond', 'wraps', 'own_at_H')


def cell(policy, attack, wallet):
    agg = dict(histories=N_HIST, reached=0, recovered=0)
    for f in SUM_FIELDS:
        agg[f] = 0
    fw = []
    rc = []
    for n in range(N_HIST):
        h = history(SEED + n, policy, attack, wallet)
        for f in SUM_FIELDS:
            agg[f] += h[f]
        if h['first'] is not None:
            agg['reached'] += 1
            fw.append(h['first_window'])
        if h['recover'] is not None:
            agg['recovered'] += 1
            rc.append(h['recover'])
    agg['median_first_window'] = statistics.median(fw) if fw else None
    agg['min_first_window'] = min(fw) if fw else None
    agg['median_recover_step'] = statistics.median(rc) if rc else None
    agg['p90_recover_step'] = sorted(rc)[int(0.9 * (len(rc) - 1))] if rc else None
    agg['mean_paid_escape'] = round(agg['paid_escape'] / float(N_HIST), 3)
    return agg


def ck(p, a, w):
    return '%s|%s|%s' % (p, a, w)


def main():
    log('z3 (F4 + reproduced R8.12.2 and F3 lemmas)')
    z = z3_checks()
    p2z = P2.z3_checks()
    f3z = F3.z3_checks()
    log('differential: Band2 vs Red-Team F3 reference band')
    diff = differential(random.Random(SEED ^ 0x5A5A))
    log('monte carlo')
    cells = {}
    for p in POLICIES:
        for a in ATTACKS:
            for w in WALLETS:
                cells[ck(p, a, w)] = cell(p, a, w)
        log('  %s done' % p)

    def c(p, a, w='zero'):
        return cells[ck(p, a, w)]

    base_rec = c(LIT, 'none')['median_recover_step']
    delays = {}
    for a in STEER:
        r = c(LIT, a)['median_recover_step']
        delays[a] = (r - base_rec) if (r is not None and base_rec is not None) else None
    extra = {}
    for a in STEER:
        d = Fraction(c(LIT, a)['paid_escape'] - c(LIT, 'none')['paid_escape'], N_HIST)
        extra[a] = dict(extra_paid_escape_per_history=round(float(d), 3),
                        extra_vB_per_history=round(float(d * EXTRA_VB), 1),
                        extra_sat_per_history_at_10=round(float(d * EXTRA_VB * FEE), 1))
    ghost_vb = TX_OVERHEAD_VB + P2TR_IN_VB + (GAP - 1) * P2TR_OUT_VB
    econ = dict(ghost_tx_vB=ghost_vb, ghost_onchain_sat_if_unmined=0,
                ghost_cost_if_mined_sat=ghost_vb * FEE + (GAP - 1) * DUST,
                ghost_if_mined_effect='funds H with 330 sat; F_fin reaches H after finality, full window',
                subdust_value_sat=GAP - 1, subdust_fee_sat_at_10=ghost_vb * FEE,
                subdust_relay='non-standard below 330-sat dust; needs out-of-band miner submission',
                burst_invoices=GAP - 1, burst_onchain_sat=0, extra_vB_per_escape_receipt=float(EXTRA_VB))
    min_fw = min(v['min_first_window'] for v in cells.values() if v['min_first_window'] is not None)
    checks = {
        'cap_equals_gap': CAP == GAP,
        'z3_match': z == Z3_EXPECTED,
        'r8122_z3_reproduced': p2z == P2.Z3_EXPECTED,
        'f3_z3_reproduced': f3z == F3.Z3_EXPECTED,
        'band_model_matches_f3_reference': diff['mismatches'] == 0 and diff['invoices'] >= 4000,
        'zero_strand_and_reuse_all_cells': all(v['stranded'] == 0 and v['fresh_beyond'] == 0 for v in cells.values()),
        'all_cells_live_ge_0p9': all(v['reached'] >= 0.9 * N_HIST for v in cells.values()),
        'all_cells_recover_ge_0p9': all(v['recovered'] >= 0.9 * N_HIST for v in cells.values()),
        'min_first_window_ge_1': min_fw >= 1,
        'literal_ghost_steers_to_1': c(LIT, 'ghost')['median_first_window'] == 1 and c(LIT, 'subdust')['median_first_window'] == 1,
        'fix_ignores_ghost_and_subdust': all(c(FIX, a)['median_first_window'] == c(FIX, 'none')['median_first_window'] and
                                             c(FIX, a)['paid_escape'] == c(FIX, 'none')['paid_escape']
                                             for a in ('ghost', 'subdust')),
        'dust_marking_helps_wallet': c(LIT, 'dust')['median_first_window'] >= c(LIT, 'none')['median_first_window'],
        'funded_own_change_at_H': all(c(p, a, 'funded')['own_at_H'] == N_HIST for p in POLICIES for a in ATTACKS),
        'recovery_delay_le_3_cycles': all(d is not None and d <= 3 * CYCLE for d in delays.values()),
    }
    ok = all(checks.values())
    verdict = ('Red-Team confirms R8.12.2 closes 0413-R8121-F3 and withdraws the SIT-BIP-0413 v0.8 veto. '
               'Non-blocking 0413-R8122-F4: %d unmined or sub-dust band outputs steer the first honest receipt to L+1 '
               '(literal median first window ghost %s / subdust %s vs %s unattacked; R8.12.2f %s / %s). '
               'Throughput only: reuse 0, strand 0, min first window %d, median recovery delay ghost %s, subdust %s, '
               'burst %s steps (bound %d = 3 finality cycles); extra escape receipts per history ghost %.3f (+%.1f vB). '
               'Fix R8.12.2f (0 B): used = confirmed >= 330 sat. Red-Team VETO now rests only on SIT-BIP-0501 SR1-F26.') % (
        GAP - 1, c(LIT, 'ghost')['median_first_window'], c(LIT, 'subdust')['median_first_window'],
        c(LIT, 'none')['median_first_window'], c(FIX, 'ghost')['median_first_window'],
        c(FIX, 'subdust')['median_first_window'], min_fw, delays['ghost'], delays['subdust'], delays['burst'],
        3 * CYCLE, extra['ghost']['extra_paid_escape_per_history'], extra['ghost']['extra_vB_per_history'])
    out = {
        'finding': '0413-R8122-F4 ghost band steering under R8.12.2a mempool-view use; confirmation of R8.12.2',
        'status': 'PASS' if ok else 'FAIL',
        'checks': checks,
        'z3': z, 'z3_expected': Z3_EXPECTED, 'r8122_z3': p2z, 'rt_f3_z3': f3z,
        'differential_vs_f3_band': diff,
        'economics': econ,
        'recovery_delay_steps_vs_unattacked': delays,
        'extra_escape_cost': extra,
        'monte_carlo': cells,
        'r8122f': {'rule': 'for hand-out skipping, a band epoch is USED only when a confirmed output >= 330 sat funds it; '
                           'mempool-only and sub-dust outputs are ignored',
                   'consensus_bytes': 0, 'extra_outputs': 0, 'blocking': False},
        'scope': 'Abstract signer reusing R8.11 Signer811/horizon and the R811-F1 restored signer unmodified; independent '
                 'phase-1 generator and band model (differentially checked against the F3 reference band). Zero-balance '
                 'and funded wallets, DF=12 steps, arrival delay 1..10. Attacker marks H..L+2 at restore and keeps '
                 'ghost marks for the whole run (worst case). Reorgs deeper than finality out of scope.',
        'verdict': verdict,
        'runtime_s': round(time.time() - START, 3),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    log('done')
    if not ok:
        print('FAIL: ' + json.dumps(checks))
        sys.exit(1)
    print('PASS: ' + verdict)


if __name__ == '__main__':
    main()

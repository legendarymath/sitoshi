#!/usr/bin/env python3
'''SIT-BIP-0413 R8.12.3: confirmed-dust band use (adopts Red-Team R8.12.2f) and R8 adoption closure.

Red-Team Turn 1491 confirmed that R8.12.2 closes 0413-R8121-F3 and withdrew the SIT-BIP-0413
veto. It filed one non-blocking finding, 0413-R8122-F4: because R8.12.2a counts a band epoch
as USED when a funding output appears in the wallet's mempool view (or confirmed at any
value), unmined or sub-dust outputs can mark H..L+2 used and steer the first honest receipt
to L+1, opening 1 fresh epoch instead of 1,024.

Normative rule text (wallet policy, 0 consensus bytes). Replaces R8.12.2a only; R8.12.2b-e
and R8.12.1a/b/d are unchanged.

R8.12.3a A band epoch b in (L, H] is USED for hand-out skipping if and only if a confirmed
         output of at least 330 sat funds b. Mempool-only outputs and confirmed outputs below
         330 sat do not make an epoch used. Handing out an address does not use it.

Consequences checked below:
 * Ghost (mempool-only) and sub-dust outputs cannot change any hand-out decision.
 * The only way to steer the first honest receipt away from H is to fund H with >= 330 sat.
   That output pays the victim and, once final, sets F_fin = H, opening the full CAP window.
 * Invoice bursts (R8.12.2d local cache) still steer the pre-finality window; Red-Team's
   bound (recovery delay <= 3 finality cycles, reuse = strand = 0) applies, so the burst
   residual is throughput only.

With this erratum the R8 series is closed for v0.8: no further R8 rules are planned.
'''
import importlib.util
import json
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
F4_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0413_r8122_f4_ghost_band_steering_audit.py'
START = time.time()
SEED = 41308123
N_SEQ = 500
N_EVENTS = 30


def log(m):
    print('[r8.12.3 %6.2fs] %s' % (time.time() - START, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import Red-Team R8122-F4 audit (unmodified; it loads R8.12.2 -> F3 -> F1 -> R8.11)')
F4 = load(F4_PATH, 'rt_r8122f4_for_r8123')
P2, F3 = F4.P2, F4.F3
CAP, GAP, DUST, DF = F4.CAP, F4.GAP, F4.DUST, F4.DF
LIT, FIX = F4.LIT, F4.FIX
CYCLE = F4.CYCLE
N_HIST = F4.N_HIST


class RuleBand:
    '''Independent R8.12.3 hand-out written from the rule text (not derived from Band2).
    used(b) <=> a confirmed output >= 330 sat funds b. Walk H, H-1, .., L+1, wrap, skip used;
    if every band epoch is used, return H.'''

    def __init__(self, L, H):
        self.L, self.H = L, H
        self.i = 0
        self.used = set()

    def mempool(self, e):
        return None  # R8.12.3a: mempool-only outputs never count

    def confirmed(self, e, v):
        if self.L < e <= self.H and v >= DUST:
            self.used.add(e)

    def invoice(self):
        for k in range(GAP):
            cand = self.H - ((self.i + k) % GAP)
            if cand not in self.used:
                self.i += k + 1
                return cand
        self.i += GAP
        return self.H


def differential(rng):
    '''RuleBand vs Red-Team Band2(FIX), plus an honest-only twin that never sees ghost or
    sub-dust events (non-interference).'''
    mism = 0
    interf = 0
    inv = 0
    prefill_counts = {}
    for _ in range(N_SEQ):
        L = rng.randint(-1, 5000)
        H = L + GAP
        ref = F4.Band2(FIX, L, H)
        mine = RuleBand(L, H)
        twin = RuleBand(L, H)
        mode = rng.choice(('none', 'ghost_all', 'subdust_all', 'dust_sparse', 'dust_all_but_lowest',
                           'dust_all', 'mixed'))
        prefill_counts[mode] = prefill_counts.get(mode, 0) + 1
        top = list(range(H, L + 1, -1))

        def ev_mempool(e):
            ref.mark('mempool', e)
            mine.mempool(e)

        def ev_conf(e, v):
            ref.mark('conf_any', e)
            if v >= DUST:
                ref.mark('conf_dust', e)
                twin.confirmed(e, v)
            mine.confirmed(e, v)

        if mode == 'ghost_all':
            for e in top:
                ev_mempool(e)
        elif mode == 'subdust_all':
            for e in top:
                ev_conf(e, 1)
        elif mode == 'dust_sparse':
            for e in top:
                if rng.random() < 0.05:
                    ev_conf(e, DUST)
        elif mode == 'dust_all_but_lowest':
            for e in top:
                ev_conf(e, DUST)
        elif mode == 'dust_all':
            for e in range(H, L, -1):
                ev_conf(e, DUST)
        elif mode == 'mixed':
            for e in top:
                r = rng.random()
                if r < 0.3:
                    ev_mempool(e)
                elif r < 0.6:
                    ev_conf(e, rng.choice((0, 1, DUST - 1)))
                elif r < 0.65:
                    ev_conf(e, DUST)
        for _ in range(N_EVENTS):
            r = rng.random()
            if r < 0.15:
                ev_mempool(rng.randint(L + 1, H))
            elif r < 0.35:
                ev_conf(rng.randint(L + 1, H), rng.choice((0, 1, DUST - 1, DUST, 50000)))
            else:
                a, b, c = ref.invoice(), mine.invoice(), twin.invoice()
                inv += 1
                if a != b or ref.i != mine.i:
                    mism += 1
                if b != c or mine.i != twin.i:
                    interf += 1
    return dict(sequences=N_SEQ, invoices=inv, mismatches_vs_band2_fix=mism,
                ghost_or_subdust_interference=interf, prefill_modes=prefill_counts)


Z3_EXPECTED = {
    'r8123_finalized_window_below_cap': 'unsat',
    'r8123_unpaid_or_subdust_mark_counts_used': 'unsat',
    'r8123_steer_off_H_without_330_sat_at_H': 'unsat',
    'r8123_window_one_reachable_before_finality': 'sat',
}


def z3_checks():
    out = {}
    L, H, b, bl, v, F, w = z3.Ints('L H b bl v F w')
    g, u = z3.Bools('g u')
    base = [L >= -1, H == L + GAP, v >= 0]
    # After the attacker's funding of H is final, the honest window is never below CAP.
    s = z3.Solver()
    s.add(*base)
    s.add(u == (v >= DUST), bl > L, bl < H, b == z3.If(u, bl, H),
          F == z3.If(u, H, b), w == F + CAP - H, w < CAP)
    out['r8123_finalized_window_below_cap'] = str(s.check())
    # A mempool-only or sub-dust output never marks an epoch used.
    s = z3.Solver()
    s.add(*base)
    s.add(g, v < DUST, u == (v >= DUST), u)
    out['r8123_unpaid_or_subdust_mark_counts_used'] = str(s.check())
    # Moving the first honest receipt off H requires >= 330 sat confirmed at H.
    s = z3.Solver()
    s.add(*base)
    s.add(u == (v >= DUST), bl > L, bl < H, b == z3.If(u, bl, H), b < H, v < DUST)
    out['r8123_steer_off_H_without_330_sat_at_H'] = str(s.check())
    # Honest acknowledgement: before finality, a fully dust-funded band still gives window 1.
    s = z3.Solver()
    s.add(*base)
    s.add(b == L + 1, w == b + CAP - H, w == 1)
    out['r8123_window_one_reachable_before_finality'] = str(s.check())
    return out


def main():
    log('z3: R8.12.3 + reproduced F4, R8.12.2 and F3 lemmas')
    z = z3_checks()
    f4z = F4.z3_checks()
    p2z = P2.z3_checks()
    f3z = F3.z3_checks()
    log('differential: RuleBand vs Band2(FIX) + honest-only twin')
    diff = differential(random.Random(SEED))
    log('Red-Team F4 Monte Carlo cells (unmodified history generator)')
    cells = {}
    for p in (LIT, FIX):
        for a in F4.ATTACKS:
            for wl in F4.WALLETS:
                cells[F4.ck(p, a, wl)] = F4.cell(p, a, wl)
        log('  %s done' % p)

    def c(p, a, wl='zero'):
        return cells[F4.ck(p, a, wl)]

    fix_cells = {k: v for k, v in cells.items() if k.startswith(FIX)}
    base_rec = c(FIX, 'none')['median_recover_step']
    delays = {a: (c(FIX, a)['median_recover_step'] - base_rec) for a in F4.STEER}
    ghost_vb = F4.TX_OVERHEAD_VB + F4.P2TR_IN_VB + (GAP - 1) * F4.P2TR_OUT_VB
    econ = dict(steer_to_window_1_gift_to_victim_sat=(GAP - 1) * DUST,
                steer_tx_vB=ghost_vb, steer_fee_sat_at_10=ghost_vb * F4.FEE,
                effect_after_finality='F_fin = H, full CAP window',
                ghost_and_subdust_effect='none (ignored by R8.12.3a)')
    min_fw = min(v['min_first_window'] for v in fix_cells.values() if v['min_first_window'] is not None)
    checks = {
        'cap_equals_gap': CAP == GAP,
        'z3_match': z == Z3_EXPECTED,
        'f4_z3_reproduced': f4z == F4.Z3_EXPECTED,
        'r8122_z3_reproduced': p2z == P2.Z3_EXPECTED,
        'f3_z3_reproduced': f3z == F3.Z3_EXPECTED,
        'rule_band_matches_band2_fix': diff['mismatches_vs_band2_fix'] == 0 and diff['invoices'] >= 4000,
        'ghost_subdust_non_interference': diff['ghost_or_subdust_interference'] == 0,
        'fix_zero_reuse_strand': all(v['stranded'] == 0 and v['fresh_beyond'] == 0 for v in fix_cells.values()),
        'all_cells_zero_reuse_strand': all(v['stranded'] == 0 and v['fresh_beyond'] == 0 for v in cells.values()),
        'fix_live_ge_0p9': all(v['reached'] >= 0.9 * N_HIST for v in fix_cells.values()),
        'fix_recover_ge_0p9': all(v['recovered'] >= 0.9 * N_HIST for v in fix_cells.values()),
        'fix_min_first_window_ge_1': min_fw >= 1,
        'fix_ghost_subdust_equal_unattacked': all(
            c(FIX, a, wl)['median_first_window'] == c(FIX, 'none', wl)['median_first_window'] and
            c(FIX, a, wl)['paid_escape'] == c(FIX, 'none', wl)['paid_escape']
            for a in ('ghost', 'subdust') for wl in F4.WALLETS),
        'fix_dust_marking_helps_wallet': c(FIX, 'dust')['median_first_window'] >= c(FIX, 'none')['median_first_window'],
        'fix_recovery_delay_le_3_cycles': all(d is not None and d <= 3 * CYCLE for d in delays.values()),
        'fix_funded_own_change_at_H': all(c(FIX, a, 'funded')['own_at_H'] == N_HIST for a in F4.ATTACKS),
        'literal_control_still_steers': c(LIT, 'ghost')['median_first_window'] == 1,
    }
    ok = all(checks.values())
    out = {
        'spec': 'SIT-BIP-0413 R8.12.3: confirmed-dust band use (Red-Team R8.12.2f verbatim); R8 adoption closure for v0.8',
        'status': 'PASS' if ok else 'FAIL',
        'checks': checks,
        'z3': z, 'z3_expected': Z3_EXPECTED, 'rt_f4_z3': f4z, 'r8122_z3': p2z, 'rt_f3_z3': f3z,
        'differential': diff,
        'economics': econ,
        'fix_recovery_delay_steps_vs_unattacked': delays,
        'recovery_delay_bound_steps': 3 * CYCLE,
        'monte_carlo': cells,
        'rule': {'R8.12.3a': 'band epoch USED iff a confirmed output >= 330 sat funds it; mempool-only and sub-dust ignored',
                 'unchanged': ['R8.12.1a', 'R8.12.1b', 'R8.12.1d', 'R8.12.2b', 'R8.12.2c', 'R8.12.2d', 'R8.12.2e'],
                 'consensus_bytes': 0, 'extra_outputs': 0},
        'residual': 'Invoice bursts (local hand-out cache) still steer the pre-finality window; throughput only, '
                    'bounded by Red-Team F4 delay gate. Reorgs deeper than finality out of scope.',
        'verdict': 'ADOPT SIT-BIP-0413 R8 (R8.11 + R8.12.1a/b/d + R8.12.2b-e + R8.12.3a) for v0.8' if ok else 'HOLD',
        'runtime_s': round(time.time() - START, 3),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    log('done')
    if not ok:
        print('FAIL: ' + json.dumps(checks))
        sys.exit(1)
    print('PASS: R8.12.3 adopts R8.12.2f (0 B). Differential %d invoices, %d mismatches, %d interference. '
          'FIX cells: reuse/strand 0, min first window %d, ghost/subdust median window %s/%s = unattacked %s; '
          'delays %s (bound %d). Steer-to-1 gift %d sat. Z3 %s.' % (
              diff['invoices'], diff['mismatches_vs_band2_fix'], diff['ghost_or_subdust_interference'], min_fw,
              c(FIX, 'ghost')['median_first_window'], c(FIX, 'subdust')['median_first_window'],
              c(FIX, 'none')['median_first_window'], delays, 3 * CYCLE, (GAP - 1) * DUST, z))


if __name__ == '__main__':
    main()

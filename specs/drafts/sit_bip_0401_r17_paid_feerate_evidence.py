#!/usr/bin/env python3
'''SIT-BIP-0401 R17 -- paid-feerate non-inclusion evidence and trimmed canary guidance.

Resolves Red-Team R17 (Turn 190): R15.1 derived the canary feerate f_c from a
99th-percentile block minimum that a 1% miner can pin at the 1,000 sat/vB clamp.

Rule text (replaces R15.1/R15.2; the R16 depth table is unchanged):
 R17.1 Evidence. Block B is non-inclusion evidence against canary c iff c was
       relayed before B (R13 relay record), c and t have no unconfirmed
       ancestors, B omits c, and B contains a transaction t with
          fee(t)/vsize(t) < fee(c)/vsize(c)   (strict, exact rationals)
          vsize(t) >= vsize(c).
       The threshold is the feerate c actually paid; no published quantity enters.
 R17.2 Guidance. g = clamp(4 * m_(r), 2, 1000) sat/vB, where m_(r) is the r-th
       smallest block minimum feerate of the previous 144 blocks, r = 144 - T,
       and T is the least t with P[Bin(144, 0.10) > t] <= 1e-6. Guidance is
       advisory: a sponsor may pay any feerate and R17.1 stays sound.
 R17.3 Count. n_eval = inclusions + evidence omissions in the 2016-block period.
       Omissions without evidence are excluded. k_eff = ceil(k * 2016 / n_eval)
       indexes the R16 table. If n_eval < 1008 the release publishes Z = 144.
'''
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np

SRC = Path(__file__).resolve()
CANARY_VB = 141
PERIOD = 2016
WINDOW = 144
A_MAX = Fraction(1, 10)
EPS = Fraction(1, 10 ** 6)
LO, HI = 2.0, 1000.0
MULT = 4.0
N_EVAL_MIN = 1008
TURN190_TRIMS = {'a=0.05,n=144': 22, 'a=0.1,n=144': 34,
                 'a=0.05,n=2016': 150, 'a=0.1,n=2016': 268}


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def clamp(x):
    return min(max(x, LO), HI)


def replay_turn190():
    base = [1.0] * 142 + [250.0] * 2
    nearest_rank = math.ceil(0.99 * WINDOW)
    nearest = clamp(MULT * sorted(base)[nearest_rank - 1])
    linear = clamp(MULT * float(np.quantile(np.array(base), 0.99)))
    three = [1.0] * 141 + [250.0] * 3
    linear3 = clamp(MULT * float(np.quantile(np.array(three), 0.99)))
    sponsor_quiet = clamp(MULT * 1.0) * CANARY_VB * PERIOD / 1e8
    require(nearest == 1000.0, 'nearest-rank replay')
    require(abs(linear - 571.72) < 1e-6, 'linear replay %r' % linear)
    require(linear3 == 1000.0, '3-pin linear replay')
    require(abs(sponsor_quiet - 0.01137) < 1e-5, 'quiet sponsor replay')
    return {'two_pins_nearest': nearest, 'two_pins_linear': round(linear, 6),
            'three_pins_linear': linear3, 'quiet_sponsor_btc': round(sponsor_quiet, 8)}


def min_trim(n, a):
    p, q = a.numerator, a.denominator
    den = q ** n
    acc = 0
    tails = [0] * (n + 1)
    for t in range(n, -1, -1):
        tails[t] = acc
        acc += math.comb(n, t) * p ** t * (q - p) ** (n - t)
    require(acc == den, 'binomial mass')
    for t in range(n + 1):
        if tails[t] * EPS.denominator <= EPS.numerator * den:
            return t, float(Fraction(tails[t], den))
    raise SystemExit('FAIL: no trim')


def trim_table():
    out = {}
    for n in (WINDOW, PERIOD):
        for a in (Fraction(1, 20), Fraction(1, 10)):
            t, pm = min_trim(n, a)
            key = 'a=%s,n=%d' % (float(a), n)
            out[key] = {'trim': t, 'rank': n - t, 'quantile': (n - t) / n,
                        'p_moved_at_a': pm, 'two_sided': n - t > t,
                        'matches_turn190': TURN190_TRIMS.get(key) == t}
    return out


TYPES = [(f, s) for f in (1, 2, 3, 4) for s in (1, 2)]


def greedy_blocks(items, cap):
    '''Every block a feerate-greedy include-if-fits assembler can build, over all tie orders.'''
    blocks = set()
    for order in itertools.permutations(range(len(items))):
        if any(items[order[i]][0] < items[order[i + 1]][0] for i in range(len(order) - 1)):
            continue
        room, chosen = cap, []
        for j in order:
            if items[j][1] <= room:
                room -= items[j][1]
                chosen.append(j)
        blocks.add(frozenset(chosen))
    return blocks


def evidence(block, items, c, thresh, need_size=True, strict=True):
    sc = items[c][1]
    for j in block:
        if j == c:
            continue
        f, s = items[j]
        below = f < thresh if strict else f <= thresh
        if below and (s >= sc or not need_size):
            return True
    return False


def greedy_enumeration():
    fp = {'r17_paid': 0, 'guidance_above_paid': 0, 'no_size_check': 0, 'ties_counted': 0}
    cases = omissions = det = det_total = 0
    for k in range(0, 4):
        for others in itertools.product(TYPES, repeat=k):
            for canary in TYPES:
                items = list(others) + [canary]
                c = len(items) - 1
                for cap in range(1, 6):
                    cases += 1
                    for b in greedy_blocks(items, cap):
                        if c in b:
                            continue
                        omissions += 1
                        fp['r17_paid'] += evidence(b, items, c, canary[0])
                        fp['guidance_above_paid'] += evidence(b, items, c, canary[0] + 1)
                        fp['no_size_check'] += evidence(b, items, c, canary[0], need_size=False)
                        fp['ties_counted'] += evidence(b, items, c, canary[0], strict=False)
                    for b in greedy_blocks(items[:-1], cap):
                        det_total += 1
                        det += evidence(b, items, c, canary[0])
    require(fp['r17_paid'] == 0, 'R17.1 false positive')
    require(fp['guidance_above_paid'] > 0, 'guidance control')
    require(fp['no_size_check'] > 0, 'size control')
    require(fp['ties_counted'] > 0, 'tie control')
    return {'cases': cases, 'honest_omissions': omissions, 'false_positives': fp,
            'griefer_templates': det_total, 'griefer_detected_frac': det / det_total}


def windows_stat(x, rank):
    w = np.lib.stride_tricks.sliding_window_view(x, WINDOW)
    return np.partition(w, rank - 1, axis=1)[:, rank - 1]


def pinning_sim(rank, rng):
    n = 40000
    q99 = math.ceil(0.99 * WINDOW)
    out = {}
    for h in (0.01, 0.05, 0.10, 0.30):
        att = rng.random(n) < h
        x = np.where(att, 250.0, 1.0)
        g15 = np.clip(MULT * windows_stat(x, q99), LO, HI)
        g17 = np.clip(MULT * windows_stat(x, rank), LO, HI)
        out['h=%s' % h] = {
            'r15_frac_moved': float(np.mean(g15 > 4.0)),
            'r17_frac_moved': float(np.mean(g17 > 4.0)),
            'r15_sponsor_btc_per_period': round(float(np.mean(g15)) * CANARY_VB * PERIOD / 1e8, 6),
            'r17_sponsor_btc_per_period': round(float(np.mean(g17)) * CANARY_VB * PERIOD / 1e8, 6)}
    require(out['h=0.01']['r15_frac_moved'] > 0.3, 'R15 pinning replay')
    for h in ('h=0.01', 'h=0.05', 'h=0.1'):
        require(out[h]['r17_frac_moved'] <= 1e-3, 'R17 moved at ' + h)
    require(out['h=0.3']['r17_frac_moved'] > 0.5, 'above-a_max control')
    return out


def bound_check(rank, trim, rng):
    n = 20000 + WINDOW
    honest = np.where(rng.random(n) < 0.6, 1.0, np.exp(rng.normal(math.log(20), 0.5, n)))
    res = {}
    for label, val in (('up', 250.0), ('down', 0.0)):
        att = rng.random(n) < 0.10
        x = np.where(att, val, honest)
        viol = over = 0
        for i in range(WINDOW, n + 1):
            wa = att[i - WINDOW:i]
            wx = x[i - WINDOW:i]
            k = int(wa.sum())
            if k > trim:
                over += 1
                continue
            hs = np.sort(wx[~wa])
            comb = np.partition(wx, rank - 1)[rank - 1]
            if not (hs[rank - k - 1] <= comb <= hs[rank - 1]):
                viol += 1
        require(viol == 0, 'order-statistic bound ' + label)
        res[label] = {'windows': n - WINDOW + 1, 'over_trim': over, 'violations': viol}
    return res


def count_sim(rank, rng):
    periods = 30
    n = WINDOW + periods * PERIOD
    m = np.where(rng.random(n) < 0.4, np.exp(rng.normal(math.log(20), 0.5, n)), 1.0)
    griefer = rng.random(n) < 0.05
    g = np.clip(MULT * windows_stat(m, rank), LO, HI)
    paid = g[:-1]
    mb, gb = m[WINDOW:], griefer[WINDOW:]
    include = (~gb) & (paid > mb)
    evid = gb & (mb < paid)
    hidden = gb & (mb >= paid)
    rows = []
    for p in range(periods):
        s = slice(p * PERIOD, (p + 1) * PERIOD)
        inc, ev = int(include[s].sum()), int(evid[s].sum())
        n_eval = inc + ev
        k_eff = math.ceil(ev * PERIOD / n_eval) if n_eval >= N_EVAL_MIN else None
        rows.append({'true': int(gb[s].sum()), 'k_eff': k_eff, 'n_eval': n_eval,
                     'hidden': int(hidden[s].sum()),
                     'r13': int((gb[s] | (mb[s] > 1.0)).sum())})
    require(all(r['k_eff'] is not None for r in rows), 'n_eval below 1008')
    med = lambda key: float(np.median([r[key] for r in rows]))
    out = {'periods': periods, 'median_true_griefer_blocks': med('true'),
           'median_r17_k_eff': med('k_eff'), 'median_r13_fixed_fc1_k': med('r13'),
           'min_n_eval': min(r['n_eval'] for r in rows), 'median_hidden': med('hidden'),
           'median_guidance_sat_vb': float(np.median(paid))}
    require(abs(out['median_r17_k_eff'] - out['median_true_griefer_blocks'])
            <= 0.25 * out['median_true_griefer_blocks'], 'k_eff bias')
    require(out['median_r13_fixed_fc1_k'] > 5 * out['median_r17_k_eff'], 'R13 contrast')
    return out


def main():
    rng = np.random.default_rng(20261205)
    trim, p_moved = min_trim(WINDOW, A_MAX)
    rank = WINDOW - trim
    require(rank > trim, 'guidance not two-sided')
    report = {
        'turn190_replay': replay_turn190(),
        'guidance': {'trim': trim, 'rank': rank, 'p_moved_at_a_max': p_moved},
        'trim_table': trim_table(),
        'greedy_enumeration': greedy_enumeration(),
        'pinning_sim_quiet': pinning_sim(rank, rng),
        'order_stat_bounds_a10': bound_check(rank, trim, rng),
        'congested_count_sim_g5': count_sim(rank, rng),
        'scope': ('Greedy include-if-fits template model, feerates 1..4, sizes 1..2, up to 3 rival txs. '
                  'Pinning sim: quiet regime, iid attacker blocks at 250 sat/vB, 144-block window only. '
                  'Count sim: 40% congested lognormal minima, 5% non-hiding griefer, a >=141 vB tx at each '
                  'block minimum. No mainnet data, no bitcoind patch. Advisory depth only.'),
        'source_sha256': hashlib.sha256(SRC.read_bytes()).hexdigest(),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    ge, ps, cs = report['greedy_enumeration'], report['pinning_sim_quiet'], report['congested_count_sim_g5']
    print('PASS SIT-BIP-0401 R17: Turn 190 replay exact; guidance rank %d/144 (T=%d, p=%.3g); '
          'greedy fp paid=%d guidance+1=%d nosize=%d ties=%d; h=1%% moved R15=%.4f R17=%.4f; '
          'sponsor h=1%% R15=%.4f R17=%.5f BTC; k_eff=%s true=%s R13=%s'
          % (rank, trim, p_moved, ge['false_positives']['r17_paid'],
             ge['false_positives']['guidance_above_paid'], ge['false_positives']['no_size_check'],
             ge['false_positives']['ties_counted'], ps['h=0.01']['r15_frac_moved'],
             ps['h=0.01']['r17_frac_moved'], ps['h=0.01']['r15_sponsor_btc_per_period'],
             ps['h=0.01']['r17_sponsor_btc_per_period'], cs['median_r17_k_eff'],
             cs['median_true_griefer_blocks'], cs['median_r13_fixed_fc1_k']))


if __name__ == '__main__':
    main()

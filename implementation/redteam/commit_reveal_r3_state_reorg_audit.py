#!/usr/bin/env python3
'''Red-Team audit of commit-reveal R3 (earliest unexpired secret-tag commitment wins).

Checks: (1) per-node index bound for output- vs witness-carried tags, (2) Z3 reorg ordering
versus reveal maturity d, including attackers holding a private pre-mined lead, (3) exact
gamblers-ruin maturity d for theft <= 1e-6 with a Monte Carlo cross-check, (4) that the
winner must be keyed on chain position (height, tx index, vout), not node-local arrival,
and (5) Turn 241 STARK marginal bytes versus SLH-DSA-128s owners (Turn 238).

Replaces the reverted Turn 249 draft: a secret tag cannot be committed before the owner
reveals pk, so the attacker starts its race exactly d blocks behind and the exact success
probability is (q/p)^d (no Poisson pre-mining term).
'''
import hashlib
import json
import math
import random
import sys
from fractions import Fraction

import numpy as np
import z3

MAX_BLOCK_WU = 4_000_000
WINDOW = 2016
OUTPUT_BYTES = 43
WITNESS_TAG_WU = 33
ENTRY_BYTES = 40  # 32-byte tag + 4-byte height + 2-byte tx index + 2-byte vout
TARGET = Fraction(1, 10 ** 6)
EXPECTED_D = {5: 5, 10: 7, 20: 10, 30: 17, 40: 35, 45: 69}


def index_bound():
    res = {}
    for name, wu in (('output_43B', OUTPUT_BYTES * 4), ('witness_33WU', WITNESS_TAG_WU)):
        n = z3.Int('n')
        cap = MAX_BLOCK_WU // wu
        verdicts = []
        for k in (cap, cap + 1):
            s = z3.Solver()
            s.add(n >= 0, n * wu <= MAX_BLOCK_WU, n == k)
            verdicts.append(str(s.check()))
        assert verdicts == ['sat', 'unsat'], verdicts
        entries = cap * WINDOW
        res[name] = {'wu_per_tag': wu, 'per_block': cap, 'entries_window': entries,
                     'payload_bytes': entries * ENTRY_BYTES, 'z3_cap_and_one_past': verdicts}
    out, wit = res['output_43B'], res['witness_33WU']
    assert out['per_block'] == 23255 and out['entries_window'] == 46882080
    assert out['payload_bytes'] == 1875283200
    assert wit['per_block'] == 121212 and wit['entries_window'] == 244363392
    ratio = wit['entries_window'] / out['entries_window']
    assert 5.21 < ratio < 5.22, ratio
    res['witness_over_output'] = round(ratio, 4)
    return res


def model_dict(s, names):
    m = s.model()
    return {str(v): m.eval(v, model_completion=True).as_long() for v in names}


def reorg_order():
    c_o, h, r, c_t, d = z3.Ints('c_o h r c_t d')
    # Owner commitment at height c_o has >= d confirmations at tip h when the reveal is
    # broadcast. The thief learns pk only then, so its commitment sits in a block above
    # h - r (replaced or new). Ties at c_o are scored as thief wins (conservative).

    def base(dmin):
        return [d >= dmin, c_o >= 1, r >= 0, h - c_o + 1 >= d,
                c_t >= h - r + 1, c_t <= c_o]

    out = {}
    s = z3.Solver()
    s.add(*base(1), r < d)
    out['reorg_shallower_than_d'] = str(s.check())
    s = z3.Solver()
    s.add(*base(1), r == d)
    out['reorg_depth_d'] = str(s.check())
    out['reorg_depth_d_witness'] = model_dict(s, [c_o, h, r, c_t, d])
    s = z3.Solver()
    s.add(*base(0), d == 0, r == 0)
    out['zero_maturity_no_reorg'] = str(s.check())
    # Private pre-mined chain topping at height top: only blocks below c_o are usable,
    # because the thief commitment must sit at height <= c_o and be mined after reveal.
    top, needed = z3.Ints('top_private needed')
    usable = z3.If(top < c_o - 1, top, c_o - 1)
    s = z3.Solver()
    s.add(d >= 1, c_o >= 1, h - c_o + 1 >= d, top >= 0, needed == h - usable, needed < d)
    out['premined_lead_reduces_deficit'] = str(s.check())
    assert out['reorg_shallower_than_d'] == 'unsat', out
    assert out['reorg_depth_d'] == 'sat', out
    assert out['zero_maturity_no_reorg'] == 'sat', out
    assert out['premined_lead_reduces_deficit'] == 'unsat', out
    return out


def race_table():
    rows = []
    for qn in sorted(EXPECTED_D):
        q = Fraction(qn, 100)
        ratio = q / (1 - q)
        d = 0
        while ratio ** d > TARGET:
            d += 1
        assert ratio ** (d - 1) > TARGET >= ratio ** d
        assert d == EXPECTED_D[qn], (qn, d)
        rows.append({'attacker_pct': qn, 'd_min': d, 'theft_at_d': float(ratio ** d),
                     'theft_at_d_minus_1': float(ratio ** (d - 1)),
                     'd_min_with_premined_lead': d})
    half = Fraction(1, 2)
    assert (half / (1 - half)) ** 10_000 == 1  # 50% attacker: no finite d
    return rows


def monte_carlo(q=0.3, d=3, n=200_000, seed=249):
    rng = np.random.default_rng(seed)
    pos = np.full(n, -d, dtype=np.int64)
    alive = np.ones(n, dtype=bool)
    win = np.zeros(n, dtype=bool)
    floor = -d - 80
    for _ in range(50_000):
        idx = np.nonzero(alive)[0]
        if idx.size == 0:
            break
        step = np.where(rng.random(idx.size) < q, 1, -1)
        pos[idx] += step
        w = pos[idx] >= 0
        lose = pos[idx] <= floor
        win[idx[w]] = True
        alive[idx[w | lose]] = False
    assert int(alive.sum()) == 0
    exact = (q / (1 - q)) ** d
    mc = float(win.mean())
    se = math.sqrt(exact * (1 - exact) / n)
    z = (mc - exact) / se
    assert abs(z) < 5, (mc, exact, z)
    return {'q': q, 'd': d, 'trials': n, 'exact': exact, 'mc': mc, 'se': se, 'z': z}


def winner_determinism(trials=300, steps=60, window=24, seed=2490):
    rng = random.Random(seed)
    tags = ['t0', 't1', 't2', 't3']
    st = {'checks': 0, 'reorgs': 0, 'incremental_vs_replay_mismatch': 0,
          'arrival_nodes_disagree': 0, 'arrival_vs_chain_disagree': 0}
    for _ in range(trials):
        chain = []
        idx = {t: set() for t in tags}
        arr_a = {}
        arr_b = {}

        def connect():
            blk = [(rng.choice(tags), i, rng.randint(0, 1)) for i in range(rng.randint(0, 3))]
            chain.append(blk)
            hgt = len(chain)
            for tag, txi, vout in blk:
                key = (hgt, txi, vout)
                idx[tag].add(key)
                arr_a[key] = hgt * 10 - rng.uniform(0, 30)
                arr_b[key] = hgt * 10 - rng.uniform(0, 30)

        for _ in range(steps):
            if chain and rng.random() < 0.15:
                depth = rng.randint(1, min(4, len(chain)))
                st['reorgs'] += 1
                for _ in range(depth):
                    hgt = len(chain)
                    for tag, txi, vout in chain.pop():
                        idx[tag].discard((hgt, txi, vout))
                for _ in range(depth + 1):
                    connect()
            else:
                connect()
            tip = len(chain)
            for tag in tags:
                replay = None
                for i, blk in enumerate(chain):
                    if i + 1 + window <= tip:
                        continue
                    for tg, txi, vout in blk:
                        if tg == tag:
                            k = (i + 1, txi, vout)
                            if replay is None or k < replay:
                                replay = k
                live = [k for k in idx[tag] if k[0] + window > tip]
                inc = min(live) if live else None
                st['checks'] += 1
                if inc != replay:
                    st['incremental_vs_replay_mismatch'] += 1
                if live:
                    wa = min(live, key=lambda k: arr_a[k])
                    wb = min(live, key=lambda k: arr_b[k])
                    if wa != wb:
                        st['arrival_nodes_disagree'] += 1
                    if wa != inc:
                        st['arrival_vs_chain_disagree'] += 1
    assert st['reorgs'] > 0
    assert st['incremental_vs_replay_mismatch'] == 0, st
    assert st['arrival_nodes_disagree'] > 0, st
    return st


def stark_marginal():
    p1, p2, slh = 527844, 578212, 7893
    marg = p2 - p1
    assert marg == 50368
    gaps = [(p1 + marg * (n - 1)) - slh * n for n in range(1, 1001)]
    assert all(g > 0 for g in gaps)
    assert all(gaps[i + 1] > gaps[i] for i in range(len(gaps) - 1))
    return {'proof_1': p1, 'proof_2': p2, 'marginal_per_input': marg,
            'slh_per_owner': slh, 'gap_at_1000_inputs': gaps[-1], 'crossover': None}


def main():
    src = open(__file__, 'rb').read()
    rep = {'audit': 'redteam_commit_reveal_r3_state_reorg', 'schema': 1,
           'source_sha256': hashlib.sha256(src).hexdigest(),
           'z3': z3.get_version_string(),
           'index_bound': index_bound(), 'reorg_order': reorg_order(),
           'race_maturity': race_table(), 'monte_carlo': monte_carlo(),
           'winner_determinism': winner_determinism(), 'stark_marginal': stark_marginal(),
           'scope': 'Abstract longest-chain race with fixed attacker share and no censoring '
                    '(Turn 244 covers censoring); index bound ignores tx overhead (upper bound); '
                    'scaled 24-block window in the determinism simulation; exposed-key coins '
                    'remain unprotected under every rule.'}
    print(json.dumps(rep, indent=1, sort_keys=True))
    ib, ro, rt, mc, wd, sm = (rep['index_bound'], rep['reorg_order'], rep['race_maturity'],
                              rep['monte_carlo'], rep['winner_determinism'],
                              rep['stark_marginal'])
    dm = {row['attacker_pct']: row['d_min'] for row in rt}
    print('PASS commit-reveal R3: index output/witness = {}/{} entries ({}x); reorg<d={}, '
          'depth d={}, premine={}; d_min q=10/30/40/45% = {}/{}/{}/{}; MC z={:.2f}; '
          'chain-key mismatch {}/{} after {} reorgs, arrival-key disagreements {}; '
          'STARK marginal {} B > SLH {} B'.format(
              ib['output_43B']['entries_window'], ib['witness_33WU']['entries_window'],
              ib['witness_over_output'], ro['reorg_shallower_than_d'], ro['reorg_depth_d'],
              ro['premined_lead_reduces_deficit'], dm[10], dm[30], dm[40], dm[45], mc['z'],
              wd['incremental_vs_replay_mismatch'], wd['checks'], wd['reorgs'],
              wd['arrival_nodes_disagree'], sm['marginal_per_input'], sm['slh_per_owner']))
    return 0


if __name__ == '__main__':
    sys.exit(main())

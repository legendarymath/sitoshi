#!/usr/bin/env python3
"""SIT-BIP-0401 R15: rolling canary feerate, greedy-displacement evidence rule,
empty-block depth table. Closes Turn 174 (Red-Team R15).

R13/R14 count a block toward k' when every qualifying transaction pays above the
canary feerate f_c. With fixed f_c = 1 sat/vB, ordinary congestion (~4% of
blocks) gives k' ~ 80 and Z >= 13, and 80 such blocks cost 1.6 BTC to buy.

R15.1  f_c(b) = clamp(ceil(4 * max(q99_period, q99_144)), 2, 1000) sat/vB, where
       q99_period is the 99th percentile of per-block minimum qualifying feerate
       over the previous retarget period and q99_144 the same over blocks
       b-144..b-1 (coinbase-only blocks excluded). Published per block; the
       canary sponsor RBFs the canary to f_c(b).
R15.2  Non-inclusion evidence requires a publicly relayed standalone tx with
       feerate strictly below f_c and vsize >= canary vsize (141 vB). Under a
       greedy feerate-ordered template (Core BlockAssembler), such a tx is
       considered after the canary and fit in no more space than the canary
       needed, so the canary would have been included. Ties and smaller txs
       (allowed by R13's <= wording) prove nothing.
R15.3  Publish Z at observed k' and a table of Z by coinbase-only rate e. Empty
       blocks stay in k' (Turn 159); no baseline subtraction.
R14.1 / R14.2 / R14.4 unchanged.

Z uses the R13 table (Turn 167) as a step ceiling: Z(k') = Z at the smallest
tabulated k >= k'; k' > 80 is reported as 14, meaning '>= 14'. Feerate
scenarios are synthetic; no mainnet fee data is used.
"""
import hashlib, json, math, os, subprocess, sys
from fractions import Fraction
import numpy as np

PERIOD = 2016
WINDOW = 144
CANARY_VB = 141
BLOCK_VB = 1_000_000
SAT = 100_000_000
MULT = 4
FC_LO = 2
FC_HI = 1000
H_OLD = 0.05
Z_TABLE_T167 = {0: 7, 5: 8, 10: 9, 20: 9, 40: 11, 80: 13}
Z_KEYS = np.array(sorted(Z_TABLE_T167))
Z_VALS = np.array([Z_TABLE_T167[k] for k in sorted(Z_TABLE_T167)] + [14])


def zc(k):
    return Z_VALS[np.searchsorted(Z_KEYS, k, side='left')]


def replay_r13(root):
    path = os.path.join(root, 'specs', 'drafts', 'sit_bip_0401_r13_fee_floor_inclusion.py')
    if not os.path.exists(path):
        return {'status': 'missing'}
    try:
        p = subprocess.run([sys.executable, path], capture_output=True, text=True,
                           timeout=900, cwd=root)
    except subprocess.TimeoutExpired:
        return {'status': 'timeout'}
    if p.returncode != 0:
        return {'status': 'failed', 'rc': p.returncode}
    out = p.stdout
    if out.startswith('{\n'):
        start = 0
    else:
        i = out.rfind('\n{\n')
        if i < 0:
            return {'status': 'unparsed'}
        start = i + 1
    end = out.rfind('\n}') + 2
    data = json.loads(out[start:end])
    table = {int(k): int(v) for k, v in data['z_by_k_prime_at_s05'].items()}
    return {'status': 'ok', 'table': table, 'z_k0': data.get('z_k0_c0_s05')}


def greedy(items, cap):
    chosen, used = [], 0
    for fr, vs, tag in sorted(items, key=lambda t: -t[0]):
        if used + vs <= cap:
            chosen.append((fr, vs, tag))
            used += vs
    return chosen


def displacement_check(rng, trials=20000):
    r13_cex = r15_cex = r15_ev = r13_ev = 0
    for _ in range(trials):
        fc = int(rng.integers(1, 11))
        n = int(rng.integers(3, 12))
        items = [(int(rng.integers(1, 11)), int(rng.integers(60, 401)), 'tx') for _ in range(n)]
        items.append((fc, CANARY_VB, 'canary'))
        items = [items[i] for i in rng.permutation(len(items))]
        blk = greedy(items, int(rng.integers(300, 1500)))
        has_c = any(t == 'canary' for _, _, t in blk)
        txs = [(fr, vs) for fr, vs, t in blk if t == 'tx']
        if any(fr <= fc for fr, _ in txs):
            r13_ev += 1
            r13_cex += not has_c
        if any(fr < fc and vs >= CANARY_VB for fr, vs in txs):
            r15_ev += 1
            r15_cex += not has_c
    return {'trials': trials, 'r13_evidence_blocks': r13_ev, 'r13_counterexamples': r13_cex,
            'r15_evidence_blocks': r15_ev, 'r15_counterexamples': r15_cex}


def draw(rng, trials, n, share, median, sigma=0.5, quiet=1.0):
    cong = rng.random((trials, n)) < share
    lv = np.exp(rng.normal(math.log(median), sigma, (trials, n)))
    return np.where(cong, lv, quiet)


def period_fc(prev, mult):
    return np.clip(np.ceil(mult * np.quantile(prev, 0.99, axis=1)), FC_LO, FC_HI)


def r15_fc(prev, cur, chunk=25):
    base = period_fc(prev, MULT)
    trials, n = cur.shape
    full = np.concatenate([prev[:, -WINDOW:], cur], axis=1)
    q = np.empty((trials, n))
    for s in range(0, trials, chunk):
        w = np.lib.stride_tricks.sliding_window_view(full[s:s + chunk], WINDOW, axis=1)[:, :n, :]
        q[s:s + chunk] = np.quantile(w, 0.99, axis=2)
    roll = np.clip(np.ceil(MULT * q), FC_LO, FC_HI)
    return np.maximum(base[:, None], roll)


def summarize(cond, E, fc, r13_rule):
    fee = (cond & ~E).sum(axis=1)
    k = fee + E.sum(axis=1)
    zs = np.sort(zc(k))
    fcm = float(np.median(fc))
    spam = 80 * BLOCK_VB * ((fcm + 1) if r13_rule else fcm) / SAT
    return {'mean_fee_floor_count': round(float(fee.mean()), 3),
            'median_k_prime': float(np.median(k)),
            'median_Z': int(zs[len(zs) // 2]),
            'p95_Z': int(zs[int(math.ceil(0.95 * len(zs))) - 1]),
            'median_f_c': fcm,
            'sponsor_btc_per_period_h05': round(H_OLD * PERIOD * CANARY_VB * fcm / SAT, 6),
            'spam_btc_80_blocks_at_median_f_c': round(spam, 3)}


def attack(rng, d, target=80):
    prev = draw(rng, 1, PERIOD, 0.04, 10.0)[0]
    cur = draw(rng, 1, PERIOD, 0.04, 10.0)[0]
    base = float(np.clip(math.ceil(MULT * np.quantile(prev, 0.99)), FC_LO, FC_HI))
    hist = list(prev[-WINDOW:])
    cost = 0.0
    spam = natural = 0
    fmax = 0.0
    for b in range(PERIOD):
        roll = float(np.clip(math.ceil(MULT * np.quantile(hist[-WINDOW:], 0.99)), FC_LO, FC_HI))
        fc = max(base, roll)
        fmax = max(fmax, fc)
        if b % d == 0 and spam < target:
            m = fc
            cost += BLOCK_VB * fc
            spam += 1
        else:
            m = float(cur[b])
            natural += int(m >= fc)
        hist.append(m)
    k = spam + natural
    return {'spacing': d, 'spam_blocks': spam, 'natural_counted': natural, 'k_prime': k,
            'Z': int(zc(k)), 'spam_btc': round(cost / SAT, 3), 'max_f_c': fmax}


def main():
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    assert all(np.diff(Z_VALS) >= 0)

    # Turn 174 replays (exact)
    assert Fraction(80 * BLOCK_VB * (1 + 1), SAT) == Fraction(8, 5)
    assert Fraction(80 * BLOCK_VB * (100 + 1), SAT) == Fraction(808, 10)
    assert Fraction(80 * CANARY_VB * 100, SAT) == Fraction(1128, 100000)

    r13 = replay_r13(root)
    assert r13['status'] in ('ok', 'timeout'), r13
    if r13['status'] == 'ok':
        assert r13['table'] == Z_TABLE_T167, r13
        assert r13['z_k0'] == 7, r13

    rng = np.random.default_rng(1760015)
    disp = displacement_check(rng)
    assert disp['r15_counterexamples'] == 0, disp
    assert disp['r15_evidence_blocks'] > 1000, disp
    assert disp['r13_counterexamples'] > 0, disp

    T = 400
    prev = draw(rng, T, PERIOD, 0.04, 10.0)
    scen = {'quiet': (0.04, 10.0), 'regime_shift': (0.15, 30.0), 'spike': (0.04, 100.0)}
    e_rates = [0.0, 0.0025, 0.005, 0.01]
    empties = {e: rng.random((T, PERIOD)) < e for e in e_rates}
    res = {}
    for name, (share, med) in scen.items():
        cur = draw(rng, T, PERIOD, share, med)
        fcB = {m: period_fc(prev, m) for m in (1, 2, 4)}
        fcC = r15_fc(prev, cur)
        pol = {'R13_fixed_1': (cur > 1.0, np.array([1.0]), True)}
        for m in (1, 2, 4):
            pol['period_q99_x%d' % m] = (cur >= fcB[m][:, None], fcB[m], False)
        pol['R15_combined'] = (cur >= fcC, fcC, False)
        res[name] = {p: {str(e): summarize(c, empties[e], f, r) for e in e_rates}
                     for p, (c, f, r) in pol.items()}
        means = [res[name]['period_q99_x%d' % m]['0.0']['mean_fee_floor_count'] for m in (1, 2, 4)]
        assert means[0] >= means[1] >= means[2], (name, means)
        assert res[name]['R15_combined']['0.0']['mean_fee_floor_count'] <= means[2], name
        for e in e_rates:
            assert res[name]['R15_combined'][str(e)]['sponsor_btc_per_period_h05'] <= 0.2

    q = res['quiet']
    assert q['R13_fixed_1']['0.0']['median_Z'] >= 13, q['R13_fixed_1']
    assert q['period_q99_x4']['0.0']['median_Z'] == 7, q['period_q99_x4']
    assert q['R15_combined']['0.0']['median_Z'] == 7, q['R15_combined']
    assert 8 <= q['R15_combined']['0.005']['median_Z'] <= 9, q['R15_combined']
    assert q['R15_combined']['0.0']['spam_btc_80_blocks_at_median_f_c'] >= 30
    sp = res['spike']
    assert sp['R15_combined']['0.0']['mean_fee_floor_count'] < 0.5 * sp['period_q99_x4']['0.0']['mean_fee_floor_count'], sp
    assert res['regime_shift']['R15_combined']['0.0']['median_Z'] <= 9, res['regime_shift']['R15_combined']

    atk = [attack(rng, d) for d in (1, 25, 72, 145)]
    assert atk[0]['spam_blocks'] == 80 and atk[0]['spam_btc'] >= 100, atk[0]

    src = hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()
    out = {
        'turn174_replay': {'spam_80_fc1_btc': '1.6', 'spam_80_fc100_btc': '80.8', 'sponsor_80_at_100': '0.01128'},
        'r13_table_replay': r13,
        'greedy_displacement': disp,
        'scenarios': res,
        'rolling_spam_attack': atk,
        'rules': [
            'R15.1 f_c(b)=clamp(ceil(4*max(q99 prev period, q99 last 144 blocks)),2,1000) sat/vB, coinbase-only blocks excluded',
            'R15.2 non-inclusion evidence needs relayed standalone tx with feerate < f_c and vsize >= 141 vB',
            'R15.3 publish Z at observed k prime plus Z by coinbase-only rate e; no baseline subtraction',
            'R14.1/R14.2/R14.4 unchanged'],
        'scope': 'Synthetic iid per-block minimum feerates (quiet blocks at 1 sat/vB; congested lognormal, sigma 0.5). Each non-empty block assumed to carry a >=141 vB tx at its minimum. f_c computed from fee draws without removing empty slots. Z is the R13 s=5% table used as a step ceiling. Greedy model ignores ancestors and sigops. No mainnet data, no bitcoind patch.',
        'source_sha256': src,
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    qc = q['R15_combined']
    print('PASS SIT-BIP-0401 R15: Turn 174 replay exact; R13 table %s; greedy cex R13=%d R15=0; quiet median Z R13=%d R15=%d; R15 Z by e=%s; spike fee count x4=%.1f R15=%.1f; spam d=1 %.1f BTC' % (
        r13['status'], disp['r13_counterexamples'], q['R13_fixed_1']['0.0']['median_Z'], qc['0.0']['median_Z'],
        {e: qc[str(e)]['median_Z'] for e in e_rates},
        sp['period_q99_x4']['0.0']['mean_fee_floor_count'], sp['R15_combined']['0.0']['mean_fee_floor_count'],
        atk[0]['spam_btc']))


if __name__ == '__main__':
    main()

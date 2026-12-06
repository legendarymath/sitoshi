#!/usr/bin/env python3
'''SIT-BIP-0413 R8.11.1: the R8.11 restore-horizon quarantine contains Red-Team's R8.9.1 band.

Red-Team 0413-R89-F1 (Turn 1443) showed that R8.9c quarantines only epochs funded on chain at
the restore height. A coin the lost signer spent while its funding was unconfirmed (CPFP
chain), or whose funding a reorg later removed and the payer re-paid, looks FRESH after a
restore, so the restored signer publishes a second one-time signature (FS-1). Red-Team's fix
R8.9.1 quarantines every e <= F_fin_obs + C.

R8.11 (Turn 1446) already quarantines every e <= H, where H is the last epoch examined by a
scan of confirmed funding history that stops after G = 1024 consecutive unfunded epochs.

Claim (R8.11.1 normative clarification, 0 consensus bytes, 0 WU):
  (a) R8.11b MUST scan confirmed funding history (spent and unspent outputs), never the UTXO
      set alone. Then the highest finalized funded epoch F_fin_obs satisfies L >= F_fin_obs,
      where L is the last funded epoch found.
  (b) G >= C is a hard constraint (R8.11 sets G = C = 1024).
  (c) Mempool or unfinalized funding never advances F_fin (R8.11a, unchanged).
  Then, for every epoch e the lost signer could have opened,
      e <= F_fin(t) + C <= F_fin_obs + C <= L + G <= H,
  so the R8.9.1 band is a subset of the R8.11 quarantine and R89-F1 is closed with no new rule.
  Deep reorgs beyond the 100-block finality depth remain out of scope, as in R8.7.3/R8.11.

The script imports Red-Team's R89-F1 audit and R8.11 without modification. It (1) reproduces
the R8.9 reuse; (2) replays Red-Team's live scenario under R8.11 with real fixed-sum OTS and
liboqs SLH-DSA witnesses; (3) re-runs Red-Team's Monte Carlo generator with an R8.11 column
and a per-history dominance check; and (4) runs Z3 on the containment lemma plus three ablations.
'''
import heapq
import importlib.util
import json
import random
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
RT_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0413_r89_f1_unconfirmed_restore_reuse_audit.py'
R811_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0413_r8_11_single_cap_salted_escape.py'
START = time.time()
RULES = ('r89', 'band', 'r811')


def log(m):
    print('[r8.11.1 %6.2fs] %s' % (time.time() - START, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import Red-Team R89-F1 audit (unmodified)')
RT = load(RT_PATH, 'rt_r89f1_for_r8111')
R89 = RT.R89
log('import R8.11 (unmodified)')
R811 = load(R811_PATH, 'r811_for_r8111')


# ---------------------------------------------------------------- Z3 containment lemma
def cover(kind):
    e, fo, fobs, L, H, C, G = z3.Ints('e f_open f_fin_obs L H C G')
    s = z3.Solver()
    s.add(C >= 1, fo >= -1, fobs >= -1, L >= -1, e >= 0)
    opened = e - fo <= C            # R8.11a opening cap at the time the lost signer opened e
    finality = fo <= fobs           # finalized funding is not reorged (depth <= 100)
    history = L >= fobs             # history scan sees spent finalized funding
    scan = H >= L + G               # scan stops only after G misses past L
    if kind == 'r811':
        s.add(opened, finality, history, scan, G == C, e > H)
    elif kind == 'gap_c_minus_1':
        s.add(opened, finality, history, scan, G == C - 1, e > H)
    elif kind == 'utxo_only_scan':
        s.add(opened, finality, scan, G == C, e > H)
    elif kind == 'unfinalized_anchor':
        s.add(opened, history, scan, G == C, e > H)
    elif kind == 'band_subset_r811':
        s.add(history, scan, G == C, fobs + C > H)
    else:
        raise ValueError(kind)
    return str(s.check())


# ---------------------------------------------------------------- live replay (real witnesses)
def replay811(epochs, gap):
    pub = []
    box = [R89.Signer('r89', epochs)]

    def emit(e, tag, label):
        path, wit, rem, why = box[0].spend(e, R89.tx(tag))
        pub.append({'e': e, 'path': path, 'digest': R89.tx(tag), 'witness': wit, 'rem': rem, 'why': why, 'label': label})

    # Identical pre-loss history to Red-Team's replay (same digests).
    emit(0, b'f1/spend0', 'pre_loss_final_coin')
    emit(1, b'f1/spend1', 'pre_loss_confirmed_coin')
    emit(2, b'f1/cpfp2-unconfirmed', 'pre_loss_chain_spend_of_mempool_funding')
    emit(3, b'f1/spend3-later-reorged', 'pre_loss_spend_then_funding_reorged')
    funded_history_at_restore = {0, 1}
    H = R811.horizon(funded_history_at_restore, gap)
    s = R89.Signer('r89', epochs)
    s.unknown = set(e for e in range(len(epochs)) if e <= H)
    box[0] = s
    emit(2, b'f1/sweep2-after-late-confirm', 'post_restore_late_confirmed')
    emit(3, b'f1/sweep3-repaid-outpoint', 'post_restore_repaid')
    emit(H + 1, b'r8111/new-invoice', 'post_restore_new_epoch')
    return pub, H


# ---------------------------------------------------------------- Monte Carlo (Red-Team generator + R8.11 column)
def trial811(rng, lam, D, cap, q_reorg, T=320, p_chain=0.20, p_drop=0.30):
    loss = rng.randrange(T // 2, T)
    restore = loss + rng.randint(0, 6)
    eps, heap, f_fin = [], [], -1
    for t in range(loss):
        while heap and heap[0][0] <= t:
            f_fin = max(f_fin, heapq.heappop(heap)[1])
        for _ in range(RT.poisson(rng, lam)):
            e = len(eps)
            if e - f_fin > cap:
                continue
            seen = t + 1
            conf = seen + RT.geom(rng, 0.5)
            reorg = repay_seen = repay_conf = None
            if rng.random() < q_reorg:
                reorg = conf + rng.randint(1, D - 1)
                repay_seen = reorg + 1 + RT.geom(rng, 0.5)
                repay_conf = repay_seen + RT.geom(rng, 0.5)
                final = repay_conf + D
            else:
                final = conf + D
            heapq.heappush(heap, (final, e))
            spend = None
            if seen < loss:
                spend = seen if rng.random() < p_chain else conf + RT.geom(rng, 0.3)
                if spend >= loss:
                    spend = None
            eps.append((f_fin, seen, conf, reorg, repay_seen, repay_conf, spend))
    while heap and heap[0][0] <= restore:
        f_fin = max(f_fin, heapq.heappop(heap)[1])

    def on_chain(conf, reorg, repay_conf):
        if reorg is None:
            return conf <= restore
        return (conf <= restore < reorg) or repay_conf <= restore

    visible = set(e for e, (_, _, conf, reorg, _, repay_conf, _) in enumerate(eps) if on_chain(conf, reorg, repay_conf))
    H = R811.horizon(visible, cap)
    out = {r: [0, 0, 0] for r in RULES}
    lemma = True
    for e, (f_open, seen, conf, reorg, repay_seen, repay_conf, spend) in enumerate(eps):
        lemma = lemma and f_open <= f_fin and e <= f_fin + cap
        old_sig = spend is not None
        dropped = old_sig and spend < conf and rng.random() < p_drop
        in_q = on_chain(conf, reorg, repay_conf)
        if reorg is None:
            coin = (not old_sig) or dropped
        else:
            coin = repay_seen >= loss and not (old_sig and spend >= reorg)
        if not coin:
            continue
        for r, unk in (('r89', in_q), ('band', e <= f_fin + cap), ('r811', e <= H)):
            if unk:
                out[r][1] += 1
            else:
                out[r][2] += 1
                if old_sig:
                    out[r][0] += 1
    return dict(out=out, lemma=lemma, dominance=(f_fin + cap <= H), opened_le_H=(len(eps) - 1 <= H),
                fin_visible=(f_fin == -1 or f_fin in visible))


def monte_carlo():
    rng = random.Random(0x0413B11)
    trials = 200
    tot = {r: [0, 0, 0] for r in RULES}
    viol = dict(lemma=0, dominance=0, opened_le_H=0, fin_visible=0)
    cells = []
    for lam in (0.5, 2.0):
        for D in (6, 100):
            for cap in (6, 1024):
                for q in (0.0, 0.3):
                    agg = {r: [0, 0, 0] for r in RULES}
                    for _ in range(trials):
                        h = trial811(rng, lam, D, cap, q)
                        for k in viol:
                            viol[k] += 0 if h[k] else 1
                        for r in RULES:
                            for i in range(3):
                                agg[r][i] += h['out'][r][i]
                                tot[r][i] += h['out'][r][i]
                    cells.append({'lambda': lam, 'D': D, 'cap': cap, 'q_reorg': q,
                                  'reuse': {r: agg[r][0] for r in RULES}, 'escape': {r: agg[r][1] for r in RULES}})
    n = trials * len(cells)
    return dict(histories=n, cells=cells, violations=viol,
                totals={r: {'reuse': tot[r][0], 'escape': tot[r][1], 'ots': tot[r][2]} for r in RULES},
                extra_escape_per_restore_r811_vs_band=round((tot['r811'][1] - tot['band'][1]) / n, 4),
                extra_escape_per_restore_r811_vs_r89=round((tot['r811'][1] - tot['r89'][1]) / n, 4))


def main():
    import oqs
    name = R89.slh_name(oqs)
    log('keys (%s, one shared SLH key as in R8.11d)' % name)
    slh = R89.Slh(oqs, name)
    epochs = [R89.Epoch(e, slh) for e in range(6)]
    checks = {}

    log('live replay: Red-Team R8.9, Red-Team band, R8.11')
    cap = 3                      # Red-Team scenario scale; R8.11 fixes G = C
    pub_r89 = RT.replay(epochs, 'r89', cap)
    pub_band = RT.replay(epochs, 'band', cap)
    pub_811, H = replay811(epochs, cap)
    runs = {'r89': pub_r89, 'band_C3': pub_band, 'r811_G3': pub_811}
    res = {}
    for k, pub in runs.items():
        ok = all(R89.verify_spend(epochs[p['e']].program, p['witness'], p['digest'], oqs, name) for p in pub)
        res[k] = {'verify_all': ok, 'keys': R89.analyse(pub),
                  'spends': [{'e': p['e'], 'label': p['label'], 'path': p['path'], 'why': p['why'], 'sig_B': len(p['witness'][0])} for p in pub]}
        checks[k + '_all_witnesses_verify'] = ok

    def post(pub, lab):
        return [p for p in pub if p['label'] == lab][0]
    checks['rt_r89_reuse_reproduced'] = res['r89']['keys']['2']['distinct_ots_digests'] == 2 and res['r89']['keys']['3']['distinct_ots_digests'] == 2
    checks['band_one_ots_per_key'] = max(v['distinct_ots_digests'] for v in res['band_C3']['keys'].values()) == 1
    checks['r811_horizon_is_4'] = H == 4
    checks['r811_one_ots_per_key'] = max(v['distinct_ots_digests'] for v in res['r811_G3']['keys'].values()) == 1
    checks['r811_forgery_256_all_keys'] = all(v['log2_forgery_work'] == 256.0 for v in res['r811_G3']['keys'].values())
    checks['r811_quarantines_2_3'] = all(post(pub_811, l)['why'] == 'unknown_after_restore' for l in ('post_restore_late_confirmed', 'post_restore_repaid'))
    checks['r811_new_epoch_ots_at_H_plus_1'] = post(pub_811, 'post_restore_new_epoch')['path'] == 'ots' and post(pub_811, 'post_restore_new_epoch')['e'] == H + 1
    band_set = set(e for e in range(len(epochs)) if e <= 0 + cap)   # Red-Team replay uses F_fin_obs = 0
    r811_set = set(e for e in range(len(epochs)) if e <= H)
    checks['replay_band_subset_r811'] = band_set <= r811_set
    ots_B = R89.witness_bytes(post(pub_811, 'post_restore_new_epoch')['witness'])
    esc_B = R89.witness_bytes(post(pub_811, 'post_restore_late_confirmed')['witness'])

    log('monte carlo (Red-Team generator + R8.11 column)')
    mc = monte_carlo()
    checks['mc_r89_reuse_positive'] = mc['totals']['r89']['reuse'] > 0
    checks['mc_band_zero_reuse'] = mc['totals']['band']['reuse'] == 0
    checks['mc_r811_zero_reuse'] = mc['totals']['r811']['reuse'] == 0
    checks['mc_zero_violations'] = all(v == 0 for v in mc['violations'].values())
    checks['mc_r811_escape_ge_band'] = mc['totals']['r811']['escape'] >= mc['totals']['band']['escape']

    log('z3')
    z3_out = {k: cover(k) for k in ('r811', 'band_subset_r811', 'gap_c_minus_1', 'utxo_only_scan', 'unfinalized_anchor')}
    z3_x = {'r811': 'unsat', 'band_subset_r811': 'unsat', 'gap_c_minus_1': 'sat', 'utxo_only_scan': 'sat', 'unfinalized_anchor': 'sat'}
    rt_z3 = {'lemma_band_c': RT.lemma_check('band_c'), 'lemma_band_c_minus_1': RT.lemma_check('band_c_minus_1')}
    checks['z3_match'] = z3_out == z3_x
    checks['rt_lemma_reproduced'] = rt_z3 == {'lemma_band_c': 'unsat', 'lemma_band_c_minus_1': 'sat'}

    ok = all(checks.values())
    report = {
        'spec': 'SIT-BIP-0413 R8.11.1: R8.11 horizon quarantine contains the R8.9.1 band; closes Red-Team 0413-R89-F1 with no new rule; R8 freeze for v0.8',
        'status': 'PASS' if ok else 'FAIL', 'slh_mechanism': name, 'checks': checks,
        'replay': res, 'replay_horizon_H': H, 'witness_B': {'ots_spend': ots_B, 'escape_spend': esc_B},
        'monte_carlo': mc, 'z3': z3_out, 'z3_expected': z3_x, 'rt_z3': rt_z3,
        'rule': {'clarification_a': 'R8.11b scans confirmed funding history incl. spent outputs, never the UTXO set alone',
                 'clarification_b': 'G >= C is a hard constraint (G = C = 1024)',
                 'clarification_c': 'mempool/unfinalized funding never advances F_fin',
                 'chain': 'e <= F_fin(t)+C <= F_fin_obs+C <= L+G <= H',
                 'consensus_bytes': 0, 'added_WU': 0,
                 'weights_WU_turn1446': {'ots_spend': 733, 'escape_spend': 7963}},
        'scope': 'Imports Red-Team R89-F1 and R8.11 unmodified. Live replay at C=G=3 with the unsalted R8.9 fixture leaf (R8.11d salting covered in Turn 1446). MC is Red-Team\'s generator with restore visibility = funding on chain at restore height (spent or unspent). Reorgs deeper than finality out of scope.',
        'runtime_s': round(time.time() - START, 3),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    log('done')
    if not ok:
        print('FAIL: ' + ', '.join(k for k, v in checks.items() if not v))
        sys.exit(1)
    print('PASS: R8.11.1 closes R89-F1. Replay: R8.9 reuses keys 2,3; R8.11 (H=%d) one OTS per key, new epoch at %d. '
          'MC %d histories: reuse r89=%d band=%d r811=%d; dominance/opened<=H violations %s; extra escapes/restore r811 vs band %.4f. '
          'Z3 %s. Witness B: OTS %d, escape %d.' % (
              H, H + 1, mc['histories'], mc['totals']['r89']['reuse'], mc['totals']['band']['reuse'], mc['totals']['r811']['reuse'],
              mc['violations'], mc['extra_escape_per_restore_r811_vs_band'], z3_out, ots_B, esc_B))


if __name__ == '__main__':
    main()

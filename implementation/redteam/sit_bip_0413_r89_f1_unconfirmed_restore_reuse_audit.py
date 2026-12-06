'''Red-Team 0413-R89-F1: R8.9c restore quarantine misses epochs the lost signer already signed.

R8.9c marks UNKNOWN only epochs 'funded before the restore height'. The R8.9 fixture
(Signer.restored(funded set), bmc() with a monotone confirmed F) assumes a signer only signs
confirmed funding that is never reorged. Real wallets also sign (a) a chain/CPFP spend of an
output whose funding is still in the mempool, and (b) a spend of a confirmed coin whose
funding a reorg later removes and the payer re-pays. If the device is lost before that
funding is on chain at the restore height, the restored signer treats the epoch as FRESH and
publishes a second L_ots signature for the same key (FS-1: forgery work < 2^64).

Fix R8.9.1 (wallet policy, 0 consensus bytes): on restore, mark UNKNOWN every epoch
e <= F_fin_obs + C, where F_fin_obs is the highest epoch whose funding is buried past finality
at the restore height and C is the R8.7.3/R8.7.4 open cap (open e only if e - F_fin <= C).
New invoices start at F_fin_obs + C + 1. Soundness: the lost signer opened e only when
e <= F_fin(t) + C, and F_fin(t) <= F_fin_obs because finalized funding is not reorged.
R8.7.2's unfinalized cap (e - F <= 3) gives no such bound, so R8.9.1 requires R8.7.3/R8.7.4.
'''
import heapq
import importlib.util
import json
import math
import random
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
R89_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0413_r8_9_stateless_escape_leaf.py'
START = time.time()
RULES = ('r89', 'band', 'band_tight')


def log(m):
    print('[rt-r89f1 %6.2fs] %s' % (time.time() - START, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import R8.9 (unmodified)')
R89 = load(R89_PATH, 'r89_for_rt_r89f1')


class BandSigner(R89.Signer):
    def restored_band(self, f_fin_obs, cap):
        s = BandSigner('r89', self.epochs)
        s.unknown = set(e for e in range(len(self.epochs)) if e <= f_fin_obs + cap)
        return s


def replay(epochs, rule, cap, f_fin_obs=0):
    pub = []
    box = [BandSigner('r89', epochs)]

    def emit(e, tag, label):
        path, wit, rem, why = box[0].spend(e, R89.tx(tag))
        pub.append({'e': e, 'path': path, 'digest': R89.tx(tag), 'witness': wit, 'rem': rem, 'why': why, 'label': label})

    # Chain view before loss (F_fin = 0, open cap C = 3 so epochs 0..3 may be open):
    #  epoch 0 funded and final; epoch 1 confirmed; epoch 2 funding only in the mempool when the
    #  signer makes a CPFP chain spend (the child is later dropped); epoch 3 confirmed and spent,
    #  then its funding is reorged out before the restore and the payer re-pays afterwards.
    emit(0, b'f1/spend0', 'pre_loss_final_coin')
    emit(1, b'f1/spend1', 'pre_loss_confirmed_coin')
    emit(2, b'f1/cpfp2-unconfirmed', 'pre_loss_chain_spend_of_mempool_funding')
    emit(3, b'f1/spend3-later-reorged', 'pre_loss_spend_then_funding_reorged')
    funded_at_restore_height = {0, 1}
    if rule == 'r89':
        box[0] = box[0].restored(funded_at_restore_height)
    else:
        box[0] = box[0].restored_band(f_fin_obs, cap)
    emit(2, b'f1/sweep2-after-late-confirm', 'post_restore_late_confirmed')
    emit(3, b'f1/sweep3-repaid-outpoint', 'post_restore_repaid')
    emit(4, b'f1/spend4-new-invoice', 'post_restore_new_epoch')
    return pub


def geom(rng, p):
    k = 0
    while rng.random() >= p:
        k += 1
    return k


def poisson(rng, lam):
    lim, k, p = math.exp(-lam), 0, 1.0
    while True:
        p *= rng.random()
        if p <= lim:
            return k
        k += 1


def trial(rng, lam, D, cap, q_reorg, T=320, p_chain=0.20, p_drop=0.30):
    loss = rng.randrange(T // 2, T)
    restore = loss + rng.randint(0, 6)
    eps, heap, f_fin = [], [], -1
    for t in range(loss):
        while heap and heap[0][0] <= t:
            f_fin = max(f_fin, heapq.heappop(heap)[1])
        for _ in range(poisson(rng, lam)):
            e = len(eps)
            if e - f_fin > cap:
                continue
            seen = t + 1
            conf = seen + geom(rng, 0.5)
            reorg = repay_seen = repay_conf = None
            if rng.random() < q_reorg:
                reorg = conf + rng.randint(1, D - 1)
                repay_seen = reorg + 1 + geom(rng, 0.5)
                repay_conf = repay_seen + geom(rng, 0.5)
                final = repay_conf + D
            else:
                final = conf + D
            heapq.heappush(heap, (final, e))
            spend = None
            if seen < loss:
                spend = seen if rng.random() < p_chain else conf + geom(rng, 0.3)
                if spend >= loss:
                    spend = None
            eps.append((f_fin, seen, conf, reorg, repay_seen, repay_conf, spend))
    while heap and heap[0][0] <= restore:
        f_fin = max(f_fin, heapq.heappop(heap)[1])
    out = {r: [0, 0, 0] for r in RULES}
    lemma = True
    for e, (f_open, seen, conf, reorg, repay_seen, repay_conf, spend) in enumerate(eps):
        lemma = lemma and f_open <= f_fin and e <= f_fin + cap
        old_sig = spend is not None
        dropped = old_sig and spend < conf and rng.random() < p_drop
        if reorg is None:
            in_q = conf <= restore
            coin = (not old_sig) or dropped
        else:
            in_q = (conf <= restore < reorg) or repay_conf <= restore
            coin = repay_seen >= loss and not (old_sig and spend >= reorg)
        if not coin:
            continue
        for r, band in (('r89', None), ('band', f_fin + cap), ('band_tight', f_fin + cap - 1)):
            unknown = in_q if band is None else e <= band
            if unknown:
                out[r][1] += 1
            else:
                out[r][2] += 1
                if old_sig:
                    out[r][0] += 1
    return out, lemma


def lemma_check(kind):
    s = z3.Solver()
    e, fo, fobs, c = z3.Ints('e f_open f_obs c')
    s.add(c >= 1, fo >= -1, fobs >= -1, e >= 0, e - fo <= c)
    if kind == 'band_c':
        s.add(fo <= fobs, e > fobs + c)
    elif kind == 'band_c_minus_1':
        s.add(fo <= fobs, e > fobs + c - 1)
    elif kind == 'band_c_r872_unfinalized_f':
        s.add(e > fobs + c)
    return str(s.check())


def bmc(rule, T=10):
    s = z3.Solver()
    s.set('timeout', 60000)
    O = [z3.Bool('O%d' % i) for i in range(T + 1)]
    S = [z3.Bool('S%d' % i) for i in range(T + 1)]
    C = [z3.Bool('C%d' % i) for i in range(T + 1)]
    U = [z3.Bool('U%d' % i) for i in range(T + 1)]
    R = [z3.Int('R%d' % i) for i in range(T + 1)]
    P = [z3.Int('P%d' % i) for i in range(T + 1)]
    W = [z3.Bool('W%d' % i) for i in range(T + 1)]
    s.add(z3.Not(O[0]), z3.Not(S[0]), z3.Not(C[0]), z3.Not(U[0]), R[0] == -1, P[0] == -1, z3.Not(W[0]))
    for i in range(T):
        a, d = z3.Int('a%d' % i), z3.Int('d%d' % i)
        s.add(a >= 0, a <= 5, d >= 0, d <= 3)
        op, see, conf, reorg, sign, rest = [a == k for k in range(6)]
        if rule == 'r89_confirmed_never_reorged':
            s.add(a != 3)
            fund_ok = C[i]
        else:
            fund_ok = S[i]
        ots_ok = z3.And(fund_ok, z3.Not(U[i]), z3.Or(R[i] == -1, R[i] == d))
        pub = z3.And(sign, ots_ok)
        s.add(O[i + 1] == z3.Or(O[i], op))
        s.add(S[i + 1] == z3.If(reorg, False, z3.Or(S[i], z3.And(see, O[i]))))
        s.add(C[i + 1] == z3.If(reorg, False, z3.Or(C[i], z3.And(conf, S[i]))))
        quarantine = O[i] if rule == 'r891_band' else C[i]
        s.add(U[i + 1] == z3.If(rest, z3.Or(U[i], quarantine), U[i]))
        s.add(R[i + 1] == z3.If(rest, -1, z3.If(pub, d, R[i])))
        s.add(P[i + 1] == z3.If(z3.And(pub, P[i] == -1), d, P[i]))
        s.add(W[i + 1] == z3.Or(W[i], z3.And(pub, P[i] != -1, P[i] != d)))
    s.add(W[T])
    return str(s.check())


def main():
    import oqs
    name = R89.slh_name(oqs)
    log('keys (%s)' % name)
    epochs = [R89.Epoch(e, R89.Slh(oqs, name)) for e in range(5)]
    checks = {}

    log('live replay with real witnesses')
    runs = {}
    for label, rule, cap in (('r89', 'r89', 3), ('r891_band_C3', 'band', 3), ('r891_band_C2', 'band', 2)):
        pub = replay(epochs, rule, cap)
        ok = all(R89.verify_spend(epochs[p['e']].program, p['witness'], p['digest'], oqs, name) for p in pub)
        runs[label] = {'pub': pub, 'verify_all': ok, 'keys': R89.analyse(pub)}
        checks[label + '_all_witnesses_verify'] = ok
    lit, band, tight = runs['r89'], runs['r891_band_C3'], runs['r891_band_C2']

    def post(run, lab):
        return [p for p in run['pub'] if p['label'] == lab][0]
    checks['r89_key2_two_ots_digests'] = lit['keys']['2']['distinct_ots_digests'] == 2
    checks['r89_key3_two_ots_digests'] = lit['keys']['3']['distinct_ots_digests'] == 2
    checks['r89_reused_forgery_below_2^64'] = all(lit['keys'][k]['log2_forgery_work'] < 64 for k in ('2', '3'))
    checks['r89_post_restore_signs_fresh_ots'] = post(lit, 'post_restore_late_confirmed')['why'] == 'fresh' and post(lit, 'post_restore_repaid')['why'] == 'fresh'
    checks['band_max_one_ots_digest_per_key'] = max(v['distinct_ots_digests'] for v in band['keys'].values()) == 1
    checks['band_forgery_256_all_keys'] = all(v['log2_forgery_work'] == 256.0 for v in band['keys'].values())
    checks['band_quarantines_epochs_2_3'] = post(band, 'post_restore_late_confirmed')['why'] == 'unknown_after_restore' and post(band, 'post_restore_repaid')['why'] == 'unknown_after_restore'
    checks['band_new_epoch_uses_ots'] = post(band, 'post_restore_new_epoch')['path'] == 'ots'
    checks['band_C_minus_1_reuses_key3_only'] = tight['keys']['3']['distinct_ots_digests'] == 2 and tight['keys']['2']['distinct_ots_digests'] == 1
    ots_wu = R89.witness_bytes(post(band, 'post_restore_new_epoch')['witness'])
    esc_wu = R89.witness_bytes(post(band, 'post_restore_late_confirmed')['witness'])

    log('monte carlo')
    rng = random.Random(0x0413F1)
    trials = 200
    cells, tot, lemma_all = [], {r: [0, 0, 0] for r in RULES}, True
    for lam in (0.5, 2.0):
        for D in (6, 100):
            for cap in (6, 1024):
                for q in (0.0, 0.3):
                    agg = {r: [0, 0, 0] for r in RULES}
                    for _ in range(trials):
                        out, lem = trial(rng, lam, D, cap, q)
                        lemma_all = lemma_all and lem
                        for r in RULES:
                            for k in range(3):
                                agg[r][k] += out[r][k]
                                tot[r][k] += out[r][k]
                    cells.append({'lambda': lam, 'D': D, 'cap': cap, 'q_reorg': q, 'reuse': {r: agg[r][0] for r in RULES}, 'escape': {r: agg[r][1] for r in RULES}, 'ots': {r: agg[r][2] for r in RULES}})
    n_trials = trials * len(cells)
    checks['mc_r89_reuse_positive'] = tot['r89'][0] > 0
    checks['mc_band_zero_reuse'] = tot['band'][0] == 0
    checks['mc_lemma_opened_within_band'] = lemma_all
    extra_esc_per_restore = (tot['band'][1] - tot['r89'][1]) / n_trials

    log('z3')
    z3_out = {
        'lemma_band_c': lemma_check('band_c'),
        'lemma_band_c_minus_1': lemma_check('band_c_minus_1'),
        'lemma_band_c_r872_unfinalized_f': lemma_check('band_c_r872_unfinalized_f'),
        'bmc_r89_mempool_or_reorg': bmc('r89'),
        'bmc_r89_confirmed_never_reorged': bmc('r89_confirmed_never_reorged'),
        'bmc_r891_band': bmc('r891_band'),
    }
    z3_expected = {
        'lemma_band_c': 'unsat', 'lemma_band_c_minus_1': 'sat', 'lemma_band_c_r872_unfinalized_f': 'sat',
        'bmc_r89_mempool_or_reorg': 'sat', 'bmc_r89_confirmed_never_reorged': 'unsat', 'bmc_r891_band': 'unsat',
    }
    checks['z3_matches_expected'] = z3_out == z3_expected

    def strip(run):
        return [{'e': p['e'], 'label': p['label'], 'path': p['path'], 'why': p['why'], 'sig_B': len(p['witness'][0])} for p in run['pub']]
    status = 'PASS' if all(checks.values()) else 'FAIL'
    verdict = ('VETO: 0413-R89-F1. R8.9c quarantines only epochs funded on chain at the restore height; a coin the lost signer spent '
               'while its funding was unconfirmed, or whose funding was reorged out and re-paid, is FRESH after restore. Live replay: '
               'keys 2/3 get 2 OTS signatures each, forgery work %s bits. MC (%d histories): R8.9 reuses %d keys; R8.9.1 band '
               'e<=F_fin_obs+C reuses 0 (C-1: %d). Extra escape spends per restore %.3f at %d WU vs %d WU OTS. Z3 %s.') % (
        [lit['keys'][k]['log2_forgery_work'] for k in ('2', '3')], n_trials, tot['r89'][0], tot['band_tight'][0],
        extra_esc_per_restore, esc_wu, ots_wu, z3_out)
    report = {
        'audit': 'Red-Team 0413-R89-F1: R8.9c restore quarantine misses mempool-funded and reorged epochs',
        'status': status, 'slh_mechanism': name,
        'replay': {k: {'spends': strip(v), 'keys': v['keys'], 'verify_all': v['verify_all']} for k, v in runs.items()},
        'weights_WU': {'ots_two_leaf_spend': ots_wu, 'escape_spend': esc_wu},
        'monte_carlo': {'trials_per_cell': trials, 'cells': cells, 'totals': {r: {'reuse': tot[r][0], 'escape': tot[r][1], 'ots': tot[r][2]} for r in RULES},
                        'extra_escape_spends_per_restore_band_vs_r89': round(extra_esc_per_restore, 4)},
        'z3': z3_out, 'z3_expected': z3_expected, 'checks': checks,
        'fix': 'R8.9.1: on restore mark UNKNOWN every e <= F_fin_obs + C (C = R8.7.3/R8.7.4 open cap); new invoices start at F_fin_obs + C + 1; requires the finalized cap, not R8.7.2 e-F<=3. 0 consensus bytes.',
        'scope': 'Imports R8.9 unmodified (fixed-sum OTS + liboqs SLH-DSA-SHA2-128s). A pre-loss OTS signature counts as published once broadcast (a dropped CPFP child was still relayed). MC: every invoice paid; geometric confirmation delay; p_chain=0.20 chain spends of unconfirmed funding, p_drop=0.30 child dropped; reorgs before finality with re-payment; restore 0..6 blocks after loss. Dual live signers remain under R8.5.',
        'verdict': verdict, 'consensus_bytes_changed': 0, 'weight_units': 0,
        'runtime_s': round(time.time() - START, 3),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    log('done')
    if status != 'PASS':
        print('FAIL: ' + ', '.join(k for k, ok in checks.items() if not ok))
        sys.exit(1)
    print('PASS: ' + verdict)


if __name__ == '__main__':
    main()

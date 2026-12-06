#!/usr/bin/env python3
'''Red-Team SIT-BIP-0413 R8.1-F1 / F2: stale-version rebroadcast and CPFP starvation.

Target: specs/drafts/sit_bip_0413_r8_1_txidfix_sighash_all.py (Turn 1327,
W-OTS-TXIDFIX-2). Imported unmodified, with its R4 signing code and the
Red-Team R8 audit it replays.

F1 (RT-ZOMBIE). Clause (ii) records the RBF lock before the first one-time
signature over the parent's outputs and forbids conflicts *afterwards*. It
says nothing about conflicting versions the wallet signed *before* the lock:
an RBF predecessor P0 (the parent P is a fee bump of P0), or an earlier
payment that fell out of mempools and was abandoned before P was built. Both
are valid, ALL-signed, witness-only, sole-key spends. Anyone who kept P0 can
rebroadcast it once P expires or is evicted. If P0 is mined, every child
signed over txid(P) is permanently invalid. The wallet's only remedy is a
second signature from each one-time key. R8.1 admits P on every flag.

F2 (RT-CPFP-STARVE). (ii) allows fee increases by CPFP only. In R8.1's own
fixture every parent output is a one-time PQ output whose child is already
signed, so no new CPFP child exists without one-time key reuse. If the
mempool floor rises above the package feerate, the user must break the lock
(re-txid, stranding children) or reuse a one-time key: a silent footgun.

Proposed W-OTS-TXIDFIX-3 = R8.1 plus:
  (v)  FIRST-SIG: a durable per-prevout signing journal; the parent qualifies
       only if, for every input prevout, it is the only transaction the
       wallet ever signed (no RBF predecessor, abandoned send, exported PSBT
       or payjoin proposal). Otherwise children wait for depth D_f.
  (vi) ANCHOR: the parent carries at least one wallet key-path P2TR output
       (>= 330 sat, 43 B / 172 WU) that is not a one-time output, so CPFP
       never requires one-time key reuse.
Consensus is unchanged.

Model scope: real BIP-340 Schnorr and Lamport-SHA256 through R4, BIP-341
field-scope digests, a UTXO-set model for which version gets mined. There is
no mempool and no regtest node. Expiry and eviction are modeled as P leaving
the UTXO race.
'''
import copy, importlib.util, itertools, json, os, random, sys, time
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
R81_PATH = os.path.join(REPO, 'specs', 'drafts', 'sit_bip_0413_r8_1_txidfix_sighash_all.py')
SEED = 41382
T = int(os.environ.get('RT_R81_TRIALS', '6'))


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R81 = load('sit_bip_0413_r81_under_redteam', R81_PATH)
R4, RTA, D_F = R81.R4, R81.RTA, R81.D_F
ANCHOR_SAT = 330
ANCHOR_OUT_BYTES = 8 + 1 + 34


# ---------------- rules ----------------

def node(depth, e=True, parents=(), w=True, l=True, a=True, s=True, f=True, n=True):
    d = R81.gnode(depth, e, list(parents), w, l, a, s)
    d['firstsig'] = f
    d['anchor'] = n
    return d


def r82_admits(x):
    if x['depth'] >= D_F:
        return True
    return bool(R81.r81_admits(dict(x, parents=[])) and x['firstsig'] and x['anchor']
                and all(r82_admits(g) for g in x['parents']))


def r82_iter(x):
    stack = [x]
    while stack:
        g = stack.pop()
        if g['depth'] >= D_F:
            continue
        for k in ('exclusive', 'witness_only', 'locked', 'all_sig', 'sole', 'firstsig', 'anchor'):
            if not g[k]:
                return False
        stack.extend(g['parents'])
    return True


def grid():
    depths = (0, D_F - 1, D_F)
    opts = list(itertools.product(depths, *([(False, True)] * 7)))
    c = {'cases': 0, 'r81_admitted': 0, 'r82_admitted': 0, 'impl_agree': 0,
         'r82_outside_r81': 0, 'r81_admits_zombie_capable': 0, 'r81_admits_no_anchor': 0,
         'all_true_chains': 0, 'all_true_chains_admitted_r82': 0}
    for L in range(1, 4):
        for prefix in itertools.product(opts, repeat=L - 1):
            for top in depths:
                x = node(top)
                for d, e, w, l, a, s, f, n in reversed(prefix):
                    x = node(d, e, [x], w, l, a, s, f, n)
                r81, r82 = R81.r81_admits(x), r82_admits(x)
                c['cases'] += 1
                c['r81_admitted'] += int(r81)
                c['r82_admitted'] += int(r82)
                c['impl_agree'] += int(r82 == r82_iter(x))
                c['r82_outside_r81'] += int(r82 and not r81)
                if r81 and not r82:
                    shallow = [p for p in prefix if p[0] < D_F]
                    if any(not p[6] for p in shallow):
                        c['r81_admits_zombie_capable'] += 1
                    if any(not p[7] for p in shallow):
                        c['r81_admits_no_anchor'] += 1
                if top == D_F and all(all(p[1:]) for p in prefix):
                    c['all_true_chains'] += 1
                    c['all_true_chains_admitted_r82'] += int(r82)
    return c


# ---------------- F1: stale-version rebroadcast with real signatures ----------------

def wallet_coin(rng, amount):
    sk = rng.randrange(1, R4.N)
    return sk, R4.coin(rng, 'schnorr', amount, R4.tr_spk(R4.schnorr_pub(sk)))


def zombie_panel(rng, ht, variant):
    out = {'trials': 0, 'p0_valid': 0, 'p_valid': 0, 'distinct_txid': 0,
           'children_valid_on_p': 0, 'children_dead_on_p0': 0,
           'p_confirmable_after_p0_mined': 0, 'stranded_children': 0,
           'r81_admits': 0, 'r82_admits': 0, 'owner_sig_bytes': None}
    for _ in range(T):
        sk, c = wallet_coin(rng, 100000)
        la, lb = R4.Lamport(rng), R4.Lamport(rng)
        if variant == 'rbf_predecessor':
            p0_out = [R4.out(50000, R4.pq_spk(la)), R4.out(48000, R4.pq_spk(lb))]
        else:
            p0_out = [R4.out(99000, R4.tr_spk(rng.randbytes(32)))]
        p0 = {'version': 2, 'locktime': 0, 'vin': [copy.deepcopy(c)], 'vout': p0_out}
        R4.sign_tx(p0, [('schnorr', sk, ht)])
        p = {'version': 2, 'locktime': 0, 'vin': [copy.deepcopy(c)],
             'vout': [R4.out(50000, R4.pq_spk(la)), R4.out(47000, R4.pq_spk(lb))]}
        R4.sign_tx(p, [('schnorr', sk, ht)])
        out['trials'] += 1
        out['p0_valid'] += int(R4.validate(p0, 'R4')[0])
        out['p_valid'] += int(R4.validate(p, 'R4')[0])
        out['owner_sig_bytes'] = len(p['vin'][0]['witness'][0])
        t0, tp = R4.txid(p0), R4.txid(p)
        out['distinct_txid'] += int(t0 != tp)
        ca = R81.child(tp, 0, 50000, la, 0x01, rng)
        cb = R81.child(tp, 1, 47000, lb, 0x01, rng)
        ok_p = R4.validate(ca, 'R4')[0] and R4.validate(cb, 'R4')[0]
        out['children_valid_on_p'] += int(ok_p)
        dead = (not R4.validate(R81.restale(ca, t0), 'R4')[0]) and (not R4.validate(R81.restale(cb, t0), 'R4')[0])
        out['children_dead_on_p0'] += int(dead)
        utxo = {(c['txid'], c['vout'])}
        for i in p0['vin']:
            utxo.discard((i['txid'], i['vout']))
        confirmable = all((i['txid'], i['vout']) in utxo for i in p['vin'])
        out['p_confirmable_after_p0_mined'] += int(confirmable)
        out['stranded_children'] += 2 * int(ok_p and not confirmable)
        flags = node(0, True, [node(D_F)], True, True, ht in R81.ALL_TYPES, True, False, True)
        out['r81_admits'] += int(R81.r81_admits(flags))
        out['r82_admits'] += int(r82_admits(flags))
    return out


# ---------------- F2: CPFP starvation in R8.1's own fixture; anchor fix ----------------

def anchor_panel(rng):
    out = {'trials': 0, 'r81_fixture_outputs': 0, 'r81_fixture_bumpable_outputs': 0,
           'anchor_parent_valid': 0, 'anchor_cpfp_valid': 0, 'anchor_cpfp_one_time_keys_used': 0,
           'anchor_bytes': ANCHOR_OUT_BYTES, 'anchor_wu': 4 * ANCHOR_OUT_BYTES, 'anchor_error': None}
    for _ in range(T):
        p, la, lb = R81.owner_parent(rng, 0x00)
        one_time = [R4.out(50000, R4.pq_spk(la)), R4.out(48000, R4.pq_spk(lb))]
        out['trials'] += 1
        out['r81_fixture_outputs'] += len(p['vout'])
        out['r81_fixture_bumpable_outputs'] += sum(1 for o in p['vout'] if o not in one_time)
        try:
            sk, c = wallet_coin(rng, 100000)
            ask = rng.randrange(1, R4.N)
            aspk = R4.tr_spk(R4.schnorr_pub(ask))
            pa = {'version': 2, 'locktime': 0, 'vin': [c],
                  'vout': [R4.out(50000, R4.pq_spk(la)), R4.out(47000, R4.pq_spk(lb)), R4.out(ANCHOR_SAT, aspk)]}
            R4.sign_tx(pa, [('schnorr', sk, 0x00)])
            out['anchor_parent_valid'] += int(R4.validate(pa, 'R4')[0])
            anc = R4.coin(rng, 'schnorr', ANCHOR_SAT, aspk)
            anc['txid'], anc['vout'], anc['witness'] = R4.txid(pa), 2, []
            sk2, c2 = wallet_coin(rng, 20000)
            cp = {'version': 2, 'locktime': 0, 'vin': [anc, c2],
                  'vout': [R4.out(19000, R4.tr_spk(rng.randbytes(32)))]}
            R4.sign_tx(cp, [('schnorr', ask, 0x00), ('schnorr', sk2, 0x00)])
            out['anchor_cpfp_valid'] += int(R4.validate(cp, 'R4')[0])
            out['anchor_cpfp_one_time_keys_used'] += sum(1 for i in cp['vin'] if i.get('kind') == 'pq')
        except Exception as exc:  # report, do not hide
            out['anchor_error'] = '%s: %s' % (type(exc).__name__, exc)
    return out


# ---------------- Z3 ----------------

def z3_models():
    res = {}
    for name in ('R81', 'R82'):
        s = z3.Solver()
        excl, wit, lock, allsig, sole, first, anchor, deep = z3.Bools('excl wit lock allsig sole first anchor deep')
        mall, selfr, acp, confl, zombie = z3.Bools('mall selfr acp confl zombie')
        s.add(z3.Not(deep), excl)
        s.add(z3.Implies(mall, z3.Not(wit)), z3.Implies(selfr, z3.Not(lock)),
              z3.Implies(acp, z3.Not(allsig)), z3.Implies(confl, z3.Not(sole)),
              z3.Implies(zombie, z3.Not(first)))
        r81 = z3.And(excl, wit, lock, allsig, sole)
        adm = r81 if name == 'R81' else z3.And(r81, first, anchor)
        s.add(adm, z3.Or(mall, selfr, acp, confl, zombie))
        res[name + '_exclusive_kill'] = str(s.check())
        # liveness: locked parent, fee floor above package, wallet budget sufficient,
        # one-time key reuse forbidden -> stuck iff no anchor
        s2 = z3.Solver()
        fee, need, budget = z3.Ints('fee need budget')
        s2.add(fee >= 0, need > fee, budget >= need - fee, lock)
        s2.add(adm if name == 'R82' else r81)
        can_bump = anchor
        s2.add(z3.Not(can_bump))
        res[name + '_cpfp_stuck'] = str(s2.check())
    return res


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    failures = []

    base = R81.grid()
    if base['cases'] != 27939 or base['impl_agree'] != base['cases']:
        failures.append('R8.1 grid replay %s' % base)

    g = grid()
    if g['cases'] != 443523 or g['impl_agree'] != g['cases']:
        failures.append('grid size/agreement %s' % g)
    if g['r82_outside_r81'] != 0 or g['r81_admits_zombie_capable'] == 0 or g['r81_admits_no_anchor'] == 0:
        failures.append('grid subset/finding %s' % g)
    if g['all_true_chains_admitted_r82'] != g['all_true_chains']:
        failures.append('grid liveness %s' % g)

    zp = {}
    for variant in ('rbf_predecessor', 'pre_lock_abandon'):
        for ht in (0x00, 0x01):
            k = '%s_0x%02x' % (variant, ht)
            v = zombie_panel(rng, ht, variant)
            zp[k] = v
            exp = {'trials': T, 'p0_valid': T, 'p_valid': T, 'distinct_txid': T,
                   'children_valid_on_p': T, 'children_dead_on_p0': T,
                   'p_confirmable_after_p0_mined': 0, 'stranded_children': 2 * T,
                   'r81_admits': T, 'r82_admits': 0}
            if any(v[key] != val for key, val in exp.items()):
                failures.append('zombie %s %s' % (k, v))

    ap = anchor_panel(rng)
    if ap['r81_fixture_bumpable_outputs'] != 0 or ap['r81_fixture_outputs'] != 2 * T:
        failures.append('F2 fixture %s' % ap)
    fix_demo = 'VERIFIED' if (ap['anchor_error'] is None and ap['anchor_parent_valid'] == T
                              and ap['anchor_cpfp_valid'] == T and ap['anchor_cpfp_one_time_keys_used'] == 0) else 'UNVERIFIED'

    zm = z3_models()
    want = {'R81_exclusive_kill': 'sat', 'R81_cpfp_stuck': 'sat', 'R82_exclusive_kill': 'unsat', 'R82_cpfp_stuck': 'unsat'}
    if zm != want:
        failures.append('z3 %s' % zm)

    stranded = sum(v['stranded_children'] for v in zp.values())
    report = {
        'finding': 'SIT-BIP-0413 R8.1-F1 RT-ZOMBIE (pre-lock signed versions rebroadcast) and R8.1-F2 RT-CPFP-STARVE (no non-one-time output to bump)',
        'target': os.path.relpath(R81_PATH, REPO),
        'seed': SEED, 'trials': T, 'D_f': D_F,
        'r81_grid_replay': base,
        'grid_r82': g,
        'zombie_panels': zp,
        'stranded_children_total': stranded,
        'anchor_panel': ap,
        'anchor_fix_demo': fix_demo,
        'z3': zm,
        'proposed_rule': {
            'W-OTS-TXIDFIX-3': 'R8.1 (i)-(iv) plus (v) FIRST-SIG: a durable per-prevout signing journal; the exclusive parent qualifies only if it is the sole transaction the wallet ever signed over each input prevout (no RBF predecessor, abandoned send, exported PSBT or payjoin proposal); and (vi) ANCHOR: at least one wallet key-path P2TR output >= 330 sat that is not a one-time output, so CPFP never needs one-time key reuse. Any failure falls back to depth D_f.',
            'cost': 'zero consensus change; +43 B (172 WU) and 330 sat per exclusive parent for (vi); (v) is wallet state only'},
        'residual': 'Wallet rules are not consensus-enforced; journals lost with a device fall back to D_f; reorgs deeper than D_f are bounded per R8.',
        'scope': 'Real BIP-340 Schnorr and Lamport-SHA256 via unmodified R4; UTXO-set race model; no mempool/regtest; expiry/eviction modeled abstractly.',
        'elapsed_s': round(time.time() - t0, 2),
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    if not failures:
        print('PASS: R8.1-F1 zombie predecessor admitted by R8.1 in %d/%d parents (0x00/0x01, RBF-predecessor and pre-lock-abandon), %d children stranded, R8.2 admits 0; F2: R8.1 fixture has %d bumpable outputs of %d; anchor fix %s; grid %d chains R8.2 subset R8.1 (zombie-capable admitted by R8.1: %d); Z3 %s'
              % (sum(v['r81_admits'] for v in zp.values()), 4 * T, stranded,
                 ap['r81_fixture_bumpable_outputs'], ap['r81_fixture_outputs'], fix_demo,
                 g['cases'], g['r81_admits_zombie_capable'], zm))
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()

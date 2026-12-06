#!/usr/bin/env python3
'''SIT-BIP-0413 R8.2: wallet rule W-OTS-TXIDFIX-4; R6 consensus unchanged.

Answers Red-Team 0413-R81-F1/F2 (implementation/redteam/
sit_bip_0413_r81_f1_zombie_predecessor_audit.py). F1: a version of the parent
signed before the RBF lock (RBF predecessor, abandoned send) can be
rebroadcast and mined after the final parent expires, stranding every
one-time child. F2: R8.1's fixture parent has no output the wallet can bump
by CPFP without reusing a one-time key.

The Red-Team fix W-OTS-TXIDFIX-3 adds (v) a per-prevout signing journal and
(vi) a 330-sat key-path anchor. R8.2 keeps both and closes three ways in
which a journal reports a first signature while an earlier one exists:

  (v-a) WRITE-AHEAD: the journal entry (prevout -> txid) is made durable
        before the signature leaves the signer. With write-after logging,
        a crash between release and logging hides the signature.
  (v-b) RESTORE TAINT: a wallet restored from a backup or seed marks every
        prevout it holds at restore time as unknown-history. Those
        prevouts never qualify; their children wait for depth D_f. An
        older journal copy cannot show signatures made after the backup.
  (v-c) SINGLE SIGNER: the exemption applies only when one declared device
        holds the signing key. Multi-device wallets fall back to D_f
        unless they replicate the journal synchronously (not modelled).
  (vi-a) CHANGE IS THE ANCHOR: an existing change output to a wallet
        key-path P2TR key satisfies (vi) at no extra cost. A dedicated
        330-sat keyed anchor (43 B, 172 WU) is added only to parents with
        no change. Keyless anchors (P2A, OP_TRUE) are not accepted: any
        third party can attach descendants to them.

Residual, measured below: a seed clone the original device does not know
about can sign a conflicting pre-lock spend. No wallet-local rule detects
that; R8.2 states it as a user-visible limit.

Model scope: real BIP-340 Schnorr and Lamport-SHA256 via the unmodified R4
draft, imported through the unmodified Red-Team audit; journal crash,
restore and multi-device events are simulated; no mempool, no regtest.
'''
import copy, importlib.util, itertools, json, os, random, sys, time
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
RT_PATH = os.path.join(REPO, 'implementation', 'redteam', 'sit_bip_0413_r81_f1_zombie_predecessor_audit.py')
SEED = 41383
T = int(os.environ.get('OTS_R82_TRIALS', '6'))
L3 = int(os.environ.get('OTS_R82_L3_SAMPLES', '150000'))


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


RT = load('sit_bip_0413_rt_r81f1_for_r82', RT_PATH)
R81, R4, D_F = RT.R81, RT.R4, RT.D_F
ANCHOR_SAT = 330
CHANGE = 17000
KEYED_ANCHOR_BYTES = 8 + 1 + 34
P2A_BYTES = 8 + 1 + 4
GOOD = ('exclusive', 'witness_only', 'locked', 'all_sig', 'sole', 'firstsig', 'anchor')


# ---------------- journal model ----------------

def prevouts(tx):
    return [(i['txid'], i['vout']) for i in tx['vin']]


class Journal:
    def __init__(self, devices=1, wal=True):
        self.rec, self.taint, self.devices, self.wal = {}, set(), devices, wal

    def _log(self, tid, tx):
        for p in prevouts(tx):
            self.rec.setdefault(p, set()).add(tid)

    def sign(self, tx, specs, crash=False):
        '''Return the released tx, or None if the signature never left the signer.'''
        tid = R4.txid(tx)
        if self.wal:
            self._log(tid, tx)
            if crash:
                return None
            R4.sign_tx(tx, specs)
        else:
            R4.sign_tx(tx, specs)
            if crash:
                return tx
            self._log(tid, tx)
        if R4.txid(tx) != tid:
            raise RuntimeError('txid changed by signing')
        return tx

    def reads_first(self, tx):
        tid = R4.txid(tx)
        return all(self.rec.get(p) == {tid} for p in prevouts(tx))

    def tainted(self, tx):
        return bool(set(prevouts(tx)) & self.taint)

    def restored(self, held):
        j = copy.deepcopy(self)
        j.taint |= set(held)
        return j


# ---------------- rule ----------------

def snode(depth, parents=(), e=True, w=True, l=True, a=True, s=True, f=True, n=True,
          wal=True, taint=False, single=True):
    x = RT.node(depth, e, list(parents), w, l, a, s, f, n)
    x.update(wal=wal, taint=taint, single=single)
    return x


def r82_admits(x):
    if x['depth'] >= D_F:
        return True
    return bool(RT.r82_admits(dict(x, parents=[])) and x['wal'] and not x['taint'] and x['single']
                and all(r82_admits(g) for g in x['parents']))


def r82_iter(x):
    stack = [x]
    while stack:
        g = stack.pop()
        if g['depth'] >= D_F:
            continue
        if not all(g[k] for k in GOOD) or not g['wal'] or g['taint'] or not g['single']:
            return False
        stack.extend(g['parents'])
    return True


def grid(rng):
    depths = (0, D_F - 1, D_F)
    opts = list(itertools.product(depths, *([(False, True)] * 10)))
    c = {'cases': 0, 'opts_per_level': len(opts), 'l3_samples': L3, 'r81_admitted': 0,
         'txidfix3_admitted': 0, 'r82_admitted': 0, 'impl_agree': 0, 'r82_outside_txidfix3': 0,
         'r82_outside_r81': 0, 'txidfix3_admits_untrusted_journal': 0,
         'all_good_chains': 0, 'all_good_admitted_r82': 0}

    def run(prefix, top):
        x = snode(top)
        for d, e, w, l, a, s, f, n, wal, clean, single in reversed(prefix):
            x = snode(d, [x], e, w, l, a, s, f, n, wal, not clean, single)
        r81, fix3, r82 = R81.r81_admits(x), RT.r82_admits(x), r82_admits(x)
        c['cases'] += 1
        c['r81_admitted'] += int(r81)
        c['txidfix3_admitted'] += int(fix3)
        c['r82_admitted'] += int(r82)
        c['impl_agree'] += int(r82 == r82_iter(x))
        c['r82_outside_txidfix3'] += int(r82 and not fix3)
        c['r82_outside_r81'] += int(r82 and not r81)
        c['txidfix3_admits_untrusted_journal'] += int(fix3 and not r82)
        if top == D_F and all(all(p[1:]) for p in prefix):
            c['all_good_chains'] += 1
            c['all_good_admitted_r82'] += int(r82)

    for top in depths:
        run((), top)
    for p in opts:
        for top in depths:
            run((p,), top)
    for _ in range(L3):
        run((rng.choice(opts), rng.choice(opts)), rng.choice(depths))
    good = [o for o in opts if all(o[1:])]
    for p in itertools.product(good, repeat=2):
        run(p, D_F)
    return c, len(good)


# ---------------- transactions ----------------

def make_p(c, la, lb, cspk):
    return {'version': 2, 'locktime': 0, 'vin': [copy.deepcopy(c)],
            'vout': [R4.out(50000, R4.pq_spk(la)), R4.out(30000, R4.pq_spk(lb)), R4.out(CHANGE, cspk)]}


def make_p0(rng, c, la, lb, variant):
    if variant == 'rbf_predecessor':
        vout, lt = [R4.out(50000, R4.pq_spk(la)), R4.out(48000, R4.pq_spk(lb))], 0
    elif variant == 'pre_lock_abandon':
        vout, lt = [R4.out(99000, R4.tr_spk(rng.randbytes(32)))], 0
    else:
        vout, lt = [R4.out(99000, R4.tr_spk(rng.randbytes(32)))], 900000
    return {'version': 2, 'locktime': lt, 'vin': [copy.deepcopy(c)], 'vout': vout}


def children_on(p, la, lb, rng):
    tp = R4.txid(p)
    return R81.child(tp, 0, 50000, la, 0x01, rng), R81.child(tp, 1, 30000, lb, 0x01, rng)


SCEN = ('rbf_predecessor', 'pre_lock_abandon', 'timelocked_presigned', 'stale_restore', 'multi_device',
        'write_after_crash', 'wal_crash', 'undeclared_clone', 'honest')
P0_OF = {'rbf_predecessor': 'rbf_predecessor', 'pre_lock_abandon': 'pre_lock_abandon',
         'timelocked_presigned': 'timelocked_presigned', 'stale_restore': 'rbf_predecessor',
         'multi_device': 'pre_lock_abandon', 'write_after_crash': 'rbf_predecessor',
         'wal_crash': 'rbf_predecessor', 'undeclared_clone': 'pre_lock_abandon', 'honest': None}
# released; admits under r81, txidfix3, r82; stranded children per trial under r81, txidfix3, r82
EXPECT = {'rbf_predecessor': (1, 1, 0, 0, 2, 0, 0), 'pre_lock_abandon': (1, 1, 0, 0, 2, 0, 0),
          'timelocked_presigned': (1, 1, 0, 0, 2, 0, 0), 'stale_restore': (1, 1, 1, 0, 2, 2, 0),
          'multi_device': (1, 1, 1, 0, 2, 2, 0), 'write_after_crash': (1, 1, 1, 0, 2, 2, 0),
          'wal_crash': (0, 1, 0, 0, 0, 0, 0), 'undeclared_clone': (1, 1, 1, 1, 2, 2, 2),
          'honest': (0, 1, 1, 1, 0, 0, 0)}
GAPS = ('stale_restore', 'multi_device', 'write_after_crash')


def journal_panel(rng, scen):
    o = {'trials': 0, 'p0_released': 0, 'p0_valid': 0, 'p_valid': 0, 'children_valid_on_p': 0,
         'children_dead_on_p0': 0, 'r81_admits': 0, 'txidfix3_admits': 0, 'r82_admits': 0,
         'stranded_r81': 0, 'stranded_txidfix3': 0, 'stranded_r82': 0, 'r82_conservative_fallback': 0}
    for _ in range(T):
        sk, c = RT.wallet_coin(rng, 100000)
        la, lb = R4.Lamport(rng), R4.Lamport(rng)
        cspk = R4.tr_spk(R4.schnorr_pub(rng.randrange(1, R4.N)))
        held = [(c['txid'], c['vout'])]
        spec = [('schnorr', sk, 0x00)]
        p = make_p(c, la, lb, cspk)
        p0 = make_p0(rng, c, la, lb, P0_OF[scen]) if P0_OF[scen] else None
        released = False
        if scen in ('rbf_predecessor', 'pre_lock_abandon', 'timelocked_presigned'):
            J = Journal()
            released = J.sign(p0, spec) is not None
            J.sign(p, spec)
        elif scen == 'stale_restore':
            J0 = Journal()
            backup = copy.deepcopy(J0)
            released = J0.sign(p0, spec) is not None
            J = backup.restored(held)
            J.sign(p, spec)
        elif scen == 'multi_device':
            other, J = Journal(devices=2), Journal(devices=2)
            released = other.sign(p0, spec) is not None
            J.sign(p, spec)
        elif scen == 'write_after_crash':
            J = Journal(wal=False)
            released = J.sign(p0, spec, crash=True) is not None
            J.sign(p, spec)
        elif scen == 'wal_crash':
            J = Journal()
            released = J.sign(p0, spec, crash=True) is not None
            J.sign(p, spec)
        elif scen == 'undeclared_clone':
            J = Journal()
            clone = J.restored(held)
            released = clone.sign(p0, spec) is not None
            J.sign(p, spec)
        else:
            J = Journal()
            J.sign(p, spec)
        flags = snode(0, [snode(D_F)], f=J.reads_first(p), n=True, wal=J.wal, taint=J.tainted(p),
                      single=(J.devices == 1))
        adm = {'r81': R81.r81_admits(flags), 'txidfix3': RT.r82_admits(flags), 'r82': r82_admits(flags)}
        o['trials'] += 1
        o['p_valid'] += int(R4.validate(p, 'R4')[0])
        ca, cb = children_on(p, la, lb, rng)
        okp = R4.validate(ca, 'R4')[0] and R4.validate(cb, 'R4')[0]
        o['children_valid_on_p'] += int(okp)
        dead = False
        if released:
            o['p0_released'] += 1
            o['p0_valid'] += int(R4.validate(p0, 'R4')[0])
            t0 = R4.txid(p0)
            dead = (not R4.validate(R81.restale(ca, t0), 'R4')[0]) and (not R4.validate(R81.restale(cb, t0), 'R4')[0])
            o['children_dead_on_p0'] += int(dead)
        for k, a in adm.items():
            o[k + '_admits'] += int(bool(a))
            o['stranded_' + k] += 2 * int(bool(a) and released and bool(okp) and dead)
        if not adm['r82'] and not released:
            o['r82_conservative_fallback'] += 1
    return o


def anchor_panel(rng):
    o = {'trials': 0, 'change_parent_valid': 0, 'change_cpfp_valid': 0, 'change_cpfp_inputs': 0,
         'change_cpfp_pq_inputs': 0, 'change_extra_parent_bytes': 0,
         'keyed_parent_valid': 0, 'keyed_cpfp_valid': 0, 'keyed_cpfp_pq_inputs': 0,
         'keyed_extra_parent_bytes': KEYED_ANCHOR_BYTES, 'keyed_extra_parent_wu': 4 * KEYED_ANCHOR_BYTES,
         'keyless_parent_valid': 0, 'keyless_third_party_child_valid': 0,
         'p2a_bytes_if_used': P2A_BYTES, 'error': None}
    for _ in range(T):
        o['trials'] += 1
        try:
            sk, c = RT.wallet_coin(rng, 100000)
            la, lb = R4.Lamport(rng), R4.Lamport(rng)
            csk = rng.randrange(1, R4.N)
            cspk = R4.tr_spk(R4.schnorr_pub(csk))
            p = make_p(c, la, lb, cspk)
            R4.sign_tx(p, [('schnorr', sk, 0x00)])
            o['change_parent_valid'] += int(R4.validate(p, 'R4')[0])
            ch = R4.coin(rng, 'schnorr', CHANGE, cspk)
            ch['txid'], ch['vout'], ch['witness'] = R4.txid(p), 2, []
            cp = {'version': 2, 'locktime': 0, 'vin': [ch],
                  'vout': [R4.out(CHANGE - 5000, R4.tr_spk(rng.randbytes(32)))]}
            R4.sign_tx(cp, [('schnorr', csk, 0x00)])
            o['change_cpfp_valid'] += int(R4.validate(cp, 'R4')[0])
            o['change_cpfp_inputs'] += len(cp['vin'])
            o['change_cpfp_pq_inputs'] += sum(1 for i in cp['vin'] if i.get('kind') == 'pq')
            # exact-amount parent: dedicated keyed anchor; CPFP needs one extra fee input
            sk2, c2 = RT.wallet_coin(rng, 100000)
            la2, lb2 = R4.Lamport(rng), R4.Lamport(rng)
            ask = rng.randrange(1, R4.N)
            aspk = R4.tr_spk(R4.schnorr_pub(ask))
            pa = {'version': 2, 'locktime': 0, 'vin': [c2],
                  'vout': [R4.out(50000, R4.pq_spk(la2)), R4.out(47000, R4.pq_spk(lb2)), R4.out(ANCHOR_SAT, aspk)]}
            R4.sign_tx(pa, [('schnorr', sk2, 0x00)])
            o['keyed_parent_valid'] += int(R4.validate(pa, 'R4')[0])
            anc = R4.coin(rng, 'schnorr', ANCHOR_SAT, aspk)
            anc['txid'], anc['vout'], anc['witness'] = R4.txid(pa), 2, []
            sk3, c3 = RT.wallet_coin(rng, 20000)
            kp = {'version': 2, 'locktime': 0, 'vin': [anc, c3],
                  'vout': [R4.out(19000, R4.tr_spk(rng.randbytes(32)))]}
            R4.sign_tx(kp, [('schnorr', ask, 0x00), ('schnorr', sk3, 0x00)])
            o['keyed_cpfp_valid'] += int(R4.validate(kp, 'R4')[0])
            o['keyed_cpfp_pq_inputs'] += sum(1 for i in kp['vin'] if i.get('kind') == 'pq')
            # keyless anchor: a third party with no key spends it
            sk4, c4 = RT.wallet_coin(rng, 100000)
            la3, lb3 = R4.Lamport(rng), R4.Lamport(rng)
            pk = {'version': 2, 'locktime': 0, 'vin': [c4],
                  'vout': [R4.out(50000, R4.pq_spk(la3)), R4.out(46670, R4.pq_spk(lb3)),
                           R4.out(ANCHOR_SAT, R4.OPTRUE_SPK)]}
            R4.sign_tx(pk, [('schnorr', sk4, 0x00)])
            o['keyless_parent_valid'] += int(R4.validate(pk, 'R4')[0])
            anc2 = R4.coin(rng, 'optrue', ANCHOR_SAT, R4.OPTRUE_SPK)
            anc2['txid'], anc2['vout'], anc2['witness'] = R4.txid(pk), 2, [bytes([0x51])]
            att = {'version': 2, 'locktime': 0, 'vin': [anc2], 'vout': [R4.out(230, R4.ATT_SPK)]}
            o['keyless_third_party_child_valid'] += int(R4.validate(att, 'R4')[0])
        except Exception as exc:  # report, do not hide
            o['error'] = '%s: %s' % (type(exc).__name__, exc)
    return o


# ---------------- Z3 ----------------

def z3_models():
    res = {}
    B = z3.Bools
    excl, wit, lock, allsig, sole, anchor, deep = B('excl wit lock allsig sole anchor deep')
    jrec, first_true, wal, taint, single = B('jrec first_true wal taint single')
    mall, selfr, acp, confl, zombie = B('mall selfr acp confl zombie')
    restore_gap, multidev_gap, crash_gap = B('restore_gap multidev_gap crash_gap')
    gaps = {'restore': restore_gap, 'multidev': multidev_gap, 'crash': crash_gap}
    base = [z3.Not(deep), excl,
            z3.Implies(mall, z3.Not(wit)), z3.Implies(selfr, z3.Not(lock)),
            z3.Implies(acp, z3.Not(allsig)), z3.Implies(confl, z3.Not(sole)),
            z3.Implies(zombie, z3.Not(first_true)),
            z3.Implies(z3.And(jrec, z3.Not(first_true)), z3.Or(restore_gap, multidev_gap, crash_gap)),
            z3.Implies(restore_gap, taint), z3.Implies(multidev_gap, z3.Not(single)),
            z3.Implies(crash_gap, z3.Not(wal))]
    r81 = z3.And(excl, wit, lock, allsig, sole)
    fix3 = z3.And(r81, jrec, anchor)
    rules = {'TXIDFIX3': fix3, 'R82': z3.And(fix3, wal, z3.Not(taint), single)}
    attacks = z3.Or(mall, selfr, acp, confl, zombie)
    for name, adm in rules.items():
        checks = [('kill', attacks), ('zombie', zombie), ('honest_live', z3.Not(attacks))]
        for g, gv in gaps.items():
            others = [v for k, v in gaps.items() if k != g]
            checks.append(('zombie_via_' + g, z3.And(zombie, gv, z3.Not(z3.Or(*others)))))
        for tag, extra in checks:
            s = z3.Solver()
            s.add(*base)
            s.add(adm, extra)
            res['%s_%s' % (name, tag)] = str(s.check())
    return res


Z3_WANT = {'TXIDFIX3_kill': 'sat', 'TXIDFIX3_zombie': 'sat', 'TXIDFIX3_honest_live': 'sat',
           'TXIDFIX3_zombie_via_restore': 'sat', 'TXIDFIX3_zombie_via_multidev': 'sat',
           'TXIDFIX3_zombie_via_crash': 'sat',
           'R82_kill': 'unsat', 'R82_zombie': 'unsat', 'R82_honest_live': 'sat',
           'R82_zombie_via_restore': 'unsat', 'R82_zombie_via_multidev': 'unsat',
           'R82_zombie_via_crash': 'unsat'}


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    failures = []

    rt_grid = RT.grid()
    if rt_grid['cases'] != 443523 or rt_grid['impl_agree'] != rt_grid['cases'] or rt_grid['r82_outside_r81'] != 0:
        failures.append('red-team grid replay %s' % rt_grid)
    rt_z3 = RT.z3_models()
    if rt_z3 != {'R81_exclusive_kill': 'sat', 'R81_cpfp_stuck': 'sat', 'R82_exclusive_kill': 'unsat', 'R82_cpfp_stuck': 'unsat'}:
        failures.append('red-team z3 replay %s' % rt_z3)

    g, ngood = grid(rng)
    exp_cases = 3 + 3 * g['opts_per_level'] + L3 + ngood * ngood
    if g['cases'] != exp_cases or g['impl_agree'] != g['cases']:
        failures.append('grid size/agreement %s (want %d)' % (g, exp_cases))
    if g['r82_outside_txidfix3'] or g['r82_outside_r81'] or g['txidfix3_admits_untrusted_journal'] == 0:
        failures.append('grid subset/finding %s' % g)
    if g['all_good_admitted_r82'] != g['all_good_chains'] or g['all_good_chains'] == 0:
        failures.append('grid liveness %s' % g)

    panels = {s: journal_panel(rng, s) for s in SCEN}
    for s, v in panels.items():
        rel, a81, afx, a82, s81, sfx, s82 = EXPECT[s]
        want = {'trials': T, 'p_valid': T, 'children_valid_on_p': T, 'p0_released': rel * T,
                'children_dead_on_p0': rel * T, 'r81_admits': a81 * T, 'txidfix3_admits': afx * T,
                'r82_admits': a82 * T, 'stranded_r81': s81 * T, 'stranded_txidfix3': sfx * T,
                'stranded_r82': s82 * T}
        if s != 'timelocked_presigned':
            want['p0_valid'] = rel * T
        if s == 'wal_crash':
            want['r82_conservative_fallback'] = T
        bad = {k: (v[k], w) for k, w in want.items() if v[k] != w}
        if bad:
            failures.append('panel %s %s' % (s, bad))

    ap = anchor_panel(rng)
    want_a = {'change_parent_valid': T, 'change_cpfp_valid': T, 'change_cpfp_inputs': T,
              'change_cpfp_pq_inputs': 0, 'keyed_parent_valid': T, 'keyed_cpfp_valid': T,
              'keyed_cpfp_pq_inputs': 0, 'keyless_parent_valid': T, 'keyless_third_party_child_valid': T,
              'error': None}
    bad = {k: (ap[k], w) for k, w in want_a.items() if ap[k] != w}
    if bad:
        failures.append('anchor %s' % bad)

    zm = z3_models()
    if zm != Z3_WANT:
        failures.append('z3 %s' % {k: zm.get(k) for k in Z3_WANT if zm.get(k) != Z3_WANT[k]})

    gap_fix3 = sum(panels[s]['txidfix3_admits'] for s in GAPS)
    gap_r82 = sum(panels[s]['r82_admits'] for s in GAPS)
    gap_strand = sum(panels[s]['stranded_txidfix3'] for s in GAPS)
    vis_r82 = sum(panels[s]['r82_admits'] for s in ('rbf_predecessor', 'pre_lock_abandon', 'timelocked_presigned'))
    report = {
        'proposal': 'SIT-BIP-0413 R8.2: W-OTS-TXIDFIX-4 = Red-Team TXIDFIX-3 (v) journal + (vi) anchor, plus (v-a) write-ahead logging, (v-b) restore taint, (v-c) single declared signer, (vi-a) wallet key-path change output accepted as the CPFP anchor; keyless anchors refused; R6 consensus unchanged',
        'answers': 'Red-Team 0413-R81-F1 (zombie predecessor) and R81-F2 (CPFP starvation)',
        'imports_unmodified': [os.path.relpath(RT_PATH, REPO)],
        'seed': SEED, 'trials': T, 'D_f': D_F,
        'redteam_replay': {'grid': rt_grid, 'z3': rt_z3},
        'grid_r82': g,
        'journal_panels': panels,
        'journal_gap_summary': {'scenarios': list(GAPS), 'txidfix3_admits': gap_fix3, 'r82_admits': gap_r82,
                                'txidfix3_stranded_children': gap_strand,
                                'residual_undeclared_clone_stranded': panels['undeclared_clone']['stranded_r82']},
        'anchor_panel': ap,
        'z3': zm,
        'rule_text': {
            'W-OTS-TXIDFIX-4': 'an unconfirmed wallet-exclusive parent substitutes for depth D_f only if R8.1 (i)-(iv) hold and: (v) for every input prevout the signing journal holds exactly one txid, the parent txid; (v-a) each journal entry is durable before the signature leaves the signer; (v-b) no input prevout was held when the wallet was last restored from a backup or seed; (v-c) the wallet declares exactly one signing device for the input keys; (vi) the parent has at least one output, at least 330 sat, that the wallet can spend by a key-path signature without any one-time key (an existing change output qualifies; otherwise add a dedicated 330-sat key-path P2TR anchor); keyless outputs (P2A, OP_TRUE) never qualify. Parents of the parent satisfy the same rule recursively or sit at depth >= D_f. Any failure falls back to depth D_f.',
            'unchanged': 'R6 consensus; R8.1 (i)-(iv); W-42-SELF, W-42-SOLE, W-OTS-DEPTH, W-OTS-NOREPAY, W-OTS-MP, W-OTS-CHAIN-2, W-OTS-FREEZE'},
        'cost': 'zero consensus change; 0 extra bytes for parents that already pay change to a wallet key-path output; +43 B (172 WU) and 330 sat for exact-amount parents; restored or multi-device coins wait for D_f',
        'residual': 'An undeclared clone of the seed that signs a conflicting pre-lock spend is invisible to the original device; the loss is limited to that parent s one-time children. Wallet rules are not consensus-enforced. Reorgs deeper than D_f remain bounded per R8.',
        'scope': 'Real BIP-340 Schnorr and Lamport-SHA256 via unmodified R4 (through the unmodified Red-Team audit); simulated journal crash/restore/multi-device events; UTXO-race model; no mempool, no regtest; nLockTime height not enforced by the R4 model.',
        'elapsed_s': round(time.time() - t0, 2),
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    if not failures:
        print('PASS: R8.2 journal gaps (stale restore, multi-device, write-after crash): TXIDFIX-3 admits %d/%d, %d children stranded; R8.2 admits %d; journal-visible predecessors R8.2 %d/%d; WAL crash -> %d conservative D_f fallbacks; undeclared clone residual %d stranded; change-as-anchor CPFP %d/%d valid, 0 one-time keys, 0 extra parent bytes (keyed anchor %d WU); keyless anchor spent by third party %d/%d; grid %d cases, TXIDFIX-3 untrusted-journal admits %d, R8.2 subset of TXIDFIX-3 and R8.1; Z3 R82 kill %s, TXIDFIX3 zombie %s'
              % (gap_fix3, 3 * T, gap_strand, gap_r82, vis_r82, 3 * T,
                 panels['wal_crash']['r82_conservative_fallback'], panels['undeclared_clone']['stranded_r82'],
                 ap['change_cpfp_valid'], T, 4 * KEYED_ANCHOR_BYTES, ap['keyless_third_party_child_valid'], T,
                 g['cases'], g['txidfix3_admits_untrusted_journal'], zm['R82_kill'], zm['TXIDFIX3_zombie']))
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()

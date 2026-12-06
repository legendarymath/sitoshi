#!/usr/bin/env python3
'''SIT-BIP-0413 R8.1: wallet rule W-OTS-TXIDFIX-2; R6 consensus unchanged.

Answers the Red-Team R8 exclusive-branch audit
(implementation/redteam/sit_bip_0413_r8_exclusive_branch_audit.py:
RT-SELFBUMP, RT-LEGACY-MALL), the stranded-child finding left open on the
proposal matrix. R8's W-OTS-DEPTH treats an unconfirmed wallet-exclusive
parent as final. If the parent can change its txid, every one-time child
signed over its outpoints becomes permanently invalid.

R8.1 adopts the Red-Team rule W-OTS-TXIDFIX, clauses (i) and (ii), and adds
(iii) and (iv), which close two more re-txid routes:

  (i)   every input of the exclusive parent spends a witness program
        (third parties cannot malleate scriptSigs: RT-LEGACY-MALL);
  (ii)  the wallet durably records an RBF lock before the first one-time
        signature over any parent output, and afterwards refuses bumpfee,
        conflicting sends and abandon-respend. Fees rise by CPFP only, and a
        multi-device wallet replicates the lock or falls back to depth D_f
        (RT-SELFBUMP);
  (iii) NEW: every signature on every parent input uses hash type 0x00 or
        0x01. Under SINGLE, NONE or ANYONECANPAY, a party with no key can
        append an input or an output, which keeps the paired outputs but
        changes the txid;
  (iv)  NEW: every spend path of every parent input's prevout requires a
        signature that only this wallet can produce (W-42-SOLE applied to
        inputs, with no keyless, hashlock-only or timelock-only leaves).
        Otherwise a third party can get a conflicting spend of that input
        mined, so the parent can never confirm.

An exclusive parent that fails any clause gets no exemption: its children wait
for depth D_f as under R8. The depth branch is unchanged. Consensus is
unchanged and the rule adds no bytes; a 0x00 Schnorr signature is 1 byte
smaller than 0x83.

Model scope: real BIP-340 Schnorr and Lamport-SHA256 from the unmodified R4
draft. Digests follow BIP-341 field scope. The UTXO-set model is used only for
the conflict case. There is no mempool policy and no regtest node; the
Red-Team audit already measured the regtest attacks.
'''
import copy, importlib.util, itertools, json, os, random, sys, time
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
RTA_PATH = os.path.join(REPO, 'implementation', 'redteam', 'sit_bip_0413_r8_exclusive_branch_audit.py')
R4_PATH = os.path.join(HERE, 'sit_bip_0413_r4_anchor_rule.py')
SEED = 41381
T = int(os.environ.get('OTS_R81_TRIALS', '6'))


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


RTA = load('sit_bip_0413_rt_r8_exclusive', RTA_PATH)
R4 = load('sit_bip_0413_r4_for_r81', R4_PATH)
D_F = RTA.D_F
if R4.ATT_SPK is None:
    R4.ATT_XONLY = R4.schnorr_pub(R4.ATT_SK)
    R4.ATT_SPK = R4.tr_spk(R4.ATT_XONLY)
ALL_TYPES = (0x00, 0x01)


# ---------------- graph rules ----------------

def gnode(depth, exclusive=False, parents=(), witness_only=True, locked=False, all_sig=True, sole=True):
    d = RTA.node(depth, exclusive, parents, witness_only, locked)
    d['all_sig'] = all_sig
    d['sole'] = sole
    return d


def r81_admits(f):
    if f['depth'] >= D_F:
        return True
    return bool(f['exclusive'] and f['witness_only'] and f['locked'] and f['all_sig'] and f['sole']
                and all(r81_admits(g) for g in f['parents']))


def r81_iter(f):
    stack = [f]
    while stack:
        g = stack.pop()
        if g['depth'] >= D_F:
            continue
        for k in ('exclusive', 'witness_only', 'locked', 'all_sig', 'sole'):
            if not g[k]:
                return False
        stack.extend(g['parents'])
    return True


def grid():
    opts = list(itertools.product((0, D_F - 1, D_F), *([(False, True)] * 5)))
    c = {'cases': 0, 'r8_admitted': 0, 'txidfix_admitted': 0, 'r81_admitted': 0,
         'impl_agree': 0, 'r81_outside_txidfix': 0, 'txidfix_outside_r8': 0,
         'txidfix_minus_r81': 0, 'all_true_chains_admitted': 0, 'all_true_chains': 0}
    for L in range(1, 4):
        for prefix in itertools.product(opts, repeat=L - 1):
            for top in (0, D_F - 1, D_F):
                f = gnode(top)
                for d, e, w, l, a, s in reversed(prefix):
                    f = gnode(d, e, [f], w, l, a, s)
                r8, fix, r81 = RTA.r8_admits(f), RTA.txidfix_admits(f), r81_admits(f)
                c['cases'] += 1
                c['r8_admitted'] += int(r8)
                c['txidfix_admitted'] += int(fix)
                c['r81_admitted'] += int(r81)
                c['impl_agree'] += int(r81 == r81_iter(f))
                c['r81_outside_txidfix'] += int(r81 and not fix)
                c['txidfix_outside_r8'] += int(fix and not r8)
                c['txidfix_minus_r81'] += int(fix and not r81)
                if top == D_F and all(all(p[1:]) for p in prefix):
                    c['all_true_chains'] += 1
                    c['all_true_chains_admitted'] += int(r81)
    return c


# ---------------- real-signature sighash test ----------------

def owner_parent(rng, ht):
    sk = rng.randrange(1, R4.N)
    c = R4.coin(rng, 'schnorr', 100000, R4.tr_spk(R4.schnorr_pub(sk)))
    la, lb = R4.Lamport(rng), R4.Lamport(rng)
    tx = {'version': 2, 'locktime': 0, 'vin': [c],
          'vout': [R4.out(50000, R4.pq_spk(la)), R4.out(48000, R4.pq_spk(lb))]}
    R4.sign_tx(tx, [('schnorr', sk, ht)])
    return tx, la, lb


def child(ptxid, vout, amount, lam, ht, rng):
    vin = {'txid': ptxid, 'vout': vout, 'seq': 0xfffffffd, 'amount': amount,
           'spk': R4.pq_spk(lam), 'kind': 'pq', 'witness': []}
    tx = {'version': 2, 'locktime': 0, 'vin': [vin],
          'vout': [R4.out(amount - 1000, R4.tr_spk(rng.randbytes(32)))]}
    R4.sign_tx(tx, [('pq', lam, ht)])
    return tx


def restale(ch, new_txid):
    c = copy.deepcopy(ch)
    c['vin'][0]['txid'] = new_txid
    return c


def sighash_panel(rng, ht):
    out = {'trials': 0, 'parent_valid': 0, 'children_valid_on_original': 0,
           'retxid_by_mutation': {n: 0 for n, _ in R4.MUTS}, 'stranded_children': 0,
           'owner_sig_bytes': None, 'r8_admits': 0, 'txidfix_admits': 0, 'r81_admits': 0}
    for _ in range(T):
        p, la, lb = owner_parent(rng, ht)
        out['trials'] += 1
        out['parent_valid'] += int(R4.validate(p, 'R4')[0])
        out['owner_sig_bytes'] = len(p['vin'][0]['witness'][0])
        tid = R4.txid(p)
        ca = child(tid, 0, 50000, la, 0x01, rng)
        cb = child(tid, 1, 48000, lb, 0x40, rng)
        out['children_valid_on_original'] += int(R4.validate(ca, 'R4')[0] and R4.validate(cb, 'R3')[0])
        f = gnode(0, True, [gnode(D_F)], True, True, ht in ALL_TYPES, True)
        out['r8_admits'] += int(RTA.r8_admits(f))
        out['txidfix_admits'] += int(RTA.txidfix_admits(f))
        out['r81_admits'] += int(r81_admits(f))
        for name, m in R4.MUTS:
            q = m(copy.deepcopy(p), rng)
            if q is None:
                continue
            nt = R4.txid(q)
            if R4.validate(q, 'R4')[0] and nt != tid:
                out['retxid_by_mutation'][name] += 1
                if q['vout'][:2] == p['vout'][:2]:
                    dead = (not R4.validate(restale(ca, nt), 'R4')[0]) and (not R4.validate(restale(cb, nt), 'R3')[0])
                    out['stranded_children'] += 2 * int(dead)
    out['retxid_total'] = sum(out['retxid_by_mutation'].values())
    out['retxid_mutations'] = sorted(n for n, v in out['retxid_by_mutation'].items() if v)
    return out


# ---------------- clause (iv): third-party conflict ----------------

def conflict_panel(rng, variant):
    out = {'trials': 0, 'parent_valid': 0, 'conflict_valid': 0, 'parent_confirmable_after_conflict': 0,
           'stranded': 0, 'r8_admits': 0, 'txidfix_admits': 0, 'r81_admits': 0}
    for _ in range(T):
        sk = rng.randrange(1, R4.N)
        c0 = R4.coin(rng, 'schnorr', 60000, R4.tr_spk(R4.schnorr_pub(sk)))
        if variant == 'keyless_path':
            c1 = R4.coin(rng, 'optrue', 50000, R4.OPTRUE_SPK)
            psk = None
        else:
            psk = rng.randrange(1, R4.N)
            c1 = R4.coin(rng, 'schnorr', 50000, R4.tr_spk(R4.schnorr_pub(psk)))
        la = R4.Lamport(rng)
        p = {'version': 2, 'locktime': 0, 'vin': [c0, copy.deepcopy(c1)],
             'vout': [R4.out(108000, R4.pq_spk(la))]}
        R4.sign_tx(p, [('schnorr', sk, 0x00), None if psk is None else ('schnorr', psk, 0x00)])
        if psk is None:
            p['vin'][1]['witness'] = [bytes([0x51])]
        out['trials'] += 1
        out['parent_valid'] += int(R4.validate(p, 'R4')[0])
        ch = child(R4.txid(p), 0, 108000, la, 0x01, rng)
        cf = {'version': 2, 'locktime': 0, 'vin': [copy.deepcopy(c1)], 'vout': [R4.out(49000, R4.ATT_SPK)]}
        cf['vin'][0]['witness'] = []
        if psk is None:
            cf['vin'][0]['witness'] = [bytes([0x51])]
        else:
            R4.sign_tx(cf, [('schnorr', psk, 0x00)])
        out['conflict_valid'] += int(R4.validate(cf, 'R4')[0])
        utxo = {(c['txid'], c['vout']) for c in (c0, c1)}
        for i in cf['vin']:
            utxo.discard((i['txid'], i['vout']))
        confirmable = all((i['txid'], i['vout']) in utxo for i in p['vin'])
        out['parent_confirmable_after_conflict'] += int(confirmable)
        out['stranded'] += int(R4.validate(ch, 'R4')[0] and not confirmable)
        f = gnode(0, True, [gnode(D_F)], True, True, True, False)
        out['r8_admits'] += int(RTA.r8_admits(f))
        out['txidfix_admits'] += int(RTA.txidfix_admits(f))
        out['r81_admits'] += int(r81_admits(f))
    return out


# ---------------- Z3 kill model ----------------

def z3_kill():
    res = {}
    for name, rule in (('R8', 'r8'), ('TXIDFIX', 'fix'), ('R81', 'r81')):
        s = z3.Solver()
        excl, wit, lock, allsig, sole, deep = z3.Bools('excl wit lock allsig sole deep')
        mall, selfr, acp, confl = z3.Bools('legacy_mall self_replace partial_sighash third_conflict')
        s.add(z3.Not(deep), excl)
        s.add(z3.Implies(mall, z3.Not(wit)), z3.Implies(selfr, z3.Not(lock)),
              z3.Implies(acp, z3.Not(allsig)), z3.Implies(confl, z3.Not(sole)))
        adm = {'r8': excl, 'fix': z3.And(excl, wit, lock), 'r81': z3.And(excl, wit, lock, allsig, sole)}[rule]
        s.add(adm, z3.Or(mall, selfr, acp, confl))
        res[name + '_exclusive_kill'] = str(s.check())
    return res


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    failures = []

    rt_grid = RTA.graph_grid()
    rt_z3 = RTA.z3_check()
    if rt_z3 != {'R8_exclusive_branch_kill': 'sat', 'R81_txidfix_kill': 'unsat'}:
        failures.append('red-team z3 replay %s' % rt_z3)
    if rt_grid['r8_admits_txid_mutable'] == 0 or rt_grid['txidfix_admits_outside_r8'] != 0:
        failures.append('red-team grid replay %s' % rt_grid)

    g = grid()
    if g['cases'] != 27939 or g['impl_agree'] != g['cases']:
        failures.append('grid size/agreement %s' % g)
    if g['r81_outside_txidfix'] or g['txidfix_outside_r8'] or g['txidfix_minus_r81'] == 0:
        failures.append('grid subset %s' % g)
    if g['all_true_chains_admitted'] != g['all_true_chains']:
        failures.append('grid liveness %s' % g)

    sig = {('0x%02x' % ht): sighash_panel(rng, ht) for ht in (0x00, 0x01, 0x83)}
    for k, v in sig.items():
        if v['parent_valid'] != T or v['children_valid_on_original'] != T:
            failures.append('controls %s %s' % (k, v))
        if v['r8_admits'] != T or v['txidfix_admits'] != T:
            failures.append('prior rules %s %s' % (k, v))
    for k in ('0x00', '0x01'):
        v = sig[k]
        if v['retxid_total'] != 0 or v['stranded_children'] != 0 or v['r81_admits'] != T:
            failures.append('ALL parent %s %s' % (k, v))
    v = sig['0x83']
    want = ['append_attacker_input_signed_all', 'append_attacker_output_from_fee']
    if v['retxid_mutations'] != want or any(v['retxid_by_mutation'][n] != T for n in want):
        failures.append('0x83 retxid %s' % v)
    if v['stranded_children'] != 4 * T or v['r81_admits'] != 0:
        failures.append('0x83 strand %s' % v)
    if not (sig['0x00']['owner_sig_bytes'] == 64 and sig['0x83']['owner_sig_bytes'] == 65):
        failures.append('sig bytes')

    conf = {k: conflict_panel(rng, k) for k in ('keyless_path', 'coheld_key')}
    for k, v in conf.items():
        exp = {'trials': T, 'parent_valid': T, 'conflict_valid': T, 'parent_confirmable_after_conflict': 0,
               'stranded': T, 'r8_admits': T, 'txidfix_admits': T, 'r81_admits': 0}
        if v != exp:
            failures.append('conflict %s %s' % (k, v))

    zk = z3_kill()
    if zk != {'R8_exclusive_kill': 'sat', 'TXIDFIX_exclusive_kill': 'sat', 'R81_exclusive_kill': 'unsat'}:
        failures.append('z3 %s' % zk)

    report = {
        'proposal': 'SIT-BIP-0413 R8.1: W-OTS-TXIDFIX-2 = Red-Team TXIDFIX (i)(ii) + (iii) SIGHASH_ALL-only parent inputs + (iv) sole, signature-gated input paths; R6 consensus unchanged',
        'answers': 'Red-Team R8 exclusive-branch audit (RT-SELFBUMP, RT-LEGACY-MALL); stranded-child item on proposal matrix',
        'imports_unmodified': [os.path.relpath(RTA_PATH, REPO), os.path.relpath(R4_PATH, REPO)],
        'seed': SEED, 'trials': T, 'D_f': D_F,
        'redteam_replay': {'graph_grid': rt_grid, 'z3': rt_z3},
        'graph_grid_r81': g,
        'sighash_panels': sig,
        'conflict_panels': conf,
        'z3_kill': zk,
        'rule_text': {
            'W-OTS-TXIDFIX-2': 'an unconfirmed wallet-exclusive parent substitutes for depth D_f only if (i) every input spends a witness program; (ii) an RBF lock is durably recorded before the first one-time signature over any output and bumpfee/conflicting sends/abandon-respend are refused thereafter (CPFP only; multi-device wallets replicate the lock or fall back to D_f); (iii) every signature on every input uses hash type 0x00 or 0x01; (iv) every spend path of every input prevout needs a signature only this wallet can produce; parents of the parent satisfy the same rule recursively or sit at depth >= D_f',
            'unchanged': 'W-42-SELF, W-42-SOLE, W-OTS-DEPTH depth branch, W-OTS-NOREPAY, W-OTS-MP, W-OTS-CHAIN-2, W-OTS-FREEZE'},
        'cost': 'zero consensus change and zero bytes; clause (iii) replaces SINGLE|ACP (65 B Schnorr) with 0x00 (64 B)',
        'residual': 'Wallet rules are not consensus-enforced; a reorg deeper than D_f remains bounded by eps = 1e-6 at q = 3/10 per R8.',
        'scope': 'Real BIP-340 Schnorr and Lamport-SHA256 via unmodified R4; BIP-341 field-scope digests; UTXO-set model for conflicts; no mempool policy, no regtest node.',
        'elapsed_s': round(time.time() - t0, 2),
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    if not failures:
        print('PASS: R8.1 0x83 parent re-txid by %s (%d/%d each), %d children stranded; 0x00/0x01 parents 0 re-txid; keyless/co-held conflicts strand %d/%d under TXIDFIX, R8.1 admits 0; grid %d chains R8.1 subset of TXIDFIX subset of R8 (TXIDFIX-only %d); Z3 R8.1 kill unsat'
              % (','.join(want), T, T, sig['0x83']['stranded_children'], T, T, g['cases'], g['txidfix_minus_r81']))
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()

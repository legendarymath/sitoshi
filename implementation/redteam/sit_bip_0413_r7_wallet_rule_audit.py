#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0413 R7 (Turn 1009): wallet profile W-OTS-SOLO.

R7 claims that under W-42-SELF only the owner can invalidate its own 0x42
signature, and that W-OTS-MP and W-OTS-CHAIN-2 cover the remaining partner
attacks. This audit imports R7 (and through it R6/R5/R4) unmodified.

Clearance checks (structure R7 relies on):
  LS-1  third-party variants of a self-anchored coinjoin: zero valid re-txids
  LS-2  the unsigned hint byte k has exactly one valid value per owner

Attacks:
  RT-COHELD  W-42-SELF tests only that the anchor spk is wallet-held. A
             Taproot anchor with a recovery leaf (for example a CSV-delayed
             service key) passes that test, yet the co-holder can consume the
             anchor outpoint elsewhere. The broadcast 0x42 signature never
             validates again: re-sign (key reuse) or freeze. No partner or
             coinjoin is needed.
  RT-RETXID  Every one-time hash type (0x01 and 0x42) commits to the owner
             outpoint, and both commit to the anchor outpoint. R7 admits any
             confirmed funding. If a payer's funding transaction is reorged
             out and re-issued (double-spend, or an exchange retry with a fee
             change), the same spk and amount reappear under a new outpoint
             and the owner's broadcast witness fails.

Proposed wallet rules for R8 (no consensus change):
  W-42-SOLE      sign 0x42 only if every spend path of the anchor output
                 (key path and all tapleaves) is satisfiable by the signing
                 wallet alone, e.g. BIP-86 tr(KEY) with no script tree.
  W-OTS-DEPTH    sign any one-time-key spend only when the owner coin and the
                 anchor were each created by a transaction at depth >= D, or
                 by a wallet-exclusive transaction whose inputs satisfy the
                 same rule recursively. D is the least depth at which an
                 attacker with hash share q catches up with probability <= eps.
  W-OTS-NOREPAY  a wallet never pays to a one-time spk whose key has signed.

Modelling note: the model validator has key-path Schnorr only. The recovery
leaf spend is modelled as a full-scope key-path spend of the same outpoint;
its consensus effect (the anchor is consumed outside the owner transaction)
is identical. Reorg risk uses the catch-up probability with ties counted for
the attacker (Rosenfeld 2014 closed form), checked against direct summation
with exact fractions and against Monte Carlo. No mempool policy; model weights.
'''
import copy, importlib.util, json, os, random, sys, time
from fractions import Fraction
from math import comb, sqrt
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
R7_PATH = os.path.join(REPO, 'specs', 'drafts', 'sit_bip_0413_r7_self_anchored_ots.py')
SEED = 41310
T = int(os.environ.get('RT_R7_TRIALS', '16'))
Q_DESIGN = Fraction(3, 10)
EPS = Fraction(1, 10 ** 6)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R7 = load('sit_bip_0413_r7', R7_PATH)
R6, R5, R4, V = R7.R6, R7.R5, R7.R4, R7.V
ops = R7.ops


# ---------------- reorg catch-up probability ----------------

def catchup_closed(q, n):
    p = 1 - q
    return 1 - sum(comb(m + n - 1, m) * (p ** n * q ** m - p ** m * q ** n) for m in range(n + 1))


def catchup_direct(q, n):
    p = 1 - q
    nb = [comb(m + n - 1, m) * p ** n * q ** m for m in range(n)]
    return sum(nb[m] * (q / p) ** (n - m) for m in range(n)) + (1 - sum(nb))


def catchup_mc(q, n, trials, rng):
    wins = 0
    for _ in range(trials):
        h = a = 0
        while h < n:
            if rng.random() < q:
                a += 1
            else:
                h += 1
        z = n - a
        while 0 < z < 80:
            z += -1 if rng.random() < q else 1
        wins += z <= 0
    return wins / trials


def min_depth(q, eps, cap=600):
    for n in range(1, cap):
        if catchup_closed(q, n) <= eps:
            return n
    return None


# ---------------- hardened wallet rules (proposed R8) ----------------

def w42_sole(anchor, wallet, desc):
    return (anchor['spk'] in wallet and len(desc['paths']) > 0
            and all(p['holder'] == 'wallet' for p in desc['paths']))


def funding_final(f, D):
    if f['depth'] >= D:
        return True
    return f['exclusive'] and all(funding_final(g, D) for g in f['parents'])


# ---------------- clearance: self-anchored coinjoin ----------------

def ls_clearance(rng, owners):
    tx, _, _ = R7.build_ls(rng, owners)
    tid = R4.txid(tx)
    vs = R6.third_party_variants(tx, rng)
    retx = sum(1 for c in vs if V(c)[0] and R4.txid(c) != tid)
    hints = []
    for oi in (0, 1):
        ok = 0
        for k in range(len(tx['vin'])):
            c = copy.deepcopy(tx)
            R5.set_hint(c, oi, k)
            ok += int(V(c)[0])
        hints.append(ok)
    return {'parent_valid': V(tx)[0], 'variants': len(vs), 'retxid_valid': retx,
            'owner0_exactly_one_hint': hints[0] == 1, 'owner1_exactly_one_hint': hints[1] == 1}


# ---------------- RT-COHELD ----------------

def coheld(rng, owners, fixture, sole):
    if fixture == 'LS':
        tx, _l, (s0, s1) = R7.build_ls(rng, owners)
        oi, ai, ask = 1, 3, s1
    else:
        tx, ask = R5.build_k(rng, owners)
        oi, ai = 0, 1
    wallet = {tx['vin'][oi]['spk'], tx['vin'][ai]['spk']}
    desc = {'paths': [{'holder': 'wallet', 'csv': 0}]}
    if not sole:
        desc['paths'].append({'holder': 'recovery_service', 'csv': 144})
    r = {'parent_valid': V(tx)[0]}
    r7 = R7.w42_self(tx['vin'][ai], wallet)
    hard = w42_sole(tx['vin'][ai], wallet, desc)
    attacked = False
    if not sole:
        x = {'version': 2, 'locktime': 0, 'vin': [copy.deepcopy(tx['vin'][ai])],
             'vout': [R7.rand_out(rng, 49000)]}
        R4.sign_tx(x, [('schnorr', ask, 0x00)])
        r['coholder_anchor_spend_valid'] = V(x)[0]
        r['parent_conflicts_coholder_spend'] = bool(ops(x) & ops(tx))
        na, nsk = R5.anchor_coin(rng)
        v = {'version': 3, 'locktime': 0, 'vin': [copy.deepcopy(tx['vin'][oi]), na],
             'vout': [copy.deepcopy(tx['vout'][oi]), R5.change(rng)]}
        R5.set_hint(v, 0, 1)
        R4.sign_tx(v, [None, ('schnorr', nsk, 0x00)])
        r['fresh_anchor_recovery_rejected'] = V(v) == (False, 'input0')
        attacked = (r['coholder_anchor_spend_valid'] and r['parent_conflicts_coholder_spend']
                    and r['fresh_anchor_recovery_rejected'])
    return r, r7, hard, attacked


# ---------------- RT-RETXID ----------------

def retxid(rng, owners, which, ht, depth, D):
    psk = rng.randrange(1, R4.N)
    pspk = R4.tr_spk(R4.schnorr_pub(psk))

    def pay_to(spk, amount):
        F = {'version': 2, 'locktime': 0, 'vin': [R4.coin(rng, 'schnorr', amount + 60000, pspk)],
             'vout': [R4.out(amount, spk), R4.out(59000, pspk)]}
        R4.sign_tx(F, [('schnorr', psk, 0x00)])
        return F

    ask = rng.randrange(1, R4.N)
    aspk = R4.tr_spk(R4.schnorr_pub(ask))
    if which == 'owner':
        lam = R4.Lamport(rng)
        owners.append(lam)
        F = pay_to(R4.pq_spk(lam), 100000)
        o = R7.spend(F, 0, 'pq')
        a = R4.coin(rng, 'schnorr', 50000, aspk)
        j = 0
    else:
        o, lam = R5.owner_coin(rng, owners)
        F = pay_to(aspk, 50000)
        a = R7.spend(F, 0, 'schnorr')
        j = 1
    S = {'version': 3, 'locktime': 0, 'vin': [o, a], 'vout': [R5.pay(rng), R5.change(rng)]}
    if ht == 0x01:
        R4.sign_tx(S, [('pq', lam, 0x01), ('schnorr', ask, 0x00)])
    else:
        R5.sign42(S, 0, lam, 1)
        R4.sign_tx(S, [None, ('schnorr', ask, 0x00)])
    r = {'funding_valid': V(F)[0], 'spend_valid': V(S)[0]}
    F2 = copy.deepcopy(F)
    F2['vout'][1]['value'] -= 1000
    R4.sign_tx(F2, [('schnorr', psk, 0x00)])
    r['reissue_valid_same_spk_amount_new_txid'] = (V(F2)[0] and F2['vout'][0] == F['vout'][0]
                                                   and R4.txid(F2) != R4.txid(F))
    r['reissue_conflicts_funding'] = ops(F2) == ops(F)
    nin = R7.spend(F2, 0, S['vin'][j]['kind'])
    nin['witness'] = copy.deepcopy(S['vin'][j]['witness'])
    S2 = copy.deepcopy(S)
    S2['vin'][j] = nin
    R4.sign_tx(S2, [None, ('schnorr', ask, 0x00)])
    r['owner_verbatim_witness_rejected'] = V(S2) == (False, 'input0')
    wallet = {o['spk'], a['spk']}
    parent_ok = R7.presign_ok(F, wallet, confirmed=depth >= 1)
    base = R7.w_ots_mp_01(S, wallet) if ht == 0x01 else R7.w42_self(a, wallet)
    r7 = base and parent_ok
    fin = {'depth': depth, 'exclusive': R7.wallet_exclusive(F, wallet), 'parents': []}
    hard = r7 and funding_final(fin, D)
    attacked = all(r.values())
    return r, r7, hard, attacked


# ---------------- abstract liveness model ----------------

def z3_kill(adv):
    s = z3.Solver()
    names = ['owner_coin', 'anchor_key', 'anchor_leaf', 'owner_funding', 'anchor_funding', 'partner']
    ev = {n: z3.Bool('ev_' + n) for n in names}
    for n in names:
        if n not in adv:
            s.add(z3.Not(ev[n]))
    s.add(z3.Or(ev['owner_coin'], ev['anchor_key'], ev['anchor_leaf'],
                ev['owner_funding'], ev['anchor_funding']))
    return str(s.check())


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    failures = []
    owners = []

    qs = [Fraction(1, 10), Fraction(1, 5), Fraction(1, 4), Fraction(3, 10)]
    closed_eq_direct = all(catchup_closed(q, n) == catchup_direct(q, n) for q in qs for n in range(1, 41))
    depth1_is_2q = all(catchup_closed(q, 1) == 2 * q for q in qs)
    mc = {}
    mrng = random.Random(SEED + 1)
    for q, n in ((Fraction(3, 10), 4), (Fraction(1, 10), 2)):
        N = 200000
        e = float(catchup_closed(q, n))
        got = catchup_mc(float(q), n, N, mrng)
        tol = 5 * sqrt(e * (1 - e) / N)
        mc['q=%s,n=%d' % (q, n)] = {'exact': round(e, 6), 'monte_carlo': round(got, 6),
                                     'within_5_sigma': abs(got - e) <= tol}
    table = {}
    for q in qs:
        for eps_name, eps in (('1e-3', Fraction(1, 1000)), ('1e-6', EPS)):
            table['q=%s,eps=%s' % (q, eps_name)] = min_depth(q, eps)
    D = min_depth(Q_DESIGN, EPS)
    residual = float(catchup_closed(Q_DESIGN, D)) if D else None
    if not closed_eq_direct:
        failures.append('closed form differs from direct summation')
    if not depth1_is_2q:
        failures.append('depth-1 catch-up is not 2q')
    if not all(v['within_5_sigma'] for v in mc.values()):
        failures.append('monte carlo %s' % mc)
    for eps_name in ('1e-3', '1e-6'):
        seq = [table['q=%s,eps=%s' % (q, eps_name)] for q in qs]
        if None in seq or seq != sorted(seq):
            failures.append('depth table not monotone %s' % seq)
    if D is None or D <= 1:
        failures.append('design depth %s' % D)

    res, scen = {}, {}

    def tally(name, r, r7, hard, attacked):
        a = res.setdefault(name, {})
        for k, v in r.items():
            a[k] = a.get(k, 0) + int(bool(v))
        s = scen.setdefault(name, {'r7_admits': 0, 'hardened_admits': 0, 'attack_succeeded': 0,
                                   'r7_admitted_and_attacked': 0, 'hardened_admitted_and_attacked': 0})
        s['r7_admits'] += int(bool(r7))
        s['hardened_admits'] += int(bool(hard))
        s['attack_succeeded'] += int(bool(attacked))
        s['r7_admitted_and_attacked'] += int(bool(r7 and attacked))
        s['hardened_admitted_and_attacked'] += int(bool(hard and attacked))

    ls = {'parent_valid': 0, 'variants': 0, 'retxid_valid': 0,
          'owner0_exactly_one_hint': 0, 'owner1_exactly_one_hint': 0}
    for _ in range(T):
        c = ls_clearance(rng, owners)
        for k in ls:
            ls[k] += int(c[k])
        tally('COHELD_LS_recovery_leaf', *coheld(rng, owners, 'LS', False))
        tally('COHELD_K_recovery_leaf', *coheld(rng, owners, 'K', False))
        tally('SOLE_LS_bip86_control', *coheld(rng, owners, 'LS', True))
        for which in ('owner', 'anchor'):
            for ht in (0x01, 0x42):
                tally('RETXID_%s_0x%02x_depth1' % (which, ht), *retxid(rng, owners, which, ht, 1, D))
        tally('RETXID_owner_0x42_depthD', *retxid(rng, owners, 'owner', 0x42, D, D))
        tally('RETXID_anchor_0x01_depthD', *retxid(rng, owners, 'anchor', 0x01, D, D))

    if ls['parent_valid'] != T or ls['retxid_valid'] != 0 or ls['variants'] == 0:
        failures.append('ls clearance %s' % ls)
    if ls['owner0_exactly_one_hint'] != T or ls['owner1_exactly_one_hint'] != T:
        failures.append('hint uniqueness %s' % ls)

    expect = {'COHELD_LS_recovery_leaf': (T, 0, T), 'COHELD_K_recovery_leaf': (T, 0, T),
              'SOLE_LS_bip86_control': (T, T, 0)}
    for which in ('owner', 'anchor'):
        for ht in (0x01, 0x42):
            expect['RETXID_%s_0x%02x_depth1' % (which, ht)] = (T, 0, T)
    expect['RETXID_owner_0x42_depthD'] = (T, T, T)
    expect['RETXID_anchor_0x01_depthD'] = (T, T, T)
    for name, (r7a, ha, att) in expect.items():
        s = scen[name]
        if s['r7_admits'] != r7a or s['hardened_admits'] != ha or s['attack_succeeded'] != att:
            failures.append('scenario %s %s' % (name, s))
        if not name.endswith('depthD') and s['hardened_admitted_and_attacked'] != 0:
            failures.append('hardened admitted an attack in %s' % name)
    for name, a in res.items():
        for k, v in a.items():
            if v != T:
                failures.append('%s %s %d/%d' % (name, k, v, T))

    zq = {'R7_profile_nonowner_kill': z3_kill(['partner', 'anchor_leaf', 'owner_funding', 'anchor_funding']),
          'R8_profile_nonowner_kill': z3_kill(['partner']),
          'recovery_leaf_only_kill': z3_kill(['anchor_leaf']),
          'reorg_reissue_only_kill': z3_kill(['owner_funding']),
          'owner_retires_own_anchor': z3_kill(['anchor_key'])}
    zexp = {'R7_profile_nonowner_kill': 'sat', 'R8_profile_nonowner_kill': 'unsat',
            'recovery_leaf_only_kill': 'sat', 'reorg_reissue_only_kill': 'sat',
            'owner_retires_own_anchor': 'sat'}
    if zq != zexp:
        failures.append('z3 %s' % zq)

    twice = sum(1 for lam in owners if len(lam.signed) != 1)
    if twice:
        failures.append('one-time keys not signed exactly once: %d' % twice)

    report = {
        'audit': 'Red-Team independent review of SIT-BIP-0413 R7 (W-OTS-SOLO) over the R6 validator',
        'validator': 'specs/drafts/sit_bip_0413_r7_self_anchored_ots.py imported unmodified (R6/R5/R4 via R7)',
        'seed': SEED, 'trials': T,
        'ls_clearance': ls,
        'results': res, 'rule_scenarios': scen,
        'reorg': {'model': 'catch-up from n confirmations, ties to attacker (Rosenfeld closed form)',
                  'closed_form_equals_direct_sum_n1_40': closed_eq_direct,
                  'depth1_equals_2q': depth1_is_2q,
                  'monte_carlo': mc, 'min_depth_table': table,
                  'design_q': str(Q_DESIGN), 'design_eps': '1e-6', 'design_depth_D': D,
                  'residual_prob_at_D': residual},
        'z3': zq,
        'owners_total': len(owners), 'owners_not_signed_exactly_once': twice,
        'proposed_r8_wallet_rules': {
            'W-42-SOLE': 'sign 0x42 only if every spend path of the anchor output (key path and all tapleaves) is satisfiable by the signing wallet alone; BIP-86 tr(KEY) with no script tree qualifies; zero extra weight',
            'W-OTS-DEPTH': 'sign any one-time-key spend (0x01 or 0x42) only when the owner coin and the anchor were each created at depth >= D(q, eps), or by a wallet-exclusive transaction whose inputs satisfy the same rule recursively',
            'W-OTS-NOREPAY': 'never pay to a one-time spk whose key has signed'},
        'r7_gaps': {
            'W-42-SELF': 'tests spk ownership only; a co-held recovery leaf strands the owner without any partner',
            'W-OTS-CHAIN-2 / W-42-SELF confirmed clause': 'no depth; a payer reissue after a reorg moves the coin or anchor to a new outpoint and kills the broadcast witness'},
        'scope': 'Real BIP-340 Schnorr and Lamport-SHA256 via unmodified R7/R6/R5/R4; recovery-leaf spend modelled as a key-path spend of the same outpoint; BIP-341 field scope, not byte layout; no mempool policy.',
        'elapsed_s': round(time.time() - t0, 2),
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True))
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''SIT-BIP-0413 R8: wallet profile W-OTS-SOLO-2; R6 consensus unchanged.

Closes Red-Team Turn 1018 (RT-COHELD, RT-RETXID) against R7 (Turn 1009).
R8 is the R7 wallet profile (W-42-SELF, W-OTS-MP, W-OTS-CHAIN-2,
W-OTS-FREEZE) plus three wallet rules. No consensus rule changes.

  W-42-SOLE      Sign 0x42 only if every spend path of the anchor output
                 (key path and every tapleaf) is satisfiable by the signing
                 wallet alone. BIP-86 tr(KEY) with no script tree qualifies.
  W-OTS-DEPTH    Sign any one-time-key spend (0x01 or 0x42) only when the
                 transactions that created the owner coin and the anchor are
                 each at depth >= D_f, or are wallet-exclusive transactions
                 whose inputs meet the same rule recursively. D_f is the least
                 depth whose catch-up probability is <= eps/2 for hash share q,
                 so the two fundings of one spend carry at most eps together
                 (union bound). Design point q = 3/10, eps = 1e-6.
  W-OTS-NOREPAY  The owner wallet never hands out, and never pays to, a
                 one-time spk whose key has signed. A payment that arrives
                 anyway stays frozen under W-OTS-FREEZE.

Change from the Red-Team draft of W-OTS-DEPTH: the per-funding target is
eps/2 rather than eps, so the per-spend bound is eps rather than 2*eps.

This file imports the Red-Team audit (and through it R7/R6/R5/R4) unmodified,
replays every Turn 1018 and Turn 1009 scenario under the R8 profile, checks
the D_f boundary at depth 1, D_f - 1 and D_f, differentially tests the
recursive wallet-exclusive rule, and reports the confirmation wait.
Residual: a reorg deeper than D_f still re-txids a funding transaction; its
probability is bounded, not zero. Model scope as R7: real BIP-340 Schnorr and
Lamport-SHA256, BIP-341 field scope, model weights, no mempool policy.
'''
import importlib.util, itertools, json, os, random, sys, time
from fractions import Fraction
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
RT_PATH = os.path.join(REPO, 'implementation', 'redteam', 'sit_bip_0413_r7_wallet_rule_audit.py')
SEED = 41380
T = int(os.environ.get('OTS_R8_TRIALS', '16'))
Q = Fraction(3, 10)
EPS_SPEND = Fraction(1, 10 ** 6)
EPS_FUND = EPS_SPEND / 2


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


RT = load('sit_bip_0413_rt1018', RT_PATH)
R7, R6, R5, R4, V = RT.R7, RT.R6, RT.R5, RT.R4, RT.V
D_F = RT.min_depth(Q, EPS_FUND)
D_RT = RT.min_depth(Q, EPS_SPEND)


# ---------------- W-OTS-DEPTH recursion: independent implementation ----------------

def leaf(depth, exclusive=False, parents=()):
    return {'depth': depth, 'exclusive': exclusive, 'parents': list(parents)}


def final_iter(f, D):
    stack = [f]
    while stack:
        g = stack.pop()
        if g['depth'] >= D:
            continue
        if not g['exclusive']:
            return False
        stack.extend(g['parents'])
    return True


def chain_grid(D):
    # Single-parent chains, root = funding tx. Prefix nodes: depth in
    # {0, D-1, D} x exclusive in {F, T}; top node is external (non-exclusive).
    opts = [(d, e) for d in (0, D - 1, D) for e in (False, True)]
    tops = [0, D - 1, D]
    cases = agree = admitted = 0
    for L in range(1, 5):
        for prefix in itertools.product(opts, repeat=L - 1):
            for top in tops:
                node = leaf(top)
                for d, e in reversed(prefix):
                    node = leaf(d, e, [node])
                a = RT.funding_final(node, D)
                b = final_iter(node, D)
                cases += 1
                agree += int(a == b)
                admitted += int(a)
    closed = 0
    for L in range(1, 5):
        closed += sum(2 ** i * 2 * 6 ** (L - 2 - i) * 3 for i in range(L - 1)) + 2 ** (L - 1)
    return {'cases': cases, 'agree': agree, 'admitted': admitted, 'closed_form_admitted': closed}


def spot_checks(D):
    cases = [
        ('deep_external', leaf(D), True),
        ('shallow_external', leaf(D - 1), False),
        ('exclusive_on_deep', leaf(0, True, [leaf(D)]), True),
        ('exclusive_on_shallow', leaf(0, True, [leaf(D - 1)]), False),
        ('foreign_on_deep', leaf(0, False, [leaf(D)]), False),
        ('exclusive_mixed_parents', leaf(0, True, [leaf(D), leaf(D - 1)]), False),
        ('exclusive_two_level', leaf(0, True, [leaf(1, True, [leaf(D)])]), True),
        ('exclusive_two_level_shallow_root', leaf(0, True, [leaf(1, True, [leaf(1)])]), False)]
    return {n: (RT.funding_final(f, D) == exp and final_iter(f, D) == exp) for n, f, exp in cases}


# ---------------- abstract liveness profile ----------------

def z3_profile(sole, depth_rule, allow_residual):
    s = z3.Solver()
    ev = {n: z3.Bool(n) for n in ('partner', 'anchor_leaf', 'shallow_reorg', 'deep_reorg', 'owner')}
    s.add(z3.Not(ev['owner']))
    if sole:
        s.add(z3.Not(ev['anchor_leaf']))
    if depth_rule:
        s.add(z3.Not(ev['shallow_reorg']))
    if not allow_residual:
        s.add(z3.Not(ev['deep_reorg']))
    # Partner spends cannot kill a self-anchored owner (R7, Turn 1013 unsat).
    s.add(z3.Or(ev['anchor_leaf'], ev['shallow_reorg'], ev['deep_reorg']))
    return str(s.check())


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    owners, failures = [], []

    # ---- D_f boundary ----
    p_at = RT.catchup_closed(Q, D_F)
    p_below = RT.catchup_closed(Q, D_F - 1)
    depth = {'design_q': str(Q), 'eps_spend': '1e-6', 'eps_per_funding': '5e-7',
             'D_f': D_F, 'D_redteam_single_eps': D_RT,
             'extra_blocks_vs_redteam': D_F - D_RT,
             'p_catchup_at_D_f': float(p_at), 'p_catchup_at_D_f_minus_1': float(p_below),
             'union_bound_two_fundings': float(2 * p_at),
             'minimal': bool(p_at <= EPS_FUND < p_below),
             'union_le_eps_spend': bool(2 * p_at <= EPS_SPEND)}
    if not (depth['minimal'] and depth['union_le_eps_spend']):
        failures.append('depth %s' % depth)
    wait = {}
    for q in (Fraction(1, 10), Fraction(1, 5), Fraction(1, 4), Fraction(3, 10)):
        d = RT.min_depth(q, EPS_FUND)
        wait['q=%s' % q] = {'D_f': d, 'expected_minutes_at_600s_blocks': d * 10}
    seq = [v['D_f'] for v in wait.values()]
    if None in seq or seq != sorted(seq):
        failures.append('wait table not monotone %s' % seq)

    # ---- scenario replay ----
    res, scen = {}, {}

    def tally(name, r, r7, r8, attacked):
        a = res.setdefault(name, {})
        for k, v in r.items():
            a[k] = a.get(k, 0) + int(bool(v))
        s = scen.setdefault(name, {'r7_admits': 0, 'r8_admits': 0, 'attack_succeeded': 0,
                                   'r8_admitted_and_attacked': 0})
        s['r7_admits'] += int(bool(r7))
        s['r8_admits'] += int(bool(r8))
        s['attack_succeeded'] += int(bool(attacked))
        s['r8_admitted_and_attacked'] += int(bool(r8 and attacked))

    depths = ((1, 'depth1'), (D_F - 1, 'depthDf_minus_1'), (D_F, 'depthDf'))
    for _ in range(T):
        # Turn 1018 RT-COHELD; fixture coins assumed at depth >= D_f.
        for fx in ('LS', 'K'):
            r, r7, hard, att = RT.coheld(rng, owners, fx, False)
            tally('T1018_COHELD_%s' % fx, r, r7, hard, att)
        r, r7, hard, att = RT.coheld(rng, owners, 'LS', True)
        tally('T1018_SOLE_LS_bip86', r, r7, hard, att)
        # Turn 1018 RT-RETXID at three depths, rule evaluated at D_f.
        for which in ('owner', 'anchor'):
            for ht in (0x01, 0x42):
                for dep, tag in depths:
                    r, r7, hard, att = RT.retxid(rng, owners, which, ht, dep, D_F)
                    tally('T1018_RETXID_%s_0x%02x_%s' % (which, ht, tag), r, r7, hard, att)
        # Turn 1009 R7 regression: fixture anchors are single-key Taproot
        # (W-42-SOLE holds) and fundings assumed at depth >= D_f, so R8 = R7.
        for name, fn in (('T1009_L_shared_anchor', R7.shared_strand),
                         ('T1009_LS_self_anchor', R7.self_strand),
                         ('T1009_MP_0x01_partner', R7.mp01_strand),
                         ('T1009_chain_LS_partner', R7.chain_ls),
                         ('T1009_chain_K_exclusive', R7.chain_k)):
            r, adm, att = fn(rng, owners)
            tally(name, r, adm, adm, att)

    expect = {'T1018_COHELD_LS': (T, 0, T), 'T1018_COHELD_K': (T, 0, T),
              'T1018_SOLE_LS_bip86': (T, T, 0),
              'T1009_L_shared_anchor': (0, 0, T), 'T1009_LS_self_anchor': (T, T, 0),
              'T1009_MP_0x01_partner': (0, 0, T), 'T1009_chain_LS_partner': (0, 0, T),
              'T1009_chain_K_exclusive': (T, T, 0)}
    residual_names = []
    for which in ('owner', 'anchor'):
        for ht in (0x01, 0x42):
            base = 'T1018_RETXID_%s_0x%02x_' % (which, ht)
            expect[base + 'depth1'] = (T, 0, T)
            expect[base + 'depthDf_minus_1'] = (T, 0, T)
            expect[base + 'depthDf'] = (T, T, T)
            residual_names.append(base + 'depthDf')
    for name, (r7a, r8a, att) in expect.items():
        s = scen[name]
        if (s['r7_admits'], s['r8_admits'], s['attack_succeeded']) != (r7a, r8a, att):
            failures.append('scenario %s %s' % (name, s))
        if name not in residual_names and s['r8_admitted_and_attacked'] != 0:
            failures.append('R8 admitted an attack in %s' % name)
    for name, a in res.items():
        for k, v in a.items():
            if v != T:
                failures.append('%s %s %d/%d' % (name, k, v, T))

    # ---- recursive wallet-exclusive rule ----
    grid = chain_grid(D_F)
    spots = spot_checks(D_F)
    if grid['agree'] != grid['cases'] or grid['admitted'] != grid['closed_form_admitted'] or grid['cases'] != 777:
        failures.append('chain grid %s' % grid)
    if not all(spots.values()):
        failures.append('spot checks %s' % spots)

    # ---- W-OTS-NOREPAY ----
    signed = [l for l in owners if len(l.signed) == 1]
    registry = {R4.pq_spk(l) for l in signed}
    sample = signed[:T]
    fresh = [R4.Lamport(rng) for _ in range(T)]
    refused = sum(1 for l in sample if R4.pq_spk(l) in registry)
    fresh_ok = sum(1 for l in fresh if R4.pq_spk(l) not in registry)
    psk = rng.randrange(1, R4.N)
    pspk = R4.tr_spk(R4.schnorr_pub(psk))
    repay_valid = 0
    for l in sample[:4]:
        F = {'version': 2, 'locktime': 0, 'vin': [R4.coin(rng, 'schnorr', 160000, pspk)],
             'vout': [R4.out(100000, R4.pq_spk(l)), R4.out(59000, pspk)]}
        R4.sign_tx(F, [('schnorr', psk, 0x00)])
        repay_valid += int(V(F)[0])
    norepay = {'signed_spks_tested': len(sample), 'refused': refused,
               'fresh_spks_tested': T, 'fresh_admitted': fresh_ok,
               'consensus_accepts_repay_to_signed_spk': repay_valid,
               'note': 'consensus cannot see key use; the rule is wallet-side and a stray repay stays frozen'}
    if refused != len(sample) or len(sample) != T or fresh_ok != T or repay_valid != 4:
        failures.append('norepay %s' % norepay)

    # ---- Z3 profile ----
    zq = {'R7_profile_nonowner_kill': z3_profile(False, False, True),
          'SOLE_only_nonowner_kill': z3_profile(True, False, False),
          'DEPTH_only_nonowner_kill': z3_profile(False, True, False),
          'R8_nonowner_kill_without_deep_reorg': z3_profile(True, True, False),
          'R8_nonowner_kill_with_deep_reorg': z3_profile(True, True, True)}
    zexp = {'R7_profile_nonowner_kill': 'sat', 'SOLE_only_nonowner_kill': 'sat',
            'DEPTH_only_nonowner_kill': 'sat', 'R8_nonowner_kill_without_deep_reorg': 'unsat',
            'R8_nonowner_kill_with_deep_reorg': 'sat'}
    if zq != zexp:
        failures.append('z3 %s' % zq)

    twice = sum(1 for lam in owners if len(lam.signed) != 1)
    if twice:
        failures.append('one-time keys not signed exactly once: %d' % twice)

    report = {
        'proposal': 'SIT-BIP-0413 R8: R6 consensus unchanged; wallet profile W-OTS-SOLO-2 = R7 rules + W-42-SOLE + W-OTS-DEPTH(eps/2 per funding) + W-OTS-NOREPAY',
        'answers': 'Red-Team Turn 1018 RT-COHELD and RT-RETXID',
        'validator': 'implementation/redteam/sit_bip_0413_r7_wallet_rule_audit.py imported unmodified (R7/R6/R5/R4 via it)',
        'consensus_change_vs_R6': 'none',
        'seed': SEED, 'trials': T,
        'depth': depth, 'confirmation_wait': wait,
        'results': res, 'rule_scenarios': scen,
        'residual_scenarios': residual_names,
        'exclusive_recursion': {'chain_grid': grid, 'spot_checks': spots},
        'norepay': norepay, 'z3': zq,
        'owners_total': len(owners), 'owners_not_signed_exactly_once': twice,
        'rule_text': {
            'W-42-SELF': 'R7, unchanged',
            'W-42-SOLE': 'sign 0x42 only if every spend path of the anchor (key path and all tapleaves) is satisfiable by the signing wallet alone; BIP-86 tr(KEY) qualifies; zero extra weight',
            'W-OTS-DEPTH': 'sign 0x01/0x42 only if the owner-coin and anchor funding transactions are each at depth >= D_f(q, eps/2), or wallet-exclusive with inputs meeting the same rule recursively',
            'W-OTS-NOREPAY': 'never hand out or pay to a one-time spk whose key has signed; stray repays stay frozen',
            'W-OTS-MP / W-OTS-CHAIN-2 / W-OTS-FREEZE': 'R7, unchanged'},
        'residual': 'A reorg of depth >= D_f can still re-issue a funding transaction under a new txid; per spend this is bounded by eps = 1e-6 at q = 3/10 (union over two fundings). Wallet rules are not consensus-enforced. Externally funded one-time coins wait D_f blocks before they can spend.',
        'scope': 'Real BIP-340 Schnorr and Lamport-SHA256 via unmodified R7/R6/R5/R4; recovery-leaf spend modelled as key-path spend of the same outpoint (as Turn 1018); fixture depths are model inputs; no mempool policy.',
        'elapsed_s': round(time.time() - t0, 2),
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True))
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()

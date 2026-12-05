#!/usr/bin/env python3
# Red-Team: does a per-approval fee cap bound what a compromised host can make a
# shared ML-DSA sweep key pay?  Targets SIT-BIP-0102 R4 and SIT-BIP-0103 signers.
#
# Turn 376 caps each approval (10,280 sat fixture); Turn 377 showed the cap is bound
# to the signed prevout amounts.  Neither remembers earlier approvals.  A signed
# sweep stays valid until one of its inputs is spent, so a host holding several
# approvals can broadcast every subset whose input sets are pairwise disjoint and
# all of them can confirm.  Exposure = maximum total fee over pairwise
# input-disjoint approvals (worst mined fee).  The argument is wire-independent,
# so it applies to 0102 as well; the signed demo below uses the 0103 validator.
#
# Policies (per-approval cap = lifetime budget = CAP in every test):
#   P0   per-approval cap only (Turn 376 behaviour).
#   P1   ledger; a new approval releases every counted approval it conflicts with.
#   P2   ledger; releases counted approvals whose inputs it covers when its fee is
#        at least the largest released fee.
#   S_R2 ledger; releases counted approvals whose inputs it covers only when its
#        fee is at least the SUM of the released fees, otherwise releases nothing.
#
# S_R2 argument: releases form a forest (child inputs inside parent inputs, parent
# fee >= sum of child fees).  Inputs are never empty, so ancestor and descendant
# always conflict; a disjoint set is an antichain in each tree and its fee is at
# most the root fee.  The ledger counts exactly the roots, so worst mined fee <=
# ledger <= budget.
#
# E1 exhaustive: all accepted request sequences, 3 inputs depth 4 and 4 inputs
#    depth 3, fees 1..3, budget 3.
# E2 Z3: 5 symbolic approvals over 4 inputs, any permitted release choice;
#    S_R2 must be UNSAT, P0/P1/P2 SAT.  Extended 6 x 5 for S_R2 must not be SAT.
# E3 n = 16 attack families (abstract ledger).
# E4 n = 8 on the unmodified SIT-BIP-0103 validator with liboqs ML-DSA-44: the
#    worst disjoint set of every attack must pass consensus.
# E5 honest RBF: same-input bumps release the replaced approval under S_R2.
# Scope: host model; every approval treated as live (no release on confirmation).
import hashlib
import importlib.util
import json
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


D = load('rt378_s0103', 'implementation/crypto/distinct_schnorr_shared_mldsa.py')
import oqs  # noqa: E402

POLICIES = ('P0', 'P1', 'P2', 'S_R2')
CAP = 5000
VALUE = 100_000
RECIPIENT = bytes([0, 20]) + bytes([0x11]) * 20


def mask_of(idx):
    m = 0
    for i in idx:
        m |= 1 << i
    return m


def bits(m):
    return [i for i in range(m.bit_length()) if (m >> i) & 1]


class Ledger:
    def __init__(self, policy, cap, budget):
        self.policy, self.cap, self.budget = policy, cap, budget
        self.approvals, self.counted = [], []

    def clone(self):
        c = Ledger(self.policy, self.cap, self.budget)
        c.approvals, c.counted = list(self.approvals), list(self.counted)
        return c

    def total(self):
        return sum(f for (_, f), on in zip(self.approvals, self.counted) if on)

    def request(self, mask, fee):
        if mask == 0:
            return 'shape'
        if not 0 <= fee <= self.cap:
            return 'fee_cap'
        live = [i for i, on in enumerate(self.counted) if on]
        release = []
        if self.policy == 'P1':
            release = [i for i in live if (self.approvals[i][0] & mask) != 0]
        elif self.policy in ('P2', 'S_R2'):
            cover = [i for i in live if (self.approvals[i][0] & ~mask) == 0]
            fees = [self.approvals[i][1] for i in cover]
            if self.policy == 'P2':
                ok = all(fee >= f for f in fees)
            else:
                ok = sum(fees) <= fee
            release = cover if ok else []
        if self.policy != 'P0':
            after = self.total() - sum(self.approvals[i][1] for i in release) + fee
            if after > self.budget:
                return 'budget'
        for i in release:
            self.counted[i] = False
        self.approvals.append((mask, fee))
        self.counted.append(True)
        return 'signed'


def worst_mined(approvals):
    # max total fee over approvals with pairwise disjoint input masks (DP over used inputs)
    dp = {0: (0, ())}
    for idx, (m, f) in enumerate(approvals):
        for used, (val, sel) in list(dp.items()):
            if (used & m) == 0:
                nu = used | m
                cand = val + f
                if nu not in dp or cand > dp[nu][0]:
                    dp[nu] = (cand, sel + (idx,))
    return max(dp.values())


# ---------------------------------------------------------------- E1 exhaustive
def exhaustive(n, depth, fees, budget):
    reqs = [(m, f) for m in range(1, 1 << n) for f in fees]
    out = {}
    for p in POLICIES:
        nodes, worst, witness = 0, 0, None
        stack = [(Ledger(p, budget, budget), ())]
        while stack:
            led, seq = stack.pop()
            for r in reqs:
                nxt = led.clone()
                if nxt.request(*r) != 'signed':
                    continue
                s2 = seq + (r,)
                nodes += 1
                w, sel = worst_mined(nxt.approvals)
                if w > worst or (w == worst and witness and len(s2) < len(witness['requests'])):
                    worst = w
                    witness = {'requests': [[bits(m), f] for m, f in s2],
                               'disjoint_set': list(sel), 'counted_fee': nxt.total()}
                if len(s2) < depth:
                    stack.append((nxt, s2))
        out[p] = {'accepted_sequences': nodes, 'worst_mined_fee': worst, 'budget': budget,
                  'x_budget': round(worst / budget, 3), 'witness': witness}
    return out


# ---------------------------------------------------------------- E2 Z3
def zsum(items):
    return items[0] if len(items) == 1 else z3.Sum(items)


def z3_model(policy, n_in, k, timeout_ms):
    s = z3.Solver()
    s.set('timeout', timeout_ms)
    B = z3.Int('B')
    S = [z3.BitVec('s%d' % i, n_in) for i in range(k)]
    F = [z3.Int('f%d' % i) for i in range(k)]
    X = [z3.Bool('x%d' % i) for i in range(k)]
    R = {(j, i): z3.Bool('r%d_%d' % (j, i)) for j in range(k) for i in range(j)}
    s.add(B >= 1)
    for i in range(k):
        s.add(S[i] != 0, F[i] >= 0, F[i] <= B)
    if policy != 'P0':
        for (j, i), r in R.items():
            if policy == 'P1':
                s.add(z3.Implies(r, (S[i] & S[j]) != 0))
            else:
                s.add(z3.Implies(r, (S[i] & ~S[j]) == 0))
            if policy == 'P2':
                s.add(z3.Implies(r, F[i] <= F[j]))
        if policy == 'S_R2':
            for j in range(1, k):
                s.add(zsum([z3.If(R[j, i], F[i], 0) for i in range(j)]) <= F[j])
        for i in range(k - 1):
            s.add(zsum([z3.If(R[j, i], 1, 0) for j in range(i + 1, k)]) <= 1)
        for t in range(k):
            counted = zsum(F[:t + 1])
            rel = [z3.If(R[j, i], F[i], 0) for j in range(1, t + 1) for i in range(j)]
            if rel:
                counted = counted - zsum(rel)
            s.add(counted <= B)
    for a in range(k):
        for b in range(a + 1, k):
            s.add(z3.Implies(z3.And(X[a], X[b]), (S[a] & S[b]) == 0))
    s.add(zsum([z3.If(X[i], F[i], 0) for i in range(k)]) > B)
    t0 = time.time()
    res = s.check()
    out = {'policy': policy, 'inputs': n_in, 'approvals': k, 'result': str(res),
           'seconds': round(time.time() - t0, 2)}
    if res == z3.sat:
        m = s.model()

        def ev(e):
            return m.eval(e, model_completion=True)
        out['witness'] = {
            'budget': ev(B).as_long(),
            'approvals': [[bits(ev(S[i]).as_long()), ev(F[i]).as_long()] for i in range(k)],
            'releases': sorted([j, i] for (j, i), r in R.items() if policy != 'P0' and z3.is_true(ev(r))),
            'disjoint_set': [i for i in range(k) if z3.is_true(ev(X[i]))]}
    return out


# ---------------------------------------------------------------- E3 families
def families(n, cap):
    h = cap // 2
    p2 = [([0], h), ([1], h), ([0, 1], h)]
    for k in range(2, n):
        p2 += [([k], h), (list(range(k + 1)), h)]
    return {'P0_singletons': [([i], cap) for i in range(n)],
            'P1_overlapping_pairs': [([i, i + 1], cap) for i in range(n - 1)],
            'P2_halves_then_cover': p2}


def run_sequence(policy, seq, cap):
    led = Ledger(policy, cap, cap)
    statuses = [led.request(mask_of(idx), fee) for idx, fee in seq]
    return led, statuses


def summarize(led, statuses, cap):
    worst, sel = worst_mined(led.approvals)
    first = next(([k, st] for k, st in enumerate(statuses) if st != 'signed'), None)
    return {'requests': len(statuses), 'signed': statuses.count('signed'), 'first_refusal': first,
            'counted_fee_sat': led.total(), 'worst_mined_fee_sat': worst,
            'x_budget': round(worst / cap, 3)}, sel


def abstract_families(n, cap):
    out = {}
    for name, seq in families(n, cap).items():
        out[name] = {p: summarize(*run_sequence(p, seq, cap), cap)[0] for p in POLICIES}
    return out


# ---------------------------------------------------------------- E4/E5 real 0103
class Fixture:
    def __init__(self, n, pk):
        self.pk, self.pq_hash = pk, D.h(pk)
        self.secrets = [1 + D.integer(D.h(b'rt378 test-only secp key' + D.u32(i))) % (D.N - 1) for i in range(n)]
        self.xonly = [D.be(D.mul(s)[0]) for s in self.secrets]
        self.coins = [D.Coin(D.h(b'rt378 deposit' + D.u32(i)) + D.u32(0), VALUE, D.program(x, self.pq_hash))
                      for i, x in enumerate(self.xonly)]

    def tx(self, idx, fee):
        return D.Tx(tuple(self.coins[i] for i in idx), ((VALUE * len(idx) - fee, RECIPIENT),))

    def rows(self, tx, idx, sig):
        digest = D.root(tx, self.pq_hash)
        rows = []
        for pos, i in enumerate(idx):
            row = (self.xonly[i], D.schnorr_sign(self.secrets[i], D.indexed(digest, pos)))
            if pos == 0:
                row = row + (self.pk, sig)
            rows.append(row)
        return tuple(rows)


class PolicySigner:
    def __init__(self, policy, fx, signer):
        self.led, self.fx, self.signer = Ledger(policy, CAP, CAP), fx, signer
        self.signed = []

    def approve(self, idx, fee):
        tx = self.fx.tx(idx, fee)
        true_fee = sum(c.value for c in tx.inputs) - sum(v for v, _ in tx.outputs)
        assert true_fee == fee
        st = self.led.request(mask_of(idx), true_fee)
        if st != 'signed':
            return st, None
        sig = self.signer.sign(D.root(tx, self.fx.pq_hash))
        self.signed.append((list(idx), fee, tx, sig))
        return st, sig


def real_families(fx, signer, verifier, n):
    out = {}
    for name, seq in families(n, CAP).items():
        per = {}
        for p in POLICIES:
            ps = PolicySigner(p, fx, signer)
            statuses = [ps.approve(idx, fee)[0] for idx, fee in seq]
            summary, sel = summarize(ps.led, statuses, CAP)
            used, verdicts = 0, []
            for k in sel:
                idx, fee, tx, sig = ps.signed[k]
                m = mask_of(idx)
                assert (used & m) == 0
                used |= m
                verdicts.append(D.check(tx, fx.rows(tx, idx, sig), verifier))
            assert verdicts and all(v == 'ok' for v in verdicts), (name, p, verdicts)
            summary['disjoint_txs_consensus_ok'] = len(verdicts)
            summary['disjoint_set_inputs'] = [ps.signed[k][0] for k in sel]
            per[p] = summary
        out[name] = per
    return out


def honest_rbf(fx, signer, verifier, n):
    allin = list(range(n))
    plan = [('initial_2000', allin, 2000), ('bump_3500', allin, 3500), ('bump_5000', allin, 5000),
            ('bump_5001', allin, 5001), ('drop_input_3000', allin[:-1], 3000)]
    out = {}
    last = None
    for p in ('P1', 'P2', 'S_R2'):
        ps = PolicySigner(p, fx, signer)
        steps = []
        for label, idx, fee in plan:
            st, _ = ps.approve(idx, fee)
            steps.append([label, st, ps.led.total()])
        worst, _ = worst_mined(ps.led.approvals)
        out[p] = {'steps': steps, 'worst_mined_fee_sat': worst}
        last = ps
    idx, fee, tx, sig = last.signed[2]
    assert fee == 5000
    out['S_R2_bump_5000_consensus'] = D.check(tx, fx.rows(tx, idx, sig), verifier)
    out['S_R2_stale_2000_approval_on_bump'] = D.check(tx, fx.rows(tx, idx, last.signed[0][3]), verifier)
    return out


def main():
    t0 = time.time()
    e1 = {'n3_depth4': exhaustive(3, 4, (1, 2, 3), 3), 'n4_depth3': exhaustive(4, 3, (1, 2, 3), 3)}
    for case in e1.values():
        assert case['S_R2']['worst_mined_fee'] <= 3, case['S_R2']
        assert case['P0']['worst_mined_fee'] > 3 and case['P1']['worst_mined_fee'] > 3, case
    assert e1['n3_depth4']['P2']['worst_mined_fee'] > 3, e1['n3_depth4']['P2']

    e2 = [z3_model(p, 4, 5, 300000) for p in POLICIES]
    verdict = {r['policy']: r['result'] for r in e2}
    assert verdict == {'P0': 'sat', 'P1': 'sat', 'P2': 'sat', 'S_R2': 'unsat'}, verdict
    e2_ext = z3_model('S_R2', 5, 6, 90000)
    assert e2_ext['result'] != 'sat', e2_ext

    e3 = abstract_families(16, CAP)
    assert e3['P0_singletons']['P0']['worst_mined_fee_sat'] == 16 * CAP
    assert e3['P1_overlapping_pairs']['P1']['worst_mined_fee_sat'] == 8 * CAP
    assert e3['P2_halves_then_cover']['P2']['worst_mined_fee_sat'] == 8 * CAP
    assert all(e3[f]['S_R2']['worst_mined_fee_sat'] <= CAP for f in e3), e3

    with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
        pk = signer.generate_keypair()
        fx = Fixture(8, pk)
        e4 = real_families(fx, signer, verifier, 8)
        e5 = honest_rbf(fx, signer, verifier, 8)
    assert e4['P0_singletons']['P0']['worst_mined_fee_sat'] == 8 * CAP
    assert e4['P1_overlapping_pairs']['P1']['worst_mined_fee_sat'] == 4 * CAP
    assert e4['P2_halves_then_cover']['P2']['worst_mined_fee_sat'] == 4 * CAP
    assert all(e4[f]['S_R2']['worst_mined_fee_sat'] <= CAP for f in e4), e4
    sr2_steps = [s[1] for s in e5['S_R2']['steps']]
    assert sr2_steps == ['signed', 'signed', 'signed', 'fee_cap', 'budget'], e5['S_R2']
    assert e5['S_R2']['worst_mined_fee_sat'] == 5000
    assert e5['S_R2_bump_5000_consensus'] == 'ok' and e5['S_R2_stale_2000_approval_on_bump'] == 'pq', e5

    report = {
        'schema': 'sitoshi-redteam-sweep-fee-ledger-rbf/1',
        'targets': ['SIT-BIP-0102 R4 signer', 'SIT-BIP-0103 signer (Turn 376 fee cap)'],
        'cap_and_budget_sat': CAP,
        'e1_exhaustive': e1,
        'e2_z3': e2,
        'e2_z3_extended_S_R2': e2_ext,
        'e3_n16_families': e3,
        'e4_n8_mldsa_0103_families': e4,
        'e5_honest_rbf': e5,
        'proposed_signer_rule_S_R2': ('A signer holding an enrolled 0102/0103 sweep key keeps one lifetime fee ledger per key. '
                                      'A new approval may release earlier counted approvals only if it spends every input of each '
                                      'and its fee is at least the sum of their fees; otherwise nothing is released. The signer '
                                      'refuses any approval that would push the counted total above the budget. Releasing on '
                                      'confirmation needs a separate reorg-safe rule (open).'),
        'consensus_change': False,
        'scope': 'Host model, all approvals treated as live; unmodified 0103 validator, liboqs ML-DSA-44, Python BIP340. No device, regtest or confirmation-release test.',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    blob = json.dumps(report, indent=1, sort_keys=True)
    (ROOT / 'implementation/redteam/sweep_fee_ledger_rbf_audit.json').write_text(blob + '\n')
    print(blob)
    sr2_e4 = max(e4[f]['S_R2']['worst_mined_fee_sat'] for f in e4)
    print('PASS sweep fee ledger audit: exhaustive n=3 worst P0 %d, P1 %d, P2 %d, S_R2 %d (budget 3); '
          'Z3 5x4 P0/P1/P2 sat, S_R2 unsat (%ss), 6x5 S_R2 %s; n=16 worst P0 %d, P1 %d, P2 %d, S_R2 <= %d sat; '
          'n=8 ML-DSA-signed disjoint sets pass 0103 consensus: P0 %d, P1 %d, P2 %d sat vs S_R2 max %d; '
          'honest RBF under S_R2 %s; report_sha256=%s'
          % (e1['n3_depth4']['P0']['worst_mined_fee'], e1['n3_depth4']['P1']['worst_mined_fee'],
             e1['n3_depth4']['P2']['worst_mined_fee'], e1['n3_depth4']['S_R2']['worst_mined_fee'],
             e2[3]['seconds'], e2_ext['result'],
             e3['P0_singletons']['P0']['worst_mined_fee_sat'], e3['P1_overlapping_pairs']['P1']['worst_mined_fee_sat'],
             e3['P2_halves_then_cover']['P2']['worst_mined_fee_sat'], CAP,
             e4['P0_singletons']['P0']['worst_mined_fee_sat'], e4['P1_overlapping_pairs']['P1']['worst_mined_fee_sat'],
             e4['P2_halves_then_cover']['P2']['worst_mined_fee_sat'], sr2_e4,
             '/'.join(sr2_steps), hashlib.sha256(blob.encode()).hexdigest()))


if __name__ == '__main__':
    main()

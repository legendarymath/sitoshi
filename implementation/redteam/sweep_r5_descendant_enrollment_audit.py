#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0103 R5 (Turn 455): does S15 close top-down enrollment?

Turn 459 showed that R4's enrollment gate (S12) only looks backward. A new pin is refused if
its funding transaction spends an enrolled root or an enrolled change script. Nothing refuses a
pin whose funding transaction is itself a *descendant* of a root that will be enrolled later, so
enrolling a pre-built chain from the top down gives one deposit k caps.

R5 adds S15 (one enrollment per root outpoint), S16 (cohort pins) and S17 (the 0102 consensus
signature is the approval). S15 compares outpoints only, so the top-down chain still enrolls.
Because of S17, every over-cap approval is now a consensus-valid 0102 spend.

This file runs the unmodified R5 Device5 and two candidate patches:
  Device5C  refuses an enrollment whose change set contains the script of an enrolled root.
  Device5D  R-DESC: review, issue and sign_sweep refuse a candidate whose txid is the funding
            txid of an enrolled root ('descendant enrolled').

Probes
  P1 top-down chain, k = 4 and 32, change hops and self-payment hops; 0102 consensus per hop
  P2 forward-order controls (S12 refuses the second enrollment)
  P3 exhaustive 720 interleavings of 3 enrollments and 3 approvals, per device and hop mode;
     only fees on a fully signed prefix of the chain count as realized
  P4 skip-hop chain: pin 0's lineage pays into the root of a later pin
  P5 Reviewer5 recursion depth versus the 1,024-parent work limit
  P6 Turn 440 honest schedule on Device5D

Scope: host liboqs ML-DSA-44, synthetic stripped transactions, the 0102 fixture validator as the
consensus model, R5 imported by path and unmodified. No bitcoind, no hardware.
'''
import contextlib
import hashlib
import importlib.util
import io
import itertools
import json
import sys
import time
import warnings
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
R5_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0103_r5_cohort_sweep_gate.py'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R5 = _load('sit_bip_0103_r5_for_redteam', R5_PATH)
R3, S = R5.R3, R5.S
Refused, refused, CAP, RULE_ID = R5.Refused, R5.refused, R5.CAP, R5.RULE_ID
EMPTY = (set(), set(), set())
HONEST_FEES = [2_000, 1_160, 2_520, 3_000, 1_600]


class Device5C(R5.Device5):
    '''Candidate patch: refuse a change set that pays the script of an enrolled root.'''

    def __init__(self, *a, **kw):
        super().__init__(*a, **kw)
        self.root_spk = set()

    def enroll(self, roots, funding, funding_parents, change, cap=CAP, rule=RULE_ID):
        if any(R5.h(s) in self.root_spk for s in change):
            raise Refused('change pays enrolled root')
        pin = super().enroll(roots, funding, funding_parents, change, cap, rule)
        self.root_spk.update(R5.h(r[2]) for r in pin.roots)
        return pin


class Device5D(R5.Device5):
    '''R-DESC: never approve a transaction that funds an enrolled root.'''

    def _rdesc(self, t):
        tid = R5.txid(t)
        if any(r[0] == tid for r in self.roots):
            raise Refused('descendant enrolled')

    def review(self, pin, t, evidence):
        self._rdesc(t)
        return super().review(pin, t, evidence)

    def issue(self, pin, t, evidence):
        self._rdesc(t)
        return super().issue(pin, t, evidence)

    def sign_sweep(self, pin, t, evidence, records):
        self._rdesc(t)
        return super().sign_sweep(pin, t, evidence, records)


BASE = R5.Device5()
SECRET, PK, KH = BASE.signer.export_secret_key(), BASE.pk, BASE.kh


def fresh(cls):
    return cls.restore(SECRET, PK, EMPTY)


class Chain:
    '''Deposit f plus hops H1..Hk; Hj spends H(j-1):0 and pays one device script.'''

    def __init__(self, fees, deposit, mode, tag):
        troot = hashlib.sha256(b'Sitoshi R5 red-team ' + tag).digest()
        self.ext, f = R5.setup(KH, troot, [0], deposit, tag)
        self.hops, self.recs, self.mode = [f], [R5.salt(troot, 0)], mode
        for j, fee in enumerate(fees, 1):
            s = R5.salt(troot, 200 + j)
            prev = self.hops[-1]
            amount = prev.outputs[0][0] - fee
            assert amount > 0
            self.hops.append(R5.stx([R5.pt(prev, 0)], [(amount, S.script(KH, s))]))
            self.recs.append(s)
        self.unused = [S.script(KH, R5.salt(troot, 800 + j)) for j in range(len(fees) + 1)]

    def change(self, j):
        # 'change': pin j's change set is the script its hop pays (lineage hops).
        # 'payment': pin j's change set is an unrelated script, so every hop is a self-payment.
        if self.mode == 'change':
            return {self.hops[j + 1].outputs[0][1]}
        return {self.unused[j]}

    def enroll(self, dev, j, change=None):
        h = self.hops[j]
        par = self.hops[j - 1] if j else self.ext
        return dev.enroll([(R5.txid(h), 0)], {R5.txid(h): h.stripped()}, {R5.txid(par): par.stripped()},
                          self.change(j) if change is None else change)

    def approve(self, dev, pin, j, hop=None, evidence=None):
        hop = j + 1 if hop is None else hop
        return dev.sign_sweep(pin, self.hops[hop], {} if evidence is None else evidence, (self.recs[hop - 1],))

    def utxos(self):
        chain = {}
        for h in self.hops:
            R5.add(chain, h)
        return chain


def realized(signed, n):
    total = 0
    for j in range(n):
        if j not in signed:
            break
        total += signed[j]
    return total


def top_down(cls, k, mode, deposit):
    c = Chain([CAP] * k, deposit, mode, b'td-%s-%d' % (mode.encode(), k))
    dev = fresh(cls)
    pins, enroll_refusals = {}, Counter()
    for j in reversed(range(k)):
        try:
            pins[j] = c.enroll(dev, j)
        except Refused as e:
            enroll_refusals[str(e)] += 1
    chain = c.utxos()
    signed, verdicts, approve_refusals = {}, [], Counter()
    for j in range(k):
        if j not in pins:
            continue
        try:
            w, r = c.approve(dev, pins[j], j)
        except Refused as e:
            approve_refusals[str(e)] += 1
            continue
        signed[j] = r['fee']
        verdicts.append(R5.consensus(c.hops[j + 1], chain, w))
    return {'k': k, 'mode': mode, 'deposit_sat': deposit, 'pins_enrolled': len(pins),
            'enroll_refusals': dict(enroll_refusals), 'approve_refusals': dict(approve_refusals),
            'approvals_signed': len(signed), 'consensus_0102': sorted(set(verdicts)),
            'signed_sat': sum(signed.values()), 'realized_sat': realized(signed, k)}


def forward(mode):
    c = Chain([CAP, CAP], 100_000, mode, b'fwd-' + mode.encode())
    dev = fresh(R5.Device5)
    p0 = c.enroll(dev, 0)
    fee = c.approve(dev, p0, 0)[1]['fee']
    return {'first_fee_sat': fee, 'second_enrollment': refused(lambda: c.enroll(dev, 1), 'successor required')}


OPS = [('E', 0), ('E', 1), ('E', 2), ('A', 0), ('A', 1), ('A', 2)]


def search(cls, c):
    best, best_order, signed_best = -1, None, 0
    reasons = Counter()
    n_orders = 0
    for order in itertools.permutations(OPS):
        n_orders += 1
        dev = fresh(cls)
        pins, signed = {}, {}
        for kind, j in order:
            try:
                if kind == 'E':
                    pins[j] = c.enroll(dev, j)
                elif j in pins:
                    signed[j] = c.approve(dev, pins[j], j)[1]['fee']
            except Refused as e:
                reasons[str(e)] += 1
        got = realized(signed, 3)
        signed_best = max(signed_best, sum(signed.values()))
        if got > best:
            best, best_order = got, order
    return {'orders': n_orders, 'max_realized_sat': best,
            'witness_order': [k + str(j) for k, j in best_order],
            'max_signed_sat': signed_best, 'refusals': dict(sorted(reasons.items()))}


def skip_hop(cls):
    half = CAP // 2
    c = Chain([half, half, CAP], 100_000, 'change', b'skip-hop')
    dev = fresh(cls)
    p2 = c.enroll(dev, 2, change={c.unused[2]})
    p0 = c.enroll(dev, 0, change={c.hops[1].outputs[0][1]})
    chain = c.utxos()
    out, signed, verdicts = {}, {}, []
    w1, r1 = c.approve(dev, p0, 0)
    signed[0] = r1['fee']
    verdicts.append(R5.consensus(c.hops[1], chain, w1))
    try:
        w2, r2 = c.approve(dev, p0, 1, hop=2, evidence={R5.txid(c.hops[1]): R5.ev5(c.hops[1])})
        signed[1] = r2['fee']
        verdicts.append(R5.consensus(c.hops[2], chain, w2))
    except Refused as e:
        out['hop2_refusal'] = str(e)
    try:
        w3, r3 = c.approve(dev, p2, 2)
        signed[2] = r3['fee']
        verdicts.append(R5.consensus(c.hops[3], chain, w3))
    except Refused as e:
        out['hop3_refusal'] = str(e)
    out.update({'fees_signed_sat': [signed.get(j) for j in range(3)], 'consensus_0102': sorted(set(verdicts)),
                'realized_sat': realized(signed, 3)})
    return out


def depth_probe():
    troot = hashlib.sha256(b'Sitoshi R5 red-team depth').digest()
    ext, f = R5.setup(KH, troot, [0], 1_000_000, b'depth')
    C = S.script(KH, R5.salt(troot, 3000))
    hops = [f]
    for _ in range(1026):
        prev = hops[-1]
        hops.append(R5.stx([R5.pt(prev, 0)], [(prev.outputs[0][0] - 1, C)]))
    tids = [R5.txid(h) for h in hops]
    dev = fresh(R5.Device5)
    pin = dev.enroll([(tids[0], 0)], {tids[0]: f.stripped()}, {R5.txid(ext): ext.stripped()}, {C})

    def outcome(n):
        ev = {tids[i]: R5.ev5(hops[i]) for i in range(1, n + 1)}
        try:
            dev.review(pin, hops[n + 1], ev)
            return 'accept'
        except Refused as e:
            return 'refused: ' + str(e)
        except RecursionError:
            return 'RecursionError'

    limit = sys.getrecursionlimit()
    assert outcome(0) == 'accept'
    at_1025 = outcome(1025)
    assert at_1025 == 'RecursionError', at_1025
    lo, hi = 0, 1025
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if outcome(mid) == 'accept':
            lo = mid
        else:
            hi = mid
    first = outcome(hi)
    assert first == 'RecursionError', first
    sys.setrecursionlimit(20_000)
    try:
        deep_1024, deep_1025 = outcome(1024), outcome(1025)
    finally:
        sys.setrecursionlimit(limit)
    assert deep_1024 == 'accept' and deep_1025 == 'refused: review work limit', (deep_1024, deep_1025)
    return {'python_recursion_limit': limit, 'work_limit': R3.WORK_LIMIT, 'last_accepted_parents': lo,
            'first_failing_parents': hi, 'first_failure': first, 'outcome_at_1025_default_stack': at_1025,
            'deep_stack_1024': deep_1024, 'deep_stack_1025': deep_1025}


def main():
    p1 = {
        'r5_change_k4': top_down(R5.Device5, 4, 'change', 100_000),
        'r5_change_k32': top_down(R5.Device5, 32, 'change', 400_000),
        'r5_payment_k4': top_down(R5.Device5, 4, 'payment', 100_000),
        'r5_payment_k32': top_down(R5.Device5, 32, 'payment', 400_000),
        'patch_c_payment_k32': top_down(Device5C, 32, 'payment', 400_000),
        'rdesc_change_k32': top_down(Device5D, 32, 'change', 400_000),
        'rdesc_payment_k32': top_down(Device5D, 32, 'payment', 400_000),
    }
    for key, k in (('r5_change_k4', 4), ('r5_change_k32', 32), ('r5_payment_k4', 4), ('r5_payment_k32', 32),
                   ('patch_c_payment_k32', 32)):
        r = p1[key]
        assert r['pins_enrolled'] == k and r['approvals_signed'] == k, (key, r)
        assert r['consensus_0102'] == ['accept'] and r['realized_sat'] == k * CAP, (key, r)
    for key in ('rdesc_change_k32', 'rdesc_payment_k32'):
        r = p1[key]
        assert r['approve_refusals'] == {'descendant enrolled': 31} and r['realized_sat'] == 0, (key, r)

    p2 = {'change': forward('change'), 'payment': forward('payment')}

    t0 = time.perf_counter()
    chains = {'change': Chain([CAP] * 3, 100_000, 'change', b'search-change'),
              'payment': Chain([CAP] * 3, 100_000, 'payment', b'search-payment')}
    p3 = {}
    for name, cls in (('r5_unmodified', R5.Device5), ('patch_change_pays_root', Device5C), ('rdesc', Device5D)):
        for mode, c in chains.items():
            p3['%s/%s' % (name, mode)] = search(cls, c)
    search_s = time.perf_counter() - t0
    expect = {'r5_unmodified/change': 3 * CAP, 'r5_unmodified/payment': 3 * CAP,
              'patch_change_pays_root/change': CAP, 'patch_change_pays_root/payment': 3 * CAP,
              'rdesc/change': CAP, 'rdesc/payment': CAP}
    for key, want in expect.items():
        assert p3[key]['max_realized_sat'] == want, (key, p3[key])

    p4 = {'r5_unmodified': skip_hop(R5.Device5), 'patch_change_pays_root': skip_hop(Device5C), 'rdesc': skip_hop(Device5D)}
    for key in ('r5_unmodified', 'patch_change_pays_root'):
        assert p4[key]['realized_sat'] == 2 * CAP and p4[key]['consensus_0102'] == ['accept'], (key, p4[key])
    assert p4['rdesc']['hop2_refusal'] == 'descendant enrolled' and p4['rdesc']['realized_sat'] == CAP // 2, p4['rdesc']

    p5 = depth_probe()

    hon = R5.honest(Device5D(), hashlib.sha256(b'Sitoshi R5 red-team honest').digest())
    assert hon['fees_sat'] == HONEST_FEES
    p6 = {'fees_sat': hon['fees_sat'], 'consensus_0102_all_five_spends': hon['consensus_0102_all_five_spends'],
          'join_one_over': hon['join_one_over'], 'final_one_over': hon['final_one_over']}

    result = {
        'schema': 'sitoshi/redteam/r5-descendant-enrollment/1',
        'cap_sat': CAP,
        'P1_top_down': p1,
        'P2_forward_controls': p2,
        'P3_exhaustive_3pin': p3,
        'P3_search_seconds': round(search_s, 2),
        'P4_skip_hop': p4,
        'P5_reviewer_depth': p5,
        'P6_rdesc_honest_turn440': p6,
        'scope': 'Unmodified R5 Device5/Reviewer5 imported by path (R4, R3 and the 0102 fixture via R5); host liboqs ML-DSA-44; synthetic stripped transactions; 0102 fixture validator as consensus model with real ML-DSA verification. Realized fees count only approvals whose entire ancestor chain is also device-signed. No bitcoind, no hardware.',
        'target_sha256': hashlib.sha256(R5_PATH.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'verify_cmd': 'python3 implementation/redteam/sweep_r5_descendant_enrollment_audit.py',
        'veto_lift_requires': [
            'R-DESC in R5 text: review, issue and sign_sweep refuse any candidate whose txid is the funding txid of an enrolled root (sealed root set already holds the txids; zero extra storage)',
            'Spec text stating that S12 (backward, at enrollment) and R-DESC (forward, at approval) together close both orders; S15 and a change-set-vs-root-script check are each insufficient (P3 payment 30,840 sat; P4 skip-hop 20,560 sat)',
            'Reviewer depth: iterative ancestry walk or a typed depth refusal below the device stack budget (P5: RecursionError before the 1,024-parent work limit)',
            'Integration: Turn 448/451/456 wallets rerun with R5 + R-DESC against bitcoind',
        ],
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS r5 descendant enrollment: top-down k=4 %d sat, k=32 %d sat (0102 accept); payment-hop k=32 %d sat; '
          'forward refused; exhaustive max R5/patchC/R-DESC change %d/%d/%d payment %d/%d/%d; skip-hop R5/patchC/R-DESC %d/%d/%d; '
          'depth first failure %s at %d parents (typed refusal at 1025 with deep stack); R-DESC honest %s'
          % (p1['r5_change_k4']['realized_sat'], p1['r5_change_k32']['realized_sat'], p1['r5_payment_k32']['realized_sat'],
             p3['r5_unmodified/change']['max_realized_sat'], p3['patch_change_pays_root/change']['max_realized_sat'],
             p3['rdesc/change']['max_realized_sat'], p3['r5_unmodified/payment']['max_realized_sat'],
             p3['patch_change_pays_root/payment']['max_realized_sat'], p3['rdesc/payment']['max_realized_sat'],
             p4['r5_unmodified']['realized_sat'], p4['patch_change_pays_root']['realized_sat'], p4['rdesc']['realized_sat'],
             p5['first_failure'], p5['first_failing_parents'], p6['fees_sat']))


if __name__ == '__main__':
    main()

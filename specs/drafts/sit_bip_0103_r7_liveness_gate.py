#!/usr/bin/env python3
'''SIT-BIP-0103 R7 (shared with SIT-BIP-0102): every change output of a signed sweep stays spendable.

R6 closed every fee-cap break on the board. Two items stayed open in the proposal matrix:
 (1) Turn 452 parity. Red-Team showed the Turn 443 reviewer approving a split with an odd
     residual (or unequal outputs) and then refusing every child ('outside equal-share
     fixture'). R7 asks whether any transaction the R6 signer approves can leave a change
     output that no later review accepts, on the signing device or on a restored one.
 (2) Device-authorized rollover (R-ROLL). A lineage longer than the 1,024-record work limit
     can only continue from a signer receipt. R7 makes that receipt part of every signature.

New clauses (S1-S19 unchanged):
 S20 No zero-value change. review, issue and sign refuse ('zero-value change') a candidate
     that has a change output worth 0 sat. Every change output is then worth at least 1 sat,
     so V > 0 and each one receives a derived S10 share. That makes its child reviewable.
     Without S20 a parent whose change outputs are all zero-valued is approved, and every
     child is then refused with 'empty change set'. Consensus permits such outputs, but
     Bitcoin Core policy already rejects them as dust.
 S21 Receipt with every signature. The signing call returns the 0102 witness together with
     the 2,428-byte S10 receipt for the same reviewed total. A host that keeps only the
     newest transaction and its receipt can always continue the lineage with one evidence
     record, whatever the lineage length.

What the script checks:
 A  Exhaustive liveness at cap 7 sat. Parents have 1-3 change outputs with values in
    {0,1,2,3,5}, with and without a payment output, and every parent fee from 0 to 7.
    For every parent R7 approves, each change output's child at exactly min(share, value)
    is accepted and one satoshi more is refused. This holds under full history and under
    the receipt, on the signing device and on a restored device, and R6 makes the same
    decisions. In every case the shares sum to the parent's remainder.
 B  Turn 452 replay with the real 10,280-sat cap as SIT-BIP-0102 consensus spends. A 73-sat
    split leaves an odd 10,207-sat remainder over equal and over unequal outputs. Both
    children pay their full share and the lineage totals exactly 10,280 sat.
 C  R-ROLL: 2,056 hops at 5 sat, restored mid-chain, with one constant-size evidence record
    per hop and a total of exactly 10,280 sat. Full history past 1,024 records ends in
    'review work limit'.
 D  The R6 closures (stride, unsigned parent, 720-order search) and Turn 440's honest
    schedule, replayed on R7.
Scope: host liboqs ML-DSA-44, synthetic stripped transactions, the 0102 fixture validator as
the consensus model and a Python sealed-store model. No bitcoind and no hardware.
'''
import contextlib
import hashlib
import importlib.util
import io
import itertools
import json
import struct
import sys
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
R6_PATH = HERE / 'sit_bip_0103_r6_descendant_gate.py'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R6 = _load('sit_bip_0103_r6_for_r7', R6_PATH)
R5, R3, S, oqs = R6.R5, R6.R3, R6.S, R6.oqs
Refused, refused = R6.Refused, R6.refused
ALG, CAP = R6.ALG, R6.CAP
View, stx, txid, pt, ev5 = R6.View, R6.stx, R6.txid, R6.pt, R6.ev5
setup, salt, add, consensus = R6.setup, R6.salt, R6.add, R6.consensus
RCP = R5.RCP
HONEST = R6.HONEST
SMALL_CAP = 7
VALUES = (0, 1, 2, 3, 5)
PAYMENT = 3


class Device7(R6.Device6):
    '''R6 device plus S20 (no zero-value change) and S21 (receipt returned with each signature).'''

    def _s20(self, pin, t):
        for a, s in t.outputs:
            if int(a) == 0 and bytes(s) in pin.change:
                raise Refused('zero-value change')

    def review(self, pin, t, evidence):
        p = self.resolve(pin)
        self._s20(p, t)
        return R6.Device6.review(self, p, t, evidence)

    def sign_sweep(self, pin, t, evidence, records):
        p = self.resolve(pin)
        self._s20(p, t)
        return R6.Device6.sign_sweep(self, p, t, evidence, records)

    def sign_with_receipt(self, pin, t, evidence, records):
        w, r = self.sign_sweep(pin, t, evidence, records)
        receipt = self.issue(pin, t, evidence)
        (total,) = struct.unpack_from('<Q', receipt, 0)
        assert total == r['remaining']
        return w, r, receipt


def twin(dev, signer, pk):
    d = Device7(signer=signer, pk=pk)
    d.pins, d.roots, d.change = (set(x) for x in dev.sealed())
    return d


def liveness(signer, pk, rsigner, cap=SMALL_CAP):
    troot = hashlib.sha256(b'Sitoshi R7 liveness tree').digest()
    kh = S.tagged('key', pk)
    C = [S.script(kh, salt(troot, 100 + i)) for i in range(3)]
    st = {'parents': 0, 'approved': 0, 'zero_value_refused': 0, 'r7_signatures_on_refusal': 0,
          'r6_signed_then_child_refused': 0, 'r6_stranded_allowance_sat': 0,
          'children_checked': 0, 'child_reviews': 0, 'one_over_refused': 0,
          'odd_remainder_multi_output_parents': 0, 'unequal_shares_over_equal_outputs': 0,
          'allowance_above_coin_value_sat': 0, 'decision_mismatch': 0}
    reasons = {}
    case = 0
    for n in (1, 2, 3):
        for vals in itertools.product(VALUES, repeat=n):
            for pay in (0, PAYMENT):
                for f in range(cap + 1):
                    amount = sum(vals) + pay + f
                    if amount == 0:
                        continue
                    case += 1
                    ext, fund = setup(kh, troot, [0], amount, b'r7-live-%d' % case)
                    outs = [(v, C[i]) for i, v in enumerate(vals)]
                    if pay:
                        outs.insert(1 if n > 1 else 0, (pay, RCP))
                    T = stx([pt(fund, 0)], outs)
                    roots = [(txid(fund), 0)]
                    fd, fp = {txid(fund): fund.stripped()}, {txid(ext): ext.stripped()}
                    d6 = R6.Device6(signer=signer, pk=pk)
                    p6 = d6.enroll(roots, fd, fp, set(C), cap=cap)
                    d7 = Device7(signer=signer, pk=pk)
                    p7 = d7.enroll(roots, fd, fp, set(C), cap=cap)
                    st['parents'] += 1
                    r6 = d6.review(p6, T, {})
                    assert r6 == {'fee': f, 'remaining': cap - f}, (vals, pay, f, r6)
                    full = {txid(T): ev5(T)}
                    if 0 in vals:
                        n0 = d7.signatures
                        refused(lambda: d7.review(p7, T, {}), 'zero-value change')
                        refused(lambda: d7.issue(p7, T, {}), 'zero-value change')
                        st['r7_signatures_on_refusal'] += d7.signatures - n0
                        st['zero_value_refused'] += 1
                        bad = False
                        for k, (v, s) in enumerate(outs):
                            if s in p6.change and v == 0:
                                try:
                                    d6.review(p6, stx([pt(T, k)], [(0, RCP)]), full)
                                except Refused as e:
                                    bad = True
                                    reasons[str(e)] = reasons.get(str(e), 0) + 1
                        if bad:
                            st['r6_signed_then_child_refused'] += 1
                            st['r6_stranded_allowance_sat'] += cap - f
                        continue
                    assert d7.review(p7, T, {}) == r6
                    rc = d7.issue(p7, T, {})
                    st['approved'] += 1
                    rd = twin(d7, rsigner, pk)
                    rec = {txid(T): ev5(T, rc)}
                    R, V = cap - f, sum(vals)
                    view = View(T)
                    shares = []
                    for k, (v, s) in enumerate(outs):
                        if s not in p7.change:
                            continue
                        sh = R3.apportion(R, view, k, p7.change)
                        assert abs(sh * V - R * v) < V, (vals, R, k, sh)
                        shares.append(sh)
                        a = min(sh, v)
                        st['allowance_above_coin_value_sat'] += sh - a
                        child = stx([pt(T, k)], [(v - a, RCP)])
                        want = {'fee': a, 'remaining': sh - a}
                        modes = ((d7, p7, full), (d7, p7, rec), (rd, p7, rec), (rd, p7, full), (d6, p6, full))
                        for d, p, e in modes:
                            st['child_reviews'] += 1
                            if d.review(p, child, e) != want:
                                st['decision_mismatch'] += 1
                        st['children_checked'] += 1
                        if sh < v:
                            over = stx([pt(T, k)], [(v - a - 1, RCP)])
                            for d, p, e in modes:
                                refused(lambda: d.review(p, over, e), 'lineage fee cap')
                            st['one_over_refused'] += 1
                    assert sum(shares) == R, (vals, R, shares)
                    if n >= 2 and R % 2:
                        st['odd_remainder_multi_output_parents'] += 1
                    if n >= 2 and len(set(vals)) == 1 and len(set(shares)) > 1:
                        st['unequal_shares_over_equal_outputs'] += 1
    assert st['decision_mismatch'] == 0
    return st, reasons


def parity(signer, pk, secret):
    dev = Device7(signer=signer, pk=pk)
    troot = hashlib.sha256(b'Sitoshi R7 parity tree').digest()
    s1, s2 = salt(troot, 100), salt(troot, 101)
    C1, C2 = S.script(dev.kh, s1), S.script(dev.kh, s2)
    X = S.script(dev.kh, salt(troot, 200))
    chain, out = {}, {}
    for label, idx, amount, vals in (('equal_outputs', 0, 1_000_001, (499_964, 499_964)),
                                     ('unequal_outputs', 1, 1_000_002, (499_964, 499_965))):
        ext, f = setup(dev.kh, troot, [idx], amount, b'r7-parity-' + label.encode())
        add(chain, f)
        pin = dev.enroll([(txid(f), 0)], {txid(f): f.stripped()}, {txid(ext): ext.stripped()}, {C1, C2})
        split = stx([pt(f, 0)], [(vals[0], C1), (vals[1], C2)])
        w, r, rc = dev.sign_with_receipt(pin, split, {}, (salt(troot, idx),))
        assert r == {'fee': 73, 'remaining': 10_207}, r
        assert consensus(split, chain, w) == 'accept'
        add(chain, split)
        restored = Device7.restore(secret, pk, dev.sealed())
        rec, full = {txid(split): ev5(split, rc)}, {txid(split): ev5(split)}
        view = View(split)
        shares = [R3.apportion(10_207, view, k, pin.change) for k in (0, 1)]
        assert sum(shares) == 10_207
        fees = [73]
        for k, s in enumerate((s1, s2)):
            sh, v = shares[k], vals[k]
            child = stx([pt(split, k)], [(v - sh, RCP)])
            over = stx([pt(split, k)], [(v - sh - 1, RCP)])
            n0 = dev.signatures
            refused(lambda: dev.sign_sweep(pin, over, rec, (s,)), 'lineage fee cap')
            assert dev.signatures == n0
            for d, e in ((dev, rec), (dev, full), (restored, rec), (restored, full)):
                assert d.review(pin, child, e) == {'fee': sh, 'remaining': 0}
                refused(lambda: d.review(pin, over, e), 'lineage fee cap')
            wc, _, _ = dev.sign_with_receipt(pin, child, rec, (s,))
            assert consensus(child, chain, wc) == 'accept'
            fees.append(sh)
        assert sum(fees) == CAP
        out[label] = {'split_fee_sat': 73, 'odd_remainder_sat': 10_207, 'output_values_sat': list(vals),
                      'derived_shares_sat': shares, 'children_0102_consensus': 'accept',
                      'lineage_fees_sat': fees, 'lineage_total_sat': sum(fees),
                      'restored_device_same_decisions': True, 'signatures_emitted_on_refusal': 0}
    assert out['equal_outputs']['derived_shares_sat'] == [5_103, 5_104]
    before = dev.sealed()
    c = stx([pt(split, 0)], [(vals[0] - 10, X)])
    s18 = refused(lambda: dev.enroll([(txid(c), 0)], {txid(c): c.stripped()},
                                     {txid(split): split.stripped()}, {X}), 'successor required')
    assert dev.sealed() == before
    out['enroll_output_of_child_of_signed_split'] = s18
    out['median_child_review_ns_with_receipt'] = R3.median_ns(lambda: restored.review(pin, child, rec))
    return out


def rollover(signer, pk, secret, hops=2_056, fee=5, restore_at=1_028, probe=1_100):
    dev = Device7(signer=signer, pk=pk)
    troot = hashlib.sha256(b'Sitoshi R7 rollover tree').digest()
    ext, f = setup(dev.kh, troot, [0], 1_000_000, b'r7-roll')
    C = S.script(dev.kh, salt(troot, 300))
    pin = dev.enroll([(txid(f), 0)], {txid(f): f.stripped()}, {txid(ext): ext.stripped()}, {C})
    prev, receipt, point, value = None, None, pt(f, 0), 1_000_000
    txs, sizes, total = [], set(), 0
    for i in range(hops):
        if i == restore_at:
            dev = Device7.restore(secret, pk, dev.sealed())
        t = stx([point], [(value - fee, C)])
        ev = {} if prev is None else {txid(prev): ev5(prev, receipt)}
        if ev:
            sizes.add(sum(len(x['raw']) + len(x['receipt']) for x in ev.values()))
        r = dev.review(pin, t, ev)
        assert r == {'fee': fee, 'remaining': CAP - fee * (i + 1)}, (i, r)
        receipt = dev.issue(pin, t, ev)
        txs.append(t)
        prev, point, value, total = t, pt(t, 0), value - fee, total + fee
    assert total == CAP and len(sizes) == 1
    tip = {txid(prev): ev5(prev, receipt)}
    nxt = stx([point], [(value, C)])
    over = refused(lambda: dev.review(pin, stx([point], [(value - 1, C)]), tip), 'lineage fee cap')
    assert dev.review(pin, nxt, tip) == {'fee': 0, 'remaining': 0}
    hist = {txid(txs[j]): ev5(txs[j]) for j in range(probe)}
    work = refused(lambda: dev.review(pin, txs[probe], hist), 'review work limit')
    lost = refused(lambda: dev.review(pin, nxt, {txid(prev): ev5(prev)}), 'missing parent')
    return {'hops': hops, 'fee_per_hop_sat': fee, 'lineage_total_sat': total,
            'restored_device_at_hop': restore_at, 'evidence_records_per_hop': 1,
            'evidence_bytes_per_hop': sizes.pop(), 'receipt_bytes': len(receipt),
            'one_sat_over_cap': over, 'zero_fee_continuation': 'accepted',
            'full_history_at_%d_records' % probe: work,
            'tip_without_receipt': lost,
            'median_tip_review_ns': R3.median_ns(lambda: dev.review(pin, nxt, tip))}


def honest7():
    orig = R5.Device5
    R5.Device5 = Device7  # honest() restores through the module-level name; route it to R7
    try:
        return R5.honest(Device7(), hashlib.sha256(b'Sitoshi R7 honest tree').digest())
    finally:
        R5.Device5 = orig


def main():
    signer, pk = R6.keypair()
    secret = signer.export_secret_key()
    rsigner = oqs.Signature(ALG, secret_key=secret)
    live, reasons = liveness(signer, pk, rsigner)
    assert live['approved'] == 1_344 and live['zero_value_refused'] == 1_133, live
    assert live['r6_signed_then_child_refused'] == 45 and live['r6_stranded_allowance_sat'] == 147, live
    assert set(reasons) == {'empty change set'} and live['r7_signatures_on_refusal'] == 0
    par = parity(signer, pk, secret)
    roll = rollover(signer, pk, secret)
    st = R6.stride(Device7, signer, pk)
    up = R6.unsigned_parent(Device7, signer, pk)
    ex = R6.exhaustive(Device7, signer, pk)
    assert st['realizable_fee_sat'] == CAP and up == 'creates enrolled root'
    assert ex['orders'] == 720 and ex['max_realizable_sat'] == CAP
    hon = honest7()
    assert hon['fees_sat'] == HONEST and sum(hon['fees_sat']) == CAP
    result = {
        'schema': 'sitoshi/sit-bip-0103-r7-liveness-gate/1',
        'algorithm': ALG, 'cap_sat': CAP,
        'new_clauses': ['S20 refuse a candidate with a zero-value change output (zero-value change)',
                        'S21 the signing call returns the 0102 witness and the 2,428-byte S10 receipt for the same total'],
        'A_exhaustive_liveness_cap7': live,
        'A_r6_child_refusal_reasons': reasons,
        'B_turn452_parity_replay_0102': par,
        'C_rollover': roll,
        'D_r6_closures_on_r7': {'stride2_realizable_sat': st['realizable_fee_sat'],
                                'unsigned_parent': up, 'exhaustive_720_orders_max_sat': ex['max_realizable_sat']},
        'D_honest_turn440_on_r7': hon['fees_sat'],
        'still_open': ['Turn 448/451/456 wallets rerun with R7 against bitcoind (Benchmarker lane)',
                       'payment-output re-enrollment remains R1 scope',
                       'zero-fee continuation after the cap is spent needs an outside fee input (CPFP or sponsor), not in this run'],
        'scope': 'Host liboqs ML-DSA-44; synthetic stripped transactions; 0102 fixture validator as consensus model for section B; Python sealed-store model. No bitcoind, no hardware.',
        'r6_sha256': hashlib.sha256(R6_PATH.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0103 R7: cap-7 search %d approved parents, %d child reviews, 0 stranded, R6=R7; '
          'R6 all-zero-change approvals %d (%d sat allowance) -> R7 zero-value change; '
          'Turn 452 odd 10,207 -> %s / %s sat, lineage %d sat 0102-valid; '
          'rollover %d hops = %d sat at %d B per hop; R6 closures stride %d, 720-order %d; honest %s'
          % (live['approved'], live['child_reviews'], live['r6_signed_then_child_refused'],
             live['r6_stranded_allowance_sat'], par['equal_outputs']['derived_shares_sat'],
             par['unequal_outputs']['derived_shares_sat'], par['equal_outputs']['lineage_total_sat'],
             roll['hops'], roll['lineage_total_sat'], roll['evidence_bytes_per_hop'],
             st['realizable_fee_sat'], ex['max_realizable_sat'], hon['fees_sat']))


if __name__ == '__main__':
    main()

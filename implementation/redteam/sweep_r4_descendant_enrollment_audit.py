#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0103 R4 (Turn 450): descendant-first enrollment.

R4's S12 gate looks only backwards. A new pin is refused if its funding
transaction spends an enrolled root or an output paying an enrolled change
script. It never asks whether the new genesis is an ANCESTOR of a root that is
already enrolled. A host that enrolls a chain of unsigned transactions from the
top down (fresh change script per hop, as wallets normally do) gets one fresh
10,280-sat cap per hop from a single deposit.

Probes (unmodified R4 Device4, liboqs ML-DSA-44, synthetic stripped txs):
 P1 forward order is refused ('successor required'); reverse order of the same
    k-hop chain enrolls k pins and approves k x 10,280 sat, each approval valid
    under the real UTXO amounts (S14 chain_check).
 P2 naive fix 'refuse a genesis that an enrolled funding tx spends' survives an
    exhaustive 720-order search of a 3-pin chain, yet a stride-2 chain with
    two-script change sets still realizes 4 x 10,280 sat.
 P3 proposed R-DESC: review/approve refuse any candidate whose txid funds an
    enrolled root. Exhaustive search: max realizable 10,280 sat. The Turn 440
    honest schedule replays unchanged through the R-DESC device.
 P4 R-ROLL closure check: R4 receipts carry a 2,056-hop chain to exactly
    10,280 sat with a constant packet; one more satoshi is refused.
 P5 full-history depth: R3's recursive reviewer is probed for the first parent
    count that fails, and whether it fails as RecursionError or typed refusal.

'Realizable' counts only fees on hops whose whole ancestry back to the deposit
was approved, because every lineage output is device-controlled and can be
spent only through approve_spend.
'''
import hashlib
import importlib.util
import itertools
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve()
ROOT = HERE.parents[2]
R4_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0103_r4_pinned_gate.py'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


R4 = _load('sit_bip_0103_r4_redteam_target', R4_PATH)
R3 = R4.R3
Tx, ev, Refused, refused, parse = R3.Tx, R3.ev, R3.Refused, R3.refused, R3.parse
CAP, EXT, GEN, C1, RCP = R3.CAP, R3.EXT, R3.GEN, R3.C1, R3.RCP
HONEST = [2_000, 1_160, 2_520, 3_000, 1_600]


def fresh(i, tag):
    return R3.script(b'redteam-r4-' + tag + (b'-%d' % i))


class Chain:
    '''T_0 = deposit funding tx; T_h spends T_{h-1}:0 and pays one fresh script.'''

    def __init__(self, fees, tag, amount=1_000_000):
        self.ext = Tx([(hashlib.sha256(b'Sitoshi redteam R4 ext ' + tag).digest(), 0)], [(amount + 1_000, EXT)])
        f = Tx([(self.ext.txid, 0)], [(amount, GEN)])
        self.txs, self.scripts, self.values = [f], [GEN], [amount]
        for i, fee in enumerate(fees, 1):
            s = fresh(i, tag)
            v = self.values[-1] - fee
            self.txs.append(Tx([(self.txs[-1].txid, 0)], [(v, s)]))
            self.scripts.append(s)
            self.values.append(v)

    def enroll(self, dev, i, change):
        parent = self.ext if i == 0 else self.txs[i - 1]
        return dev.enroll((self.txs[i].txid, 0), self.txs[i].raw(), {parent.txid: parent.raw()}, change)

    def evidence(self, i, h):
        return {self.txs[j].txid: ev(self.txs[j]) for j in range(i + 1, h)}

    def utxo(self, h):
        return {(self.txs[h - 1].txid, 0): self.values[h - 1]}


class SpentSetDevice(R4.Device4):
    '''Naive patch: refuse a genesis that an enrolled pin's funding tx spends.'''

    def __init__(self, *a, **kw):
        super().__init__(*a, **kw)
        self.spent = set()

    def enroll(self, genesis, funding_raw, funding_parents, change, **kw):
        if genesis in self.spent:
            raise Refused('descendant enrolled')
        pin = super().enroll(genesis, funding_raw, funding_parents, change, **kw)
        self.spent.update(parse(funding_raw).ins)
        return pin


class DescGateDevice(R4.Device4):
    '''Proposed R-DESC: never review or approve a tx whose txid funds an enrolled root.'''

    def _desc(self, tx):
        if tx.txid in {r[0] for r in self.roots}:
            raise Refused('creates enrolled root')

    def review(self, pin, tx, evidence):
        self._desc(tx)
        return super().review(pin, tx, evidence)

    def approve_spend(self, pin, tx, evidence):
        self._desc(tx)
        return super().approve_spend(pin, tx, evidence)


def realizable(approved, k):
    total = 0
    for h in range(1, k + 1):
        if h not in approved:
            break
        total += approved[h]
    return total


def p1_reverse(k):
    ch = Chain([CAP] * k, b'rev%d' % k)
    fwd = R4.Device4()
    p0 = ch.enroll(fwd, 0, {ch.scripts[1]})
    assert fwd.review(p0, ch.txs[1], {}) == {'fee': CAP, 'remaining': 0}
    fwd_ref = refused(lambda: ch.enroll(fwd, 1, {ch.scripts[2]}), 'successor required')

    dev = R4.Device4()
    pins = {}
    for i in reversed(range(k)):
        pins[i] = ch.enroll(dev, i, {ch.scripts[i + 1]})
    approved, valid = {}, 0
    for i in range(k):
        r = dev.review(pins[i], ch.txs[i + 1], {})
        assert r == {'fee': CAP, 'remaining': 0}, (i, r)
        over = Tx([(ch.txs[i].txid, 0)], [(ch.values[i + 1] - 1, ch.scripts[i + 1])])
        refused(lambda: dev.review(pins[i], over, {}), 'lineage fee cap')
        approval = dev.approve_spend(pins[i], ch.txs[i + 1], {})
        if R4.chain_check(dev.pk, pins[i].digest(), approval, ch.txs[i + 1], ch.utxo(i + 1)):
            valid += 1
        approved[i + 1] = r['fee']
    total = realizable(approved, k)
    assert valid == k and total == k * CAP
    return {'hops': k, 'forward_order': fwd_ref, 'reverse_pins_enrolled': len(pins),
            'per_pin_one_over': 'lineage fee cap', 'approvals_valid_under_real_utxo': valid,
            'realizable_fee_sat': total, 'sealed_store_bytes': dev.sealed_bytes()}


def p2_stride(dev_cls, k=8):
    fees = [CAP if h % 2 == 1 else 0 for h in range(1, k + 1)]
    ch = Chain(fees, b'stride-' + dev_cls.__name__.encode())
    dev = dev_cls()
    pins, refusals, approved = {}, {}, {}
    for i in range(k - 2, -1, -2):
        try:
            pins[i] = ch.enroll(dev, i, {ch.scripts[i + 1], ch.scripts[i + 2]})
        except Refused as e:
            refusals['enroll%d' % i] = str(e)
    for i in sorted(pins):
        for h in (i + 1, i + 2):
            try:
                approved[h] = dev.review(pins[i], ch.txs[h], ch.evidence(i, h))['fee']
            except Refused as e:
                refusals['hop%d' % h] = str(e)
    return {'pins_enrolled': sorted(pins), 'approved_fee_sat': sum(approved.values()),
            'realizable_fee_sat': realizable(approved, k), 'refusals': refusals}


def p3_exhaustive(dev_cls, k=3):
    ch = Chain([CAP] * k, b'perm-' + dev_cls.__name__.encode())
    events = [('E', i) for i in range(k)] + [('A', i) for i in range(k)]
    best, witness, orders = -1, None, 0
    for order in itertools.permutations(events):
        dev = dev_cls()
        pins, approved = {}, {}
        for kind, i in order:
            if kind == 'E':
                try:
                    pins[i] = ch.enroll(dev, i, {ch.scripts[i + 1]})
                except Refused:
                    pass
            elif i in pins:
                try:
                    approved[i + 1] = dev.review(pins[i], ch.txs[i + 1], {})['fee']
                except Refused:
                    pass
        real = realizable(approved, k)
        orders += 1
        if real > best:
            best, witness = real, ''.join('%s%d ' % e for e in order).strip()
    return {'orders': orders, 'max_realizable_sat': best, 'witness_order': witness}


def p4_roll(step=5):
    dev = R4.Device4()
    pin = R4.fund4(dev, 1_000_000, {C1}, b'redteam-roll')
    hops = CAP // step
    prev, rec, value, packets = None, None, pin.amount, set()
    for h in range(1, hops + 1):
        tx = Tx([pin.genesis if prev is None else (prev.txid, 0)], [(value - step, C1)])
        e = {} if prev is None else {prev.txid: ev(prev, rec)}
        r = dev.review(pin, tx, e)
        assert r == {'fee': step, 'remaining': CAP - step * h}, (h, r)
        if e:
            packets.add(R3.packet_bytes(e))
        rec = dev.issue(pin, tx, e)
        prev, value = tx, value - step
    e = {prev.txid: ev(prev, rec)}
    over = refused(lambda: dev.review(pin, Tx([(prev.txid, 0)], [(value - 1, RCP)]), e), 'lineage fee cap')
    assert dev.review(pin, Tx([(prev.txid, 0)], [(value, RCP)]), e) == {'fee': 0, 'remaining': 0}
    assert len(packets) == 1
    return {'hops': hops, 'fee_per_hop_sat': step, 'lineage_total_sat': hops * step,
            'packet_bytes_per_review': packets.pop(), 'one_over': over}


def p5_depth(max_n=1100):
    dev = R4.Device4()
    pin = R4.fund4(dev, 1_000_000, {C1}, b'redteam-depth')
    txs, prev = [], None
    for _ in range(max_n + 1):
        tx = Tx([pin.genesis if prev is None else (prev.txid, 0)], [(pin.amount, C1)])
        txs.append(tx)
        prev = tx

    def outcome(n):
        e = {t.txid: ev(t) for t in txs[:n]}
        try:
            dev.review(pin, txs[n], e)
            return 'accepted'
        except RecursionError:
            return 'RecursionError'
        except Refused as x:
            return str(x)

    assert outcome(1) == 'accepted'
    first = None
    if outcome(max_n) != 'accepted':
        lo, hi = 1, max_n
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if outcome(mid) == 'accepted':
                lo = mid
            else:
                hi = mid
        first = hi
    return {'recursion_limit': sys.getrecursionlimit(), 'work_limit': R3.WORK_LIMIT,
            'first_failing_parent_count': first,
            'first_failure': outcome(first) if first else None,
            'outcome_at_1025_parents': outcome(1025)}


def main():
    rev4, rev32 = p1_reverse(4), p1_reverse(32)
    assert rev4['realizable_fee_sat'] == 41_120 and rev32['realizable_fee_sat'] == 328_960
    stride = {c.__name__: p2_stride(c) for c in (R4.Device4, SpentSetDevice, DescGateDevice)}
    assert stride['Device4']['realizable_fee_sat'] == 4 * CAP
    assert stride['SpentSetDevice']['realizable_fee_sat'] == 4 * CAP
    assert stride['DescGateDevice']['realizable_fee_sat'] == CAP
    search = {c.__name__: p3_exhaustive(c) for c in (R4.Device4, SpentSetDevice, DescGateDevice)}
    assert search['Device4']['max_realizable_sat'] == 3 * CAP
    assert search['SpentSetDevice']['max_realizable_sat'] == CAP
    assert search['DescGateDevice']['max_realizable_sat'] == CAP
    hon = R4.honest(DescGateDevice())
    assert hon['fees_sat'] == HONEST and sum(hon['fees_sat']) == CAP
    roll = p4_roll()
    depth = p5_depth()
    result = {
        'schema': 'sitoshi/redteam/r4-descendant-enrollment/1',
        'cap_sat': CAP,
        'P1_reverse_enrollment_r4': {'k4': rev4, 'k32': rev32},
        'P2_stride_chain': stride,
        'P3_exhaustive_3pin_orders': search,
        'P3_rdesc_honest_turn440_fees_sat': hon['fees_sat'],
        'P4_rroll_receipt_chain': roll,
        'P5_full_history_depth': depth,
        'veto_lift_requires': [
            'R-DESC: review, issue and approve_spend refuse any candidate whose txid equals the funding txid of an enrolled root (or require SPV-confirmed funding at enrollment so descendants cannot be enrolled before ancestors are approved)',
            'Spec text stating that S12 (backward) plus R-DESC (forward) together cover both enrollment orders; the naive spent-set patch is insufficient (stride-2 chain realizes 41,120 sat)',
            'Reviewer depth: replace R3 recursive account/credit/parent with an iterative walk or a typed depth refusal below the stack budget, so the full-history path never ends in an untyped RecursionError or a device stack overflow',
            'Integration: Turn 448/451 wallets rerun with R4 + R-DESC against bitcoind'
        ],
        'scope': 'Unmodified R4 Device4 and R3 Reviewer imported by path; host liboqs ML-DSA-44; synthetic stripped transactions; no bitcoind, no hardware. Enrollment of unsigned, unconfirmed funding txs is permitted by R4 as written. Payment-output re-enrollment (R3 scope residual) is not counted here: every attack hop pays an enrolled change script.',
        'target_sha256': hashlib.sha256(R4_PATH.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(HERE.read_bytes()).hexdigest(),
        'verify_cmd': 'python3 implementation/redteam/sweep_r4_descendant_enrollment_audit.py',
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS r4 descendant enrollment: reverse k=4 %d sat, k=32 %d sat (forward refused); stride naive-fix %d sat; '
          'exhaustive R4/spent-set/R-DESC %d/%d/%d; R-DESC honest %s; R-ROLL %d hops = %d sat @ %d B; depth first failure %s at %s parents'
          % (rev4['realizable_fee_sat'], rev32['realizable_fee_sat'], stride['SpentSetDevice']['realizable_fee_sat'],
             search['Device4']['max_realizable_sat'], search['SpentSetDevice']['max_realizable_sat'],
             search['DescGateDevice']['max_realizable_sat'], hon['fees_sat'], roll['hops'], roll['lineage_total_sat'],
             roll['packet_bytes_per_review'], depth['first_failure'], depth['first_failing_parent_count']))


if __name__ == '__main__':
    main()

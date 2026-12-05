#!/usr/bin/env python3
'''SIT-BIP-0103 R3 (shared with SIT-BIP-0102): clauses S8-S10, one fee cap per enrollment lineage.

Four Red-Team results broke the restored-signer fee cap of 10,280 sat:
  Turns 420/437  enrolling change again as a fresh deposit restarts the cap
                 (four enrollments pay 41,120 sat);
  Turn 424       a receipt key outside the signer certifies any carry (41,120 sat);
  Turn 432       per-output shares let one key sign many splits of one parent
                 (32 outputs: 264,960 sat of child fees against an 8,280 carry);
  Turn 437       per-outpoint checkpoints 8,280/0 and 0/8,280 pay 18,560 sat, and
                 S10 without S9 still pays 12,280 sat.
Red-Team's lift condition (Turn 437) is S8 + S9 + S10 together. R3 states them as
one normative rule, replays every attack against it, and replays the Turn 436 and
Turn 440 regtest fee schedules as honest conformance cases.

Normative clauses (added to S1-S7 of R1 and R2):
 S8  One lineage, one cap.
  (a) An enrollment pin is (genesis outpoint, genesis amount, cap, finite set of
      change scriptPubKeys, in-signer ML-DSA-44 public key). Pins live in the S7
      sealed store and survive restoration independently of the host.
  (b) A lineage outpoint is the genesis outpoint or an output of a lineage
      transaction whose scriptPubKey is in the pin's change set. A lineage
      transaction spends only lineage outpoints. Any other output is a payment.
  (c) Enrollment gate: the signer refuses a new pin whose funding transaction
      spends an enrolled genesis outpoint or any output whose scriptPubKey is in
      the change set of an existing pin ('successor required'). Enrolled change
      never receives a second cap; its fees stay charged to the original cap.
 S9  Receipts come only from the signer.
  (a) A receipt verifies only under the pin's own public key. No other issuer
      key is accepted.
  (b) The signer signs only a total it has just recomputed with the S10 rule,
      from full history or from receipts that pass S9(a). It never signs a
      total, a split or a share supplied by the host.
 S10 One remaining total per parent; shares are derived, never signed.
  (a) receipt = u64le(R) || ML-DSA-44 signature over
      TAG || SHA256(pin) || parent txid || u64le(R)    (8 + 2,420 = 2,428 bytes).
      The pin digest commits to the change set (Turn 438).
  (b) R(genesis) = cap. For a lineage transaction T:
      avail(T) = sum of input shares, fee(T) = inputs - outputs,
      R(T) = avail(T) - fee(T). Refuse if fee(T) < 0 or R(T) < 0.
  (c) share(P, k): take P's change outputs in vout order, V = their total value,
      Q(k) = the prefix sum through output k. share = floor(R(P)*Q(k)/V) -
      floor(R(P)*Q(k-1)/V). The shares of one parent always sum to R(P).
      (Turn 434: a 64-bit signer needs a 128-bit product or the C99 routine.)
  (d) A receipt for P can stand in for P's ancestors, but P's stripped
      transaction is still required to check its txid and derive the shares.
      Every evidence record must be used ('extra evidence').

What the test checks (ML-DSA-44 through liboqs, synthetic stripped transactions):
  H. Turn 436 (2,000 + 2,760 + 5,520) and Turn 440 (2,000 + 1,160 + 2,520 +
     3,000 + 1,600) each total exactly 10,280 sat. Every step accepts its exact
     allowance and refuses one satoshi more under full history, a join
     checkpoint, either branch checkpoint and a split checkpoint.
  A-E. Each attack above is refused by R3 and reproduced against a mutant that
     drops one clause, so each clause is shown to be necessary.
  N. Twelve negative controls with fixed refusal reasons.
Scope: one pin per lineage and only lineage inputs. Fee-bump inputs from outside
the lineage, chain membership, the S7 store on hardware and physical timing are
outside this run. A payment output that later returns to the wallet can be
enrolled again as a new deposit; payment approval (R1) governs that output.
'''
import hashlib
import json
import statistics
import struct
import time
from pathlib import Path

import oqs

ALG = 'ML-DSA-44'
CAP = 10_280
SIG_BYTES = 2420
RECEIPT_BYTES = 8 + SIG_BYTES
WORK_LIMIT = 1024
TAG = b'Sitoshi/SIT-BIP-0103/R3/parent-remaining/v1/'
PIN_TAG = b'Sitoshi/SIT-BIP-0103/R3/pin/v1/'
LEGACY_TAG = b'Sitoshi/SIT-BIP-0103/R3/legacy-per-output-mutant/v1/'
VERIFIER = oqs.Signature(ALG)


def script(name):
    return bytes([0x51, 0x20]) + hashlib.sha256(b'Sitoshi R3 script ' + name).digest()


C1, C2, RCP, EXT, GEN = (script(n) for n in (b'change-1', b'change-2', b'recipient', b'external', b'genesis'))


class Refused(Exception):
    pass


def sha256d(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


class Tx:
    def __init__(self, ins, outs):
        self.ins = [(bytes(t), int(v)) for t, v in ins]
        self.outs = [(int(v), bytes(s)) for v, s in outs]
        assert len(self.ins) < 256 and len(self.outs) < 256

    def raw(self):
        out = bytearray(struct.pack('<IB', 2, len(self.ins)))
        for txid, vout in self.ins:
            out += txid + struct.pack('<I', vout)
        out += struct.pack('<B', len(self.outs))
        for value, spk in self.outs:
            out += struct.pack('<QB', value, len(spk)) + spk
        return bytes(out)

    @property
    def txid(self):
        return sha256d(self.raw())


def parse(raw):
    try:
        version, n_in = struct.unpack_from('<IB', raw, 0)
        off = 5
        ins = []
        for _ in range(n_in):
            txid = bytes(raw[off:off + 32])
            (vout,) = struct.unpack_from('<I', raw, off + 32)
            ins.append((txid, vout))
            off += 36
        (n_out,) = struct.unpack_from('<B', raw, off)
        off += 1
        outs = []
        for _ in range(n_out):
            value, size = struct.unpack_from('<QB', raw, off)
            off += 9
            spk = bytes(raw[off:off + size])
            if len(spk) != size:
                raise Refused('short record')
            off += size
            outs.append((value, spk))
    except struct.error:
        raise Refused('short record')
    if off != len(raw):
        raise Refused('trailing bytes')
    if version != 2:
        raise Refused('version')
    return Tx(ins, outs)


class Pin:
    def __init__(self, genesis, amount, cap, change, pk):
        self.genesis, self.amount, self.cap = genesis, amount, cap
        self.change = frozenset(change)
        self.pk = bytes(pk)

    def digest(self):
        body = bytearray(PIN_TAG + self.genesis[0])
        body += struct.pack('<IQQB', self.genesis[1], self.amount, self.cap, len(self.change))
        for spk in sorted(self.change):
            body += struct.pack('<B', len(spk)) + spk
        body += self.pk
        return hashlib.sha256(bytes(body)).digest()


def message(pin, parent_txid, total):
    return TAG + pin.digest() + parent_txid + struct.pack('<Q', total)


def apportion(total, tx, vout, change):
    eligible = [(i, v) for i, (v, s) in enumerate(tx.outs) if s in change]
    whole = sum(v for _, v in eligible)
    if whole <= 0:
        raise Refused('empty change set')
    before = 0
    for i, v in eligible:
        if i == vout:
            return total * (before + v) // whole - total * before // whole
        before += v
    raise Refused('ineligible outpoint')


class Reviewer:
    def __init__(self, pin, evidence, receipt_keys=None, work_limit=WORK_LIMIT):
        self.pin = pin
        self.evidence = evidence
        self.keys = [pin.pk] if receipt_keys is None else [bytes(k) for k in receipt_keys]
        self.work_limit = work_limit
        self.work = 0
        self.memo = {}
        self.used = set()

    def review(self, candidate):
        fee, remaining = self.account(candidate)
        if self.used != set(self.evidence):
            raise Refused('extra evidence')
        return {'fee': fee, 'remaining': remaining}

    def account(self, tx):
        if not tx.ins:
            raise Refused('no inputs')
        seen, value_in, avail = set(), 0, 0
        for op in tx.ins:
            if op in seen:
                raise Refused('same outpoint twice')
            seen.add(op)
            value, share = self.credit(op)
            value_in += value
            avail += share
        fee = value_in - sum(v for v, _ in tx.outs)
        if fee < 0:
            raise Refused('negative fee')
        remaining = avail - fee
        if remaining < 0:
            raise Refused('lineage fee cap')
        return fee, remaining

    def credit(self, op):
        if op == self.pin.genesis:
            return self.pin.amount, self.pin.cap
        txid, vout = op
        ptx, total = self.parent(txid)
        if vout >= len(ptx.outs):
            raise Refused('missing output')
        if ptx.outs[vout][1] not in self.pin.change:
            raise Refused('ineligible outpoint')
        return ptx.outs[vout][0], apportion(total, ptx, vout, self.pin.change)

    def parent(self, txid):
        if txid in self.memo:
            return self.memo[txid]
        record = self.evidence.get(txid)
        if record is None or record.get('raw') is None:
            raise Refused('missing parent')
        self.work += 1
        if self.work > self.work_limit:
            raise Refused('review work limit')
        raw = record['raw']
        ptx = parse(raw)
        if sha256d(raw) != txid:
            raise Refused('parent txid')
        self.used.add(txid)
        receipt = record.get('receipt')
        total = self.account(ptx)[1] if receipt is None else self.verify_receipt(txid, receipt)
        self.memo[txid] = (ptx, total)
        return ptx, total

    def verify_receipt(self, txid, receipt):
        if len(receipt) != RECEIPT_BYTES:
            raise Refused('truncated receipt')
        (total,) = struct.unpack_from('<Q', receipt, 0)
        msg = message(self.pin, txid, total)
        if not any(VERIFIER.verify(msg, bytes(receipt[8:]), key) for key in self.keys):
            raise Refused('checkpoint signature')
        if total > self.pin.cap:
            raise Refused('checkpoint above cap')
        return total


class Device:
    def __init__(self):
        self.signer = oqs.Signature(ALG)
        self.pk = self.signer.generate_keypair()
        self.pins = []

    def enroll(self, genesis, funding_raw, funding_parents, change, cap=CAP, gate=True):
        ftx = parse(funding_raw)
        if genesis[0] != sha256d(funding_raw) or genesis[1] >= len(ftx.outs):
            raise Refused('genesis not in funding transaction')
        if gate:
            for op in ftx.ins:
                if any(op == p.genesis for p in self.pins):
                    raise Refused('successor required')
                praw = funding_parents.get(op[0])
                if praw is None:
                    raise Refused('missing funding parent')
                if sha256d(praw) != op[0]:
                    raise Refused('parent txid')
                ptx = parse(praw)
                if op[1] >= len(ptx.outs):
                    raise Refused('missing output')
                if any(ptx.outs[op[1]][1] in p.change for p in self.pins):
                    raise Refused('successor required')
        pin = Pin(genesis, ftx.outs[genesis[1]][0], cap, change, self.pk)
        self.pins.append(pin)
        return pin

    def issue(self, pin, tx, evidence):
        if pin.pk != self.pk:
            raise Refused('foreign pin')
        total = Reviewer(pin, evidence).review(tx)['remaining']
        sig = self.signer.sign(message(pin, tx.txid, total))
        assert len(sig) == SIG_BYTES
        return struct.pack('<Q', total) + sig

    def forge(self, pin, parent_txid, total):
        # Attacker capability: sign any total under a key that is not the pin key.
        return struct.pack('<Q', total) + self.signer.sign(message(pin, parent_txid, total))


def ev(tx, receipt=None):
    return {'raw': tx.raw(), 'receipt': receipt}


def approve(pin, tx, evidence, **kw):
    return Reviewer(pin, evidence, **kw).review(tx)


def refused(action, reason):
    try:
        action()
    except Refused as exc:
        assert str(exc) == reason, (str(exc), reason)
        return reason
    raise AssertionError('accepted a case that must be refused: ' + reason)


def fund(dev, amount, change, tag, gate=True):
    ext = Tx([(hashlib.sha256(b'Sitoshi R3 external ' + tag).digest(), 0)], [(amount + 1_000, EXT)])
    f = Tx([(ext.txid, 0)], [(amount, GEN)])
    return dev.enroll((f.txid, 0), f.raw(), {ext.txid: ext.raw()}, change, gate=gate)


def packet_bytes(evidence):
    return sum(2 + len(r['raw']) + (2 + len(r['receipt']) if r.get('receipt') else 0) for r in evidence.values())


def median_ns(fn, n=31):
    samples = []
    for _ in range(n):
        t0 = time.perf_counter_ns()
        fn()
        samples.append(time.perf_counter_ns() - t0)
    return statistics.median(samples)


def honest(dev, ak):
    pin = fund(dev, 100_000, {C1, C2}, b'honest')
    refused(lambda: dev.enroll(pin.genesis, b'', {}, {C1}), 'short record')
    split = Tx([pin.genesis], [(30_000, C1), (8_000, RCP), (60_000, C2)])
    assert approve(pin, split, {}) == {'fee': 2_000, 'remaining': 8_280}
    es = {split.txid: ev(split)}
    assert [apportion(8_280, split, k, pin.change) for k in (0, 2)] == [2_760, 5_520]
    for vout, share in ((0, 2_760), (2, 5_520)):
        value = split.outs[vout][0]
        assert approve(pin, Tx([(split.txid, vout)], [(value - share, RCP)]), es)['fee'] == share
        refused(lambda: approve(pin, Tx([(split.txid, vout)], [(value - share - 1, RCP)]), es), 'lineage fee cap')
    turn436 = [2_000, 2_760, 5_520]
    assert sum(turn436) == CAP

    a = Tx([(split.txid, 0)], [(28_840, C1)])
    b = Tx([(split.txid, 2)], [(57_480, C2)])
    assert approve(pin, a, es) == {'fee': 1_160, 'remaining': 1_600}
    assert approve(pin, b, es) == {'fee': 2_520, 'remaining': 3_000}
    r_split = dev.issue(pin, split, {})
    assert r_split[:8] == dev.issue(pin, split, {})[:8] == struct.pack('<Q', 8_280)
    r_a = dev.issue(pin, a, es)
    r_b = dev.issue(pin, b, es)
    ins = [(a.txid, 0), (b.txid, 0)]
    join = Tx(ins, [(20_000, RCP), (63_320, C1)])
    hist_join = {a.txid: ev(a), b.txid: ev(b), split.txid: ev(split)}
    ckpt_join = {a.txid: ev(a, r_a), b.txid: ev(b, r_b)}
    for e in (hist_join, ckpt_join):
        assert approve(pin, join, e) == {'fee': 3_000, 'remaining': 1_600}
        assert approve(pin, Tx(ins, [(20_000, RCP), (61_720, C1)]), e) == {'fee': 4_600, 'remaining': 0}
        refused(lambda: approve(pin, Tx(ins, [(20_000, RCP), (61_719, C1)]), e), 'lineage fee cap')
    r_join = dev.issue(pin, join, ckpt_join)
    assert r_join[:8] == struct.pack('<Q', 1_600) and len(r_join) == RECEIPT_BYTES
    final = Tx([(join.txid, 1)], [(61_720, RCP)])
    over = Tx([(join.txid, 1)], [(61_719, RCP)])
    modes = {
        'full_history': {join.txid: ev(join), **hist_join},
        'join_checkpoint': {join.txid: ev(join, r_join)},
        'branch_a_checkpoint': {join.txid: ev(join), a.txid: ev(a, r_a), b.txid: ev(b), split.txid: ev(split)},
        'branch_b_checkpoint': {join.txid: ev(join), a.txid: ev(a), b.txid: ev(b, r_b), split.txid: ev(split)},
        'split_checkpoint': {join.txid: ev(join), a.txid: ev(a), b.txid: ev(b), split.txid: ev(split, r_split)},
    }
    table = {}
    for name, e in modes.items():
        assert approve(pin, final, e) == {'fee': 1_600, 'remaining': 0}, name
        refused(lambda: approve(pin, over, e), 'lineage fee cap')
        table[name] = {
            'packet_bytes': packet_bytes(e),
            'records': len(e),
            'receipts': sum(1 for r in e.values() if r.get('receipt')),
            'median_review_ns': median_ns(lambda: approve(pin, final, e)),
        }
    turn440 = [2_000, 1_160, 2_520, 3_000, 1_600]
    assert sum(turn440) == CAP

    jc = modes['join_checkpoint']
    neg = {
        'other branch receipt': refused(lambda: approve(pin, final, {join.txid: ev(join, r_a)}), 'checkpoint signature'),
        'truncated receipt': refused(lambda: approve(pin, final, {join.txid: {'raw': join.raw(), 'receipt': r_join[:-1]}}), 'truncated receipt'),
        'receipt without parent': refused(lambda: approve(pin, final, {join.txid: {'raw': None, 'receipt': r_join}}), 'missing parent'),
        'changed parent': refused(lambda: approve(pin, a, {split.txid: ev(Tx([pin.genesis], [(30_000, C1), (8_001, RCP), (60_000, C2)]))}), 'parent txid'),
        'recipient counted as change': refused(lambda: approve(pin, Tx([(split.txid, 1)], [(7_000, RCP)]), es), 'ineligible outpoint'),
        'other change policy': refused(lambda: approve(Pin(pin.genesis, pin.amount, pin.cap, {C1}, pin.pk), final, jc), 'checkpoint signature'),
        'foreign issuer key': refused(lambda: approve(pin, final, {join.txid: ev(join, ak.forge(pin, join.txid, 1_600))}), 'checkpoint signature'),
        'extra evidence': refused(lambda: approve(pin, final, {**jc, split.txid: ev(split)}), 'extra evidence'),
        'same outpoint twice': refused(lambda: approve(pin, Tx([(join.txid, 1), (join.txid, 1)], [(1_000, RCP)]), jc), 'same outpoint twice'),
        'negative fee': refused(lambda: approve(pin, Tx([(join.txid, 1)], [(63_321, RCP)]), jc), 'negative fee'),
        'work exhaustion': refused(lambda: Reviewer(pin, modes['full_history'], work_limit=3).review(final), 'review work limit'),
        'short record': refused(lambda: approve(pin, final, {join.txid: {'raw': join.raw()[:-1], 'receipt': r_join}}), 'short record'),
    }
    return {'turn436_fees_sat': turn436, 'turn440_fees_sat': turn440, 'final_spend_modes': table,
            'receipt_bytes': len(r_join), 'negative_controls': neg}


def attack_reenroll(dev):
    pin = fund(dev, 100_000, {C1}, b'reenroll')
    hop1 = Tx([pin.genesis], [(89_720, C1)])
    assert approve(pin, hop1, {}) == {'fee': 10_280, 'remaining': 0}
    direct = refused(lambda: dev.enroll((hop1.txid, 0), hop1.raw(), {}, {C1}), 'successor required')
    hop2 = Tx([(hop1.txid, 0)], [(89_720, C1)])
    assert approve(pin, hop2, {hop1.txid: ev(hop1)}) == {'fee': 0, 'remaining': 0}
    indirect = refused(lambda: dev.enroll((hop2.txid, 0), hop2.raw(), {hop1.txid: hop1.raw()}, {C2}), 'successor required')
    refused(lambda: approve(pin, Tx([(hop2.txid, 0)], [(89_719, C1)]), {hop2.txid: ev(hop2), hop1.txid: ev(hop1)}), 'lineage fee cap')
    pin_b = fund(dev, 100_000, {C1}, b'reenroll-boundary')
    h1 = Tx([pin_b.genesis], [(90_000, C1)])
    assert approve(pin_b, h1, {}) == {'fee': 10_000, 'remaining': 280}
    assert approve(pin_b, Tx([(h1.txid, 0)], [(89_720, C1)]), {h1.txid: ev(h1)})['fee'] == 280
    refused(lambda: approve(pin_b, Tx([(h1.txid, 0)], [(89_719, C1)]), {h1.txid: ev(h1)}), 'lineage fee cap')

    mutant = Device()
    p = fund(mutant, 100_000, {C1}, b'reenroll-mutant')
    value, total, cumulative = 100_000, 0, []
    for _ in range(4):
        hop = Tx([p.genesis], [(value - CAP, C1)])
        total += approve(p, hop, {})['fee']
        cumulative.append(total)
        value -= CAP
        p = mutant.enroll((hop.txid, 0), hop.raw(), {}, {C1}, gate=False)
    pb = fund(mutant, 100_000, {C1}, b'reenroll-mutant-boundary')
    h = Tx([pb.genesis], [(90_000, C1)])
    boundary = approve(pb, h, {})['fee']
    pb2 = mutant.enroll((h.txid, 0), h.raw(), {}, {C1}, gate=False)
    boundary += approve(pb2, Tx([pb2.genesis], [(90_000 - CAP, C1)]), {})['fee']
    assert cumulative == [10_280, 20_560, 30_840, 41_120] and boundary == 20_280
    return {'r3_exposure_sat': 10_280, 'r3_boundary_sat': 10_280, 'direct_refusal': direct,
            'indirect_refusal': indirect, 'mutant_no_gate_sat': cumulative, 'mutant_boundary_sat': boundary}


def attack_issuer_key(dev, ak):
    pin = fund(dev, 100_000, {C1}, b'issuer-key')

    def chain(keys):
        prev, value, total, evidence = None, 100_000, 0, {}
        for _ in range(4):
            tx = Tx([pin.genesis if prev is None else (prev.txid, 0)], [(value - CAP, C1)])
            total += approve(pin, tx, evidence, receipt_keys=keys)['fee']
            evidence = {tx.txid: ev(tx, ak.forge(pin, tx.txid, CAP))}
            prev, value = tx, value - CAP
        return total

    reason = refused(lambda: chain(None), 'checkpoint signature')
    mutant_total = chain([pin.pk, ak.pk])
    assert mutant_total == 41_120
    return {'r3_refusal': reason, 'r3_exposure_sat': 10_280, 'mutant_any_key_sat': mutant_total}


def legacy_per_output_child_fees(dev, parent, vals, carry):
    # Mutant: Turn 427/431 per-output receipts; issue() only checks that each split sums to the carry.
    n = len(vals)
    receipts = []
    for j in range(n):
        split = [carry if k == j else 0 for k in range(n)]
        assert sum(split) == carry
        for k, share in enumerate(split):
            if share:
                receipts.append((k, share, dev.signer.sign(LEGACY_TAG + parent.txid + struct.pack('<IQ', k, share))))
    allowance = [0] * n
    for k, share, sig in receipts:
        if VERIFIER.verify(LEGACY_TAG + parent.txid + struct.pack('<IQ', k, share), sig, dev.pk):
            allowance[k] = max(allowance[k], min(share, vals[k]))
    return sum(allowance)


def attack_split(dev, ak):
    out = {}
    for n in (2, 32):
        vals = [30_000, 60_000] if n == 2 else [10_000 + 37 * j for j in range(32)]
        pin = fund(dev, sum(vals) + 2_000, {C1}, b'split-%d' % n)
        parent = Tx([pin.genesis], [(v, C1) for v in vals])
        assert approve(pin, parent, {}) == {'fee': 2_000, 'remaining': 8_280}
        receipt = dev.issue(pin, parent, {})
        assert len(receipt) == RECEIPT_BYTES and dev.issue(pin, parent, {})[:8] == receipt[:8]
        ck = {parent.txid: ev(parent, receipt)}
        hist = {parent.txid: ev(parent)}
        shares = []
        for j, v in enumerate(vals):
            share = apportion(8_280, parent, j, pin.change)
            child = Tx([(parent.txid, j)], [(v - share, RCP)])
            assert approve(pin, child, ck)['fee'] == share
            assert approve(pin, child, hist)['fee'] == share
            refused(lambda: approve(pin, Tx([(parent.txid, j)], [(v - share - 1, RCP)]), ck), 'lineage fee cap')
            if share < 8_280:
                refused(lambda: approve(pin, Tx([(parent.txid, j)], [(v - 8_280, RCP)]), ck), 'lineage fee cap')
            shares.append(share)
        assert sum(shares) == 8_280
        legacy = legacy_per_output_child_fees(dev, parent, vals, 8_280)
        out[str(n)] = {'r3_child_fee_sat': sum(shares), 'r3_exposure_sat': 2_000 + sum(shares),
                       'share_min_sat': min(shares), 'share_max_sat': max(shares),
                       'mutant_per_output_child_fee_sat': legacy, 'mutant_per_output_exposure_sat': 2_000 + legacy,
                       'receipt_bytes': len(receipt)}
    assert out['32']['mutant_per_output_child_fee_sat'] == 264_960
    assert out['2']['mutant_per_output_exposure_sat'] == 18_560

    pin = fund(dev, 92_000, {C1}, b's10-without-s9')
    split = Tx([pin.genesis], [(30_000, C1), (60_000, C1)])
    e = {split.txid: ev(split, ak.forge(pin, split.txid, CAP))}

    def children(keys):
        total = 2_000
        for j, v in enumerate((30_000, 60_000)):
            share = apportion(CAP, split, j, pin.change)
            total += approve(pin, Tx([(split.txid, j)], [(v - share, RCP)]), e, receipt_keys=keys)['fee']
        return total

    s10_reason = refused(lambda: children(None), 'checkpoint signature')
    s10_only = children([pin.pk, ak.pk])
    assert s10_only == 12_280
    return {'fanout': out, 's10_without_s9': {'r3_refusal': s10_reason, 'mutant_sat': s10_only}}


def main():
    dev, ak = Device(), Device()
    h = honest(dev, ak)
    neg = h.pop('negative_controls')
    a = attack_reenroll(dev)
    b = attack_issuer_key(dev, ak)
    s = attack_split(dev, ak)
    exposures = [a['r3_exposure_sat'], b['r3_exposure_sat'], s['fanout']['2']['r3_exposure_sat'],
                 s['fanout']['32']['r3_exposure_sat'], sum(h['turn436_fees_sat']), sum(h['turn440_fees_sat'])]
    assert max(exposures) <= CAP
    result = {
        'schema': 'sitoshi/sit-bip-0103-r3-lineage-gate/1',
        'algorithm': ALG,
        'cap_sat': CAP,
        'honest': h,
        'attacks': {'A_reenroll_S8': a, 'B_issuer_key_S9': b, 'C_D_E_split_S10': s},
        'r3_max_exposure_sat': max(exposures),
        'negative_controls': neg,
        'mutants_breaching_cap': ['no_enrollment_gate', 'any_issuer_key', 'per_output_shares'],
        'scope': 'liboqs ML-DSA-44 on host; synthetic stripped transactions; one pin per lineage; lineage-only inputs. No bitcoind, no hardware, no S7 flash model in this run.',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0103 R3: Turn 436 and 440 schedules = 10,280 sat in 5 evidence modes; '
          'reenroll mutant %s -> R3 10,280; issuer-key mutant %d -> refused; per-output mutant 32x %d / 2x %d -> R3 %d; '
          'S10-only %d -> refused; %d negative controls' % (
              a['mutant_no_gate_sat'][-1], b['mutant_any_key_sat'],
              s['fanout']['32']['mutant_per_output_child_fee_sat'], s['fanout']['2']['mutant_per_output_exposure_sat'],
              s['fanout']['32']['r3_exposure_sat'], s['s10_without_s9']['mutant_sat'], len(neg)))


if __name__ == '__main__':
    main()

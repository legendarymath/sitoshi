#!/usr/bin/env python3
'''SIT-BIP-0103 R4 (shared with SIT-BIP-0102): device-held enrollment pins on top of R3.

Turn 444 (Red-Team) showed that Turn 440's restored signer takes its Enrollment from
the host. R3 has the same gap: Device.issue() only checks pin.pk, so a host-built Pin
with cap = deposit amount gets a signed 958,880-sat carry (reproduced below against the
unmodified R3 code). R4 adds four clauses to S1-S10. Fee arithmetic does not change.

 S11 R-PIN. The device stores pin digests in sealed storage that does not depend on the host.
     Every review, receipt and spend approval first recomputes the digest of the
     host-supplied pin and refuses ('enrollment pin') unless it is stored. The host
     can carry the full pin (genesis, amount, cap, change set, key, rule id), but only
     the 32-byte digest is trusted. Amount and cap are set at enrollment from the
     funding transaction the device parsed; the host never supplies them later.
 S12 Device-held S8 gate. The device also stores enrolled roots (36 B) and the SHA256
     of each enrolled change scriptPubKey (32 B). A new enrollment needs its funding
     transaction and every funding parent. The device refuses it if any funding input
     is an enrolled root, or spends an output that pays an enrolled change script
     ('successor required'), or if a funding parent is missing ('missing funding parent').
 S13 One share rule. The pin digest commits to rule id b'prefix-floor/v1' (the S10(c)
     cumulative-floor rule). Enrolling with any other rule is refused
     ('remainder rule'). Because the rule id is in the pin, no restored device can
     review a split under a different rule.
 S14 Amount-committing spend approval. approval = u64le(fee) || ML-DSA-44 signature over
     TAG || pin digest || txid || SHA256(u64le amounts reviewed, input order) || u64le(fee).
     A verifier that recomputes the amounts from the real UTXO set rejects an approval
     made against host-understated amounts, even if S11 were missing.

On-device storage per enrollment: 32 (pin) + 36 (root) + 32 x |change set| bytes.
If sealed storage is lost, the device fails closed: every pin is refused until
enrollment is restored from a sealed backup.
Scope: host liboqs ML-DSA-44, synthetic stripped transactions, Python model of the
sealed store and the amount-committing verifier. This is not consensus code. There is
no bitcoind and no hardware.
'''
import hashlib
import importlib.util
import json
import struct
import sys
from pathlib import Path

import oqs

HERE = Path(__file__).resolve().parent
R3_PATH = HERE / 'sit_bip_0103_r3_lineage_gate.py'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


R3 = _load('sit_bip_0103_r3', R3_PATH)
Tx, parse, Refused, sha256d, apportion, ev, refused = R3.Tx, R3.parse, R3.Refused, R3.sha256d, R3.apportion, R3.ev, R3.refused
C1, C2, RCP, EXT, GEN = R3.C1, R3.C2, R3.RCP, R3.EXT, R3.GEN
ALG, CAP, SIG_BYTES = R3.ALG, R3.CAP, R3.SIG_BYTES
RULE_ID = b'prefix-floor/v1'
PIN_TAG4 = b'Sitoshi/SIT-BIP-0103/R4/pin/v1/'
SPEND_TAG = b'Sitoshi/SIT-BIP-0103/R4/spend-approval/v1/'


def h(spk):
    return hashlib.sha256(spk).digest()


class Pin4(R3.Pin):
    def __init__(self, genesis, amount, cap, change, pk, rule=RULE_ID):
        super().__init__(genesis, amount, cap, change, pk)
        self.rule = bytes(rule)

    def digest(self):
        return hashlib.sha256(PIN_TAG4 + R3.Pin.digest(self) + bytes([len(self.rule)]) + self.rule).digest()


def spend_message(pin_digest, tx, amounts, fee):
    blob = b''.join(struct.pack('<Q', a) for a in amounts)
    return SPEND_TAG + pin_digest + tx.txid + hashlib.sha256(blob).digest() + struct.pack('<Q', fee)


def chain_check(pk, pin_digest, approval, tx, utxo):
    # Model verifier: amounts come from the real UTXO set, never from the host.
    amounts = [utxo[op] for op in tx.ins]
    fee = sum(amounts) - sum(v for v, _ in tx.outs)
    if len(approval) != 8 + SIG_BYTES or struct.unpack_from('<Q', approval)[0] != fee:
        return False
    return R3.VERIFIER.verify(spend_message(pin_digest, tx, amounts, fee), bytes(approval[8:]), pk)


class Device4:
    def __init__(self, pin_check=True, signer=None, pk=None):
        if signer is None:
            signer = oqs.Signature(ALG)
            pk = signer.generate_keypair()
        self.signer, self.pk = signer, bytes(pk)
        self.pins, self.roots, self.change = set(), set(), set()
        self.pin_check = pin_check

    @classmethod
    def restore(cls, secret, pk, sealed):
        d = cls(signer=oqs.Signature(ALG, secret_key=secret), pk=pk)
        d.pins, d.roots, d.change = (set(x) for x in sealed)
        return d

    def sealed(self):
        return (frozenset(self.pins), frozenset(self.roots), frozenset(self.change))

    def sealed_bytes(self):
        return 32 * len(self.pins) + 36 * len(self.roots) + 32 * len(self.change)

    def enroll(self, genesis, funding_raw, funding_parents, change, cap=CAP, rule=RULE_ID):
        if rule != RULE_ID:
            raise Refused('remainder rule')
        ftx = parse(funding_raw)
        if genesis[0] != sha256d(funding_raw) or genesis[1] >= len(ftx.outs):
            raise Refused('genesis not in funding transaction')
        for op in ftx.ins:
            if op in self.roots:
                raise Refused('successor required')
            praw = funding_parents.get(op[0])
            if praw is None:
                raise Refused('missing funding parent')
            if sha256d(praw) != op[0]:
                raise Refused('parent txid')
            ptx = parse(praw)
            if op[1] >= len(ptx.outs):
                raise Refused('missing output')
            if h(ptx.outs[op[1]][1]) in self.change:
                raise Refused('successor required')
        pin = Pin4(genesis, ftx.outs[genesis[1]][0], cap, change, self.pk, rule)
        self.pins.add(pin.digest())
        self.roots.add(genesis)
        self.change.update(h(s) for s in pin.change)
        return pin

    def resolve(self, pin):
        if pin.pk != self.pk:
            raise Refused('foreign pin')
        if self.pin_check and pin.digest() not in self.pins:
            raise Refused('enrollment pin')
        if pin.rule != RULE_ID:
            raise Refused('remainder rule')
        return pin

    def review(self, pin, tx, evidence):
        return R3.Reviewer(self.resolve(pin), evidence).review(tx)

    def issue(self, pin, tx, evidence):
        total = self.review(pin, tx, evidence)['remaining']
        sig = self.signer.sign(R3.message(pin, tx.txid, total))
        assert len(sig) == SIG_BYTES
        return struct.pack('<Q', total) + sig

    def approve_spend(self, pin, tx, evidence):
        pin = self.resolve(pin)
        rv = R3.Reviewer(pin, evidence)
        fee = rv.review(tx)['fee']
        amounts = [pin.amount if op == pin.genesis else rv.memo[op[0]][0].outs[op[1]][0] for op in tx.ins]
        sig = self.signer.sign(spend_message(pin.digest(), tx, amounts, fee))
        return struct.pack('<Q', fee) + sig


def fund4(dev, amount, change, tag):
    ext = Tx([(hashlib.sha256(b'Sitoshi R4 external ' + tag).digest(), 0)], [(amount + 1_000, EXT)])
    f = Tx([(ext.txid, 0)], [(amount, GEN)])
    return dev.enroll((f.txid, 0), f.raw(), {ext.txid: ext.raw()}, change)


def honest(dev):
    pin = fund4(dev, 100_000, {C1, C2}, b'honest')
    fees = []

    def take(tx, e):
        r = dev.review(pin, tx, e)
        fees.append(r['fee'])
        return r

    split = Tx([pin.genesis], [(30_000, C1), (8_000, RCP), (60_000, C2)])
    assert take(split, {}) == {'fee': 2_000, 'remaining': 8_280}
    r_split = dev.issue(pin, split, {})
    es = {split.txid: ev(split, r_split)}
    a = Tx([(split.txid, 0)], [(28_840, C1)])
    b = Tx([(split.txid, 2)], [(57_480, C2)])
    assert take(a, es) == {'fee': 1_160, 'remaining': 1_600}
    assert take(b, es) == {'fee': 2_520, 'remaining': 3_000}
    r_a, r_b = dev.issue(pin, a, es), dev.issue(pin, b, es)
    ins = [(a.txid, 0), (b.txid, 0)]
    join = Tx(ins, [(20_000, RCP), (63_320, C1)])
    ck = {a.txid: ev(a, r_a), b.txid: ev(b, r_b)}
    assert take(join, ck) == {'fee': 3_000, 'remaining': 1_600}
    join_over = refused(lambda: dev.review(pin, Tx(ins, [(20_000, RCP), (61_719, C1)]), ck), 'lineage fee cap')
    r_join = dev.issue(pin, join, ck)
    jc = {join.txid: ev(join, r_join)}
    final = Tx([(join.txid, 1)], [(61_720, RCP)])
    assert take(final, jc) == {'fee': 1_600, 'remaining': 0}
    final_over = refused(lambda: dev.review(pin, Tx([(join.txid, 1)], [(61_719, RCP)]), jc), 'lineage fee cap')
    assert fees == [2_000, 1_160, 2_520, 3_000, 1_600] and sum(fees) == CAP
    approval = dev.approve_spend(pin, final, jc)
    assert chain_check(dev.pk, pin.digest(), approval, final, {(join.txid, 1): 63_320})

    # Restoration: same key, sealed store carried over -> identical decisions.
    secret = dev.signer.export_secret_key()
    restored = Device4.restore(secret, dev.pk, dev.sealed())
    assert restored.review(pin, final, jc) == {'fee': 1_600, 'remaining': 0}
    r_join2 = restored.issue(pin, join, ck)
    assert r_join2[:8] == r_join[:8] == struct.pack('<Q', 1_600)
    assert restored.review(pin, final, {join.txid: ev(join, r_join2)})['fee'] == 1_600
    blank = Device4.restore(secret, dev.pk, (set(), set(), set()))
    lost_store = refused(lambda: blank.review(pin, final, jc), 'enrollment pin')
    r4_ns = R3.median_ns(lambda: dev.review(pin, final, jc))
    r3_ns = R3.median_ns(lambda: R3.Reviewer(pin, jc).review(final))
    return {'fees_sat': fees, 'join_one_over': join_over, 'final_one_over': final_over,
            'restored_device_same_decisions': True, 'lost_sealed_store': lost_store,
            'receipt_bytes': len(r_join), 'approval_bytes': len(approval),
            'enrollment_store_bytes_2_change': 32 + 36 + 32 * 2,
            'median_final_review_ns': {'r4_with_pin_check': r4_ns, 'r3_reviewer': r3_ns}}


def attack_host_pin():
    out = {}
    # Against unmodified R3: host-built Pin with cap = deposit.
    d3 = R3.Device()
    p3 = R3.fund(d3, 1_000_000, {C1}, b'r3-host-cap')
    forged3 = R3.Pin(p3.genesis, p3.amount, p3.amount, p3.change, p3.pk)
    big3 = Tx([p3.genesis], [(p3.amount - 4 * CAP, C1)])
    refused(lambda: R3.approve(p3, big3, {}), 'lineage fee cap')
    rec3 = d3.issue(forged3, big3, {})
    carry3 = struct.unpack_from('<Q', rec3)[0]
    child3 = Tx([(big3.txid, 0)], [(big3.outs[0][0] - 500_000, RCP)])
    child_fee3 = R3.approve(forged3, child3, {big3.txid: ev(big3, rec3)})['fee']
    assert (carry3, child_fee3) == (958_880, 500_000)
    out['r3_unmodified'] = {'root_fee_sat': 4 * CAP, 'signed_carry_sat': carry3, 'child_fee_sat': child_fee3,
                            'lineage_total_sat': 4 * CAP + child_fee3}

    dev = Device4()
    pin = fund4(dev, 1_000_000, {C1}, b'host-pin')
    big = Tx([pin.genesis], [(pin.amount - 4 * CAP, C1)])
    low = Tx([pin.genesis], [(979_440, C1)])
    out['r4_refusals'] = {
        'host_cap': refused(lambda: dev.issue(Pin4(pin.genesis, pin.amount, pin.amount, pin.change, dev.pk), big, {}), 'enrollment pin'),
        'host_amount': refused(lambda: dev.review(Pin4(pin.genesis, 989_720, CAP, pin.change, dev.pk), low, {}), 'enrollment pin'),
        'host_change_set': refused(lambda: dev.review(Pin4(pin.genesis, pin.amount, CAP, {RCP}, dev.pk), Tx([pin.genesis], [(pin.amount - CAP, RCP)]), {}), 'enrollment pin'),
        'host_rule': refused(lambda: dev.review(Pin4(pin.genesis, pin.amount, CAP, pin.change, dev.pk, b'floor/largest/v1'), big, {}), 'enrollment pin'),
        'enroll_other_rule': refused(lambda: fund_rule(dev), 'remainder rule'),
        'honest_pin_big_fee': refused(lambda: dev.review(pin, big, {}), 'lineage fee cap'),
    }

    # Mutant: R4 without S11. S14 still catches the understated amount.
    m = Device4(pin_check=False)
    mp = fund4(m, 1_000_000, {C1}, b'host-pin')
    assert mp.genesis == pin.genesis
    forged_m = Pin4(mp.genesis, mp.amount, mp.amount, mp.change, m.pk)
    r = m.review(forged_m, big, {})
    assert r == {'fee': 41_120, 'remaining': 958_880}
    under = Pin4(mp.genesis, 989_720, CAP, mp.change, m.pk)
    assert m.review(under, low, {})['fee'] == 10_280
    approval = m.approve_spend(under, low, {})
    real_ok = chain_check(m.pk, under.digest(), approval, low, {mp.genesis: 1_000_000})
    stated_ok = chain_check(m.pk, under.digest(), approval, low, {mp.genesis: 989_720})
    assert (real_ok, stated_ok) == (False, True)
    out['mutant_no_pin_check'] = {'host_cap_fee_sat': r['fee'], 'host_cap_carry_sat': r['remaining'],
                                  'understated_reviewed_fee_sat': 10_280, 'understated_real_fee_sat': 20_560,
                                  'approval_valid_under_real_utxo': real_ok, 'approval_valid_under_host_amounts': stated_ok}
    return out


def fund_rule(dev):
    ext = Tx([(hashlib.sha256(b'Sitoshi R4 rule').digest(), 0)], [(51_000, EXT)])
    f = Tx([(ext.txid, 0)], [(50_000, GEN)])
    return dev.enroll((f.txid, 0), f.raw(), {ext.txid: ext.raw()}, {C1}, rule=b'floor/largest/v1')


def attack_chain():
    dev = Device4()
    pin = fund4(dev, 1_000_000, {C1}, b'chain')
    hop = Tx([pin.genesis], [(pin.amount - CAP, C1)])
    assert dev.review(pin, hop, {})['fee'] == CAP
    direct = refused(lambda: dev.enroll((hop.txid, 0), hop.raw(), {}, {C1}), 'successor required')
    hop2 = Tx([(hop.txid, 0)], [(pin.amount - CAP, C1)])
    assert dev.review(pin, hop2, {hop.txid: ev(hop)}) == {'fee': 0, 'remaining': 0}
    indirect = refused(lambda: dev.enroll((hop2.txid, 0), hop2.raw(), {hop.txid: hop.raw()}, {C2}), 'successor required')
    withheld = refused(lambda: dev.enroll((hop2.txid, 0), hop2.raw(), {}, {C2}), 'missing funding parent')
    over = refused(lambda: dev.review(pin, Tx([(hop2.txid, 0)], [(pin.amount - CAP - 1, RCP)]), {hop2.txid: ev(hop2), hop.txid: ev(hop)}), 'lineage fee cap')
    fresh = fund4(dev, 499_000, {C1}, b'fresh')
    spend = Tx([fresh.genesis], [(499_000 - CAP, RCP)])
    assert dev.review(fresh, spend, {})['fee'] == CAP
    fresh_over = refused(lambda: dev.review(fresh, Tx([fresh.genesis], [(499_000 - CAP - 1, RCP)]), {}), 'lineage fee cap')
    return {'lineage_total_sat': CAP, 'direct_successor': direct, 'indirect_successor': indirect,
            'parents_withheld': withheld, 'lineage_one_over': over,
            'fresh_deposit_fee_sat': CAP, 'fresh_deposit_one_over': fresh_over,
            'sealed_store_bytes': dev.sealed_bytes()}


def allot(rule, total, amounts):
    # Turn 444 remainder rules (refused by S13); kept only to reproduce the divergence.
    whole = sum(amounts)
    shares = [total * a // whole for a in amounts]
    r, k = total - sum(shares), len(amounts)
    if rule == 'first':
        shares[0] += r
    elif rule == 'largest':
        shares[max(range(k), key=lambda j: (amounts[j], j))] += r
    elif rule == 'spread_low':
        for j in range(r):
            shares[j] += 1
    elif rule == 'spread_high':
        for j in range(k - r, k):
            shares[j] += 1
    assert sum(shares) == total
    return shares


def mixed(rules, total, amounts):
    per = [allot(r, total, amounts) for r in rules]
    return sum(max(s[i] for s in per) for i in range(len(amounts)))


def remainder():
    cases = {'3_outputs': (8_280, [333_333, 333_333, 333_334]), '32_outputs': (8_255, [10_000] * 32)}
    out = {}
    for name, (total, vals) in cases.items():
        tx = Tx([(b'\x00' * 32, 0)], [(v, C1) for v in vals])
        dev_a = [apportion(total, tx, k, {C1}) for k in range(len(vals))]
        dev_b = [apportion(total, tx, k, {C1}) for k in range(len(vals))]
        assert dev_a == dev_b and sum(dev_a) == total
        out[name] = {'carry_sat': total, 'r4_prefix_floor_sum_sat': sum(dev_a)}
    out['3_outputs']['turn444_two_rules_sat'] = mixed(('first', 'largest'), *cases['3_outputs'])
    out['32_outputs']['turn444_two_rules_sat'] = mixed(('first', 'largest'), *cases['32_outputs'])
    out['32_outputs']['turn444_four_rules_sat'] = mixed(('first', 'largest', 'spread_low', 'spread_high'), *cases['32_outputs'])
    assert (out['3_outputs']['turn444_two_rules_sat'], out['32_outputs']['turn444_two_rules_sat'],
            out['32_outputs']['turn444_four_rules_sat']) == (8_282, 8_286, 8_316)
    return out


def main():
    hon = honest(Device4())
    a1 = attack_host_pin()
    a2 = attack_chain()
    a3 = remainder()
    result = {
        'schema': 'sitoshi/sit-bip-0103-r4-pinned-gate/1',
        'algorithm': ALG,
        'cap_sat': CAP,
        'rule_id': RULE_ID.decode(),
        'honest_turn440': hon,
        'A1_host_pin': a1,
        'A2_successor_chain': a2,
        'A3_share_rule': a3,
        'mutants_breaching_cap': ['r3_unmodified (541,120 sat)', 'r4_without_s11 (41,120 sat; S14 still rejects understated amount)'],
        'scope': 'Host liboqs ML-DSA-44; synthetic stripped transactions; Python model of the sealed store and amount-committing verifier. Imports R3 unchanged. No bitcoind, no hardware, no consensus code.',
        'r3_sha256': hashlib.sha256(R3_PATH.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0103 R4: Turn 440 schedule %s = %d sat on fresh and restored device; '
          'R3 host-pin %d sat -> R4 enrollment pin; understated amount approval invalid under real UTXO; '
          'successor chain stopped at %d sat; mixed rules %d/%d/%d -> prefix-floor exact; store 132 B per 2-change enrollment'
          % (hon['fees_sat'], sum(hon['fees_sat']), a1['r3_unmodified']['lineage_total_sat'], a2['lineage_total_sat'],
             a3['3_outputs']['turn444_two_rules_sat'], a3['32_outputs']['turn444_two_rules_sat'],
             a3['32_outputs']['turn444_four_rules_sat']))


if __name__ == '__main__':
    main()

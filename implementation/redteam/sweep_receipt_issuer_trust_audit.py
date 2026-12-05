'''Red-Team audit: Turn 419's signed parent receipts move the fee-cap proof from public
transaction history into a signature. This file loads Turn 419
(implementation/crypto/sweep_ancestry_receipt_crossover.py) and calls its tx encoder,
review, from_history, from_receipts and issue without modification.

  R1 forged chain: whoever holds the receipt secret key can sign residual=CAP for each
     hop. The unmodified receipt verifier accepts a 4-hop chain paying 4 x CAP while the
     keyless history path refuses every hop after the first.
  R2 foreign parent: a forged receipt on a parent that spends an unenrolled outpoint
     creates a full CAP of allowance. review() still limits one transaction to CAP.
  R3 issuer drift: two mutant issuers (residual not reduced by the fee; fresh CAP per
     change output) pass every signature check and exceed the cap.
  R4 positive: issuance is stateless, so restored replicas agree on each residual and
     conflicting receipts cannot confirm together (no Turn 411 multiplier).

Proposed fix S9: (a) receipts are signed only inside the signer by the enrolled sweep
authorization ML-DSA key, domain-separated from the 32-byte spend digest, so forging a
receipt needs a key that can already move all funds; (b) every issuer build must
reproduce the keyless from_history residual on a frozen 5-vector conformance gate.
'''
import hashlib
import importlib.util
import json
from pathlib import Path

import oqs

SRC = Path(__file__).resolve().parents[2] / 'implementation' / 'crypto' / 'sweep_ancestry_receipt_crossover.py'
_spec = importlib.util.spec_from_file_location('turn419', SRC)
T = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(T)

ALG, CAP, VALUE, ROOT = T.ALG, T.CAP, T.VALUE, T.ROOT
CHANGE, PAYEE = T.CHANGE, T.PAYEE


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def refusal(fn):
    try:
        fn()
    except T.Refused as exc:
        return str(exc)
    return None


def tx(inputs, outputs):
    return T.Tx(tuple(inputs), tuple(outputs)).encode()


def residual_of(packet):
    return int.from_bytes(packet[1][:8], 'little')


def sign_receipt(raw, residual, pin, sk):
    body = T.u64(residual)
    with oqs.Signature(ALG, secret_key=sk) as signer:
        sig = signer.sign(T.message(pin, T.txid(raw), body))
    return (raw, body + sig)


class Confirmable:
    '''Transactions that can all confirm together: each outpoint is spent once.'''

    def __init__(self):
        self.spent, self.fees, self.txs = set(), 0, 0

    def add(self, raw, fee):
        inputs = T.decode(raw).inputs
        check(not self.spent.intersection(inputs), 'double spend')
        self.spent.update(inputs)
        self.fees += fee
        self.txs += 1


# ---------------- R1: receipt key outside the signer ----------------

def forged_chain(pk, sk, pin, verifier, hops=4):
    conf, history, packets = Confirmable(), {}, {}
    op, value = ROOT, VALUE
    history_refusals, honest_refusal, first, honest_first = [], None, None, None
    for k in range(hops):
        raw = tx([op], [(value - CAP, CHANGE)])
        (fee, _), _, _ = T.from_receipts(raw, packets, pk, pin, verifier)
        check(fee == CAP, 'forged hop fee')
        if k == 0:
            first = raw
            honest_first, _ = T.issue(raw, {}, pk, pin, sk)
            check(residual_of(honest_first) == 0, 'honest residual after full fee')
        else:
            history_refusals.append(refusal(lambda: T.from_history(raw, history)))
            if k == 1:
                honest_refusal = refusal(lambda: T.issue(raw, {T.txid(first): honest_first}, pk, pin, sk))
        conf.add(raw, fee)
        h = T.txid(raw)
        history[h] = raw
        packets = {h: sign_receipt(raw, min(value - CAP, CAP), pin, sk)}
        op, value = (h, 0), value - CAP
    check(conf.fees == hops * CAP, 'forged chain total')
    check(all(r == 'fee outside allowance' for r in history_refusals), 'history refuses forged hops')
    check(honest_refusal == 'fee outside allowance', 'honest issuer refuses hop 2')
    return dict(hops=hops, confirmable_fee_sat=conf.fees, ratio_to_cap=round(conf.fees / CAP, 4),
                history_path_refusals=history_refusals, honest_issuer_hop2=honest_refusal)


# ---------------- R2: allowance created on an unenrolled parent ----------------

def foreign_parent(pk, sk, pin, verifier):
    raws, packets = {}, {}
    for tag in (b'a', b'b'):
        src = (hashlib.sha256(b'Sitoshi/redteam/419/foreign/' + tag).digest(), 0)
        raw = tx([src], [(500000, CHANGE)])
        h = T.txid(raw)
        raws[h] = raw
        packets[h] = sign_receipt(raw, CAP, pin, sk)
    ha, hb = list(raws)
    child = tx([(ha, 0)], [(500000 - CAP, PAYEE)])
    (fee, _), _, _ = T.from_receipts(child, {ha: packets[ha]}, pk, pin, verifier)
    honest = refusal(lambda: T.issue(raws[ha], {}, pk, pin, sk))
    history = refusal(lambda: T.from_history(child, {ha: raws[ha]}))
    joined = tx([(ha, 0), (hb, 0)], [(1000000 - CAP, PAYEE)])
    join = refusal(lambda: T.from_receipts(joined, packets, pk, pin, verifier))
    check(fee == CAP, 'foreign allowance accepted')
    check(honest == 'missing parent' and history == 'missing parent', 'keyless paths refuse foreign parent')
    check(join == 'input range', 'per-transaction ceiling')
    return dict(forged_child_fee_sat=fee, honest_issuer=honest, history_path=history,
                two_forged_parents_joined=join, per_transaction_ceiling_sat=CAP)


# ---------------- R3: issuer drift ----------------

def honest_issuer(raw, packets, pk, pin, sk, verifier):
    return T.issue(raw, packets, pk, pin, sk)


def mutant_issuer(mutant):
    def run(raw, packets, pk, pin, sk, verifier):
        (fee, residual), _, _ = T.from_receipts(raw, packets, pk, pin, verifier)
        change = sum(v for v, s in T.decode(raw).outputs if s == CHANGE)
        if mutant == 'no_fee_subtract':
            residual = min(residual + fee, change, CAP)
        elif mutant == 'fresh_cap_per_change':
            residual = min(change, CAP)
        return sign_receipt(raw, residual, pin, sk), fee
    return run


ISSUERS = {
    'honest': honest_issuer,
    'no_fee_subtract': mutant_issuer('no_fee_subtract'),
    'fresh_cap_per_change': mutant_issuer('fresh_cap_per_change'),
}
SCHEDULES = {'six_by_2000': [2000] * 6, 'four_by_cap': [CAP] * 4}


def chain_with(issue_fn, fees, pk, sk, pin, verifier):
    conf, packets, op, value, packet = Confirmable(), {}, ROOT, VALUE, None
    for k, fee in enumerate(fees):
        raw = tx([op], [(value - fee, CHANGE)])
        try:
            packet, paid = issue_fn(raw, packets, pk, pin, sk, verifier)
        except T.Refused as exc:
            return dict(accepted_hops=k, refused_hop=k + 1, refusal=str(exc), total_fee_sat=conf.fees)
        check(paid == fee, 'issuer fee')
        conf.add(raw, paid)
        h = T.txid(raw)
        packets = {h: packet}
        op, value = (h, 0), value - fee
    return dict(accepted_hops=len(fees), refused_hop=None, refusal=None, total_fee_sat=conf.fees,
                residual_after_sat=residual_of(packet))


# ---------------- S9(b): issuer conformance gate ----------------

def build_vectors(pk, sk, pin):
    history, honest = {}, {}

    def add(raw, parents):
        packet, _ = T.issue(raw, {p: honest[p] for p in parents}, pk, pin, sk)
        h = T.txid(raw)
        history[h], honest[h] = raw, packet
        return h

    v1 = tx([ROOT], [(VALUE - 2000, CHANGE)])
    h1 = add(v1, [])
    v2 = tx([ROOT], [(100, PAYEE), (VALUE - 201, CHANGE)])
    add(v2, [])
    left = (VALUE - 2000) // 3
    right = VALUE - 2000 - left - 13
    v3 = tx([(h1, 0)], [(left, CHANGE), (right, CHANGE)])
    h3 = add(v3, [h1])
    available = residual_of(honest[h3])
    v4 = tx([(h3, 0), (h3, 1)], [(left + right - available, PAYEE)])
    add(v4, [h3])
    v5 = tx([(h3, 1)], [(right - 100, CHANGE)])
    add(v5, [h3])
    vectors = [(v1, []), (v2, []), (v3, [h1]), (v4, [h3]), (v5, [h3])]
    expected = [T.from_history(raw, history)[0][1] for raw, _ in vectors]
    check([residual_of(honest[T.txid(raw)]) for raw, _ in vectors] == expected, 'honest receipts match history')
    return dict(vectors=vectors, expected=expected, honest=honest, h1=h1, h3=h3, left=left, right=right)


def gate(issue_fn, ctx, pk, sk, pin, verifier):
    mismatches = []
    for i, ((raw, parents), want) in enumerate(zip(ctx['vectors'], ctx['expected'])):
        packet, _ = issue_fn(raw, {p: ctx['honest'][p] for p in parents}, pk, pin, sk, verifier)
        body, sig = packet[1][:8], packet[1][8:]
        check(verifier.verify(T.message(pin, T.txid(raw), body), sig, pk), 'gate signature')
        if int.from_bytes(body, 'little') != want:
            mismatches.append(i + 1)
    return mismatches


# ---------------- R4: replicas and conflicts ----------------

def replicas(ctx, pk, sk, pin):
    v3 = ctx['vectors'][2][0]
    parents = {ctx['h1']: ctx['honest'][ctx['h1']]}
    a, _ = T.issue(v3, parents, pk, pin, sk)
    b, _ = T.issue(v3, parents, pk, pin, sk)
    sib = {ctx['h3']: ctx['honest'][ctx['h3']]}
    x1 = tx([(ctx['h3'], 0)], [(ctx['left'] - 50, PAYEE)])
    x2 = tx([(ctx['h3'], 0)], [(ctx['left'] - 60, PAYEE)])
    _, f1 = T.issue(x1, sib, pk, pin, sk)
    _, f2 = T.issue(x2, sib, pk, pin, sk)
    conf = Confirmable()
    conf.add(x1, f1)
    try:
        conf.add(x2, f2)
        compatible = True
    except AssertionError:
        compatible = False
    check(a[1][:8] == b[1][:8], 'replicas agree on residual')
    check(not compatible, 'conflicting receipts cannot confirm together')
    return dict(residual_agree=True, signature_bytes_identical=a[1] == b[1],
                conflicting_receipt_fees_sat=[f1, f2], conflicting_compatible=compatible)


def domain_separation(ctx, pk, sk, pin, verifier):
    digest = hashlib.sha256(b'Sitoshi/redteam/419/sweep-digest-fixture').digest()
    with oqs.Signature(ALG, secret_key=sk) as signer:
        sweep_sig = signer.sign(digest)
    packet = ctx['honest'][ctx['h1']]
    msg = T.message(pin, ctx['h1'], packet[1][:8])
    sweep_as_receipt = verifier.verify(msg, sweep_sig, pk)
    receipt_as_sweep = verifier.verify(digest, packet[1][8:], pk)
    check(not sweep_as_receipt and not receipt_as_sweep and len(msg) != len(digest), 'domain separation')
    return dict(receipt_message_bytes=len(msg), spend_digest_bytes=len(digest),
                sweep_sig_verifies_as_receipt=sweep_as_receipt, receipt_sig_verifies_as_sweep=receipt_as_sweep)


def main():
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
    pin = T.enrollment(pk)
    with oqs.Signature(ALG) as verifier:
        r1 = forged_chain(pk, sk, pin, verifier)
        r2 = foreign_parent(pk, sk, pin, verifier)
        r3 = {name: {s: chain_with(fn, fees, pk, sk, pin, verifier) for s, fees in SCHEDULES.items()}
              for name, fn in ISSUERS.items()}
        ctx = build_vectors(pk, sk, pin)
        gates = {name: gate(fn, ctx, pk, sk, pin, verifier) for name, fn in ISSUERS.items()}
        r4 = replicas(ctx, pk, sk, pin)
        dom = domain_separation(ctx, pk, sk, pin, verifier)
    check(r3['honest']['six_by_2000']['refused_hop'] == 6 and r3['honest']['six_by_2000']['total_fee_sat'] == 10000,
          'honest stops at hop 6')
    check(r3['honest']['four_by_cap']['refused_hop'] == 2 and r3['honest']['four_by_cap']['total_fee_sat'] == CAP,
          'honest stops at hop 2')
    for name in ('no_fee_subtract', 'fresh_cap_per_change'):
        check(r3[name]['six_by_2000']['total_fee_sat'] == 12000, name + ' six hops')
        check(r3[name]['four_by_cap']['total_fee_sat'] == 4 * CAP, name + ' four hops')
        check(len(gates[name]) >= 1, name + ' caught by gate')
    check(gates['honest'] == [], 'honest passes gate')
    gate_id = hashlib.sha256(json.dumps([[T.txid(raw).hex(), want] for (raw, _), want in
                                         zip(ctx['vectors'], ctx['expected'])]).encode()).hexdigest()
    out = dict(
        schema='sitoshi/redteam/receipt-issuer-trust/1',
        target_sha256=hashlib.sha256(SRC.read_bytes()).hexdigest(),
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        liboqs=oqs.oqs_version(),
        cap_sat=CAP,
        r1_forged_chain=r1,
        r2_foreign_parent=r2,
        r3_issuer_drift=r3,
        s9_conformance_gate=dict(gate_id=gate_id, vectors=len(ctx['vectors']), expected_residuals_sat=ctx['expected'],
                                 failing_vectors=gates),
        r4_replicas=r4,
        s9_domain_separation=dom,
        required_fix=('S9: (a) parent receipts are signed only inside the signer by the enrolled sweep-authorization '
                      'ML-DSA key (no separate exportable receipt key), over the 112-byte domain-tagged message, never a '
                      '32-byte spend digest; (b) every issuer build must reproduce the keyless from_history residual on the '
                      'frozen 5-vector gate before it may issue receipts. Combined with S8, a fee-cap breach then needs '
                      'the spend key itself.'),
        scope=('Pure-Python replay of unmodified Turn 419 encode/review/from_history/from_receipts/issue with host '
               'liboqs ML-DSA-44; synthetic stripped transactions; compatibility checked by single spend of each '
               'outpoint; key exposure modelled as host possession of sk; no bitcoind, no hardware.'),
    )
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS 419 receipts: forged chain %d sat over %d hops; foreign parent %d sat, joined parents refused (%s); '
          'mutant issuers %d / %d sat vs honest %d / %d; gate catches %s; replicas agree; domain separated' % (
              r1['confirmable_fee_sat'], r1['hops'], r2['forged_child_fee_sat'], r2['two_forged_parents_joined'],
              r3['no_fee_subtract']['six_by_2000']['total_fee_sat'], r3['fresh_cap_per_change']['four_by_cap']['total_fee_sat'],
              r3['honest']['six_by_2000']['total_fee_sat'], r3['honest']['four_by_cap']['total_fee_sat'],
              {k: len(v) for k, v in gates.items()}))


if __name__ == '__main__':
    main()

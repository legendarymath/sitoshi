#!/usr/bin/env python3
"""Red-Team: is a sweep's single ML-DSA-44 approval bound to the fee a signer reviews?

Targets (unmodified council fixtures):
  SIT-BIP-0102 R3  implementation/crypto/tree_opened_mldsa_sweep.py
  SIT-BIP-0103     implementation/crypto/distinct_schnorr_shared_mldsa.py
  device adapter   implementation/crypto/device_signing_receipt.py ('sign those bytes')

Threat model: the host is compromised (it holds the 0103 per-deposit Schnorr keys
and builds every request). The signer holds the ML-DSA key and enforces a fee
cap (fixture value 5,000 sat) by recomputing the consensus message from the
unsigned transaction and the prevouts (amount, script) the host supplies.

A1 amount/script lies: for every input, +1 sat, -1 sat, a swapped own-deposit
   script, and a fee-hiding lie (true fee 50,000 sat presented as 4,000 sat).
   The signer signs every one; consensus with the true prevouts must reject all.
A2 ablation: drop the prevouts from each digest; the fee-hiding lie must then
   be accepted on every input (shows the prevout commitment is load-bearing).
A3 cross-protocol: one ML-DSA key backs both a 0102 and a 0103 sweep with
   byte-identical stripped transactions; swapping signatures must fail both ways.
A4 raw-digest API: a signer that signs any 32-byte message (device receipt
   adapter contract) lets the host sign the 50,000 sat burn; consensus accepts.
A5 RBF: the old approval fails on a bump; re-approval passes under the cap and
   is refused over it.
Also reports the bytes a signer must receive to recompute each digest.
"""
import hashlib
import importlib.util
import inspect
import json
import sys
import time
from collections import Counter
from dataclasses import replace
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


S = load('rt374_s0102', 'implementation/crypto/tree_opened_mldsa_sweep.py')
D = load('rt374_s0103', 'implementation/crypto/distinct_schnorr_shared_mldsa.py')
R = load('rt374_receipt', 'implementation/crypto/device_signing_receipt.py')
import oqs  # noqa: E402

CAP = 5000
BURN_EXTRA = 49000   # honest fixture fee 1,000 -> burn fee 50,000
HIDE = 46000         # presented burn fee 4,000 <= CAP


# ---------------------------------------------------------------- 0102 signer
class Device102:
    def __init__(self, signer, pk, approved, msg_fn=None):
        self.signer, self.pk, self.approved = signer, pk, set(approved)
        self.msg_fn = msg_fn or (lambda tx, coins, recs: S.message(tx, coins, recs))

    def approve(self, tx, claimed, records):
        fee = sum(claimed[p][0] for p in tx.points) - sum(v for v, _ in tx.outputs)
        if fee < 0 or fee > CAP:
            return None, 'fee_cap'
        if any(spk not in self.approved for _, spk in tx.outputs):
            return None, 'destination'
        if any(claimed[p][1][:2] != S.PROGRAM for p in tx.points):
            return None, 'not_sweep_input'
        return self.signer.sign(self.msg_fn(tx, claimed, records)), 'signed'


class FixedMessageVerifier:
    """Ablated consensus: verify against a digest that omits prevouts."""
    def __init__(self, real, msg):
        self.real, self.msg = real, msg

    def verify(self, _msg, sig, pk):
        return self.real.verify(self.msg, sig, pk)


def noprev102(tx, _coins, records):
    layout = b''.join(S.field(r if r is not None else b'') for r in records)
    return S.tagged('spend', tx.stripped() + layout)


def outcome102(tx, coins, w, verifier):
    try:
        S.validate(tx, coins, w, verifier)
        return 'accepted'
    except S.Invalid as exc:
        return str(exc)


def burn_of(tx):
    (v0, s0), (v1, s1) = tx.outputs
    return replace(tx, outputs=((v0, s0), (v1 - BURN_EXTRA, s1)))


def audit_0102(n, base, root, pk, signer, verifier):
    kh = S.tagged('key', pk)
    idx = list(range(base, base + n))
    tx, coins = S.fixture(idx, root, kh)
    recs = S.wallet_records(root, idx, True)
    dev = Device102(signer, pk, [spk for _, spk in tx.outputs])
    sig, st = dev.approve(tx, coins, recs)
    assert st == 'signed' and outcome102(tx, coins, S.make_witness(pk, sig, recs), verifier) == 'accepted'
    burn = burn_of(tx)
    assert dev.approve(burn, coins, recs)[1] == 'fee_cap'
    tally, accepted = Counter(), 0
    for j, p in enumerate(tx.points):
        amount, spk = coins[p]
        lies = [('amount+1', tx, (amount + 1, spk)), ('amount-1', tx, (amount - 1, spk)),
                ('script_swap', tx, (amount, S.script(kh, S.wallet_node(root, 4000 + j, 0)))),
                ('fee_hiding', burn, (amount - HIDE, spk))]
        for name, target, fake in lies:
            claimed = dict(coins)
            claimed[p] = fake
            sig, st = dev.approve(target, claimed, recs)
            assert st == 'signed', (name, st)
            res = outcome102(target, coins, S.make_witness(pk, sig, recs), verifier)
            tally[name + ':' + res] += 1
            accepted += res == 'accepted'
    assert accepted == 0, tally
    assert all(k.endswith(':signature') for k in tally), tally
    # A2 ablation
    abl = Device102(signer, pk, [spk for _, spk in tx.outputs], noprev102)
    abl_ok = 0
    for j, p in enumerate(tx.points):
        claimed = dict(coins)
        claimed[p] = (coins[p][0] - HIDE, coins[p][1])
        sig, st = abl.approve(burn, claimed, recs)
        assert st == 'signed'
        res = outcome102(burn, coins, S.make_witness(pk, sig, recs),
                         FixedMessageVerifier(verifier, noprev102(burn, coins, recs)))
        abl_ok += res == 'accepted'
    assert abl_ok == n, abl_ok
    # A5 RBF
    (v0, s0), (v1, s1) = tx.outputs
    old_sig = dev.approve(tx, coins, recs)[0]
    bump = replace(tx, outputs=((v0, s0), (v1 - 3000, s1)))
    over = replace(tx, outputs=((v0, s0), (v1 - CAP - 1, s1)))
    rbf = {
        'old_approval_on_bump': outcome102(bump, coins, S.make_witness(pk, old_sig, recs), verifier),
        'reapproved_fee_4000': outcome102(bump, coins, S.make_witness(pk, dev.approve(bump, coins, recs)[0], recs), verifier),
        'over_cap_fee_6001': dev.approve(over, coins, recs)[1],
    }
    assert rbf == {'old_approval_on_bump': 'signature', 'reapproved_fee_4000': 'accepted', 'over_cap_fee_6001': 'fee_cap'}, rbf
    return {'inputs': n, 'opening_records': sum(r is not None for r in recs), 'mutants': sum(tally.values()),
            'accepted': 0, 'rejections': dict(sorted(tally.items())), 'truthful_burn': 'fee_cap',
            'ablation_fee_hiding_accepted': '%d/%d' % (abl_ok, n), 'rbf': rbf}, (tx, coins, recs, burn)


# ---------------------------------------------------------------- 0103 signer
class Device103:
    def __init__(self, signer, pk, approved):
        self.signer, self.pk, self.approved = signer, pk, set(approved)

    def approve(self, claimed_tx):
        fee = sum(c.value for c in claimed_tx.inputs) - sum(v for v, _ in claimed_tx.outputs)
        if fee < 0 or fee > CAP:
            return None, 'fee_cap'
        if any(spk not in self.approved for _, spk in claimed_tx.outputs):
            return None, 'destination'
        return self.signer.sign(D.root(claimed_tx, D.h(self.pk))), 'signed'


def with_pq(rows, sig):
    return (tuple(rows[0][:3]) + (sig,),) + tuple(rows[1:])


def coin_set(tx, j, **kw):
    ins = list(tx.inputs)
    ins[j] = replace(ins[j], **kw)
    return replace(tx, inputs=tuple(ins))


def audit_0103(tx102, pk, signer, verifier):
    n = len(tx102.points)
    secrets = [1 + D.integer(D.h(b'rt374 test-only secp key' + D.u32(i))) % (D.N - 1) for i in range(n)]
    xonly = [D.be(D.mul(s)[0]) for s in secrets]
    coins = tuple(D.Coin(p, 100000, D.program(x, D.h(pk))) for p, x in zip(tx102.points, xonly))
    tx = D.Tx(coins, tx102.outputs)
    assert D.stripped(tx) == tx102.stripped(), 'cross-protocol fixture must share stripped bytes'
    rows = D.signed_rows(tx, secrets, pk, signer, True)
    assert D.check(tx, rows, verifier) == 'ok'
    dev = Device103(signer, pk, [spk for _, spk in tx.outputs])
    sig, st = dev.approve(tx)
    assert st == 'signed' and D.check(tx, with_pq(rows, sig), verifier) == 'ok'
    burn = replace(tx, outputs=burn_of(tx102).outputs)
    assert dev.approve(burn)[1] == 'fee_cap'
    burn_rows = D.signed_rows(burn, secrets, pk, signer, True)  # host signs Schnorr rows
    tally, accepted = Counter(), 0
    for j, c in enumerate(tx.inputs):
        lies = [('amount+1', tx, rows, coin_set(tx, j, value=c.value + 1)),
                ('amount-1', tx, rows, coin_set(tx, j, value=c.value - 1)),
                ('script_swap', tx, rows, coin_set(tx, j, script=D.program(xonly[(j + 1) % n], D.h(pk)))),
                ('fee_hiding', burn, burn_rows, coin_set(burn, j, value=c.value - HIDE))]
        for name, target, base_rows, claimed in lies:
            sig, st = dev.approve(claimed)
            assert st == 'signed', (name, st)
            res = D.check(target, with_pq(base_rows, sig), verifier)
            tally[name + ':' + res] += 1
            accepted += res == 'ok'
    assert accepted == 0, tally
    assert all(k.endswith(':pq') for k in tally), tally
    # A2 ablation: root without h(spent amounts+scripts)
    orig = D.root

    def root_noprev(t, pq_hash):
        return D.tag(D.DOMAIN + 'Transaction', D.NETWORK + D.ALGORITHM + pq_hash + D.h(D.stripped(t)))

    D.root = root_noprev
    try:
        abl_rows = D.signed_rows(burn, secrets, pk, signer, True)
        abl_ok = 0
        for j, c in enumerate(tx.inputs):
            sig, st = dev.approve(coin_set(burn, j, value=c.value - HIDE))
            assert st == 'signed'
            abl_ok += D.check(burn, with_pq(abl_rows, sig), verifier) == 'ok'
    finally:
        D.root = orig
    assert abl_ok == n, abl_ok
    return {'inputs': n, 'mutants': sum(tally.values()), 'accepted': 0, 'rejections': dict(sorted(tally.items())),
            'truthful_burn': 'fee_cap', 'ablation_fee_hiding_accepted': '%d/%d' % (abl_ok, n)}, (tx, rows, burn, burn_rows)


# ------------------------------------------------------- cross-protocol / raw
def receipt_prefix(pk):
    fields = [R.FORMAT.encode(), b'ML-DSA-44', bytes(32), pk, (0).to_bytes(4, 'big')]
    return b''.join(len(x).to_bytes(4, 'big') + x for x in fields)[:64]


def main():
    t0 = time.time()
    src = (ROOT / 'implementation/crypto/device_signing_receipt.py').read_text()
    assert 'Sign those bytes' in src and R.FORMAT == 'sitoshi-device-signing-v1'
    assert R.ALGORITHMS['ML-DSA-44'][:2] == (S.PK_BYTES, S.SIG_BYTES)
    root = hashlib.sha256(b'rt374 sweep signer digest binding root').digest()
    with oqs.Signature(S.ALG) as signer, oqs.Signature(S.ALG) as verifier:
        pk = signer.generate_keypair()
        r8, (tx8, coins8, recs8, burn8) = audit_0102(8, 8, root, pk, signer, verifier)
        r16, _ = audit_0102(16, 32, root, pk, signer, verifier)
        r103, (tx103, rows103, burn103, burn_rows103) = audit_0103(tx8, pk, signer, verifier)
        # A3 cross-protocol with identical stripped bytes and one key
        m102 = S.message(tx8, coins8, recs8)
        m103 = D.root(tx103, D.h(pk))
        assert m102 != m103
        sig102 = signer.sign(m102)
        swap_into_0103 = D.check(tx103, with_pq(rows103, sig102), verifier)
        swap_into_0102 = outcome102(tx8, coins8, S.make_witness(pk, rows103[0][3], recs8), verifier)
        assert (swap_into_0103, swap_into_0102) == ('pq', 'signature')
        prefixes = {'0102/spend': S.tag_prefix('spend'),
                    '0103/Transaction': D.h((D.DOMAIN + 'Transaction').encode()) * 2,
                    '0103/Input': D.h((D.DOMAIN + 'Input').encode()) * 2,
                    'device-receipt': receipt_prefix(pk)}
        assert len(set(prefixes.values())) == 4
        # A4 raw 32-byte adapter (device_signing_receipt 'sign' contract)
        def raw_adapter(request):
            msg = bytes.fromhex(request['message'])
            assert len(msg) == 32
            return {'signature': signer.sign(msg).hex()}
        dev102 = Device102(signer, pk, [spk for _, spk in tx8.outputs])
        dev103 = Device103(signer, pk, [spk for _, spk in tx8.outputs])
        raw102 = bytes.fromhex(raw_adapter({'message': S.message(burn8, coins8, recs8).hex()})['signature'])
        raw103 = bytes.fromhex(raw_adapter({'message': D.root(burn103, D.h(pk)).hex()})['signature'])
        raw = {'burn_fee_sat': 1000 + BURN_EXTRA, 'cap_sat': CAP,
               '0102_consensus': outcome102(burn8, coins8, S.make_witness(pk, raw102, recs8), verifier),
               '0103_consensus': D.check(burn103, with_pq(burn_rows103, raw103), verifier),
               '0102_policy_signer': dev102.approve(burn8, coins8, recs8)[1],
               '0103_policy_signer': dev103.approve(burn103)[1]}
        assert raw == {'burn_fee_sat': 50000, 'cap_sat': CAP, '0102_consensus': 'accepted', '0103_consensus': 'ok',
                       '0102_policy_signer': 'fee_cap', '0103_policy_signer': 'fee_cap'}, raw
    # signer transport bytes needed to recompute each digest
    transport = []
    kh0 = S.tagged('key', b'\x00' * S.PK_BYTES)
    for n in (1, 2, 8, 16, 32):
        idx = list(range(64, 64 + n))
        tx, coins = S.fixture(idx, root, kh0)
        prev = sum(len(S.coin_bytes(coins[p])) for p in tx.points)
        lay = lambda recs: sum(len(S.field(r if r is not None else b'')) for r in recs)
        transport.append({'inputs': n, 'stripped_B': len(tx.stripped()), 'prevouts_B': prev,
                          '0102_tree_B': len(tx.stripped()) + prev + lay(S.wallet_records(root, idx, True)),
                          '0102_singleton_B': len(tx.stripped()) + prev + lay(S.wallet_records(root, idx, False)),
                          '0103_B': len(tx.stripped()) + prev})
    chain_tag = {'0102_spend_digest_has_network_tag': 'NETWORK' in inspect.getsource(S.message),
                 '0103_transaction_digest_has_network_tag': 'NETWORK' in inspect.getsource(D.root)}
    report = {
        'schema': 'sitoshi-redteam-sweep-signer-digest-binding/1',
        'targets': ['SIT-BIP-0102 R3', 'SIT-BIP-0103'],
        'fee_cap_sat_fixture': CAP,
        'a1_a2_a5_0102': [r8, r16],
        'a1_a2_0103': r103,
        'a3_cross_protocol': {'shared_ml_dsa_key': True, 'identical_stripped_bytes': True,
                              'sig0102_in_0103': swap_into_0103, 'sig0103_in_0102': swap_into_0102,
                              'distinct_64B_preimage_prefixes': sorted(prefixes)},
        'a4_raw_digest_adapter': raw,
        'signer_transport_bytes': transport,
        'observation_chain_split': chain_tag,
        'proposed_signer_rule_S_R1': 'A signer holding a key enrolled for 0102/0103 deposits MUST compute the ML-DSA message itself from the unsigned tx, every prevout (amount, script) and, for 0102, the opening layout; it MUST refuse raw 32-byte sign requests for that key. Device-receipt trials must use a key never enrolled for funds.',
        'consensus_change': False,
        'scope': 'Unmodified council fixtures, liboqs ML-DSA-44, Python BIP340; host model only, no device run.',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    blob = json.dumps(report, indent=1, sort_keys=True)
    (ROOT / 'implementation/redteam/sweep_signer_digest_binding_audit.json').write_text(blob + '\n')
    print(blob)
    total = r8['mutants'] + r16['mutants'] + r103['mutants']
    print('PASS sweep signer digest binding: %d host lies (0102 n=8 %d, n=16 %d; 0103 n=8 %d) all rejected; '
          'ablated digests accept fee hiding %s / %s / %s; cross-protocol swap rejected (%s, %s); '
          'raw 32-byte adapter signs a %d sat burn past the %d sat cap (0102 %s, 0103 %s); report_sha256=%s'
          % (total, r8['mutants'], r16['mutants'], r103['mutants'], r8['ablation_fee_hiding_accepted'],
             r16['ablation_fee_hiding_accepted'], r103['ablation_fee_hiding_accepted'], swap_into_0103,
             swap_into_0102, raw['burn_fee_sat'], CAP, raw['0102_consensus'], raw['0103_consensus'],
             hashlib.sha256(blob.encode()).hexdigest()))


if __name__ == '__main__':
    main()

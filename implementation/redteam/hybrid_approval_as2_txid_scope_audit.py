'''Red-Team: Turn 795's AS-2 approval subject still hashes the txid. Its reference code
computes that txid with every scriptSig blanked, so it disagrees with Bitcoin Core on any
payment with a legacy input. The rule text, using the real txid, breaks on Turn 791's keyless
high-S variant. Deleting the txid lets a SIGHASH_NONE approval match a redirected payment.

AS-2 (specs/drafts/sit_bip_hybrid_as2_message_subject.py:138) starts
SHA256(LABEL || txid || ...), taking txid from the Turn 784 helper rt.txid, whose serializer
writes an empty scriptSig for every input. AS-2's own validity check admits only Taproot
prevouts, so its 15 vectors never exercise a scriptSig.

This offline audit loads AS-2 and Turn 791's legacy tooling unchanged and replays one payment
(input 0: Alice Taproot, key path or pk leaf; input 1: Bob P2PKH) over seeded keys, outpoints
and amounts. Variants:

  joint, bob_renonce, high_s, nonminimal_push   co-signer / keyless txid changes
  alice_renonce, alice_all                      approver witness changes
  redirected_copy                               invalid copy with new outputs
  none_joint, none_high_s, none_redirect        Alice signs SIGHASH_NONE or ANYONECANPAY|NONE;
                                                Bob validly re-signs a redirected payment

Rules: AS-2 reference code as shipped; AS-2 rule text with the Core txid; AS-2 with the txid
deleted; AS-2c, which replaces the txid with a scriptSig-free transaction core digest
(version, outpoints, sequences, outputs, locktime).

Wallet-approval identity only; no funds at risk; consensus, R6.20 and v0.6 are unchanged.
'''
import hashlib
import importlib.util
import json
import random
import time
from pathlib import Path

import oqs

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
AS2_REL = 'specs/drafts/sit_bip_hybrid_as2_message_subject.py'
R791_REL = 'implementation/redteam/hybrid_approval_legacy_txid_malleation_audit.py'
VERIFY_CMD = 'python3 implementation/redteam/hybrid_approval_as2_txid_scope_audit.py'
TRIALS = 24
FEE = 20000
SEED = 799
LABEL_C = b'Sitoshi/redteam-AS-2c/core-subject/v1' + bytes([0])
RULES = ('as2_reference_code', 'as2_rule_text', 'as2_minus_txid', 'as2c_core_digest')
PAIRS = (('bob_renonce', 'joint'), ('high_s', 'joint'), ('nonminimal_push', 'joint'),
         ('alice_renonce', 'joint'), ('alice_all', 'joint'), ('redirected_copy', 'joint'),
         ('none_high_s', 'none_joint'), ('none_redirect', 'none_joint'))
MALLEATED = ('joint', 'bob_renonce', 'high_s', 'nonminimal_push')


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load(rel, name):
    path = ROOT / rel
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


M, R791_SHA = load(R791_REL, 'r791_rule')
T = M.T
N, G = T.N, T.G
AS2, AS2_SHA = load(AS2_REL, 'as2_rule')
AS2.rt = T


class TxidView:
    '''Delegates to the Turn 784 helpers; only the txid AS-2 hashes is replaced.'''

    def __init__(self, fn):
        self._fn = fn

    def __getattr__(self, name):
        return getattr(T, name)

    def txid(self, tx):
        return self._fn(tx)


def core_digest(tx):
    '''Everything the txid commits to except scriptSigs.'''
    sha = lambda b: hashlib.sha256(b).digest()
    body = (tx['version'].to_bytes(4, 'little') + len(tx['vin']).to_bytes(4, 'little')
            + sha(b''.join(t + v.to_bytes(4, 'little') for t, v, _ in tx['vin']))
            + sha(b''.join(q.to_bytes(4, 'little') for _, _, q in tx['vin']))
            + len(tx['vout']).to_bytes(4, 'little')
            + sha(b''.join(v.to_bytes(8, 'little') + T.ser_script(s) for v, s in tx['vout']))
            + tx['locktime'].to_bytes(4, 'little'))
    return T.th('Sitoshi/AS-2c/tx-core', body)


VIEWS = {'as2_reference_code': T,
         'as2_rule_text': TxidView(M.txid2),
         'as2_minus_txid': TxidView(lambda tx: '00' * 32),
         'as2c_core_digest': TxidView(lambda tx: core_digest(tx).hex())}


def subject(rule, tx, spent, own):
    AS2.rt = VIEWS[rule]
    try:
        s = AS2.as2_subject(tx, spent, own)[0]
    except ValueError:
        return None
    finally:
        AS2.rt = T
    return hashlib.sha256(LABEL_C + s).digest() if rule == 'as2c_core_digest' else s


def expected():
    def row(mall_ok, none_hs, none_redir):
        r = {'alice_renonce': True, 'alice_all': False, 'redirected_copy': False,
             'none_high_s': none_hs, 'none_redirect': none_redir}
        r.update({k: mall_ok for k in ('bob_renonce', 'high_s', 'nonminimal_push')})
        return r
    return {'as2_reference_code': row(True, True, False),
            'as2_rule_text': row(False, False, False),
            'as2_minus_txid': row(True, True, True),
            'as2c_core_digest': row(True, True, False)}


def hash160(b):
    try:
        return hashlib.new('ripemd160', hashlib.sha256(b).digest()).digest(), True
    except ValueError:
        return hashlib.sha256(hashlib.sha256(b).digest()).digest()[:20], False


def keypath(a):
    pa = T.pmul(G, a)
    ix = T.xb(pa)
    t = int.from_bytes(T.th('TapTweak', ix), 'big')
    dq = ((a if pa[1] % 2 == 0 else N - a) + t) % N
    qx, _ = T.taproot_output(ix, b'')
    require(T.xb(T.pmul(G, dq)) == qx, 'tweaked key mismatch')
    return {'kind': 'key', 'd': dq, 'pk': qx, 'spk': bytes([0x51, 0x20]) + qx, 'leaf': None, 'tail': []}


def scriptpath(a):
    ax = T.xb(T.pmul(G, a))
    script = bytes([0x20]) + ax + bytes([0xac])
    lf = T.make_leaf(script)
    require(T.check_cb(lf['spk'], script, lf['cb']), 'control block self-check')
    return {'kind': 'script', 'd': a, 'pk': ax, 'spk': lf['spk'], 'leaf': lf['hash'], 'tail': [script, lf['cb']]}


def alice_ok(tx, spent, fx):
    s = tx['wit'][0][0]
    ht = AS2.sig_hash_type(s)
    if ht is None:
        return False
    try:
        m = AS2.sigmsg(tx, 0, spent, ht, fx['leaf'])
    except ValueError:
        return False
    return T.verify(fx['pk'], m, s[:64])


def build(fx, db, ops, amts, pay, alt, nht):
    AS2.rt = T
    pb = T.pmul(G, db)
    pub = bytes([2 + (pb[1] & 1)]) + T.xb(pb)
    h160, real160 = hash160(pub)
    b_spk = bytes([0x76, 0xa9, 0x14]) + h160 + bytes([0x88, 0xac])
    spent = [(amts[0], fx['spk']), (amts[1], b_spk)]
    base = {'version': 2, 'locktime': 0,
            'vin': [(ops[0][0], ops[0][1], 0xfffffffd), (ops[1][0], ops[1][1], 0xfffffffd)],
            'vout': [(sum(amts) - FEE, pay)], 'wit': [[], []], 'ss': [b'', b'']}
    redir = dict(base, vout=[(sum(amts) - FEE, alt)])
    leaf = fx['leaf']

    def asig(tx, ht, aux):
        m = AS2.sigmsg(tx, 0, spent, ht, leaf)
        s = T.sign(fx['d'], m, T.aux(aux))
        require(T.verify(fx['pk'], m, s), 'alice BIP340 self-check')
        return s + (bytes([ht]) if ht else b'')

    def bsign(tx, tag):
        return M.ecdsa_sign(db, M.legacy_sighash(tx, 1, b_spk), tag)

    sa, sa2, sall, sn = asig(base, 0, 1), asig(base, 0, 2), asig(base, 1, 1), asig(base, nht, 3)
    require(sa != sa2, 'alice renonce identical')
    r1, s1 = bsign(base, b'joint')
    r2, s2 = bsign(base, b'renonce')
    r3, s3 = bsign(redir, b'redirect')
    require((r1, s1) != (r2, s2), 'bob renonce identical')
    require(N - s1 > N // 2, 'high-S twin')
    ss_joint = M.script_sig(M.der(r1, s1), pub)
    ss_hs = M.script_sig(M.der(r1, N - s1), pub)

    def wit(sig):
        return [[sig] + list(fx['tail']), []]
    v = {'joint': (dict(base, wit=wit(sa), ss=[b'', ss_joint]), (r1, s1)),
         'bob_renonce': (dict(base, wit=wit(sa), ss=[b'', M.script_sig(M.der(r2, s2), pub)]), (r2, s2)),
         'high_s': (dict(base, wit=wit(sa), ss=[b'', ss_hs]), (r1, N - s1)),
         'nonminimal_push': (dict(base, wit=wit(sa), ss=[b'', M.script_sig(M.der(r1, s1), pub, True)]), (r1, s1)),
         'alice_renonce': (dict(base, wit=wit(sa2), ss=[b'', ss_joint]), (r1, s1)),
         'alice_all': (dict(base, wit=wit(sall), ss=[b'', ss_joint]), (r1, s1)),
         'redirected_copy': (dict(redir, wit=wit(sa), ss=[b'', ss_joint]), (r1, s1)),
         'none_joint': (dict(base, wit=wit(sn), ss=[b'', ss_joint]), (r1, s1)),
         'none_high_s': (dict(base, wit=wit(sn), ss=[b'', ss_hs]), (r1, N - s1)),
         'none_redirect': (dict(redir, wit=wit(sn), ss=[b'', M.script_sig(M.der(r3, s3), pub)]), (r3, s3))}
    txs, valid = {}, {}
    for k, (x, (r, s)) in v.items():
        txs[k] = x
        valid[k] = bool(alice_ok(x, spent, fx) and M.ecdsa_verify(pb, M.legacy_sighash(x, 1, b_spk), r, s))
    require(valid == {k: k != 'redirected_copy' for k in v}, 'consensus validity ' + json.dumps(valid, sort_keys=True))
    return txs, spent, real160


def run_trial(fx, db, ops, amts, pay, alt, nht):
    txs, spent, real160 = build(fx, db, ops, amts, pay, alt, nht)
    own = {0: (fx['pk'],)}
    subj = {k: {r: subject(r, x, spent, own) for r in RULES} for k, x in txs.items()}
    for r in RULES:
        for b in ('joint', 'none_joint'):
            require(subj[b][r] is not None, r + ': no subject on ' + b)
    tbl = {r: {k: subj[k][r] is not None and subj[k][r] == subj[b][r] for k, b in PAIRS} for r in RULES}
    ref_txid = {k: T.txid(txs[k]) for k in MALLEATED}
    core_txid = {k: M.txid2(txs[k]) for k in MALLEATED}
    require(len(set(ref_txid.values())) == 1, 'reference txid must ignore scriptSig')
    require(len(set(core_txid.values())) == 4, 'Core txid must take 4 values')
    require(ref_txid['joint'] != core_txid['joint'], 'reference txid equals Core txid despite a scriptSig')
    blank = dict(txs['joint'], ss=[b'', b''])
    require(T.txid(blank) == M.txid2(blank), 'helpers must agree when every scriptSig is empty')
    code_vs_text = subj['joint']['as2_reference_code'] != subj['joint']['as2_rule_text']
    require(code_vs_text, 'AS-2 code and rule text agree on the signed payment')
    return tbl, subj, txs, spent, real160, ref_txid, core_txid


def mldsa(subj):
    out, wrong, sig_len = {}, 0, 0
    with oqs.Signature('ML-DSA-44') as s, oqs.Signature('ML-DSA-44') as o:
        pk = s.generate_keypair()
        pko = o.generate_keypair()
        for r in RULES:
            sigs = {b: s.sign(subj[b][r]) for b in ('joint', 'none_joint')}
            sig_len = len(sigs['joint'])
            out[r] = {k: subj[k][r] is not None and bool(s.verify(subj[k][r], sigs[b], pk)) for k, b in PAIRS}
            wrong += sum(int(bool(s.verify(subj[b][r], sigs[b], pko))) for b in sigs)
    return out, wrong, sig_len


def main():
    t0 = time.monotonic()
    require(T.bip340_vector0(), 'BIP340 vector 0')
    rng = random.Random(SEED)
    exp = expected()
    per_kind, named, real160_all = {}, {}, True
    nht_count = {'0x02': 0, '0x82': 0}
    disagree = 0
    for kind in ('key', 'script'):
        ok = 0
        for t in range(TRIALS):
            a, db = rng.randrange(1, N), rng.randrange(1, N)
            fx = keypath(a) if kind == 'key' else scriptpath(a)
            ops = [(rng.randbytes(32), rng.randrange(4)) for _ in range(2)]
            require(ops[0] != ops[1], 'duplicate outpoint')
            amts = [rng.randrange(30000, 10 ** 9) for _ in range(2)]
            pay, alt = bytes([0x51, 0x20]) + rng.randbytes(32), bytes([0x51, 0x20]) + rng.randbytes(32)
            nht = 0x02 if t % 2 == 0 else 0x82
            nht_count['0x%02x' % nht] += 1
            tbl, subj, txs, spent, real160, ref_txid, core_txid = run_trial(fx, db, ops, amts, pay, alt, nht)
            real160_all = real160_all and real160
            disagree += 1
            require(tbl == exp, kind + ' trial ' + str(t) + ': ' + json.dumps(tbl, sort_keys=True))
            ok += 1
            if t == 0:
                approvals, wrong, sig_len = mldsa(subj)
                require(approvals == exp, kind + ' ML-DSA approvals ' + json.dumps(approvals, sort_keys=True))
                require(wrong == 0, 'wrong-key approval verified')
                require(sig_len == 2420, 'ML-DSA-44 signature bytes ' + str(sig_len))
                AS2.rt = T
                named[kind] = {'reference_code_txid': ref_txid['joint'], 'core_txids': core_txid,
                               'none_hash_type': '0x%02x' % nht,
                               'as2_detail_joint': AS2.as2_subject(txs['joint'], spent, {0: (fx['pk'],)})[1],
                               'as2_detail_none_joint': AS2.as2_subject(txs['none_joint'], spent, {0: (fx['pk'],)})[1],
                               'mldsa44_approvals': approvals, 'mldsa44_wrong_key_verifies': wrong,
                               'mldsa44_signature_bytes': sig_len}
        per_kind[kind] = {'trials': TRIALS, 'matched_expected_table': ok}
    out = {'role': 'Red-Team', 'schema': 'sitoshi/redteam-as2-txid-scope/1', 'result': 'PASS',
           'expected_equal_to_signed_payment': exp, 'trials': per_kind, 'seed': SEED,
           'none_hash_types': nht_count, 'code_vs_rule_text_disagree_on_signed_payment': disagree,
           'named_fixtures': named,
           'p2pkh_hash160': 'ripemd160' if real160_all else 'synthetic sha256d[:20] (ripemd160 unavailable)',
           'findings': [
               'F1: AS-2 reference code hashes rt.txid, which blanks every scriptSig; it is not the Core txid for '
               'any payment with a legacy input, so a wallet following the rule text and one running the reference '
               'code issue different subjects for the same signed payment.',
               'F2: AS-2 rule text (Core txid) rejects the co-signer ECDSA re-sign and the keyless high-S and '
               'non-minimal-push variants, the class Core 28 mined in Turn 791.',
               'F3: deleting the txid is not a fix: AS-2 admits SIGHASH_NONE and ANYONECANPAY|NONE approver '
               'signatures, whose BIP341 message omits outputs, so the subject then matches a valid payment Bob '
               're-signed to a different destination.'],
           'lift_condition': ('Replace the AS-2 txid with a scriptSig-free core digest (version, input count, '
                              'SHA256 of outpoints, SHA256 of sequences, output count, SHA256 of outputs, '
                              'locktime), or restrict approver hash types to ones that commit all outputs and '
                              'inputs and drop the txid; add a mixed Taproot/P2PKH vector to the AS-2 file and '
                              'replay this audit green against the revised draft.'),
           'source_sha256': {AS2_REL: AS2_SHA, R791_REL: R791_SHA,
                             'self': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
           'scope': ('Offline; Taproot key path or single pk leaf (NUMS internal key) plus one legacy P2PKH input; '
                     'approver hash types DEFAULT, ALL, NONE, ANYONECANPAY|NONE; no annex. Core acceptance of the '
                     'keyless variant class was measured live in Turn 791. Wallet-approval identity only; no funds '
                     'at risk; consensus, R6.20 and v0.6 unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 2)}
    print(json.dumps(out, indent=1, sort_keys=True))
    n = 2 * TRIALS
    print('PASS Red-Team AS-2 txid scope: ' + str(n) + ' payments x 10 variants; reference txid identical across 4 '
          + 'scriptSig variants, Core txid 4 distinct; code vs rule text disagree on ' + str(disagree) + '/' + str(n)
          + ' signed payments; rule text accepts 0/3 co-signer/keyless variants; AS-2 minus txid accepts '
          + 'none_redirect ' + str(n) + '/' + str(n) + ' (NONE ' + str(nht_count['0x02']) + ', ACP|NONE '
          + str(nht_count['0x82']) + '); AS-2c accepts 3/3 + none_high_s, rejects alice_all, redirected_copy, '
          + 'none_redirect; ML-DSA-44 2420 B, wrong-key 0; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()

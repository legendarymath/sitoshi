'''Red-Team: Turn 787's AS-1 approval subject hashes the txid, so Turn 791's legacy
txid malleation breaks it too. Deleting the txid alone opens a copied-signature gap.

AS-1 (specs/drafts/sit_bip_hybrid_as1_approval_subject.py) signs
SHA256(LABEL || txid || ...). Turn 791 showed that with a legacy P2PKH co-signer
input the txid is not fixed after signing: the co-signer can re-sign with a fresh
ECDSA nonce, and anyone can flip S or re-encode the push; a miner confirmed the
keyless high-S variant on Core 28 regtest while the approver BIP341 message stayed
byte-identical.

This offline audit loads AS-1 and the Turn 791 outpoint-scoped rule from their
files unchanged and replays seven variants of one payment (input 0: Alice
Taproot, key path or pk-leaf script path; input 1: Bob P2PKH) over seeded random
keys, outpoints and amounts:

  joint, bob_renonce, high_s, nonminimal_push      (co-signer / keyless txid changes)
  alice_renonce                                    (Alice fresh BIP340 nonce, same message)
  alice_all                                        (Alice re-signs with SIGHASH_ALL)
  redirected_copy                                  (outputs changed, Alice's signature copied;
                                                    invalid, models an unvalidated PSBT view)

Rules compared: AS-1 as drafted; AS-1 with the txid replaced by a constant; and
the Turn 791 subject (outpoint, prevout script, amount, key, hash type, BIP341
message of the unique verifying approver signature; no txid, no index).

Wallet-approval identity only; no funds at risk; consensus, R6.20 and the v0.6
fee display are unchanged. Core acceptance of these variant classes was measured
live in Turn 791; this file is offline.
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
AS1_REL = 'specs/drafts/sit_bip_hybrid_as1_approval_subject.py'
R791_REL = 'implementation/redteam/hybrid_approval_legacy_txid_malleation_audit.py'
VERIFY_CMD = 'python3 implementation/redteam/hybrid_approval_as1_legacy_txid_replay_audit.py'
TRIALS = 32
FEE = 20000
SEED = 792
VARIANTS = ('joint', 'bob_renonce', 'high_s', 'nonminimal_push', 'alice_renonce', 'alice_all', 'redirected_copy')
COSIGNER = ('bob_renonce', 'high_s', 'nonminimal_push')
RULES = ('as1', 'as1_minus_txid', 'outpoint_scoped')


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load(rel, name):
    path = ROOT / rel
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


A, AS1_SHA = load(AS1_REL, 'as1_rule')
M, R791_SHA = load(R791_REL, 'r791_rule')
T = M.T
N, G = T.N, T.G


def expected():
    f = {k: False for k in VARIANTS if k != 'joint'}
    return {'as1': dict(f),
            'as1_minus_txid': dict(f, bob_renonce=True, high_s=True, nonminimal_push=True, redirected_copy=True),
            'outpoint_scoped': dict(f, bob_renonce=True, high_s=True, nonminimal_push=True, alice_renonce=True)}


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


def build(fx, db, ops, amts, pay_spk, alt_spk):
    pb = T.pmul(G, db)
    pub = bytes([2 + (pb[1] & 1)]) + T.xb(pb)
    h160, real160 = hash160(pub)
    b_spk = bytes([0x76, 0xa9, 0x14]) + h160 + bytes([0x88, 0xac])
    spent = [(amts[0], fx['spk']), (amts[1], b_spk)]
    base = {'version': 2, 'locktime': 0,
            'vin': [(ops[0][0], ops[0][1], 0xfffffffd), (ops[1][0], ops[1][1], 0xfffffffd)],
            'vout': [(sum(amts) - FEE, pay_spk)], 'wit': [[], []], 'ss': [b'', b'']}
    leaf = fx['leaf']
    m_def = T.sighash(base, 0, spent, 0, leaf)
    m_all = T.sighash(base, 0, spent, 1, leaf)
    sa = T.sign(fx['d'], m_def, T.aux(1))
    sa2 = T.sign(fx['d'], m_def, T.aux(2))
    sall = T.sign(fx['d'], m_all, T.aux(1)) + bytes([1])
    require(sa != sa2, 'alice renonce produced identical signature')
    for s, m in ((sa, m_def), (sa2, m_def), (sall[:64], m_all)):
        require(T.verify(fx['pk'], m, s), 'alice BIP340 self-check')
    z = M.legacy_sighash(base, 1, b_spk)
    r1, s1 = M.ecdsa_sign(db, z, b'joint')
    r2, s2 = M.ecdsa_sign(db, z, b'renonce')
    require((r1, s1) != (r2, s2), 'bob renonce identical')
    require(M.ecdsa_verify(pb, z, r1, s1) and M.ecdsa_verify(pb, z, r2, s2), 'bob ECDSA self-check')
    require(M.ecdsa_verify(pb, z, r1, N - s1) and N - s1 > N // 2, 'high-S twin')
    ss_joint = M.script_sig(M.der(r1, s1), pub)
    ss = {'joint': ss_joint, 'bob_renonce': M.script_sig(M.der(r2, s2), pub),
          'high_s': M.script_sig(M.der(r1, N - s1), pub),
          'nonminimal_push': M.script_sig(M.der(r1, s1), pub, True)}

    def wit(sig):
        return [[sig] + list(fx['tail']), []]
    v = {k: dict(base, wit=wit(sa), ss=[b'', ss[k]]) for k in ss}
    v['alice_renonce'] = dict(base, wit=wit(sa2), ss=[b'', ss_joint])
    v['alice_all'] = dict(base, wit=wit(sall), ss=[b'', ss_joint])
    v['redirected_copy'] = dict(base, wit=wit(sa), ss=[b'', ss_joint], vout=[(sum(amts) - FEE, alt_spk)])
    for k, x in v.items():
        require(M.legacy_sighash(x, 1, b_spk) == z or k == 'redirected_copy', k + ': legacy sighash changed')
        if k == 'redirected_copy':
            m_r = T.sighash(x, 0, spent, 0, leaf)
            require(m_r != m_def, 'redirect must change the BIP341 message')
            require(not T.verify(fx['pk'], m_r, sa), 'copied signature must not verify on redirect')
        else:
            require(T.sighash(x, 0, spent, 0, leaf) == m_def, k + ': BIP341 message changed')
    return v, spent, real160


def dec(tx, txid_hex):
    return {'txid': txid_hex, 'vin': [{'txinwitness': [i.hex() for i in w]} for w in tx['wit']]}


def subjects(tx, spent, fx):
    own = [(0, fx['spk'], spent[0][0], (fx['pk'],))]
    return {'as1': A.as1_or_none(dec(tx, M.txid2(tx)), own),
            'as1_minus_txid': A.as1_or_none(dec(tx, '00' * 32), own),
            'outpoint_scoped': M.outpoint_scoped(tx, spent, M.own_parts(tx, spent, {0: fx['pk']}))}


def table(v, spent, fx):
    subj = {k: subjects(v[k], spent, fx) for k in VARIANTS}
    for r in RULES:
        require(subj['joint'][r] is not None, r + ': no subject on the signed payment')
    tbl = {r: {k: subj[k][r] is not None and subj[k][r] == subj['joint'][r] for k in VARIANTS if k != 'joint'}
           for r in RULES}
    return tbl, subj


def vsize(x):
    return (3 * len(M.ser2(x, False)) + len(M.ser2(x, True)) + 3) // 4


def identities(v):
    txid = {k: M.txid2(x) for k, x in v.items()}
    wtxid = {k: M.wtxid2(x) for k, x in v.items()}
    require(len({txid[k] for k in ('joint',) + COSIGNER}) == 4, 'co-signer variants must give 4 txids')
    require(txid['alice_renonce'] == txid['joint'] == txid['alice_all'], 'alice witness changes keep the txid')
    require(txid['redirected_copy'] not in {txid[k] for k in VARIANTS if k != 'redirected_copy'}, 'redirect txid')
    require(len(set(wtxid.values())) == 7, 'seven distinct wtxids')
    return txid, wtxid


def mldsa(subj):
    out, wrong, sig_len = {}, 0, 0
    with oqs.Signature('ML-DSA-44') as s, oqs.Signature('ML-DSA-44') as o:
        pk = s.generate_keypair()
        pko = o.generate_keypair()
        for r in RULES:
            sig = s.sign(subj['joint'][r])
            sig_len = len(sig)
            out[r] = {k: subj[k][r] is not None and bool(s.verify(subj[k][r], sig, pk))
                      for k in VARIANTS if k != 'joint'}
            wrong += int(bool(s.verify(subj['joint'][r], sig, pko)))
    return out, wrong, sig_len


def main():
    t0 = time.monotonic()
    T.bip340_vector0()
    rng = random.Random(SEED)
    exp = expected()
    per_kind, named, real160_all = {}, {}, True
    for kind in ('key', 'script'):
        ok = 0
        for t in range(TRIALS):
            a, db = rng.randrange(1, N), rng.randrange(1, N)
            fx = keypath(a) if kind == 'key' else scriptpath(a)
            ops = [(rng.randbytes(32), rng.randrange(4)) for _ in range(2)]
            require(ops[0] != ops[1], 'duplicate outpoint')
            amts = [rng.randrange(30000, 10 ** 9) for _ in range(2)]
            pay, alt = bytes([0x51, 0x20]) + rng.randbytes(32), bytes([0x51, 0x20]) + rng.randbytes(32)
            v, spent, real160 = build(fx, db, ops, amts, pay, alt)
            real160_all = real160_all and real160
            txid, wtxid = identities(v)
            tbl, subj = table(v, spent, fx)
            require(tbl == exp, kind + ' trial ' + str(t) + ': ' + json.dumps(tbl, sort_keys=True))
            for k in COSIGNER:
                require(wtxid[k] != wtxid['joint'] and subj[k]['as1'] != subj['joint']['as1'],
                        'T790 paired receipt would match ' + k)
            ok += 1
            if t == 0:
                approvals, wrong, sig_len = mldsa(subj)
                require(approvals == exp, kind + ' ML-DSA approvals ' + json.dumps(approvals, sort_keys=True))
                require(wrong == 0, 'wrong-key approval verified')
                require(sig_len == 2420, 'ML-DSA-44 signature bytes ' + str(sig_len))
                as1_modes = A.as1_subject(dec(v['joint'], txid['joint']), [(0, fx['spk'], spent[0][0], (fx['pk'],))])[1]
                named[kind] = {'txid': txid, 'wtxid': wtxid, 'as1_mode': as1_modes,
                               'vsize': {k: vsize(v[k]) for k in ('joint',) + COSIGNER},
                               'mldsa44_approvals': approvals, 'mldsa44_wrong_key_verifies': wrong,
                               'mldsa44_signature_bytes': sig_len}
        per_kind[kind] = {'trials': TRIALS, 'matched_expected_table': ok}
    require(named['key']['as1_mode'] == ['key'] and named['script']['as1_mode'] == ['script_own_keys'],
            'AS-1 modes ' + str([named['key']['as1_mode'], named['script']['as1_mode']]))
    out = {'role': 'Red-Team', 'schema': 'sitoshi/redteam-as1-legacy-txid-replay/1', 'result': 'PASS',
           'expected_equal_to_signed_payment': exp, 'trials': per_kind, 'seed': SEED, 'named_fixtures': named,
           'p2pkh_hash160': 'ripemd160' if real160_all else 'synthetic sha256d[:20] (ripemd160 unavailable)',
           'finding': ('AS-1 hashes the txid. With a legacy co-signer input, a co-signer ECDSA re-sign or a keyless '
                       'high-S / non-minimal-push variant changes the txid while the approver BIP341 message and '
                       'witness stay identical, so AS-1 (and the Turn 790 paired wtxid+AS-1 receipt) fails on the '
                       'payment the approver made. Deleting the txid from AS-1 is not enough: AS-1 never checks the '
                       'approver signature against a message, so it then accepts an invalid copy with redirected '
                       'outputs.'),
           'lift_condition': ('Replace the AS-1 txid prefix and raw signature items with the Turn 791 subject: per '
                              'approver input, outpoint, prevout script, amount, approver x-only key, hash type and '
                              'the BIP341 message of the unique approver signature that verifies; no txid, no index. '
                              'Replay this file green against the revised draft.'),
           'note_alice_renonce': ('AS-1 rejects an approver fresh-nonce re-sign of the same message; the Turn 791 '
                                  'subject accepts it. Reported as a design difference, not counted as a break.'),
           'source_sha256': {AS1_REL: AS1_SHA, R791_REL: R791_SHA,
                             'self': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
           'scope': ('Offline; Taproot key path or single pk leaf (NUMS internal key) plus one legacy P2PKH input; '
                     'SIGHASH_DEFAULT/ALL; no annex. Core acceptance of these variant classes was measured live in '
                     'Turn 791. Wallet-approval identity only; no funds at risk; consensus, R6.20 and v0.6 unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 2)}
    print(json.dumps(out, indent=1, sort_keys=True))
    vk, vs = named['key']['vsize'], named['script']['vsize']
    print('PASS Red-Team AS-1 legacy txid replay: ' + str(2 * TRIALS) + ' payments x 7 variants; AS-1 accepts 0/3 '
          + 'co-signer/keyless variants (key + script path); AS-1 minus txid accepts redirected_copy; outpoint-scoped '
          + '3/3 accepted, alice_all and redirected_copy rejected; ML-DSA-44 2420 B, wrong-key 0; vsize key '
          + str(vk['joint']) + '/' + str(vk['high_s']) + ' script ' + str(vs['joint']) + '/' + str(vs['high_s'])
          + ' vB; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()

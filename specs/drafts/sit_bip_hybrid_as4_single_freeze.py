'''SIT-BIP hybrid AS-4 freeze: executable SIGHASH_SINGLE and ANYONECANPAY|SINGLE coverage.

Turn 808 (AS-4) signs S4 = SHA256(LABEL4 || S3 || u32(n_out) || SHA256(outputs)). It tested DEFAULT, ALL,
NONE, ANYONECANPAY|ALL and ANYONECANPAY|NONE, and covered SINGLE only in rule text. Under SINGLE the BIP341
message commits the approver's paired output and nothing else. A co-signer can therefore re-sign the payment
with a different second output while the approver's signature stays valid. Under ANYONECANPAY|SINGLE, other
parties can also append inputs or prepend input/output pairs without touching that signature.

Vectors per payment (approver Alice: Taproot key path or single pk leaf; co-signer Bob: P2PKH, SIGHASH_ALL):
  cosigner_renonce        Bob re-signs with a fresh nonce, changing the txid          SINGLE, ACP|SINGLE
  other_output_redirect   Bob re-signs with his output sent elsewhere                 SINGLE, ACP|SINGLE
  paired_output_redirect  Alice's paired output changed, her old signature kept       SINGLE, ACP|SINGLE
  foreign_input_appended  a third input appended, outputs unchanged                   ACP|SINGLE
  pair_prepended          an input/output pair prepended, Alice moves to index 1      ACP|SINGLE
In every valid variant the gate requires Alice's signature to be byte-identical, so each case is a change her
hash type allowed. AS-3 accepts other_output_redirect, the SINGLE form of Turn 801 F3. AS-4 rejects it.
AS-4 also rejects pair_prepended because it binds the approval to the mined outputs. A SINGLE approver who
expects others to add pairs must approve the final transaction. This file freezes AS-4 for v0.7.
Wallet-approval identity only; consensus, R6.20 and v0.6 are unchanged.
'''
import hashlib
import importlib.util
import json
import random
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AS4_REL = 'specs/drafts/sit_bip_hybrid_as4_output_subject.py'
AS3_REL = 'specs/drafts/sit_bip_hybrid_as3_outpoint_subject.py'
AS2_REL = 'specs/drafts/sit_bip_hybrid_as2_message_subject.py'
RT784_REL = 'implementation/redteam/hybrid_approval_leaf_cosigner_rewitness_audit.py'
RT791_REL = 'implementation/redteam/hybrid_approval_legacy_txid_malleation_audit.py'
RT801_REL = 'implementation/redteam/hybrid_approval_as2_txid_scope_audit.py'
VERIFY_CMD = 'python3 specs/drafts/sit_bip_hybrid_as4_single_freeze.py'
TURN808_SHA = {AS4_REL: '0033afe0edb22b9a00ee448b02069cc74c356ec42f36455fb718f4b6ff395e00',
               AS3_REL: 'd4530a30c4f472a9f971aed442ae3e9919607ef18f31b996d5ef58871da43961'}
TRIALS = 5
SEED = 809
FEE = 20000
SEQ = 0xfffffffd
HTS = (0x03, 0x83)
RULES = ('as3', 'as4', 'as2c')
BASE_VECTORS = ('cosigner_renonce', 'other_output_redirect', 'paired_output_redirect')
VECTORS = {0x03: BASE_VECTORS, 0x83: BASE_VECTORS + ('foreign_input_appended', 'pair_prepended')}
EXPECTED = {
    'cosigner_renonce': {'valid': True, 'as3': True, 'as4': True, 'as2c': True},
    'other_output_redirect': {'valid': True, 'as3': True, 'as4': False, 'as2c': False},
    'paired_output_redirect': {'valid': False, 'as3': False, 'as4': False, 'as2c': False},
    'foreign_input_appended': {'valid': True, 'as3': True, 'as4': True, 'as2c': False},
    'pair_prepended': {'valid': True, 'as3': True, 'as4': False, 'as2c': False},
}
RULE_FROZEN = ('AS-4 (frozen for v0.7). Unchanged from Turn 808: S4 = SHA256(LABEL4 || S3 || u32(n_out) || '
               'SHA256(outputs in BIP341 sha_outputs framing)). DEFAULT, ALL and ANYONECANPAY|ALL match AS-3 '
               'exactly. NONE, SINGLE and their ANYONECANPAY forms also pin every mined output, so a co-signer '
               'redirect of any output voids the approval. Inputs that other parties add under ANYONECANPAY do not '
               'void it unless the outputs change. A SINGLE approver who expects others to add input/output pairs '
               'must approve the final transaction. A SINGLE signature whose input index has no paired output is '
               'invalid under BIP341, so the wallet refuses to issue a subject for it.')


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load(rel, name):
    path = ROOT / rel
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


def trial(C, kind, rng, ht):
    as3, as4, r801 = C['as3'], C['as4'], C['r801']
    T, M = r801.T, r801.M
    N, G = T.N, T.G
    a, db = rng.randrange(1, N), rng.randrange(1, N)
    fx = r801.keypath(a) if kind == 'key' else r801.scriptpath(a)
    ops = [(rng.randbytes(32), rng.randrange(4)) for _ in range(3)]
    require(len(set(ops)) == 3, 'duplicate outpoint')
    amts = [rng.randrange(60000, 10 ** 9) for _ in range(3)]
    pay, chg, carol, alt = [bytes([0x51, 0x20]) + rng.randbytes(32) for _ in range(4)]
    pb = T.pmul(G, db)
    pub = bytes([2 + (pb[1] & 1)]) + T.xb(pb)
    b_spk = bytes([0x76, 0xa9, 0x14]) + r801.hash160(pub)[0] + bytes([0x88, 0xac])
    A, B, Cin = [(o[0], o[1], SEQ) for o in ops]
    spA, spB, spC = (amts[0], fx['spk']), (amts[1], b_spk), (amts[2], b_spk)
    half = FEE // 2
    oA, oB, oC = (amts[0] - half, pay), (amts[1] - half, chg), (amts[2] - half, carol)

    def skel(vin, vout):
        return {'version': 2, 'locktime': 0, 'vin': list(vin), 'vout': list(vout),
                'wit': [[] for _ in vin], 'ss': [b''] * len(vin)}

    def alice_sig(tx, sp, aidx):
        m = as3.as2.sigmsg(tx, aidx, sp, ht, fx['leaf'])
        return T.sign(fx['d'], m, T.aux(41)) + bytes([ht])

    def finish(tx, sp, aidx, sig, tag):
        tx['wit'][aidx] = [sig] + list(fx['tail'])
        ok_b = True
        for i in range(len(tx['vin'])):
            if i != aidx:
                h = M.legacy_sighash(tx, i, b_spk)
                r, s = M.ecdsa_sign(db, h, tag + bytes([i]))
                tx['ss'][i] = M.script_sig(M.der(r, s), pub)
                ok_b = ok_b and bool(M.ecdsa_verify(pb, h, r, s))
        ok_a = bool(T.verify(fx['pk'], as3.as2.sigmsg(tx, aidx, sp, ht, fx['leaf']), sig[:64]))
        return ok_a, ok_b

    base = skel([A, B], [oA, oB])
    sb = alice_sig(base, [spA, spB], 0)
    require(finish(base, [spA, spB], 0, sb, b'base') == (True, True), kind + ': base payment invalid')

    plan = [('cosigner_renonce', [A, B], [oA, oB], [spA, spB], 0, b'renonce', True),
            ('other_output_redirect', [A, B], [oA, (oB[0], alt)], [spA, spB], 0, b'redirect', True),
            ('paired_output_redirect', [A, B], [(oA[0], alt), oB], [spA, spB], 0, b'paired', False)]
    if ht & 0x80:
        plan += [('foreign_input_appended', [A, B, Cin], [oA, oB], [spA, spB, spC], 0, b'append', True),
                 ('pair_prepended', [Cin, A, B], [oC, oA, oB], [spC, spA, spB], 1, b'prepend', True)]
    cases = {}
    for name, vin, vout, sp, aidx, tag, valid in plan:
        tx = skel(vin, vout)
        if valid:
            sig = alice_sig(tx, sp, aidx)
            require(sig == sb, name + ': hash type 0x%02x does not leave this change unsigned' % ht)
        else:
            sig = sb
        ok = finish(tx, sp, aidx, sig, tag)
        require(ok == (valid, True), name + ': validity ' + str(ok))
        if name == 'cosigner_renonce':
            require(tx['ss'][1] != base['ss'][1], 'renonce produced the same scriptSig')
        cases[name] = (tx, sp, aidx, valid)

    own = {as3.op_bytes(A): (fx['pk'],)}

    def subjects(tx, sp, aidx):
        s3 = as3.as3_or_none(tx, sp, own)
        return {'as3': s3, 'as4': as4.as4_from(s3, tx),
                'as2c': r801.subject('as2c_core_digest', tx, sp, {aidx: (fx['pk'],)})}

    b = subjects(base, [spA, spB], 0)
    require(all(v is not None for v in b.values()), kind + ': base subject refused')
    rows, ml = {}, []
    for name, (tx, sp, aidx, valid) in cases.items():
        v = subjects(tx, sp, aidx)
        row = {r: v[r] is not None and v[r] == b[r] for r in RULES}
        row['valid'] = valid
        rows[name] = row
        ml.append((name, b['as4'], v['as4']))
    return rows, ml


def run_trials(C):
    rng = random.Random(SEED)
    counts, mcases, n = {}, [], 0
    for kind in ('key', 'script'):
        for t in range(TRIALS):
            for ht in HTS:
                rows, ml = trial(C, kind, rng, ht)
                exp = {k: EXPECTED[k] for k in VECTORS[ht]}
                require(rows == exp, '%s trial %d 0x%02x: %s' % (kind, t, ht, json.dumps(rows, sort_keys=True)))
                for k, row in rows.items():
                    c = counts.setdefault('0x%02x:%s' % (ht, k), dict({r: 0 for r in RULES}, runs=0))
                    for r in RULES:
                        c[r] += int(row[r])
                    c['runs'] += 1
                if t == 0:
                    mcases.extend(('%s:0x%02x:%s' % (kind, ht, m[0]),) + tuple(m[1:]) for m in ml)
                n += 1
    return counts, mcases, n


def mldsa(cases):
    import oqs
    out, wrong, sig_len = {}, 0, 0
    with oqs.Signature('ML-DSA-44') as s, oqs.Signature('ML-DSA-44') as o:
        pk = s.generate_keypair()
        pko = o.generate_keypair()
        for name, sb, sv in cases:
            sig = s.sign(sb)
            sig_len = len(sig)
            ok = sv is not None and bool(s.verify(sv, sig, pk))
            require(ok == EXPECTED[name.split(':')[2]]['as4'], 'ML-DSA approval ' + name)
            wrong += int(bool(s.verify(sb, sig, pko)))
            out[name] = ok
    require(wrong == 0, 'wrong-key approval verified')
    require(sig_len == 2420, 'ML-DSA-44 signature bytes ' + str(sig_len))
    return {'issued': len(out), 'approval_verifies': sum(out.values()),
            'approval_rejects': len(out) - sum(out.values()), 'wrong_key_verifies': wrong,
            'signature_bytes': sig_len}


def main():
    t0 = time.monotonic()
    as4, as4_sha = load(AS4_REL, 'as4_for_single_freeze')
    as3, as3_sha = load(AS3_REL, 'as3_for_single_freeze')
    as3.rt, rt_sha = load(RT784_REL, 'rt784_for_single_freeze')
    as3.as2, as2_sha = load(AS2_REL, 'as2_for_single_freeze')
    as3.rt791, rt791_sha = load(RT791_REL, 'rt791_for_single_freeze')
    as3.as2.rt = as3.TxidShim(as3.rt, as3.rt791.txid2)
    require(as3.rt.bip340_vector0(), 'BIP340 vector 0')
    require(0x03 in as3.as2.HASH_TYPES and 0x83 in as3.as2.HASH_TYPES, 'AS-2 sigmsg lacks SINGLE')
    r801, r801_sha = load(RT801_REL, 'rt801_for_single_freeze')
    C = {'as3': as3, 'as4': as4, 'r801': r801}
    counts, mcases, n = run_trials(C)
    ml = mldsa(mcases)
    diff_as3 = sorted(k for k in EXPECTED if EXPECTED[k]['as4'] != EXPECTED[k]['as3'])
    diff_as2c = sorted(k for k in EXPECTED if EXPECTED[k]['as4'] != EXPECTED[k]['as2c'])
    require(diff_as3 == ['other_output_redirect', 'pair_prepended'], 'AS-3 differences ' + str(diff_as3))
    require(diff_as2c == ['foreign_input_appended'], 'AS-2c differences ' + str(diff_as2c))
    redir = sum(counts['0x%02x:other_output_redirect' % h]['as3'] for h in HTS)
    redir4 = sum(counts['0x%02x:other_output_redirect' % h]['as4'] for h in HTS)
    app = counts['0x83:foreign_input_appended']
    pre = counts['0x83:pair_prepended']
    out = {'role': 'Architect', 'schema': 'sitoshi/sit-bip-hybrid-as4-single-freeze/1', 'result': 'PASS',
           'frozen_rule': RULE_FROZEN, 'freezes': 'AS-4 (Turn 808) for v0.7',
           'finding': 'AS-3 accepts a co-signer redirect of an unpaired output under SINGLE and ANYONECANPAY|SINGLE',
           'expected': EXPECTED, 'accept_counts': counts, 'hash_type_runs': n,
           'payments': 2 * TRIALS, 'as4_differs_from_as3_on': diff_as3, 'as4_differs_from_as2c_on': diff_as2c,
           'mldsa44': ml, 'seed': SEED,
           'turn808_sources_unchanged': {AS4_REL: as4_sha == TURN808_SHA[AS4_REL],
                                         AS3_REL: as3_sha == TURN808_SHA[AS3_REL]},
           'source_sha256': {AS4_REL: as4_sha, AS3_REL: as3_sha, AS2_REL: as2_sha, RT784_REL: rt_sha,
                             RT791_REL: rt791_sha, RT801_REL: r801_sha,
                             'self': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
           'scope': ('Offline; BIP340 and legacy ECDSA checked with the Turn 784/791/801 subsets; approver Taproot '
                     'key path or single pk leaf at SIGHASH_SINGLE or ANYONECANPAY|SINGLE; co-signer P2PKH inputs at '
                     'SIGHASH_ALL. Wallet-approval identity only; consensus, R6.20 and v0.6 unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 1)}
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS SIT-BIP hybrid AS-4 SINGLE freeze: ' + str(2 * TRIALS) + ' payments x 2 hash types; '
          + 'other_output_redirect AS-3 ' + str(redir) + '/' + str(n) + ', AS-4 ' + str(redir4) + '/' + str(n)
          + '; ACP|SINGLE foreign_input_appended AS-4 ' + str(app['as4']) + '/' + str(app['runs']) + ', AS-2c '
          + str(app['as2c']) + '/' + str(app['runs']) + '; pair_prepended AS-4 ' + str(pre['as4']) + '/'
          + str(pre['runs']) + '; approver signature identical in every permitted change; ML-DSA-44 '
          + str(ml['approval_verifies']) + ' verify / ' + str(ml['approval_rejects']) + ' reject, wrong-key 0/'
          + str(ml['issued']) + '; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()

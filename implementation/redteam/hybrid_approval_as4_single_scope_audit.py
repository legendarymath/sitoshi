'''Red-Team: AS-4 (Turn 808) admits SIGHASH_SINGLE approver signatures that it never tested.

AS-4 signs S4 = SHA256(LABEL4 || S3 || u32(n_out) || SHA256(outputs)) and its rule text says that
under NONE, SINGLE and their ANYONECANPAY forms it pins the mined outputs. Its scope line says
'SINGLE is covered by the rule text only'. This audit runs the SINGLE cases.

F1 ANYONECANPAY|SINGLE (0x83): any third party may append its own input and output. The approver
   signature and BIP341 message stay byte-identical and the approver's paired output is paid as
   signed, yet AS-4 rejects: anyone holding any Taproot coin can void the approval.
F2 SINGLE (0x03): a co-signer re-signs to take a fee bump from its own change output. The approver
   signature is unchanged, yet AS-4 rejects: a co-signer can void the approval.
F3 AS-3 accepts both, but under 0x83 it also accepts a keyless redirect of the approver's own change
   output, which a SINGLE signature does not cover. The key-signed data is identical across the
   benign and the theft variants, so no subject computed from it can separate them. SINGLE and
   NONE approver hash types must be refused at issuance.
F4 Lemma: under 0x00, 0x01 and 0x81 the BIP341 message already changes for every output mutation,
   so with approver hash types restricted to those three, AS-4's output field is redundant and
   AS-3, AS-4 and Turn 809's AS-2r agree on every admitted pair.

Offline; Taproot key path or single pk leaf for the approver, Taproot key path for the third party
or co-signer; no annex; fee and relay policy not modelled. Wallet-approval identity only; no funds
at risk; consensus, R6.20 and v0.6 unchanged.
'''
import hashlib
import importlib.util
import json
import random
import time
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
AS4_REL = 'specs/drafts/sit_bip_hybrid_as4_output_subject.py'
AS3_REL = 'specs/drafts/sit_bip_hybrid_as3_outpoint_subject.py'
AS2_REL = 'specs/drafts/sit_bip_hybrid_as2_message_subject.py'
RT784_REL = 'implementation/redteam/hybrid_approval_leaf_cosigner_rewitness_audit.py'
RT791_REL = 'implementation/redteam/hybrid_approval_legacy_txid_malleation_audit.py'
RT801_REL = 'implementation/redteam/hybrid_approval_as2_txid_scope_audit.py'
RT809_REL = 'implementation/redteam/hybrid_approval_as2c_anyonecanpay_audit.py'
VERIFY_CMD = 'python3 implementation/redteam/hybrid_approval_as4_single_scope_audit.py'
SEED = 811
TRIALS = 12
LEMMA_TRIALS = 6
FEE = 20000
BUMP = 1000
SEQ = 0xfffffffd
ADMIT = (0x00, 0x01, 0x81)
ALL_HT = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
OUT_FIELDS = ('out0_value', 'out0_script', 'out1_value', 'out1_script', 'add_output', 'swap_outputs')
SINGLE0 = {'out0_value', 'out0_script', 'swap_outputs'}
RULES = ('as3', 'as4', 'as2r')
PAIRS = (('acp_append', 'acp_base'), ('acp_prepend', 'acp_base'), ('acp_alice_all', 'acp_base'),
         ('acp_redirect_invalid', 'acp_base'), ('single_change_redirect', 'single_base'),
         ('single_append_pair', 'single_base'), ('cosig_fee_bump', 'cosig_base'),
         ('cosig_out0_redirect_invalid', 'cosig_base'))
ACP_KEYS = ('acp_append', 'acp_prepend', 'acp_alice_all', 'acp_redirect_invalid')
T_, F_, R_ = True, False, 'refused'
EXP = {
    'as3': {'acp_append': T_, 'acp_prepend': T_, 'acp_alice_all': F_, 'acp_redirect_invalid': F_,
            'single_change_redirect': T_, 'single_append_pair': T_, 'cosig_fee_bump': T_,
            'cosig_out0_redirect_invalid': F_},
    'as4': {'acp_append': T_, 'acp_prepend': T_, 'acp_alice_all': F_, 'acp_redirect_invalid': F_,
            'single_change_redirect': F_, 'single_append_pair': F_, 'cosig_fee_bump': F_,
            'cosig_out0_redirect_invalid': F_},
    'as2r': {'acp_append': T_, 'acp_prepend': T_, 'acp_alice_all': F_, 'acp_redirect_invalid': F_,
             'single_change_redirect': R_, 'single_append_pair': R_, 'cosig_fee_bump': R_,
             'cosig_out0_redirect_invalid': R_},
}
IDENTITY = (('acp_prepend', 'acp_base', 0x81), ('single_append_pair', 'single_base', 0x83),
            ('single_change_redirect', 'single_base', 0x83), ('cosig_fee_bump', 'cosig_base', 0x03))


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load(rel, name):
    path = ROOT / rel
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


def setup():
    srcs = {}
    a4, srcs[AS4_REL] = load(AS4_REL, 'as4_rt812')
    as3, srcs[AS3_REL] = load(AS3_REL, 'as3_rt812')
    as3.rt, srcs[RT784_REL] = load(RT784_REL, 'rt784_rt812')
    as3.as2, srcs[AS2_REL] = load(AS2_REL, 'as2_rt812')
    as3.rt791, srcs[RT791_REL] = load(RT791_REL, 'rt791_rt812')
    as3.as2.rt = as3.TxidShim(as3.rt, as3.rt791.txid2)
    require(as3.rt.bip340_vector0(), 'BIP340 vector 0')
    r801, srcs[RT801_REL] = load(RT801_REL, 'rt801_rt812')
    a4.as3, a4.r801 = as3, r801
    m809, srcs[RT809_REL] = load(RT809_REL, 'rt809_rt812')
    return a4, as3, m809, srcs


def lemma(m, rng):
    AS2 = m.AS2
    AS2.rt = m.T
    fx = m.R.keypath(rng.randrange(1, m.N))

    def tspk():
        return bytes([0x51, 0x20]) + rng.randbytes(32)
    vin = [(rng.randbytes(32), 0, SEQ)]
    spent = [(rng.randrange(10 ** 6, 10 ** 8), fx['spk'])]
    vout = [(rng.randrange(10 ** 4, 10 ** 5), tspk()), (rng.randrange(10 ** 5, 10 ** 6), tspk())]
    base = m.mk(vin, vout, [[]])
    rows = {}
    for f in OUT_FIELDS:
        o = list(vout)
        if f == 'out0_value':
            o[0] = (vout[0][0] + 1, vout[0][1])
        elif f == 'out0_script':
            o[0] = (vout[0][0], tspk())
        elif f == 'out1_value':
            o[1] = (vout[1][0] + 1, vout[1][1])
        elif f == 'out1_script':
            o[1] = (vout[1][0], tspk())
        elif f == 'add_output':
            o.append((1000, tspk()))
        elif f == 'swap_outputs':
            o = [vout[1], vout[0]]
        tx = m.mk(vin, o, [[]])
        rows[f] = {'0x%02x' % ht: AS2.sigmsg(tx, 0, spent, ht, None) != AS2.sigmsg(base, 0, spent, ht, None)
                   for ht in ALL_HT}
    return rows


def lemma_expected(f):
    return {'0x%02x' % ht: (ht in ADMIT) or (ht in (0x03, 0x83) and f in SINGLE0) for ht in ALL_HT}


def build_cosig(m, fx, cfx, opA, opC, amtA, amtC, pay, carol_out):
    inA, inC = (opA[0], opA[1], SEQ), (opC[0], opC[1], SEQ)
    sp = [(amtA, fx['spk']), (amtC, cfx['spk'])]
    tail = list(fx['tail'])
    out = [(amtA - FEE, pay), (amtC - FEE, carol_out)]
    base = m.mk([inA, inC], out, [[], []])
    s03 = m.sign_alice(fx, base, 0, sp, 0x03, 21)
    base['wit'][0] = [s03] + tail
    base['wit'][1] = [m.sign_carol(cfx, base, 1, sp, 22)]
    bump = m.mk([inA, inC], [out[0], (amtC - FEE - BUMP, carol_out)], [[s03] + tail, []])
    bump['wit'][1] = [m.sign_carol(cfx, bump, 1, sp, 23)]
    redir = m.mk([inA, inC], [(amtA - FEE, carol_out), out[1]], [[s03] + tail, []])
    redir['wit'][1] = [m.sign_carol(cfx, redir, 1, sp, 24)]
    return {'cosig_base': (base, sp, 0, 1), 'cosig_fee_bump': (bump, sp, 0, 1),
            'cosig_out0_redirect_invalid': (redir, sp, 0, 1)}


def verdicts(a4, as3, m, v, fx):
    subj = {}
    for k, (tx, sp, ai, _) in v.items():
        own_op = {as3.op_bytes(tx['vin'][ai]): (fx['pk'],)}
        s3 = as3.as3_or_none(tx, sp, own_op)
        subj[k] = {'as3': s3, 'as4': a4.as4_from(s3, tx),
                   'as2r': m.as2r_or_none(tx, sp, {ai: (fx['pk'],)})}
    tbl = {}
    for r in RULES:
        row = {}
        for k, b in PAIRS:
            sb = subj[b][r]
            row[k] = 'refused' if sb is None else (subj[k][r] is not None and subj[k][r] == sb)
        tbl[r] = row
    return subj, tbl


def mldsa(subj):
    checks = (('as4', 'single_base', 'single_append_pair', False), ('as4', 'cosig_base', 'cosig_fee_bump', False),
              ('as3', 'single_base', 'single_change_redirect', True), ('as4', 'acp_base', 'acp_prepend', True),
              ('as3', 'acp_base', 'acp_prepend', True))
    out, wrong, sig_len = {}, 0, 0
    with oqs.Signature('ML-DSA-44') as s, oqs.Signature('ML-DSA-44') as o:
        pk = s.generate_keypair()
        pko = o.generate_keypair()
        for r, b, k, want in checks:
            sb, sv = subj[b][r], subj[k][r]
            require(sb is not None, 'ML-DSA base subject missing ' + r + ':' + b)
            sig = s.sign(sb)
            sig_len = len(sig)
            ok = sv is not None and bool(s.verify(sv, sig, pk))
            require(ok == want, 'ML-DSA ' + r + ':' + k + ' verified ' + str(ok))
            wrong += int(bool(s.verify(sb, sig, pko)))
            out[r + ':' + k] = ok
    require(wrong == 0, 'wrong-key approval verified')
    require(sig_len == 2420, 'ML-DSA-44 signature bytes ' + str(sig_len))
    return {'approvals': out, 'wrong_key_verifies': wrong, 'signature_bytes': sig_len}


def main():
    t0 = time.monotonic()
    a4, as3, m, srcs = setup()
    rng = random.Random(SEED)

    rows = None
    for _ in range(LEMMA_TRIALS):
        rows = lemma(m, rng)
        for f in OUT_FIELDS:
            require(rows[f] == lemma_expected(f), 'lemma ' + f + ' ' + json.dumps(rows[f], sort_keys=True))
    hts = sorted(rows[OUT_FIELDS[0]])
    redundant = [h for h in hts if all(rows[f][h] for f in OUT_FIELDS)]
    uncovered = {h: sorted(f for f in OUT_FIELDS if not rows[f][h]) for h in hts}
    require(redundant == sorted('0x%02x' % h for h in ADMIT), 'output field redundant for ' + str(redundant))

    counts = {r: {k: 0 for k, _ in PAIRS} for r in RULES}
    trials, ml, stolen_certified, voided_bump = {}, None, 0, 0
    for kind in ('key', 'script'):
        ok = 0
        for t in range(TRIALS):
            a, c = rng.randrange(1, m.N), rng.randrange(1, m.N)
            require(a != c, 'same key')
            fx = m.R.keypath(a) if kind == 'key' else m.R.scriptpath(a)
            cfx = m.R.keypath(c)
            opA = (rng.randbytes(32), rng.randrange(4))
            opC = (rng.randbytes(32), rng.randrange(4))
            require(opA != opC, 'duplicate outpoint')
            amtA = rng.randrange(10 ** 5, 10 ** 9)
            amtC = rng.randrange(40000, 10 ** 7)
            spks = [bytes([0x51, 0x20]) + rng.randbytes(32) for _ in range(5)]
            v = m.build_acp(fx, cfx, opA, opC, amtA, amtC, spks)
            v.update(build_cosig(m, fx, cfx, opA, opC, amtA, amtC, spks[0], spks[4]))
            valid = {k: m.valid_variant(x, fx, cfx) for k, x in v.items()}
            require(valid == {k: not k.endswith('_invalid') for k in v}, 'validity ' + json.dumps(valid, sort_keys=True))
            m.AS2.rt = m.T
            for k, b, ht in IDENTITY:
                tx, sp, ai, _ = v[k]
                btx, bsp, bai, _ = v[b]
                require(tx['wit'][ai] == btx['wit'][bai], k + ': approver witness changed')
                require(m.AS2.sigmsg(tx, ai, sp, ht, fx['leaf']) == m.AS2.sigmsg(btx, bai, bsp, ht, fx['leaf']),
                        k + ': approver BIP341 message changed')
                require(m.R.M.txid2(tx) != m.R.M.txid2(btx), k + ': txid unchanged')
            subj, tbl = verdicts(a4, as3, m, v, fx)
            require(tbl == EXP, kind + ' trial ' + str(t) + ': ' + json.dumps(tbl, sort_keys=True))
            for r in RULES:
                for k, _ in PAIRS:
                    if tbl[r][k] is True:
                        counts[r][k] += 1
            stolen_certified += amtA - amtA // 2 - FEE
            voided_bump += BUMP
            if ml is None and kind == 'key':
                ml = mldsa(subj)
            ok += 1
        trials[kind] = {'trials': TRIALS, 'matched_expected_table': ok}

    admitted_equal = all(EXP['as3'][k] == EXP['as4'][k] == EXP['as2r'][k] for k in ACP_KEYS)
    require(admitted_equal, 'AS-3, AS-4 and AS-2r differ on an admitted ACP|ALL pair')
    n = 2 * TRIALS
    out = {'role': 'Red-Team', 'schema': 'sitoshi/redteam-as4-single-scope/1', 'result': 'PASS', 'seed': SEED,
           'target': 'AS-4 (Turn 808), AS-3 (Turn 803)',
           'lemma': {'trials': LEMMA_TRIALS, 'fields': list(OUT_FIELDS),
                     'output_field_redundant_for': redundant, 'output_fields_not_in_message': uncovered},
           'trials': trials, 'expected': EXP, 'accept_counts': counts, 'payments': n,
           'as3_certified_keyless_change_theft_sat_total': stolen_certified,
           'as4_voided_cosigner_fee_bump_sat_total': voided_bump,
           'admitted_hash_types_as3_eq_as4_eq_as2r': admitted_equal, 'mldsa44': ml,
           'findings': [
               'F1: under ANYONECANPAY|SINGLE a third party appends an input+output pair; approver witness and '
               'BIP341 message are byte-identical, AS-4 rejects on every trial: anyone can void the approval.',
               'F2: under SINGLE a co-signer re-signs to take a fee bump from its own change; approver signature '
               'unchanged, AS-4 rejects on every trial: a co-signer can void the approval.',
               'F3: AS-3 accepts F1 and F2 but also accepts a keyless redirect of the approver change output under '
               'ANYONECANPAY|SINGLE; key-signed data cannot separate the benign and theft variants.',
               'F4: under 0x00/0x01/0x81 the BIP341 message changes for all 6 output mutations, so with approver '
               'hash types restricted to these AS-4 adds nothing over AS-3 and both equal AS-2r.'],
           'lift_condition': ('Architect amends AS-4 (or AS-3) so the wallet refuses to issue or match an approval '
                              'when any approver signature uses a hash type outside 0x00/0x01/0x81, adds a SINGLE '
                              'and an ANYONECANPAY|SINGLE vector, and this audit plus Turns 801 and 809 replay '
                              'green against the amended draft.'),
           'source_sha256': dict(srcs, self=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()),
           'scope': ('Offline; Taproot key path or single pk leaf approver, Taproot key-path third party or '
                     'co-signer; no annex; fee and relay policy not modelled. Wallet-approval identity only; no '
                     'funds at risk; consensus, R6.20 and v0.6 unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 2)}
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS Red-Team AS-4 SINGLE scope: lemma ' + str(LEMMA_TRIALS) + 'x' + str(len(OUT_FIELDS))
          + ' output fields, redundant for ' + ','.join(redundant) + '; ' + str(n) + ' payments: AS-4 accepts '
          + '0x83 append pair ' + str(counts['as4']['single_append_pair']) + '/' + str(n) + ', 0x03 co-signer fee bump '
          + str(counts['as4']['cosig_fee_bump']) + '/' + str(n) + '; AS-3 accepts keyless 0x83 change redirect '
          + str(counts['as3']['single_change_redirect']) + '/' + str(n) + ' (' + str(stolen_certified)
          + ' sat); AS-2r refuses SINGLE; ACP|ALL AS-3 = AS-4 = AS-2r; ML-DSA-44 '
          + str(ml['signature_bytes']) + ' B, wrong-key 0; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()

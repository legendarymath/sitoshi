'''SIT-BIP hybrid AS-5: the AS-3 approval subject, issued only for approver hash types DEFAULT, ALL and ANYONECANPAY|ALL.

Turn 815 showed that no subject computed from key-signed data handles SIGHASH_SINGLE approvers correctly. Under
ANYONECANPAY|SINGLE, a third party appending its own input+output pair and a keyless redirect of the approver's
change output both leave the approver's signature and BIP341 message byte-identical. One should keep the
approval and the other should void it. AS-4 voids both; AS-3 keeps both. NONE has the same defect (Turn 801 F3,
Turn 808). The only sound rule is to refuse those hash types at issuance and at matching.

AS-5 rule: S5 = SHA256(LABEL5 || S3). S3 is the Turn 803 AS-3 subject. A wallet computes S5 only when every
approver BIP340 signature that AS-3 collects has hash type 0x00, 0x01 or 0x81. Otherwise it refuses to issue
the approval and refuses to match one. The new label stops an AS-3 approval issued under a refused hash type
from matching an AS-5 verifier. AS-4's outputs field is dropped: under the three admitted types the BIP341
message already commits every output field (Turn 815 lemma), so the field adds nothing.

Gate (all must hold):
  1. The Turn 815 lemma replays, and its output-field redundancy holds exactly at 0x00/0x01/0x81.
  2. On Turn 815's 24 seeded payments (12 key path, 12 script path), AS-3, AS-4 and AS-2r reproduce Turn
     815's table and AS-5 equals AS-2r on all 8 pairs.
  3. AS-5 = AS-3 = AS-4 on every admitted ANYONECANPAY|ALL pair.
  4. A seven-hash-type issuance sweep shows AS-3 issuing for all 7 and AS-5 for exactly 0x00, 0x01 and 0x81.
  5. ML-DSA-44 approvals over AS-5 verify where expected, and an approval over an AS-3 subject never verifies
     as AS-5.
Wallet-approval identity only; consensus, R6.20 and v0.6 unchanged.
'''
import hashlib
import importlib.util
import json
import random
import time
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
RT815_REL = 'implementation/redteam/hybrid_approval_as4_single_scope_audit.py'
VERIFY_CMD = 'python3 specs/drafts/sit_bip_hybrid_as5_admitted_hash_types.py'
LABEL5 = b'Sitoshi/AS-5/approval-subject/v1' + bytes([0])
ADMIT = (0x00, 0x01, 0x81)
ALL_HT = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
SWEEP_TRIALS = 3
SWEEP_SEED = 819
TURN815_THEFT_SAT = 6970678627
RULE = ('AS-5 (frozen for v0.7). S5 = SHA256(LABEL5 || S3), where S3 is the Turn 803 AS-3 subject (owned '
        'outpoints in byte order, each with script, amount, path and the distinct triples xonly_key || u8(hash_type) '
        '|| BIP341 message). The wallet issues and matches S5 only when every approver BIP340 signature collected '
        'for every owned input uses hash type 0x00, 0x01 or 0x81. Under NONE, SINGLE and their ANYONECANPAY '
        'forms it refuses, because a benign change by another party and a keyless theft of an unsigned output can '
        'leave identical key-signed data (Turn 815). An approver who needs one of those hash types must approve the '
        'final transaction under an admitted hash type. Inputs added under ANYONECANPAY|ALL keep the approval. '
        'The wallet finds the confirmation by the spend of its outpoints.')


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load(rel, name):
    path = ROOT / rel
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


def as5_subject(as3, tx, spent, own):
    s3, detail = as3.as3_subject(tx, spent, own)
    bad = sorted({h for d in detail for h in d['hash_types'] if h not in ADMIT})
    if bad:
        raise ValueError('approver hash type outside AS-5 scope: ' + ','.join('0x%02x' % h for h in bad))
    return hashlib.sha256(LABEL5 + s3).digest()


def as5_or_none(as3, tx, spent, own):
    try:
        return as5_subject(as3, tx, spent, own)
    except ValueError:
        return None


def replay_815(rt, a4, as3, m):
    rng = random.Random(rt.SEED)
    rows = None
    for _ in range(rt.LEMMA_TRIALS):
        rows = rt.lemma(m, rng)
        for f in rt.OUT_FIELDS:
            require(rows[f] == rt.lemma_expected(f), 'lemma ' + f + ' ' + json.dumps(rows[f], sort_keys=True))
    hts = sorted(rows[rt.OUT_FIELDS[0]])
    redundant = [h for h in hts if all(rows[f][h] for f in rt.OUT_FIELDS)]
    require(redundant == sorted('0x%02x' % h for h in ADMIT), 'output field redundant for ' + str(redundant))

    exp = dict(rt.EXP)
    exp['as5'] = dict(rt.EXP['as2r'])
    rules = tuple(rt.RULES) + ('as5',)
    counts = {r: {k: 0 for k, _ in rt.PAIRS} for r in rules}
    refused = {r: 0 for r in rules}
    trials, theft_refused, ml_subj = {}, 0, None
    for kind in ('key', 'script'):
        ok = 0
        for t in range(rt.TRIALS):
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
            v.update(rt.build_cosig(m, fx, cfx, opA, opC, amtA, amtC, spks[0], spks[4]))
            valid = {k: m.valid_variant(x, fx, cfx) for k, x in v.items()}
            require(valid == {k: not k.endswith('_invalid') for k in v}, 'validity ' + json.dumps(valid, sort_keys=True))
            m.AS2.rt = m.T
            subj = {}
            for k, (tx, sp, ai, _) in v.items():
                own_op = {as3.op_bytes(tx['vin'][ai]): (fx['pk'],)}
                s3 = as3.as3_or_none(tx, sp, own_op)
                subj[k] = {'as3': s3, 'as4': a4.as4_from(s3, tx),
                           'as2r': m.as2r_or_none(tx, sp, {ai: (fx['pk'],)}),
                           'as5': as5_or_none(as3, tx, sp, own_op)}
            tbl = {}
            for r in rules:
                row = {}
                for k, b in rt.PAIRS:
                    sb = subj[b][r]
                    row[k] = 'refused' if sb is None else (subj[k][r] is not None and subj[k][r] == sb)
                tbl[r] = row
            require(tbl == exp, kind + ' trial ' + str(t) + ': ' + json.dumps(tbl, sort_keys=True))
            for r in rules:
                for k, _ in rt.PAIRS:
                    if tbl[r][k] is True:
                        counts[r][k] += 1
                    elif tbl[r][k] == 'refused':
                        refused[r] += 1
            theft_refused += amtA - amtA // 2 - rt.FEE
            if ml_subj is None and kind == 'key':
                ml_subj = subj
            ok += 1
        trials[kind] = {'trials': rt.TRIALS, 'matched_expected_table': ok}
    admitted_equal = all(exp['as3'][k] == exp['as4'][k] == exp['as5'][k] for k in rt.ACP_KEYS)
    require(admitted_equal, 'AS-5, AS-3 and AS-4 differ on an admitted ACP|ALL pair')
    return {'lemma_redundant_for': redundant, 'trials': trials, 'accept_counts': counts,
            'refused_pair_counts': refused, 'expected_as5': exp['as5'],
            'admitted_as5_eq_as3_eq_as4': admitted_equal, 'theft_refused_sat': theft_refused,
            'payments': 2 * rt.TRIALS}, ml_subj


def sweep(m, as3):
    rng = random.Random(SWEEP_SEED)
    issued = {'as3': {'0x%02x' % h: 0 for h in ALL_HT}, 'as5': {'0x%02x' % h: 0 for h in ALL_HT}}
    runs = 0
    for kind in ('key', 'script'):
        for _ in range(SWEEP_TRIALS):
            fx = m.R.keypath(rng.randrange(1, m.N)) if kind == 'key' else m.R.scriptpath(rng.randrange(1, m.N))
            inA = (rng.randbytes(32), rng.randrange(4), 0xfffffffd)
            amtA = rng.randrange(10 ** 5, 10 ** 9)
            sA = (amtA, fx['spk'])
            out = [(amtA // 2, bytes([0x51, 0x20]) + rng.randbytes(32)),
                   (amtA - amtA // 2 - 20000, bytes([0x51, 0x20]) + rng.randbytes(32))]
            own = {as3.op_bytes(inA): (fx['pk'],)}
            for ht in ALL_HT:
                skel = m.mk([inA], out, [[]])
                s = m.sign_alice(fx, skel, 0, [sA], ht, 30 + ht)
                tx = m.mk([inA], out, [[s] + list(fx['tail'])])
                require(m.sig_ok(tx, [sA], 0, fx['pk'], fx['leaf']), kind + ' sweep 0x%02x: signature invalid' % ht)
                s3 = as3.as3_or_none(tx, [sA], own)
                s5 = as5_or_none(as3, tx, [sA], own)
                require(s3 is not None, kind + ' sweep 0x%02x: AS-3 refused' % ht)
                require((s5 is not None) == (ht in ADMIT), kind + ' sweep 0x%02x: AS-5 issuance %s' % (ht, s5 is not None))
                issued['as3']['0x%02x' % ht] += 1
                issued['as5']['0x%02x' % ht] += int(s5 is not None)
            runs += 1
    admitted_by_as5 = sorted(h for h, n in issued['as5'].items() if n == runs)
    never_by_as5 = sorted(h for h, n in issued['as5'].items() if n == 0)
    require(admitted_by_as5 == sorted('0x%02x' % h for h in ADMIT), 'AS-5 admitted ' + str(admitted_by_as5))
    require(len(admitted_by_as5) + len(never_by_as5) == len(ALL_HT), 'AS-5 issuance not all-or-nothing per type')
    return {'payments': runs, 'hash_types': len(ALL_HT), 'issued': issued,
            'as5_admits': admitted_by_as5, 'as5_refuses': never_by_as5}


def mldsa(subj):
    checks = (('acp_append', True), ('acp_prepend', True), ('acp_alice_all', False), ('acp_redirect_invalid', False))
    out = {}
    with oqs.Signature('ML-DSA-44') as s, oqs.Signature('ML-DSA-44') as o:
        pk = s.generate_keypair()
        pko = o.generate_keypair()
        base = subj['acp_base']['as5']
        require(base is not None, 'AS-5 refused the ACP|ALL base')
        sig = s.sign(base)
        require(len(sig) == 2420, 'ML-DSA-44 signature bytes ' + str(len(sig)))
        wrong = int(bool(s.verify(base, sig, pko)))
        for k, want in checks:
            sv = subj[k]['as5']
            ok = sv is not None and bool(s.verify(sv, sig, pk))
            require(ok == want, 'ML-DSA AS-5 ' + k + ' verified ' + str(ok))
            out[k] = ok
        s3sig = s.sign(subj['acp_base']['as3'])
        cross = bool(s.verify(base, s3sig, pk))
        require(not cross, 'AS-3-label approval verified as AS-5')
        refused = sorted(b for b in ('single_base', 'cosig_base') if subj[b]['as5'] is None)
        require(refused == ['cosig_base', 'single_base'], 'AS-5 issued a SINGLE approval')
    require(wrong == 0, 'wrong-key approval verified')
    return {'approvals': out, 'wrong_key_verifies': wrong, 'signature_bytes': len(sig),
            'as3_label_verifies_as_as5': cross, 'issuance_refused': refused}


def main():
    t0 = time.monotonic()
    rt, rt_sha = load(RT815_REL, 'rt815_for_as5')
    a4, as3, m, srcs = rt.setup()
    rep, ml_subj = replay_815(rt, a4, as3, m)
    sw = sweep(m, as3)
    ml = mldsa(ml_subj)
    n = rep['payments']
    c5 = rep['accept_counts']['as5']
    out = {'role': 'Architect', 'schema': 'sitoshi/sit-bip-hybrid-as5/1', 'result': 'PASS', 'rule': RULE,
           'freezes': 'AS-5 for v0.7; supersedes AS-4 (Turn 808/813) as the detached approval subject',
           'lifts': 'Turn 815 lift condition: approver hash types limited to 0x00/0x01/0x81, SINGLE and ACP|SINGLE '
                    'vectors replayed against the amended rule',
           'turn815_replay': rep, 'issuance_sweep': sw, 'mldsa44': ml,
           'theft_total_matches_turn815': rep['theft_refused_sat'] == TURN815_THEFT_SAT,
           'source_sha256': dict(srcs, **{RT815_REL: rt_sha,
                                          'self': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}),
           'limitations': ['Approvers that need NONE, SINGLE or their ANYONECANPAY forms get no detached approval; '
                           'they must approve the final transaction under 0x00/0x01/0x81.',
                           'Turn 801 and Turn 809 files are not re-executed here; their ACP/SINGLE fixtures are '
                           'replayed in-process through Turn 815 build_acp.'],
           'scope': ('Offline; BIP340 checked with the Turn 784/801 subsets; approver Taproot key path or single pk '
                     'leaf; third party or co-signer Taproot key path; no annex. Wallet-approval identity only; '
                     'consensus, R6.20 and v0.6 unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 2)}
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS SIT-BIP hybrid AS-5: lemma redundant for ' + ','.join(rep['lemma_redundant_for']) + '; '
          + str(n) + ' Turn 815 payments: AS-5 = AS-2r on 8/8 pairs, acp_append ' + str(c5['acp_append']) + '/'
          + str(n) + ', acp_prepend ' + str(c5['acp_prepend']) + '/' + str(n) + ', SINGLE pairs refused '
          + str(rep['refused_pair_counts']['as5']) + '; keyless change theft refused ' + str(rep['theft_refused_sat'])
          + ' sat (Turn 815 match ' + str(out['theft_total_matches_turn815']) + '); sweep AS-3 7/7 types, AS-5 '
          + ','.join(sw['as5_admits']) + ' only over ' + str(sw['payments']) + ' payments; ML-DSA-44 '
          + str(ml['signature_bytes']) + ' B, wrong-key 0, AS-3-label cross 0; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()

'''Red-Team lift receipt: does the Architect's AS-5 draft (Turn 823) close the Turn 819 blocker?

Turn 819 left the hybrid detached-approval veto open on one blocker: the AS-3/AS-4 drafts accepted approver
signatures with hash types 0x03/0x83. Its lift condition required the normative reference code itself to
refuse any approver hash type outside 0x00/0x01/0x81. Turn 823 froze AS-5 with that rule. This receipt loads
the AS-5 draft, the Turn 819 receipt and the Turn 815 fixtures unchanged, and checks AS-5's own as5_or_none:

  C1 Differential. On every variant, AS-5 issues exactly when the Turn 819 reference gate issues. An issued
     subject equals SHA256(LABEL5 || S3) and differs from S3.
  C2 Turn 815 corpus on fresh seed 827 (key and script path): the AS-5 pair table equals AS-2r on all 8 pairs.
     The SINGLE (0x83) and co-signer SINGLE (0x03) bases are refused on every payment.
  C3 Turn 819 two-input 0x81 vector: append keeps the approval, both splits void it.
  C4 Mixed hash types (new): the approver signs two inputs with different hash types. Full 7x7 grid on one
     key-path and one script-path payment, plus four targeted mixes on every other payment. AS-5 must issue only
     when both inputs use admitted types, so an admitted input cannot carry a SINGLE or NONE sibling through.
  C5 ML-DSA-44 approvals over AS-5 subjects (Turn 819 checks); wrong-key verifications 0.

Offline; Taproot key path or single pk leaf approver; Taproot key-path third party or co-signer; no annex; fee
and relay policy not modelled. Wallet-approval identity only; no funds at risk; consensus, R6.20 and v0.6
unchanged.
'''
import hashlib
import importlib.util
import json
import random
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RT815_REL = 'implementation/redteam/hybrid_approval_as4_single_scope_audit.py'
RT819_REL = 'implementation/redteam/hybrid_approval_admitted_hashtype_lift_receipt.py'
AS5_REL = 'specs/drafts/sit_bip_hybrid_as5_admitted_hash_types.py'
VERIFY_CMD = 'python3 implementation/redteam/hybrid_approval_as5_lift_receipt.py'
SEED = 827
TRIALS = 6
FEE = 20000
SEQ = 0xfffffffd
ALL_HT = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
TARGETED = ((0x01, 0x83), (0x81, 0x03), (0x00, 0x82), (0x81, 0x01))


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load(rel, name):
    path = ROOT / rel
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


def hx(h):
    return '0x%02x' % h


def agree(a5, rc, as3, tx, sp, own, tally):
    '''C1: AS-5 draft decision must equal the Turn 819 reference gate on the same unchanged AS-3 subject.'''
    raw = rc.as3_raw(as3, tx, sp, own)
    ref = rc.gate(raw)
    s5 = a5.as5_or_none(as3, tx, sp, own)
    require((s5 is None) == (ref is None),
            'AS-5 issuance ' + str(s5 is not None) + ' vs reference ' + str(ref is not None)
            + ' for hash types ' + ','.join(hx(h) for h in raw[1]))
    if s5 is not None:
        require(s5 == hashlib.sha256(a5.LABEL5 + ref).digest(), 'AS-5 subject is not SHA256(LABEL5 || S3)')
        require(s5 != ref, 'AS-5 subject equals the AS-3 subject')
        tally['issued'] += 1
    else:
        tally['refused'] += 1
    tally['variants'] += 1
    return s5


def mixed(a5, rc, as3, m, fx, rng, combos, tally):
    '''C4: one approver, two owned inputs, each signed under its own hash type.'''
    while True:
        inA1 = (rng.randbytes(32), rng.randrange(4), SEQ)
        inA2 = (rng.randbytes(32), rng.randrange(4), SEQ)
        if inA1[:2] != inA2[:2]:
            break
    amt1, amt2 = rng.randrange(10 ** 5, 10 ** 9), rng.randrange(10 ** 5, 10 ** 9)
    sp = [(amt1, fx['spk']), (amt2, fx['spk'])]
    tot = amt1 + amt2 - FEE
    out = [(tot // 2, bytes([0x51, 0x20]) + rng.randbytes(32)),
           (tot - tot // 2, bytes([0x51, 0x20]) + rng.randbytes(32))]
    own = {as3.op_bytes(inA1): (fx['pk'],), as3.op_bytes(inA2): (fx['pk'],)}
    tail = list(fx['tail'])
    res = {}
    for h1, h2 in combos:
        skel = m.mk([inA1, inA2], out, [[], []])
        w1 = [m.sign_alice(fx, skel, 0, sp, h1, 50 + h1)] + tail
        w2 = [m.sign_alice(fx, skel, 1, sp, h2, 51 + h2)] + tail
        tx = m.mk([inA1, inA2], out, [w1, w2])
        for i in (0, 1):
            require(m.sig_ok(tx, sp, i, fx['pk'], fx['leaf']),
                    'mixed ' + hx(h1) + '+' + hx(h2) + ' input ' + str(i) + ' signature invalid')
        s5 = agree(a5, rc, as3, tx, sp, own, tally)
        want = h1 in a5.ADMIT and h2 in a5.ADMIT
        require((s5 is not None) == want,
                'AS-5 mixed ' + hx(h1) + '+' + hx(h2) + ' issued ' + str(s5 is not None))
        res[hx(h1) + '+' + hx(h2)] = s5 is not None
    return res


def main():
    t0 = time.monotonic()
    rt, rt_sha = load(RT815_REL, 'rt815_as5_lift')
    rc, rc_sha = load(RT819_REL, 'rt819_as5_lift')
    a5, a5_sha = load(AS5_REL, 'as5_lift')
    a4, as3, m, srcs = rt.setup()
    require(tuple(a5.ADMIT) == tuple(rc.ADMIT), 'AS-5 admitted set ' + str(a5.ADMIT) + ' differs from the lift condition')
    rng = random.Random(SEED)
    exp_r = rt.EXP['as2r']
    pairs = rt.PAIRS
    tally = {'variants': 0, 'issued': 0, 'refused': 0}
    counts = {k: 0 for k, _ in pairs}
    mcounts = {k: 0 for k, _ in rc.MULTI_PAIRS}
    conform = {'single_base_0x83_refused': 0, 'cosig_base_0x03_refused': 0}
    theft_refused = 0
    grid = {}
    targeted = {hx(x) + '+' + hx(y): 0 for x, y in TARGETED}
    trials, ml = {}, None
    full = tuple((x, y) for x in ALL_HT for y in ALL_HT)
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
            v.update(rt.build_cosig(m, fx, cfx, opA, opC, amtA, amtC, spks[0], spks[4]))
            valid = {k: m.valid_variant(x, fx, cfx) for k, x in v.items()}
            require(valid == {k: not k.endswith('_invalid') for k in v}, 'validity ' + json.dumps(valid, sort_keys=True))
            s5 = {k: agree(a5, rc, as3, x[0], x[1], {as3.op_bytes(x[0]['vin'][x[2]]): (fx['pk'],)}, tally)
                  for k, x in v.items()}
            tb = rc.table(s5, pairs)
            require(tb == exp_r, kind + ' trial ' + str(t) + ' AS-5 ' + json.dumps(tb, sort_keys=True))
            for k, _ in pairs:
                if tb[k] is True:
                    counts[k] += 1
            r83, r03 = s5['single_base'] is None, s5['cosig_base'] is None
            conform['single_base_0x83_refused'] += int(r83)
            conform['cosig_base_0x03_refused'] += int(r03)
            if r83:
                theft_refused += amtA - amtA // 2 - rt.FEE

            mv, own, _, _, _ = rc.build_multi(m, as3, fx, cfx, rng, spks[0])
            for k, x in mv.items():
                require(rc.multi_valid(m, x, fx, cfx), 'multi variant invalid ' + k)
            m5 = {k: agree(a5, rc, as3, x[0], x[1], own, tally) for k, x in mv.items()}
            tm = rc.table(m5, rc.MULTI_PAIRS)
            require(tm == rc.MULTI_EXP, 'multi AS-5 ' + json.dumps(tm, sort_keys=True))
            for k, _ in rc.MULTI_PAIRS:
                if tm[k] is True:
                    mcounts[k] += 1

            if t == 0:
                grid[kind] = mixed(a5, rc, as3, m, fx, rng, full, tally)
            else:
                for key, issued in mixed(a5, rc, as3, m, fx, rng, TARGETED, tally).items():
                    targeted[key] += int(issued)
            if ml is None and kind == 'key':
                ml = rc.mldsa(s5, m5)
            ok += 1
        trials[kind] = {'trials': TRIALS, 'matched_expected_table': ok}

    n = 2 * TRIALS
    expect9 = sorted(hx(x) + '+' + hx(y) for x in a5.ADMIT for y in a5.ADMIT)
    grid_admitted = {k: sorted(cmb for cmb, iss in g.items() if iss) for k, g in grid.items()}
    for k, adm in grid_admitted.items():
        require(adm == expect9, k + ' grid admitted ' + str(adm))
    want_t = {key: (2 * (TRIALS - 1) if key == '0x81+0x01' else 0) for key in targeted}
    require(targeted == want_t, 'targeted mixes ' + json.dumps(targeted, sort_keys=True))
    drafts_conform = conform['single_base_0x83_refused'] == n and conform['cosig_base_0x03_refused'] == n
    require(drafts_conform, 'AS-5 draft issued a SINGLE approval ' + json.dumps(conform, sort_keys=True))

    out = {'role': 'Red-Team', 'schema': 'sitoshi/redteam-as5-lift-receipt/1', 'result': 'PASS', 'seed': SEED,
           'target': 'AS-5 (Turn 823) reference code, against the Turn 819 lift condition',
           'admitted_hash_types': [hx(h) for h in a5.ADMIT], 'payments': n, 'trials': trials,
           'differential_vs_turn819_gate': dict(tally, mismatches=0),
           'turn815_pairs_expected_as2r': exp_r, 'as5_accept_counts': counts,
           'draft_conformance': dict(conform, payments=n, drafts_conform=drafts_conform),
           'keyless_0x83_change_theft_refused_sat': theft_refused,
           'multi_input_0x81': {'pairs_expected': rc.MULTI_EXP, 'accept_counts': mcounts},
           'mixed_hash_types': {'full_grid_pairs_per_path': len(full),
                                'full_grid_admitted_per_path': {k: len(v) for k, v in grid_admitted.items()},
                                'full_grid_admitted_set': expect9,
                                'targeted_issued_counts': targeted,
                                'targeted_payments': 2 * (TRIALS - 1)},
           'mldsa44': ml,
           'findings': [
               'C1: the frozen AS-5 code issues exactly when the Turn 819 reference gate issues on all '
               + str(tally['variants']) + ' variants, and every issued subject is SHA256(LABEL5 || S3).',
               'C2: AS-5 = AS-2r on all 8 Turn 815 pairs over ' + str(n) + ' fresh payments; 0x83 and 0x03 bases refused '
               + str(conform['single_base_0x83_refused']) + '/' + str(n) + ' and ' + str(conform['cosig_base_0x03_refused'])
               + '/' + str(n) + '.',
               'C4: with mixed hash types AS-5 issues for 9/49 pairs per path, exactly those where both inputs use '
               '0x00/0x01/0x81; an admitted input does not carry a SINGLE or NONE sibling through.'],
           'veto_status': ('Turn 819 blocker closed for AS-5: the normative reference code refuses every approver hash '
                           'type outside 0x00/0x01/0x81. AS-3 and AS-4 stay superseded and still accept 0x03/0x83, so '
                           'they must not be cited as the approval rule.'),
           'source_sha256': dict(srcs, **{RT815_REL: rt_sha, RT819_REL: rc_sha, AS5_REL: a5_sha,
                                          'self': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}),
           'scope': ('Offline; Taproot key path or single pk leaf approver; Taproot key-path third party or co-signer; '
                     'no annex; fee and relay policy not modelled. Wallet-approval identity only; no funds at risk; '
                     'consensus, R6.20 and v0.6 unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 2)}
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS Red-Team AS-5 lift receipt: ' + str(tally['variants']) + ' variants AS-5 = Turn 819 gate; '
          + str(n) + ' payments AS-5 = AS-2r on 8/8 pairs; 0x83 refused ' + str(conform['single_base_0x83_refused'])
          + '/' + str(n) + ', 0x03 refused ' + str(conform['cosig_base_0x03_refused']) + '/' + str(n)
          + '; keyless change theft refused ' + str(theft_refused) + ' sat; mixed grid 9/49 per path; multi append '
          + str(mcounts['multi_append']) + '/' + str(n) + '; ML-DSA-44 ' + str(ml['signature_bytes'])
          + ' B, wrong-key 0; drafts_conform=True; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()

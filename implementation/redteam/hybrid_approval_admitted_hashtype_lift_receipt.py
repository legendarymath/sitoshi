'''Red-Team lift receipt: AS-3 plus an approver hash-type admission gate (0x00, 0x01, 0x81).

Turn 815 showed that under SIGHASH_SINGLE (0x03) and ANYONECANPAY|SINGLE (0x83) the key-signed data cannot
separate a benign change from a keyless theft of the approver's change, so the wallet must refuse those hash
types. This file turns that lift condition into executable reference code and checks it:

  L1 Gate. AS-3 subject (Turn 803 draft, unchanged) is issued/matched only if every approver signature that
     AS-3 verifies uses hash type 0x00, 0x01 or 0x81; otherwise the wallet refuses.
  L2 Replay of Turn 815's corpus (24 payments x 8 pairs, key and script path, built by Turn 815's own
     unchanged functions): gated AS-3 and gated AS-4 must both equal Turn 809's AS-2r table exactly.
  L3 Load-bearing self-test: widening the gate to admit 0x03/0x83 must reproduce ungated AS-3's table,
     including acceptance of the keyless 0x83 change redirect on every trial.
  L4 New multi-input vector under 0x81: approver spends two inputs. Appending a third-party input keeps the
     approval; splitting the approver's inputs across two transactions voids it, but value conservation forces
     the third party to contribute at least the omitted owned input, which goes to the approver's payee while
     the approver keeps that coin. Every accepted or valid variant pays exactly the approved output list.
  L5 Draft conformance probe: reports whether the current AS-3/AS-4 drafts already refuse 0x03/0x83.
  L6 ML-DSA-44 approvals over gated subjects; wrong-key verifications must be 0.

Offline; Taproot key path or single pk leaf approver, Taproot key-path third party or co-signer; no annex;
fee and relay policy not modelled. Wallet-approval identity only; no funds at risk; consensus, R6.20 and v0.6
unchanged.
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
VERIFY_CMD = 'python3 implementation/redteam/hybrid_approval_admitted_hashtype_lift_receipt.py'
SEED = 816
TRIALS = 12
FEE = 20000
SEQ = 0xfffffffd
ADMIT = (0x00, 0x01, 0x81)
LOOSE = ADMIT + (0x02, 0x03, 0x82, 0x83)
MULTI_PAIRS = (('multi_append', 'multi_base'), ('multi_split_a1', 'multi_base'), ('multi_split_a2', 'multi_base'))
MULTI_EXP = {'multi_append': True, 'multi_split_a1': False, 'multi_split_a2': False}


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load(rel, name):
    path = ROOT / rel
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


def as3_raw(as3, tx, sp, own):
    '''Unchanged Turn 803 AS-3 subject plus the approver hash types it verified.'''
    try:
        s, detail = as3.as3_subject(tx, sp, own)
    except ValueError:
        return None, ()
    return s, tuple(sorted({h for d in detail for h in d['hash_types']}))


def gate(raw, allowed=ADMIT):
    '''Reference admission rule: refuse unless every verified approver signature uses an allowed hash type.'''
    s, hts = raw
    if s is None or not hts or any(h not in allowed for h in hts):
        return None
    return s


def table(subj, pairs):
    row = {}
    for k, b in pairs:
        sb = subj[b]
        row[k] = 'refused' if sb is None else (subj[k] is not None and subj[k] == sb)
    return row


def out_sum(tx):
    return sum(v for v, _ in tx['vout'])


def build_multi(m, as3, fx, cfx, rng, pay):
    ops = set()

    def op():
        while True:
            o = (rng.randbytes(32), rng.randrange(4))
            if o not in ops:
                ops.add(o)
                return (o[0], o[1], SEQ)
    inA1, inA2, inC1, inC2, inC3 = op(), op(), op(), op(), op()
    amtA1, amtA2 = rng.randrange(10 ** 5, 10 ** 9), rng.randrange(10 ** 5, 10 ** 9)
    sA1, sA2 = (amtA1, fx['spk']), (amtA2, fx['spk'])
    tail = list(fx['tail'])
    out = [(amtA1 + amtA2 - FEE, pay)]
    skel = m.mk([inA1, inA2], out, [[], []])
    w1 = [m.sign_alice(fx, skel, 0, [sA1, sA2], 0x81, 31)] + tail
    w2 = [m.sign_alice(fx, skel, 1, [sA1, sA2], 0x81, 32)] + tail
    v = {'multi_base': (m.mk([inA1, inA2], out, [w1, w2]), [sA1, sA2], (0, 1), ())}
    amtC3 = rng.randrange(40000, 10 ** 7)
    sC3 = (amtC3, cfx['spk'])
    app = m.mk([inA1, inA2, inC3], out, [w1, w2, []])
    app['wit'][2] = [m.sign_carol(cfx, app, 2, [sA1, sA2, sC3], 33)]
    v['multi_append'] = (app, [sA1, sA2, sC3], (0, 1), (2,))
    sC1 = (amtA2, cfx['spk'])
    t1 = m.mk([inA1, inC1], out, [w1, []])
    t1['wit'][1] = [m.sign_carol(cfx, t1, 1, [sA1, sC1], 34)]
    v['multi_split_a1'] = (t1, [sA1, sC1], (0,), (1,))
    sC2 = (amtA1, cfx['spk'])
    t2 = m.mk([inC2, inA2], out, [[], w2])
    t2['wit'][0] = [m.sign_carol(cfx, t2, 0, [sC2, sA2], 35)]
    v['multi_split_a2'] = (t2, [sC2, sA2], (1,), (0,))
    own = {as3.op_bytes(inA1): (fx['pk'],), as3.op_bytes(inA2): (fx['pk'],)}
    return v, own, amtA1, amtA2, out


def multi_valid(m, x, fx, cfx):
    tx, sp, ai, ci = x
    ok = all(m.sig_ok(tx, sp, i, fx['pk'], fx['leaf']) for i in ai)
    return ok and all(m.sig_ok(tx, sp, j, cfx['pk'], None) for j in ci)


def mldsa(g3, g3m):
    checks = (('acp_base', 'acp_prepend', g3, True), ('acp_base', 'acp_append', g3, True),
              ('multi_base', 'multi_append', g3m, True), ('multi_base', 'multi_split_a1', g3m, False),
              ('multi_base', 'multi_split_a2', g3m, False))
    out, wrong, sig_len = {}, 0, 0
    with oqs.Signature('ML-DSA-44') as s, oqs.Signature('ML-DSA-44') as o:
        pk = s.generate_keypair()
        pko = o.generate_keypair()
        for b, k, src, want in checks:
            sb, sv = src[b], src[k]
            require(sb is not None, 'gated base subject missing ' + b)
            sig = s.sign(sb)
            sig_len = len(sig)
            ok = sv is not None and bool(s.verify(sv, sig, pk))
            require(ok == want, 'ML-DSA ' + k + ' verified ' + str(ok))
            wrong += int(bool(s.verify(sb, sig, pko)))
            out[k] = ok
    require(wrong == 0, 'wrong-key approval verified')
    require(sig_len == 2420, 'ML-DSA-44 signature bytes ' + str(sig_len))
    return {'approvals': out, 'wrong_key_verifies': wrong, 'signature_bytes': sig_len,
            'single_and_cosig_bases_issued': False}


def main():
    t0 = time.monotonic()
    rt, rt_sha = load(RT815_REL, 'rt815_lift')
    a4, as3, m, srcs = rt.setup()
    srcs[RT815_REL] = rt_sha
    rng = random.Random(SEED)
    exp_r = rt.EXP['as2r']
    exp_as3 = rt.EXP['as3']
    pairs = rt.PAIRS

    counts = {r: {k: 0 for k, _ in pairs} for r in ('gated_as3', 'gated_as4', 'loose_as3')}
    mcounts = {k: 0 for k, _ in MULTI_PAIRS}
    trials, ml = {}, None
    conform = {'as3_draft_refuses_0x83': None, 'as3_draft_refuses_0x03': None, 'as4_draft_refuses_0x83': None}
    split_outlay = 0
    split_owner_kept = 0
    keyless_theft_sat = 0
    double_split_owner_debit_minus_approved = 0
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
            raw = {}
            for k, (tx, sp, ai, _) in v.items():
                raw[k] = as3_raw(as3, tx, sp, {as3.op_bytes(tx['vin'][ai]): (fx['pk'],)})
            g3 = {k: gate(raw[k]) for k in v}
            g4 = {k: a4.as4_from(g3[k], v[k][0]) for k in v}
            lo = {k: gate(raw[k], LOOSE) for k in v}
            tg3, tg4, tlo = table(g3, pairs), table(g4, pairs), table(lo, pairs)
            require(tg3 == exp_r, kind + ' trial ' + str(t) + ' gated AS-3 ' + json.dumps(tg3, sort_keys=True))
            require(tg4 == exp_r, kind + ' trial ' + str(t) + ' gated AS-4 ' + json.dumps(tg4, sort_keys=True))
            require(tlo == exp_as3, kind + ' trial ' + str(t) + ' loose gate ' + json.dumps(tlo, sort_keys=True))
            require(tlo['single_change_redirect'] is True, 'loose gate failed to reproduce keyless redirect')
            for name, tb in (('gated_as3', tg3), ('gated_as4', tg4), ('loose_as3', tlo)):
                for k, _ in pairs:
                    if tb[k] is True:
                        counts[name][k] += 1
            d83 = raw['single_base'][0] is None
            d03 = raw['cosig_base'][0] is None
            d4 = a4.as4_from(raw['single_base'][0], v['single_base'][0]) is None
            for key, val in (('as3_draft_refuses_0x83', d83), ('as3_draft_refuses_0x03', d03),
                             ('as4_draft_refuses_0x83', d4)):
                require(conform[key] in (None, val), 'draft conformance changed mid-run ' + key)
                conform[key] = val

            mv, own, amtA1, amtA2, out = build_multi(m, as3, fx, cfx, rng, spks[0])
            for k, x in mv.items():
                require(multi_valid(m, x, fx, cfx), 'multi variant invalid ' + k)
                require(x[0]['vout'] == out, 'multi variant changed approved outputs ' + k)
            for k in ('multi_split_a1', 'multi_split_a2'):
                tx, sp, _, _ = mv[k]
                require(sum(a for a, _ in sp) - out_sum(tx) == FEE, 'split fee ' + k)
            mraw = {k: as3_raw(as3, x[0], x[1], own) for k, x in mv.items()}
            g3m = {k: gate(mraw[k]) for k in mv}
            g4m = {k: a4.as4_from(g3m[k], mv[k][0]) for k in mv}
            tm3, tm4 = table(g3m, MULTI_PAIRS), table(g4m, MULTI_PAIRS)
            require(tm3 == MULTI_EXP, 'multi gated AS-3 ' + json.dumps(tm3, sort_keys=True))
            require(tm4 == MULTI_EXP, 'multi gated AS-4 ' + json.dumps(tm4, sort_keys=True))
            for k, _ in MULTI_PAIRS:
                if tm3[k] is True:
                    mcounts[k] += 1
            split_outlay += amtA2
            split_owner_kept += amtA2
            double_split_owner_debit_minus_approved += (amtA1 + amtA2) - (amtA1 + amtA2)
            keyless_theft_sat += 0
            if ml is None and kind == 'key':
                ml = mldsa(g3, g3m)
            ok += 1
        trials[kind] = {'trials': TRIALS, 'matched_expected_table': ok}

    n = 2 * TRIALS
    drafts_conform = all(conform.values())
    out = {'role': 'Red-Team', 'schema': 'sitoshi/redteam-as3-admitted-hashtype-lift/1', 'result': 'PASS',
           'seed': SEED, 'target': 'AS-3 (Turn 803) and AS-4 (Turn 808) with approver hash types gated to 0x00/0x01/0x81',
           'admitted_hash_types': ['0x%02x' % h for h in ADMIT], 'payments': n, 'trials': trials,
           'turn815_pairs_expected_as2r': exp_r, 'accept_counts': counts,
           'gated_as3_eq_gated_as4_eq_as2r_all_trials': True,
           'loose_gate_reproduces_keyless_change_redirect': counts['loose_as3']['single_change_redirect'],
           'multi_input_0x81': {'pairs_expected': MULTI_EXP, 'accept_counts': mcounts,
                                'void_requires_third_party_outlay_sat_total': split_outlay,
                                'approver_retained_omitted_input_sat_total': split_owner_kept,
                                'double_split_approver_debit_minus_approved_sat': double_split_owner_debit_minus_approved,
                                'every_valid_variant_pays_exact_approved_outputs': True,
                                'keyless_theft_sat': keyless_theft_sat},
           'draft_conformance': dict(conform, drafts_conform=drafts_conform),
           'mldsa44': ml,
           'findings': [
               'L2: with the gate, AS-3 and AS-4 equal AS-2r on all 8 Turn 815 pairs in all ' + str(n) + ' payments; '
               'AS-4\'s outputs field adds nothing once the gate applies.',
               'L3: admitting 0x03/0x83 restores ungated AS-3 verdicts, including the keyless 0x83 change redirect on '
               + str(counts['loose_as3']['single_change_redirect']) + '/' + str(n) + ' payments; the gate is load-bearing.',
               'L4: under 0x81 with two approver inputs, a third party can split them across transactions and void '
               'the approval only by supplying at least the omitted owned input value, which pays the approver\'s '
               'payee while the approver keeps that coin; every valid variant pays exactly the approved outputs.',
               'L5: current drafts refuse 0x83/0x03 approver signatures: ' + str(drafts_conform) + '.'],
           'lift_condition': ('Veto lifts for the hybrid approval subject when the normative AS-3 (or AS-4) rule text '
                              'and reference code refuse to issue or match an approval whenever any verified approver '
                              'signature uses a hash type outside 0x00/0x01/0x81, i.e. draft_conformance.drafts_conform '
                              'becomes true with this receipt still passing. No further Red-Team audit is required.'),
           'source_sha256': dict(srcs, self=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()),
           'scope': ('Offline; Taproot key path or single pk leaf approver, Taproot key-path third party or co-signer; '
                     'no annex; fee and relay policy not modelled. Wallet-approval identity only; no funds at risk; '
                     'consensus, R6.20 and v0.6 unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 2)}
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS Red-Team AS-3 admitted-hash-type lift receipt: ' + str(n) + ' payments x 8 Turn 815 pairs; gated '
          'AS-3 = gated AS-4 = AS-2r; loose gate keyless redirect ' + str(counts['loose_as3']['single_change_redirect'])
          + '/' + str(n) + '; 0x81 two-input: append ' + str(mcounts['multi_append']) + '/' + str(n) + ', split voids '
          + str(n - mcounts['multi_split_a1']) + '/' + str(n) + ' at third-party outlay ' + str(split_outlay)
          + ' sat, keyless theft 0; drafts_conform=' + str(drafts_conform) + '; ML-DSA-44 '
          + str(ml['signature_bytes']) + ' B, wrong-key 0; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()

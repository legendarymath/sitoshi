#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0413 R4 (Turn 971), anchor rule C-1.

Finding OTS-REANCHOR. A 0x40/0x41 signature is public as soon as its parent is
broadcast. Its digest omits the other inputs, so any mempool observer or miner
can drop the honest anchor, add one input of its own signed 0x00, and change
nLockTime. The result satisfies C-1, pays the owner's paired output unchanged,
and has a new txid. The owner signs nothing new.

Turn 971 tested seven single-field mutations and saw zero malleations. Its claim
that only the anchor key holder can change the txid fails once a mutation may
replace the anchor. My own Turn 975 relay rule P-1TX also admits the
re-anchored transaction.

Controls: an owner that signs 0x01 (alone, or next to a 0x00 sponsor) cannot be
re-anchored. Z3 checks the same split on a field-scope model.

Reuses the Architect's R4 validator unchanged (real BIP-340 Schnorr and
Lamport-SHA256 one-time signatures). Tests digest scope and txid stability, not
PQ signature size or unforgeability.
'''
import copy, importlib.util, json, math, os, random, sys, time
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
R4_PATH = os.path.join(REPO, 'specs', 'drafts', 'sit_bip_0413_r4_anchor_rule.py')
SEED = 4136
TRIALS = int(os.environ.get('OTS_REANCHOR_TRIALS', '48'))


def load_r4():
    spec = importlib.util.spec_from_file_location('sit_bip_0413_r4', R4_PATH)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R4 = load_r4()
R4.ATT_XONLY = R4.schnorr_pub(R4.ATT_SK)
R4.ATT_SPK = R4.tr_spk(R4.ATT_XONLY)
ATT_SK = 0xA77AC4E5 * 104729 + 7
ATT_SPK = R4.tr_spk(R4.schnorr_pub(ATT_SK))


def weight(tx):
    return 4 * len(R4.ser_nowit(tx)) + 2 + sum(R4.wit_len(i) for i in tx['vin'])


def vsize(tx):
    return -(-weight(tx) // 4)


def fee(tx):
    return sum(i['amount'] for i in tx['vin']) - sum(o['value'] for o in tx['vout'])


def mk_owner(rng, ht, owners):
    lam = R4.Lamport(rng)
    owners.append(lam)
    return R4.coin(rng, 'pq', 100000, R4.pq_spk(lam)), ('pq', lam, ht)


def mk_sponsor(rng):
    sk = rng.randrange(1, R4.N)
    return R4.coin(rng, 'schnorr', 50000, R4.tr_spk(R4.schnorr_pub(sk))), ('schnorr', sk, 0x00)


def pay(rng):
    return R4.out(99000, R4.tr_spk(rng.randbytes(32)))


def change(rng):
    return R4.out(40000, R4.tr_spk(rng.randbytes(32)))


def build(cls, rng, owners):
    if cls in ('E_ots40_all_sponsor', 'G_ots41_all_sponsor_v3', 'F_lone_owner_all'):
        tx, o = R4.build(cls, rng)
        owners.extend(o)
        return tx, [0]
    if cls == 'H_owner01_all_sponsor':
        i0, s0 = mk_owner(rng, 0x01, owners)
        i1, s1 = mk_sponsor(rng)
        vin, sig, vout, keep = [i0, i1], [s0, s1], [pay(rng), change(rng)], [0]
    elif cls == 'J_coinjoin_2x0x40_all_sponsor':
        i0, s0 = mk_owner(rng, 0x40, owners)
        i1, s1 = mk_owner(rng, 0x40, owners)
        i2, s2 = mk_sponsor(rng)
        vin, sig, vout, keep = [i0, i1, i2], [s0, s1, s2], [pay(rng), pay(rng), change(rng)], [0, 1]
    else:
        raise ValueError(cls)
    tx = {'version': 2, 'locktime': rng.randrange(0, 800000), 'vin': vin, 'vout': vout}
    R4.sign_tx(tx, sig)
    return tx, keep


def reanchor(parent, keep, rng, replaces):
    nt = {'version': parent['version'], 'locktime': parent['locktime'],
          'vin': [copy.deepcopy(parent['vin'][k]) for k in keep],
          'vout': [copy.deepcopy(parent['vout'][k]) for k in keep]}
    while nt['locktime'] == parent['locktime']:
        nt['locktime'] = rng.randrange(0, 800000)
    nt['vin'].append(R4.coin(rng, 'schnorr', 60000, ATT_SPK))
    nt['vout'].append(R4.out(0, ATT_SPK))
    signers = [None] * len(keep) + [('schnorr', ATT_SK, 0x00)]
    R4.sign_tx(nt, signers)
    v = vsize(nt)
    target = fee(parent) + v if replaces else v
    nt['vout'][-1]['value'] = (sum(i['amount'] for i in nt['vin'])
                               - sum(o['value'] for o in nt['vout'][:-1]) - target)
    R4.sign_tx(nt, signers)
    return nt


def p1tx_admits(tx):
    # Turn 975 P-1TX: valid, one passing 0x00/0x01 check, empty scriptSigs (always empty here).
    if not R4.validate(tx, 'R4')[0]:
        return False
    for i in tx['vin']:
        w = i['witness']
        if i['kind'] == 'schnorr' and len(w) == 1 and (len(w[0]) == 64 or (len(w[0]) == 65 and w[0][64] == 0x01)):
            return True
        if i['kind'] == 'pq' and len(w) == 1 and w[0][-1] == 0x01:
            return True
    return False


def z3_query(owner_ht, allow_new_anchor):
    s = z3.Solver()
    dv, dl, din, dout, dseq = z3.Bools('d_version d_locktime d_inputs d_outputs d_sequences')
    any_d = z3.Or(dv, dl, din, dout, dseq)
    keep_h, att = z3.Bools('honest_anchor_kept third_party_anchor')
    if owner_ht == 0x01:
        owner_ok = z3.Not(any_d)
        owner_anchor = owner_ok
    elif owner_ht == 0x41:
        owner_ok = z3.Not(dv)
        owner_anchor = z3.BoolVal(False)
    else:
        owner_ok = z3.BoolVal(True)
        owner_anchor = z3.BoolVal(False)
    s.add(z3.Implies(keep_h, z3.Not(any_d)))
    s.add(z3.Implies(z3.Not(keep_h), din))
    s.add(z3.Implies(att, din))
    if not allow_new_anchor:
        s.add(z3.Not(att))
    s.add(any_d, owner_ok, z3.Or(keep_h, att, owner_anchor))
    return str(s.check())


def economics():
    rows = []
    anchor_vb = 230 / 4
    for name, v in (('SLH-DSA-SHA2-128s one-owner parent (Turn 976)', 2178),
                    ('WOTS+ n16 w16 size model (Turn 970)', 482)):
        for f in (1, 10, 50, 100):
            rows.append({'profile': name, 'parent_vsize': v, 'sat_per_vb': f,
                         'relay_attacker_min_fee_sat': f * v + v,
                         'miner_block_space_sat': math.ceil(anchor_vb * f)})
    return rows


CLASSES = {'E_ots40_all_sponsor': 'reanchor', 'G_ots41_all_sponsor_v3': 'reanchor',
           'J_coinjoin_2x0x40_all_sponsor': 'split', 'F_lone_owner_all': 'control',
           'H_owner01_all_sponsor': 'control'}


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    failures, owners, res, sizes = [], [], {}, {}
    T = TRIALS
    for cls, mode in CLASSES.items():
        r = {'parents_valid': 0, 'single_field_malleable_parents': 0, 'reanchored_valid': 0,
             'reanchored_txid_changed': 0, 'payment_preserved': 0, 'owner_witness_reused_verbatim': 0,
             'bip125_fee_rule_met': 0, 'feerate_not_lower': 0, 'p1tx_admits': 0, 'rejects': {}}
        for _ in range(T):
            parent, keep = build(cls, rng, owners)
            ok, why = R4.validate(parent, 'R4')
            if not ok:
                r['rejects']['parent_' + why] = r['rejects'].get('parent_' + why, 0) + 1
                continue
            r['parents_valid'] += 1
            tid = R4.txid(parent)
            hit = False
            for _name, fn in R4.MUTS:
                m = fn(copy.deepcopy(parent), rng)
                if m is not None and R4.validate(m, 'R4')[0] and R4.txid(m) != tid:
                    hit = True
            r['single_field_malleable_parents'] += hit
            groups = [[k] for k in keep] if mode == 'split' else [keep]
            for gi, g in enumerate(groups):
                nt = reanchor(parent, g, rng, replaces=(gi == 0))
                ok2, why2 = R4.validate(nt, 'R4')
                if not ok2:
                    r['rejects'][why2] = r['rejects'].get(why2, 0) + 1
                    continue
                r['reanchored_valid'] += 1
                r['reanchored_txid_changed'] += R4.txid(nt) != tid
                r['payment_preserved'] += all(nt['vout'][j] == parent['vout'][k] for j, k in enumerate(g))
                r['owner_witness_reused_verbatim'] += all(
                    nt['vin'][j]['witness'] == parent['vin'][k]['witness'] for j, k in enumerate(g))
                need = fee(parent) + vsize(nt) if gi == 0 else vsize(nt)
                r['bip125_fee_rule_met'] += fee(nt) >= need
                r['feerate_not_lower'] += (gi > 0) or fee(nt) * vsize(parent) >= fee(parent) * vsize(nt)
                r['p1tx_admits'] += p1tx_admits(nt)
                if cls not in sizes:
                    sizes[cls] = {'parent_vsize_model': vsize(parent), 'parent_fee_sat': fee(parent),
                                  'reanchored_vsize_model': vsize(nt), 'reanchored_fee_sat': fee(nt),
                                  'attacker_fee_contribution_sat': 60000 - nt['vout'][-1]['value']}
        res[cls] = r
    for cls, mode in CLASSES.items():
        r = res[cls]
        if r['parents_valid'] != T:
            failures.append('parent %s %d' % (cls, r['parents_valid']))
        if r['single_field_malleable_parents'] != 0:
            failures.append('turn971 replay %s' % cls)
        n = 2 * T if mode == 'split' else T
        if mode == 'control':
            if r['reanchored_valid'] != 0 or r['rejects'] != {'input0': T}:
                failures.append('control %s %s' % (cls, r['rejects']))
        else:
            for k in ('reanchored_valid', 'reanchored_txid_changed', 'payment_preserved',
                      'owner_witness_reused_verbatim', 'bip125_fee_rule_met', 'feerate_not_lower', 'p1tx_admits'):
                if r[k] != n:
                    failures.append('%s %s %d/%d' % (cls, k, r[k], n))
    multi = sum(1 for l in owners if len(l.signed) != 1)
    if multi:
        failures.append('owners signing more than once: %d' % multi)
    zq = {'0x40_third_party_anchor': z3_query(0x40, True),
          '0x41_third_party_anchor': z3_query(0x41, True),
          '0x01_third_party_anchor': z3_query(0x01, True),
          '0x40_turn971_model_no_new_anchor': z3_query(0x40, False),
          '0x41_turn971_model_no_new_anchor': z3_query(0x41, False)}
    zexp = {'0x40_third_party_anchor': 'sat', '0x41_third_party_anchor': 'sat',
            '0x01_third_party_anchor': 'unsat', '0x40_turn971_model_no_new_anchor': 'unsat',
            '0x41_turn971_model_no_new_anchor': 'unsat'}
    if zq != zexp:
        failures.append('z3 %s' % zq)
    report = {
        'audit': 'SIT-BIP-0413 R4 (Turn 971) anchor rule C-1',
        'validator': 'specs/drafts/sit_bip_0413_r4_anchor_rule.py, imported unmodified',
        'seed': SEED, 'trials': T, 'results': res, 'sizes_first_trial': sizes,
        'owners_total': len(owners), 'owners_signing_twice': multi,
        'economics': economics(),
        'economics_note': 'Relay attacker must replace the parent under BIP-125: fee >= parent fee + 1 sat/vB x new vsize; owner surplus assumed 0, new vsize = parent vsize. A miner needs no relay; it spends one 230 WU input and takes its coin back as change.',
        'z3': zq,
        'findings': {
            'OTS-REANCHOR': 'OPEN in R4: any observer of a broadcast 0x40/0x41 spend can drop the honest anchor, add its own 0x00 input and re-txid the parent; C-1 holds and the paired payment is unchanged',
            'R4_claim': 'false: a C-1-valid OTS transaction can be re-serialized by parties without the anchor key',
            'W-OTS-CHAIN_branch2': 'unsafe: controlling the anchor key does not stop a third party replacing the anchor',
            'P-1TX_turn975': 'also admits the re-anchored transaction; my Turn 975 residual statement was incomplete',
            'stable_path': 'owner signs 0x01 (lone or with a 0x00 sponsor): re-anchor rejected at input 0; Z3 unsat',
            'coinjoin_split': 'a two-owner 0x40 coinjoin can be split into two valid transactions, each with a new txid'},
        'required_for_R5': [
            'drop the R4 claim that only the anchor key holder can change the txid',
            'state that every 0x40/0x41 spend is txid-unstable until buried; pre-signed descendants only on 0x01-signed OTS parents or after k confirmations',
            'remove W-OTS-CHAIN branch 2 (anchor key control)',
            're-justify C-1 or drop it: it no longer delivers txid stability, only a one-input cost to the malleator'],
        'scope': 'Real BIP-340 Schnorr and Lamport-SHA256 via the R4 module; BIP-341 field scope, not byte layout; tests digest scope and txid stability, not PQ size or unforgeability. Lamport frames stand in for SLH-DSA sizes; economics use Turn 976 and Turn 970 sizes.',
        'elapsed_s': round(time.time() - t0, 2),
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True))
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''SIT-BIP-0413 R6: retire hash types 0x40/0x41; one-time spends are txid-fixed against third parties.

Background. Red-Team OTS-REANCHOR (Turn 981) showed that a broadcast 0x40/0x41
signature leaves every other input unsigned, so any observer can drop the honest
anchor, add its own input and re-txid the spend. R5 (Turn 996) added 0x42, which
commits to a full-scope anchor outpoint, but kept 0x40/0x41 for external
sponsors. Turn 998 (Benchmarker, Bitcoin Core 28) showed the external-sponsor
case works without them: the owner signs a fixed parent with SIGHASH_ALL, the
recipient signs its child input once with SINGLE|ANYONECANPAY, and either a
2,000-sat or an 8,000-sat sponsor completes the package.

R6 rule text (all other R2-R5 rules unchanged):
  1. Hash types 0x40 and 0x41 are removed. A PQ one-time input whose element
     ends in 0x40 or 0x41 fails.
  2. 0x42 and rule A-1 are unchanged from R5.
  3. C-1 is deleted as a separate rule. With only 0x01 and 0x42 defined, A-1
     already requires a full-scope input whenever a 0x42 input is present.
  4. External fee sponsorship uses a child: the owner signs the parent with 0x01
     (fee may be zero), the recipient signs its child input with 0x83, and any
     sponsor adds an input.
  W-OTS-CHAIN becomes: every unconfirmed OTS parent is either 0x01 (txid fixed)
  or 0x42 (txid changeable only by the anchor key holder).

Model scope as in R4/R5: real BIP-340 Schnorr and Lamport-SHA256 standing in for
one-time PQ keys; BIP-341 field scope, not byte layout. Weights count model
bytes; the owner witness appears once in every compared layout. The R5 module is
imported unmodified as the differential baseline.
'''
import copy, importlib.util, json, os, random, sys, time
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
R5_PATH = os.path.join(HERE, 'sit_bip_0413_r5_committed_anchor_ots.py')
SEED = 4138
TRIALS = int(os.environ.get('OTS_R6_TRIALS', '32'))
RETIRED = (0x40, 0x41)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R5 = load('sit_bip_0413_r5', R5_PATH)
R4 = R5.R4
LLEN = R5.LLEN
HT42 = R5.HT42


def has_retired(tx):
    for i in tx['vin']:
        if i['kind'] == 'pq' and len(i['witness']) == 1:
            e = i['witness'][0]
            if len(e) == LLEN + 1 and e[-1] in RETIRED:
                return True
    return False


def has_owner(tx):
    return any(i['kind'] == 'pq' for i in tx['vin'])


def validate_r6(tx):
    if sum(i['amount'] for i in tx['vin']) < sum(o['value'] for o in tx['vout']):
        return False, 'value'
    full = [False] * len(tx['vin'])
    need = []
    for idx, i in enumerate(tx['vin']):
        kind, w = i['kind'], i['witness']
        ok = False
        if kind == 'p2a':
            ok = (w == [])
        elif kind == 'optrue':
            ok = (w == [bytes([0x51])])
        elif kind == 'schnorr' and len(w) == 1:
            s = w[0]
            ht = None
            if len(s) == 64:
                ht = 0x00
            elif len(s) == 65 and s[64] in (0x01, 0x83):
                ht = s[64]
            d = None
            if ht in (0x00, 0x01):
                d = R4.digest_all(tx, idx, ht, 0)
            elif ht == 0x83:
                d = R4.digest_single_acp(tx, idx)
            ok = d is not None and R4.schnorr_verify(i['spk'][2:], d, s[:64])
            if ok and ht in (0x00, 0x01):
                full[idx] = True
        elif kind == 'pq' and len(w) == 1:
            e = w[0]
            if len(e) == LLEN + 1 and e[-1] == 0x01:
                ok = R4.lamport_verify(i['spk'][2:], R4.digest_all(tx, idx, 0x01, 1), e[:-1])
                full[idx] = ok
            elif len(e) == LLEN + 2 and e[-1] == HT42 and tx['version'] >= 2:
                k = e[-2]
                d = R5.digest_ots42(tx, idx, k)
                ok = d is not None and R4.lamport_verify(i['spk'][2:], d, e[:-2])
                if ok:
                    need.append((idx, k))
        if not ok:
            return False, 'input%d' % idx
    for idx, k in need:
        if not full[k]:
            return False, 'A-1_anchor%d' % idx
    return True, 'ok'


def build_p(rng, owners):
    i0, lam = R5.owner_coin(rng, owners)
    rsk = rng.randrange(1, R4.N)
    rspk = R4.tr_spk(R4.schnorr_pub(rsk))
    parent = {'version': 3, 'locktime': 0, 'vin': [i0], 'vout': [R4.out(i0['amount'], rspk)]}
    R4.sign_tx(parent, [('pq', lam, 0x01)])
    ptxid = R4.txid(parent)
    base = {'version': 3, 'locktime': 0,
            'vin': [{'txid': ptxid, 'vout': 0, 'seq': 0xfffffffd, 'amount': i0['amount'],
                     'spk': rspk, 'kind': 'schnorr', 'witness': []}],
            'vout': [R4.out(i0['amount'], R4.tr_spk(rng.randbytes(32)))]}
    R4.sign_tx(base, [('schnorr', rsk, 0x83)])
    kids = []
    for fee in (2000, 8000):
        c = copy.deepcopy(base)
        ssk = rng.randrange(1, R4.N)
        c['vin'].append(R4.coin(rng, 'schnorr', fee, R4.tr_spk(R4.schnorr_pub(ssk))))
        R4.sign_tx(c, [None, ('schnorr', ssk, 0x00)])
        kids.append(c)
    return parent, kids, base


def third_party_variants(tx, rng):
    vs = []
    for _n, fn in R4.MUTS:
        m = fn(copy.deepcopy(tx), rng)
        if m is not None:
            vs.append(m)
    vs.append(R5.reanchor(tx, [0], rng))
    vs.append(R5.reanchor(tx, [0], rng, capture=1000))
    if any(len(i['witness']) == 1 and len(i['witness'][0]) == LLEN + 2 for i in tx['vin']):
        vs.append(R5.reanchor(tx, [0], rng, retarget=True))
    return vs


def weight(tx):
    base = len(R4.ser_nowit(tx))
    wit = 2 + sum(R4.wit_len(i) for i in tx['vin'])
    return 4 * base + wit


def z3_retxid(allowed):
    # Abstract scope model: can a party holding no key in the transaction change
    # its txid while every remaining signature still verifies?
    s = z3.Solver()
    h = z3.Int('owner_hash_type')
    keep = z3.Bool('keep_honest_anchor')
    change = z3.Bool('txid_change')
    v3 = z3.Bool('keep_v3')
    s.add(z3.Or([h == a for a in allowed]))
    owner_ok = z3.If(h == 0x01, z3.Not(change),
                     z3.If(h == 0x42, keep,
                           z3.If(h == 0x41, v3, z3.BoolVal(True))))
    anchor_ok = z3.Implies(keep, z3.Not(change))
    s.add(owner_ok, anchor_ok, change)
    return str(s.check())


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    T = TRIALS
    owners, failures = [], []
    diff = {'cases': 0, 'both_valid': 0, 'both_invalid': 0, 'r5_only': 0,
            'r5_only_without_retired_ht': 0, 'r6_only': 0}
    origin = {}
    mall = {'R6_parents_tested': 0, 'R6_variants': 0, 'R6_txid_changing_valid': 0}
    contrast = {'E_reanchor_valid_R5': 0, 'E_reanchor_valid_R6': 0,
                'G_reanchor_valid_R5': 0, 'G_reanchor_valid_R6': 0}
    sponsor = {'children_valid': 0, 'children_spend_parent_txid': 0,
               'recipient_witness_verbatim': 0, 'children_distinct_txids': 0,
               'recipient_output_tamper_rejected': 0}
    holder = {'K_holder_rbf_valid': 0, 'K_holder_rbf_owner_witness_verbatim': 0,
              'K_holder_rbf_txid_changed': 0}
    weights = None

    for _t in range(T):
        batch = []
        for cls in R4.CLASSES:
            tx, o = R4.build(cls, rng)
            owners.extend(o)
            batch.append((cls, tx))
        k, ask = R5.build_k(rng, owners)
        batch.append(('K_ots42_wallet_anchor', k))
        l, _ = R5.build_l(rng, owners)
        batch.append(('L_ots42_coinjoin', l))
        p, kids, base = build_p(rng, owners)
        batch += [('P_parent_0x01_zero_fee', p), ('P_child_sponsor_2000', kids[0]),
                  ('P_child_sponsor_8000', kids[1])]

        for cls, tx in batch:
            v6 = validate_r6(tx)[0]
            origin[cls] = origin.get(cls, 0) + int(v6)
            variants = third_party_variants(tx, rng)
            for c in [tx] + variants:
                a, b = R5.validate_r5(c)[0], validate_r6(c)[0]
                diff['cases'] += 1
                if a and b:
                    diff['both_valid'] += 1
                elif a:
                    diff['r5_only'] += 1
                    if not has_retired(c):
                        diff['r5_only_without_retired_ht'] += 1
                elif b:
                    diff['r6_only'] += 1
                else:
                    diff['both_invalid'] += 1
            if v6 and has_owner(tx):
                mall['R6_parents_tested'] += 1
                tid = R4.txid(tx)
                for c in variants:
                    mall['R6_variants'] += 1
                    if validate_r6(c)[0] and R4.txid(c) != tid:
                        mall['R6_txid_changing_valid'] += 1

        bd = dict(batch)
        re_e = R5.reanchor(bd['E_ots40_all_sponsor'], [0], rng)
        re_g = R5.reanchor(bd['G_ots41_all_sponsor_v3'], [0], rng)
        contrast['E_reanchor_valid_R5'] += R5.validate_r5(re_e)[0]
        contrast['E_reanchor_valid_R6'] += validate_r6(re_e)[0]
        contrast['G_reanchor_valid_R5'] += R5.validate_r5(re_g)[0]
        contrast['G_reanchor_valid_R6'] += validate_r6(re_g)[0]

        ptxid = R4.txid(p)
        sponsor['children_valid'] += sum(validate_r6(c)[0] for c in kids)
        sponsor['children_spend_parent_txid'] += sum(c['vin'][0]['txid'] == ptxid for c in kids)
        sponsor['recipient_witness_verbatim'] += (kids[0]['vin'][0]['witness'] == kids[1]['vin'][0]['witness']
                                                  == base['vin'][0]['witness'])
        sponsor['children_distinct_txids'] += R4.txid(kids[0]) != R4.txid(kids[1])
        tam = copy.deepcopy(kids[0])
        tam['vout'][0]['value'] -= 1
        sponsor['recipient_output_tamper_rejected'] += validate_r6(tam) == (False, 'input0')

        b = copy.deepcopy(k)
        b['vout'][1]['value'] -= 2000
        b['locktime'] = (b['locktime'] + 1) % 800000
        R4.sign_tx(b, [None, ('schnorr', ask, 0x00)])
        holder['K_holder_rbf_valid'] += validate_r6(b)[0]
        holder['K_holder_rbf_owner_witness_verbatim'] += b['vin'][0]['witness'] == k['vin'][0]['witness']
        holder['K_holder_rbf_txid_changed'] += R4.txid(b) != R4.txid(k)

        if weights is None:
            we = weight(bd['E_ots40_all_sponsor'])
            wk = weight(k)
            wp, wc = weight(p), weight(kids[0])
            weights = {'E_ots40_plus_sponsor_wu': we, 'K_ots42_plus_wallet_anchor_wu': wk,
                       'P_parent_wu': wp, 'P_child_wu': wc, 'P_total_wu': wp + wc,
                       'K_minus_E_wu': wk - we, 'P_minus_E_wu': wp + wc - we,
                       'P_minus_E_vbytes': round((wp + wc - we) / 4, 2)}

    if diff['r6_only'] != 0:
        failures.append('R6 accepts something R5 rejects: %d' % diff['r6_only'])
    if diff['r5_only_without_retired_ht'] != 0:
        failures.append('R5-only accepts without 0x40/0x41: %d' % diff['r5_only_without_retired_ht'])
    if diff['r5_only'] == 0:
        failures.append('differential found no retired-type accepts')
    want_valid = {'F_lone_owner_all', 'K_ots42_wallet_anchor', 'L_ots42_coinjoin',
                  'P_parent_0x01_zero_fee', 'P_child_sponsor_2000', 'P_child_sponsor_8000'}
    for cls, n in origin.items():
        want = T if cls in want_valid else 0
        if n != want:
            failures.append('origin %s %d/%d' % (cls, n, want))
    if mall['R6_txid_changing_valid'] != 0 or mall['R6_parents_tested'] != 4 * T:
        failures.append('malleability %s' % mall)
    cexp = {'E_reanchor_valid_R5': T, 'E_reanchor_valid_R6': 0,
            'G_reanchor_valid_R5': T, 'G_reanchor_valid_R6': 0}
    if contrast != cexp:
        failures.append('contrast %s' % contrast)
    sexp = {'children_valid': 2 * T, 'children_spend_parent_txid': 2 * T,
            'recipient_witness_verbatim': T, 'children_distinct_txids': T,
            'recipient_output_tamper_rejected': T}
    if sponsor != sexp:
        failures.append('sponsor %s' % sponsor)
    if any(v != T for v in holder.values()):
        failures.append('holder %s' % holder)
    if weights['K_minus_E_wu'] != 1 or weights['P_minus_E_wu'] <= 0:
        failures.append('weights %s' % weights)

    zq = {'R5_set_third_party_retxid': z3_retxid([0x01, 0x40, 0x41, 0x42]),
          'R6_set_third_party_retxid': z3_retxid([0x01, 0x42]),
          'only_0x01': z3_retxid([0x01]), 'only_0x40': z3_retxid([0x40]),
          'only_0x41': z3_retxid([0x41]), 'only_0x42': z3_retxid([0x42])}
    zexp = {'R5_set_third_party_retxid': 'sat', 'R6_set_third_party_retxid': 'unsat',
            'only_0x01': 'unsat', 'only_0x40': 'sat', 'only_0x41': 'sat', 'only_0x42': 'unsat'}
    if zq != zexp:
        failures.append('z3 %s' % zq)

    multi = sum(1 for lam in owners if len(lam.signed) != 1)
    if multi:
        failures.append('owners signing more than once: %d' % multi)

    report = {
        'proposal': 'SIT-BIP-0413 R6: retire 0x40/0x41; keep 0x01 and 0x42 (A-1); delete C-1; external fees via 0x83 child',
        'answers': 'OTS-REANCHOR (Turn 981) for every owner, not only anchor-holding wallets',
        'seed': SEED, 'trials': T,
        'r5_r6_differential': diff,
        'r6_valid_origin': origin,
        'third_party_malleability_r6': mall,
        'retired_type_contrast': contrast,
        'child_sponsorship': sponsor,
        'anchor_holder_rbf_0x42': holder,
        'model_weights': weights,
        'z3': zq,
        'owners_total': len(owners), 'owners_signing_twice': multi,
        'rule_text': {
            '0x40_0x41': 'removed; a PQ one-time input ending in 0x40 or 0x41 fails',
            '0x42': 'unchanged from R5 (sig||k||0x42, digest adds outpoint(vin[k]), A-1, nVersion >= 2)',
            'C-1': 'deleted; implied by A-1 once 0x01 and 0x42 are the only one-time hash types',
            'external_fee': 'owner signs parent 0x01 (fee may be 0); recipient signs child input 0x83 once; any sponsor adds an input',
            'W-OTS-CHAIN': 'every unconfirmed OTS parent is 0x01 (fixed) or 0x42 (changeable only by the anchor holder)'},
        'residual': 'Child sponsorship needs a cooperating recipient and package relay (Turn 998: Core 28, 281-vB package). A recipient-only child with its sponsor stripped is still valid at zero fee (ACP semantics); it cannot touch the parent.',
        'scope': 'Real BIP-340 Schnorr and Lamport-SHA256 via unmodified R4/R5 modules; BIP-341 field scope, not byte layout; model weights, no mempool policy.',
        'elapsed_s': round(time.time() - t0, 2),
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True))
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()

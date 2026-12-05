#!/usr/bin/env python3
'''SIT-BIP-0413 R5: anchor-committed one-time hash type 0x42 (rule A-1) and corrected C-1 scope.

Answers Red-Team OTS-REANCHOR (Turn 981). Under R4 a broadcast 0x40/0x41
signature is public, and its digest leaves the other inputs out. Any observer
can drop the honest anchor, add an input of its own signed 0x00 and re-txid the
transaction. R5 makes three changes and otherwise keeps R2/R3/R4 as they are.

  1. Claim withdrawn. 0x40/0x41 spends are txid-unstable until confirmed.
     C-1 stays, with a narrower justification: it forces any malleator to
     spend and sign an input of its own, and it keeps all-OTS, P2A-only and
     OP_TRUE-only transactions (R3 classes A-D) invalid. It does not fix the txid.

  2. New hash type 0x42 (consensus, new hash type only). The witness element is
     sig || k || 0x42, where k is a one-byte anchor index hint that is not signed.
     Digest = TaggedHash(SitoshiOTS42, 0x00 || 0x42 || R2 OTS fields ||
     outpoint(vin[k])). The digest commits to the anchor outpoint by value, so
     the owner pair stays position-free.
     A-1: k < len(vin), k != own index, and vin[k] must pass a full-scope
     check (BIP-341 0x00/0x01 or PQ 0x01) in the same transaction.
     Requires nVersion >= 2. Cost: +1 witness byte per 0x42 input.

     Effect: the anchor signature covers every input, output, nVersion and
     nLockTime, and only the anchor key holder can spend vin[k]. So nobody
     else can re-txid the transaction, split a 0x42 coinjoin (the anchor can be
     spent in only one transaction) or take the owner surplus. The anchor
     holder can still RBF-bump or reorder slots without a second one-time
     signature.

  3. W-OTS-CHAIN revised. A wallet may pre-sign a child of an OTS parent only
     if the parent is (a) signed 0x01, (b) signed 0x42 with an anchor key the
     wallet holds, or (c) confirmed. R4 branch 2 (anchor key control under
     0x40/0x41) is removed.

Residual: a 0x42 signature is bound to one anchor outpoint. If the anchor
holder spends that outpoint elsewhere, the owner must sign again. Wallets
should use 0x42 only with anchors they control, and 0x40/0x41 with external
sponsors (txid-unstable until confirmed).

Model scope as in R4: real BIP-340 Schnorr and Lamport-SHA256 standing in for
one-time PQ keys; BIP-341 field scope, not byte layout. The R4 module is
imported unmodified for primitives and as the differential baseline.
'''
import copy, importlib.util, json, os, random, struct, sys, time
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
R4_PATH = os.path.join(HERE, 'sit_bip_0413_r4_anchor_rule.py')
SEED = 4137
TRIALS = int(os.environ.get('OTS_R5_TRIALS', '32'))
HT42 = 0x42
LLEN = 8192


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


def digest_ots42(tx, idx, k):
    if idx >= len(tx['vout']) or k >= len(tx['vin']) or k == idx:
        return None
    i = tx['vin'][idx]
    m = bytes([0, HT42]) + R4.ser_outpoint(i) + struct.pack('<q', i['amount'])
    m += R4.varint(len(i['spk'])) + i['spk'] + struct.pack('<I', i['seq']) + R4.LEAF
    m += R4.sha256(R4.ser_out(tx['vout'][idx]))
    m += R4.ser_outpoint(tx['vin'][k])
    return R4.tagged('SitoshiOTS42', m)


def validate_r5(tx):
    if sum(i['amount'] for i in tx['vin']) < sum(o['value'] for o in tx['vout']):
        return False, 'value'
    full = [False] * len(tx['vin'])
    need = []
    ots = 0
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
            if len(e) == LLEN + 1:
                ht, sig = e[-1], e[:-1]
                d = None
                if ht == 0x01:
                    d = R4.digest_all(tx, idx, 0x01, 1)
                elif ht == 0x40 and tx['version'] >= 2:
                    d = R4.digest_ots(tx, idx, 0x40)
                elif ht == 0x41 and tx['version'] == 3:
                    d = R4.digest_ots(tx, idx, 0x41)
                ok = d is not None and R4.lamport_verify(i['spk'][2:], d, sig)
                if ok and ht == 0x01:
                    full[idx] = True
                if ok and ht in (0x40, 0x41):
                    ots += 1
            elif len(e) == LLEN + 2 and e[-1] == HT42 and tx['version'] >= 2:
                k = e[-2]
                d = digest_ots42(tx, idx, k)
                ok = d is not None and R4.lamport_verify(i['spk'][2:], d, e[:-2])
                if ok:
                    need.append((idx, k))
                    ots += 1
        if not ok:
            return False, 'input%d' % idx
    for idx, k in need:
        if not full[k]:
            return False, 'A-1_anchor%d' % idx
    if ots and not any(full):
        return False, 'C-1'
    return True, 'ok'


def owner_coin(rng, owners, amount=100000):
    lam = R4.Lamport(rng)
    owners.append(lam)
    return R4.coin(rng, 'pq', amount, R4.pq_spk(lam)), lam


def anchor_coin(rng, amount=50000):
    sk = rng.randrange(1, R4.N)
    return R4.coin(rng, 'schnorr', amount, R4.tr_spk(R4.schnorr_pub(sk))), sk


def pay(rng):
    return R4.out(99000, R4.tr_spk(rng.randbytes(32)))


def change(rng):
    return R4.out(40000, R4.tr_spk(rng.randbytes(32)))


def sign42(tx, idx, lam, k):
    d = digest_ots42(tx, idx, k)
    tx['vin'][idx]['witness'] = [lam.sign(d) + bytes([k, HT42])]


def set_hint(tx, idx, k):
    e = tx['vin'][idx]['witness'][0]
    tx['vin'][idx]['witness'] = [e[:-2] + bytes([k, HT42])]


def build_k(rng, owners, anchor_ht=0x00):
    i0, lam = owner_coin(rng, owners)
    i1, ask = anchor_coin(rng)
    tx = {'version': 3, 'locktime': rng.randrange(0, 800000), 'vin': [i0, i1],
          'vout': [pay(rng), change(rng)]}
    sign42(tx, 0, lam, 1)
    R4.sign_tx(tx, [None, ('schnorr', ask, anchor_ht)])
    return tx, ask


def build_l(rng, owners):
    i0, l0 = owner_coin(rng, owners)
    i1, l1 = owner_coin(rng, owners)
    i2, ask = anchor_coin(rng)
    tx = {'version': 3, 'locktime': rng.randrange(0, 800000), 'vin': [i0, i1, i2],
          'vout': [pay(rng), pay(rng), change(rng)]}
    sign42(tx, 0, l0, 2)
    sign42(tx, 1, l1, 2)
    R4.sign_tx(tx, [None, None, ('schnorr', ask, 0x00)])
    return tx, ask


def reanchor(parent, keep, rng, capture=0, retarget=False, keep_anchor=None):
    nt = {'version': parent['version'], 'locktime': parent['locktime'],
          'vin': [copy.deepcopy(parent['vin'][k]) for k in keep],
          'vout': [copy.deepcopy(parent['vout'][k]) for k in keep]}
    while nt['locktime'] == parent['locktime']:
        nt['locktime'] = rng.randrange(0, 800000)
    if keep_anchor is not None:
        nt['vin'].append(copy.deepcopy(parent['vin'][keep_anchor]))
        nt['vout'].append(copy.deepcopy(parent['vout'][keep_anchor]))
    ai = len(nt['vin'])
    nt['vin'].append(R4.coin(rng, 'schnorr', 60000, ATT_SPK))
    nt['vout'].append(R4.out(59000 + capture, ATT_SPK))
    if retarget:
        for j in range(len(keep)):
            if len(nt['vin'][j]['witness'][0]) == LLEN + 2:
                set_hint(nt, j, ai)
    R4.sign_tx(nt, [None] * ai + [('schnorr', ATT_SK, 0x00)])
    return nt


def z3_query(owner, holder_allowed, split=False):
    s = z3.Solver()
    d, a1, a2, holder, third = z3.Bools('d_any a_in_tx1 a_in_tx2 holder_resigns third_party_anchor')
    s.add(z3.If(a1, 1, 0) + z3.If(a2, 1, 0) <= 1)
    if not holder_allowed:
        s.add(z3.Not(holder))
    s.add(z3.Implies(third, d))
    a_valid = z3.And(a1, z3.Or(z3.Not(d), holder))
    if owner == 0x42:
        s.add(a1, a_valid)
        if split:
            s.add(a2)
    else:
        s.add(z3.Or(a_valid, third))
        if split:
            s.add(third)
    s.add(d)
    return str(s.check())


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    T = TRIALS
    owners, failures = [], []

    diff = {'cases': 0, 'disagreements': 0, 'r5_valid_origin': {c: 0 for c in R4.CLASSES}}
    for _ in range(T):
        for cls in R4.CLASSES:
            tx, o = R4.build(cls, rng)
            owners.extend(o)
            cases = [tx] + [fn(copy.deepcopy(tx), rng) for _n, fn in R4.MUTS]
            for c in cases:
                if c is None:
                    continue
                diff['cases'] += 1
                if R4.validate(c, 'R4')[0] != validate_r5(c)[0]:
                    diff['disagreements'] += 1
            diff['r5_valid_origin'][cls] += validate_r5(tx)[0]
    if diff['disagreements'] != 0:
        failures.append('R4 differential disagreements %d' % diff['disagreements'])
    for cls in R4.CLASSES:
        want = T if cls[0] in 'EFG' else 0
        if diff['r5_valid_origin'][cls] != want:
            failures.append('origin %s' % cls)

    names = ['E_parent_valid', 'E_reanchor_valid', 'E_surplus_capture_valid',
             'G_parent_valid', 'G_reanchor_valid',
             'K_parent_valid', 'K_reanchor_rejected_input0', 'K_retarget_rejected_input0',
             'K_keep_anchor_rejected_input1', 'K_surplus_capture_rejected',
             'K_single_field_malleable', 'K_holder_rbf_valid', 'K_holder_rbf_txid_changed',
             'K_holder_rbf_owner_witness_verbatim', 'K_holder_slot_move_valid',
             'K_self_hint_rejected_input0', 'K_rebind_new_anchor_rejected_input0',
             'K_anchor_single_acp_rejected_A1', 'K_anchor_p2a_rejected_A1',
             'L_parent_valid', 'L_split_groups_rejected_input0',
             'L_split_retarget_rejected_input0', 'L_single_field_malleable']
    r = {n: 0 for n in names}
    for _ in range(T):
        e, o = R4.build('E_ots40_all_sponsor', rng)
        owners.extend(o)
        r['E_parent_valid'] += validate_r5(e)[0]
        r['E_reanchor_valid'] += validate_r5(reanchor(e, [0], rng))[0]
        r['E_surplus_capture_valid'] += validate_r5(reanchor(e, [0], rng, capture=1000))[0]
        g, o = R4.build('G_ots41_all_sponsor_v3', rng)
        owners.extend(o)
        r['G_parent_valid'] += validate_r5(g)[0]
        r['G_reanchor_valid'] += validate_r5(reanchor(g, [0], rng))[0]

        k, ask = build_k(rng, owners)
        tid = R4.txid(k)
        r['K_parent_valid'] += validate_r5(k)[0]
        r['K_reanchor_rejected_input0'] += validate_r5(reanchor(k, [0], rng)) == (False, 'input0')
        r['K_retarget_rejected_input0'] += validate_r5(reanchor(k, [0], rng, retarget=True)) == (False, 'input0')
        r['K_keep_anchor_rejected_input1'] += validate_r5(reanchor(k, [0], rng, keep_anchor=1)) == (False, 'input1')
        r['K_surplus_capture_rejected'] += not validate_r5(reanchor(k, [0], rng, capture=1000))[0]
        hit = False
        for _n, fn in R4.MUTS:
            m = fn(copy.deepcopy(k), rng)
            if m is not None and validate_r5(m)[0] and R4.txid(m) != tid:
                hit = True
        r['K_single_field_malleable'] += hit
        b = copy.deepcopy(k)
        b['vout'][1]['value'] -= 2000
        b['locktime'] = (b['locktime'] + 1) % 800000
        R4.sign_tx(b, [None, ('schnorr', ask, 0x00)])
        r['K_holder_rbf_valid'] += validate_r5(b)[0]
        r['K_holder_rbf_txid_changed'] += R4.txid(b) != tid
        r['K_holder_rbf_owner_witness_verbatim'] += b['vin'][0]['witness'] == k['vin'][0]['witness']
        s = {'version': 3, 'locktime': k['locktime'],
             'vin': [copy.deepcopy(k['vin'][1]), copy.deepcopy(k['vin'][0])],
             'vout': [copy.deepcopy(k['vout'][1]), copy.deepcopy(k['vout'][0])]}
        set_hint(s, 1, 0)
        R4.sign_tx(s, [('schnorr', ask, 0x00), None])
        r['K_holder_slot_move_valid'] += validate_r5(s)[0]
        sh = copy.deepcopy(k)
        set_hint(sh, 0, 0)
        r['K_self_hint_rejected_input0'] += validate_r5(sh) == (False, 'input0')
        nb, bsk = anchor_coin(rng)
        rb = {'version': 3, 'locktime': k['locktime'], 'vin': [copy.deepcopy(k['vin'][0]), nb],
              'vout': [copy.deepcopy(k['vout'][0]), change(rng)]}
        R4.sign_tx(rb, [None, ('schnorr', bsk, 0x00)])
        r['K_rebind_new_anchor_rejected_input0'] += validate_r5(rb) == (False, 'input0')
        ka, _ = build_k(rng, owners, anchor_ht=0x83)
        r['K_anchor_single_acp_rejected_A1'] += validate_r5(ka) == (False, 'A-1_anchor0')
        i0, lam = owner_coin(rng, owners)
        p = {'version': 3, 'locktime': 0, 'vin': [i0, R4.coin(rng, 'p2a', 240, R4.P2A_SPK)],
             'vout': [pay(rng)]}
        sign42(p, 0, lam, 1)
        r['K_anchor_p2a_rejected_A1'] += validate_r5(p) == (False, 'A-1_anchor0')

        l, _ = build_l(rng, owners)
        lt = R4.txid(l)
        r['L_parent_valid'] += validate_r5(l)[0]
        for grp in ([0], [1]):
            r['L_split_groups_rejected_input0'] += validate_r5(reanchor(l, grp, rng)) == (False, 'input0')
            r['L_split_retarget_rejected_input0'] += validate_r5(reanchor(l, grp, rng, retarget=True)) == (False, 'input0')
        hit = False
        for _n, fn in R4.MUTS:
            m = fn(copy.deepcopy(l), rng)
            if m is not None and validate_r5(m)[0] and R4.txid(m) != lt:
                hit = True
        r['L_single_field_malleable'] += hit

    expect = {n: T for n in names}
    expect['L_split_groups_rejected_input0'] = 2 * T
    expect['L_split_retarget_rejected_input0'] = 2 * T
    expect['K_single_field_malleable'] = 0
    expect['L_single_field_malleable'] = 0
    for n in names:
        if r[n] != expect[n]:
            failures.append('%s %d/%d' % (n, r[n], expect[n]))

    k0, _ = build_k(rng, owners)
    e0, o = R4.build('E_ots40_all_sponsor', rng)
    owners.extend(o)
    cost = {'owner_element_bytes_0x42': len(k0['vin'][0]['witness'][0]),
            'owner_element_bytes_0x40': len(e0['vin'][0]['witness'][0]),
            'owner_input_wu_0x42': R4.input_weight(k0['vin'][0]),
            'owner_input_wu_0x40': R4.input_weight(e0['vin'][0]),
            'anchor_input_wu_0x00': R4.input_weight(k0['vin'][1])}
    cost['witness_delta_bytes'] = cost['owner_element_bytes_0x42'] - cost['owner_element_bytes_0x40']
    if cost['witness_delta_bytes'] != 1 or cost['anchor_input_wu_0x00'] != 230:
        failures.append('cost %s' % cost)

    zq = {'0x42_third_party_reanchor': z3_query(0x42, False),
          '0x42_anchor_holder_rebump': z3_query(0x42, True),
          '0x42_coinjoin_split': z3_query(0x42, True, split=True),
          '0x40_third_party_reanchor': z3_query(0x40, False),
          '0x40_coinjoin_split': z3_query(0x40, False, split=True)}
    zexp = {'0x42_third_party_reanchor': 'unsat', '0x42_anchor_holder_rebump': 'sat',
            '0x42_coinjoin_split': 'unsat', '0x40_third_party_reanchor': 'sat',
            '0x40_coinjoin_split': 'sat'}
    if zq != zexp:
        failures.append('z3 %s' % zq)

    multi = sum(1 for lam in owners if len(lam.signed) != 1)
    if multi:
        failures.append('owners signing more than once: %d' % multi)

    report = {
        'proposal': 'SIT-BIP-0413 R5: hash type 0x42 with anchor commitment A-1; C-1 kept as a cost floor',
        'answers': 'OTS-REANCHOR (Turn 981)',
        'seed': SEED, 'trials': T,
        'r4_differential_existing_hash_types': diff,
        'results': r,
        'cost': cost,
        'z3': zq,
        'owners_total': len(owners), 'owners_signing_twice': multi,
        'rule_text': {
            'C-1': 'unchanged; justification narrowed to cost floor and rejection of unsigned-only anchors; does not fix txid',
            '0x40_0x41': 'txid-unstable until confirmed; owner surplus above the paired output can be taken by any re-anchorer',
            '0x42': 'witness sig||k||0x42; digest adds outpoint(vin[k]); A-1 requires vin[k] to pass a full-scope check, k != own index; nVersion >= 2',
            'W-OTS-CHAIN': 'pre-sign children only on 0x01 parents, 0x42 parents whose anchor key the wallet holds, or confirmed parents'},
        'residual': 'A 0x42 signature is bound to one anchor outpoint; if the anchor holder spends it elsewhere the owner must sign again. Use 0x42 only with wallet-held anchors.',
        'scope': 'Real BIP-340 Schnorr and Lamport-SHA256 via the unmodified R4 module; BIP-341 field scope, not byte layout; no mempool policy or PQ size modelled.',
        'elapsed_s': round(time.time() - t0, 2),
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True))
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()

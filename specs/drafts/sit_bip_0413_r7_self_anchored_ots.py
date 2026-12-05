#!/usr/bin/env python3
'''SIT-BIP-0413 R7: self-anchored one-time spends (wallet profile W-OTS-SOLO); R6 consensus unchanged.

Answers Red-Team OTS42-STRAND and OTS42-CHAIN (Turn 1004). R6 (Turn 1005)
retired 0x40/0x41, which also removed the Red-Team fallback for owners who do
not hold the anchor. R7 keeps every R6 consensus rule and closes the gap with
four normative wallet rules:

  W-42-SELF      Sign 0x42 only when the anchor vin[k] pays a key the signing
                 wallet holds, and the anchor prevout is confirmed or created by
                 a wallet-exclusive transaction. Each owner in a multi-owner
                 transaction brings its own anchor (self-anchored coinjoin LS).
  W-OTS-MP       Never sign 0x01 with a one-time key in a transaction that has
                 an input the wallet does not hold. Multi-party one-time spends
                 use 0x42 under W-42-SELF.
  W-OTS-CHAIN-2  Pre-sign a one-time-key child only on a confirmed or
                 wallet-exclusive parent.
  W-OTS-FREEZE   A one-time key never signs twice. If its signed spend becomes
                 invalid, the coin stays frozen; this draft defines no re-sign.

Claim tested: under W-42-SELF only the owner can invalidate its own 0x42
signature. The owner input and its anchor are spendable only by that owner,
and the 0x42 digest covers no other input. If a partner drops the owner or
double-spends its own input, the owner rebuilds a two-input transaction with
the same signature bytes; only the unsigned hint byte k changes.

Model scope as R4-R6: real BIP-340 Schnorr and Lamport-SHA256 via the
unmodified R6/R5/R4 modules; BIP-341 field scope, not byte layout; model
weights; no mempool policy.
'''
import copy, importlib.util, json, os, random, sys, time
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
R6_PATH = os.path.join(HERE, 'sit_bip_0413_r6_retire_unanchored_ots.py')
SEED = 4139
T = int(os.environ.get('OTS_R7_TRIALS', '32'))


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R6 = load('sit_bip_0413_r6', R6_PATH)
R5 = R6.R5
R4 = R6.R4
V = R6.validate_r6


def spend(tx, j, kind):
    o = tx['vout'][j]
    return {'txid': R4.txid(tx), 'vout': j, 'seq': 0xfffffffd, 'amount': o['value'],
            'spk': o['spk'], 'kind': kind, 'witness': []}


def ops(tx):
    return {(i['txid'], i['vout']) for i in tx['vin']}


def sig_bytes(i):
    return i['witness'][0][:-2]


def rand_out(rng, v):
    return R4.out(v, R4.tr_spk(rng.randbytes(32)))


# ---------------- wallet rules ----------------

def wallet_exclusive(tx, wallet):
    return all(i['spk'] in wallet for i in tx['vin'])


def w42_self(anchor, wallet, anchor_parent=None):
    if anchor['spk'] not in wallet:
        return False
    return anchor_parent is None or wallet_exclusive(anchor_parent, wallet)


def w_ots_mp_01(tx, wallet):
    return wallet_exclusive(tx, wallet)


def presign_ok(parent, wallet, confirmed=False):
    return confirmed or wallet_exclusive(parent, wallet)


# ---------------- fixtures and attacks ----------------

def build_ls(rng, owners, vout0=None):
    i0, l0 = R5.owner_coin(rng, owners)
    i1, l1 = R5.owner_coin(rng, owners)
    a0, s0 = R5.anchor_coin(rng)
    a1, s1 = R5.anchor_coin(rng)
    first = vout0 if vout0 is not None else R5.pay(rng)
    tx = {'version': 3, 'locktime': rng.randrange(0, 800000), 'vin': [i0, i1, a0, a1],
          'vout': [first, R5.pay(rng), R5.change(rng), R5.change(rng)]}
    R5.sign42(tx, 0, l0, 2)
    R5.sign42(tx, 1, l1, 3)
    R4.sign_tx(tx, [None, None, ('schnorr', s0, 0x00), ('schnorr', s1, 0x00)])
    return tx, (l0, l1), (s0, s1)


def shared_strand(rng, owners):
    l, ask = R5.build_l(rng, owners)
    r = {'parent_valid': V(l)[0]}
    s = {'version': 3, 'locktime': l['locktime'],
         'vin': [copy.deepcopy(l['vin'][0]), copy.deepcopy(l['vin'][2])],
         'vout': [copy.deepcopy(l['vout'][0]), rand_out(rng, 45000)]}
    R5.set_hint(s, 0, 1)
    R4.sign_tx(s, [None, ('schnorr', ask, 0x00)])
    r['holder_strand_valid'] = V(s)[0]
    na, nsk = R5.anchor_coin(rng)
    v = {'version': 3, 'locktime': 0, 'vin': [copy.deepcopy(l['vin'][1]), na],
         'vout': [copy.deepcopy(l['vout'][1]), R5.change(rng)]}
    R5.set_hint(v, 0, 1)
    R4.sign_tx(v, [None, ('schnorr', nsk, 0x00)])
    r['victim_verbatim_rejected'] = V(v) == (False, 'input0')
    admits = w42_self(l['vin'][2], {l['vin'][1]['spk']})
    return r, admits, r['holder_strand_valid'] and r['victim_verbatim_rejected']


def self_strand(rng, owners):
    tx, (l0, l1), (s0, s1) = build_ls(rng, owners)
    r = {'parent_valid': V(tx)[0]}
    s = {'version': 3, 'locktime': tx['locktime'],
         'vin': [copy.deepcopy(tx['vin'][0]), copy.deepcopy(tx['vin'][2])],
         'vout': [copy.deepcopy(tx['vout'][0]), rand_out(rng, 45000)]}
    R5.set_hint(s, 0, 1)
    R4.sign_tx(s, [None, ('schnorr', s0, 0x00)])
    r['partner_strand_valid'] = V(s)[0]
    x = {'version': 2, 'locktime': 0, 'vin': [copy.deepcopy(tx['vin'][2])],
         'vout': [rand_out(rng, 49000)]}
    R4.sign_tx(x, [('schnorr', s0, 0x00)])
    r['partner_anchor_doublespend_valid'] = V(x)[0]
    r['third_party_retarget_rejected'] = not V(R5.reanchor(tx, [1], rng, retarget=True))[0]
    v = {'version': 3, 'locktime': 0,
         'vin': [copy.deepcopy(tx['vin'][1]), copy.deepcopy(tx['vin'][3])],
         'vout': [copy.deepcopy(tx['vout'][1]), copy.deepcopy(tx['vout'][3])]}
    R5.set_hint(v, 0, 1)
    R4.sign_tx(v, [None, ('schnorr', s1, 0x00)])
    r['victim_recovery_valid'] = V(v)[0]
    r['victim_sig_bytes_verbatim'] = sig_bytes(v['vin'][0]) == sig_bytes(tx['vin'][1])
    r['recovery_disjoint_from_attacks'] = not (ops(v) & (ops(s) | ops(x)))
    r['victim_signed_once'] = len(l1.signed) == 1
    wallet1 = {tx['vin'][1]['spk'], tx['vin'][3]['spk']}
    admits = w42_self(tx['vin'][3], wallet1)
    attacked = r['partner_strand_valid'] and not r['victim_recovery_valid']
    return r, admits, attacked


def mp01_strand(rng, owners):
    i0, l0 = R5.owner_coin(rng, owners)
    p, psk = R5.anchor_coin(rng)
    tx = {'version': 3, 'locktime': rng.randrange(0, 800000), 'vin': [i0, p],
          'vout': [R5.pay(rng), R5.change(rng)]}
    R4.sign_tx(tx, [('pq', l0, 0x01), ('schnorr', psk, 0x00)])
    r = {'parent_valid': V(tx)[0]}
    x = {'version': 2, 'locktime': 0, 'vin': [copy.deepcopy(tx['vin'][1])],
         'vout': [rand_out(rng, 49000)]}
    R4.sign_tx(x, [('schnorr', psk, 0x00)])
    r['partner_doublespend_valid'] = V(x)[0]
    na, nsk = R5.anchor_coin(rng)
    v = {'version': 3, 'locktime': 0, 'vin': [copy.deepcopy(tx['vin'][0]), na],
         'vout': [copy.deepcopy(tx['vout'][0]), R5.change(rng)]}
    R4.sign_tx(v, [None, ('schnorr', nsk, 0x00)])
    r['owner_verbatim_rejected'] = V(v) == (False, 'input0')
    admits = w_ots_mp_01(tx, {i0['spk']})
    return r, admits, r['partner_doublespend_valid'] and r['owner_verbatim_rejected']


def presigned_child(rng, P):
    a2, ask2 = R5.anchor_coin(rng)
    return a2, ask2


def chain_ls(rng, owners):
    lamC = R4.Lamport(rng)
    owners.append(lamC)
    P, (l0, l1), (s0, s1) = build_ls(rng, owners, vout0=R4.out(99000, R4.pq_spk(lamC)))
    a2, ask2 = R5.anchor_coin(rng)
    C = {'version': 3, 'locktime': 0, 'vin': [spend(P, 0, 'pq'), a2],
         'vout': [R5.pay(rng), R5.change(rng)]}
    R5.sign42(C, 0, lamC, 1)
    R4.sign_tx(C, [None, ('schnorr', ask2, 0x00)])
    r = {'parent_valid': V(P)[0], 'child_valid': V(C)[0]}
    x = {'version': 2, 'locktime': 0, 'vin': [copy.deepcopy(P['vin'][3])],
         'vout': [rand_out(rng, 49000)]}
    R4.sign_tx(x, [('schnorr', s1, 0x00)])
    r['partner_conflict_valid'] = V(x)[0] and bool(ops(x) & ops(P))
    Pp = {'version': 3, 'locktime': P['locktime'],
          'vin': [copy.deepcopy(P['vin'][0]), copy.deepcopy(P['vin'][2])],
          'vout': [copy.deepcopy(P['vout'][0]), copy.deepcopy(P['vout'][2])]}
    R5.set_hint(Pp, 0, 1)
    R4.sign_tx(Pp, [None, ('schnorr', s0, 0x00)])
    r['owner_rebuild_valid'] = V(Pp)[0]
    r['owner_sig_bytes_verbatim'] = sig_bytes(Pp['vin'][0]) == sig_bytes(P['vin'][0])
    r['parent_txid_changed'] = R4.txid(Pp) != R4.txid(P)
    Cp = copy.deepcopy(C)
    Cp['vin'][0]['txid'] = R4.txid(Pp)
    R4.sign_tx(Cp, [None, ('schnorr', ask2, 0x00)])
    r['presigned_child_stale_rejected'] = V(Cp) == (False, 'input0')
    wallet0 = {P['vin'][0]['spk'], P['vin'][2]['spk'], R4.pq_spk(lamC), a2['spk']}
    admits = presign_ok(P, wallet0)
    return r, admits, r['presigned_child_stale_rejected']


def chain_k(rng, owners):
    lamC = R4.Lamport(rng)
    owners.append(lamC)
    i0, l0 = R5.owner_coin(rng, owners)
    a0, s0 = R5.anchor_coin(rng)
    P = {'version': 3, 'locktime': rng.randrange(0, 800000), 'vin': [i0, a0],
         'vout': [R4.out(99000, R4.pq_spk(lamC)), R5.change(rng)]}
    R5.sign42(P, 0, l0, 1)
    R4.sign_tx(P, [None, ('schnorr', s0, 0x00)])
    a2, ask2 = R5.anchor_coin(rng)
    C = {'version': 3, 'locktime': 0, 'vin': [spend(P, 0, 'pq'), a2],
         'vout': [R5.pay(rng), R5.change(rng)]}
    R5.sign42(C, 0, lamC, 1)
    R4.sign_tx(C, [None, ('schnorr', ask2, 0x00)])
    tid = R4.txid(P)
    mall = sum(1 for c in R6.third_party_variants(P, rng) if V(c)[0] and R4.txid(c) != tid)
    r = {'parent_valid': V(P)[0], 'child_valid': V(C)[0], 'third_party_retxid_zero': mall == 0}
    admits = presign_ok(P, {i0['spk'], a0['spk'], R4.pq_spk(lamC), a2['spk']})
    return r, admits, mall > 0


# ---------------- abstract liveness model ----------------

def z3_kill(victim_anchor, adversary_controls, hash_type, tx_inputs):
    # Can a party other than owner 1 make owner 1's signature permanently
    # invalid by spending, elsewhere, an outpoint it controls?
    s = z3.Solver()
    names = ['o0', 'o1', 'a0', 'a1', 'p']
    spent = {n: z3.Bool('spent_' + n) for n in names}
    for n in names:
        if n not in adversary_controls:
            s.add(z3.Not(spent[n]))
    if hash_type == 0x42:
        dead = z3.Or(spent['o1'], spent[victim_anchor])
    else:
        dead = z3.Or([spent[n] for n in tx_inputs])
    s.add(dead)
    return str(s.check())


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    owners, failures, res, scen = [], [], {}, {}

    def tally(name, r, admits, attacked):
        a = res.setdefault(name, {})
        for k, v in r.items():
            a[k] = a.get(k, 0) + int(bool(v))
        s = scen.setdefault(name, {'rule_admits': 0, 'attack_succeeded': 0, 'admitted_and_attacked': 0})
        s['rule_admits'] += int(bool(admits))
        s['attack_succeeded'] += int(bool(attacked))
        s['admitted_and_attacked'] += int(bool(admits and attacked))

    weights = None
    for _ in range(T):
        tally('L_shared_anchor_strand', *shared_strand(rng, owners))
        tally('LS_self_anchor_strand', *self_strand(rng, owners))
        tally('MP_0x01_partner_doublespend', *mp01_strand(rng, owners))
        tally('chain_LS_parent_partner_conflict', *chain_ls(rng, owners))
        tally('chain_K_wallet_exclusive_control', *chain_k(rng, owners))
        if weights is None:
            l, _ = R5.build_l(rng, owners)
            ls, _, _ = build_ls(rng, owners)
            wl, wls = R6.weight(l), R6.weight(ls)
            weights = {'L_shared_two_owner_wu': wl, 'LS_self_two_owner_wu': wls,
                       'LS_minus_L_wu': wls - wl, 'LS_minus_L_vbytes': round((wls - wl) / 4, 2),
                       'anchor_input_wu': R4.input_weight(ls['vin'][3]),
                       'L_valid': V(l)[0], 'LS_valid': V(ls)[0]}

    expect = {'L_shared_anchor_strand': (0, T),
              'LS_self_anchor_strand': (T, 0),
              'MP_0x01_partner_doublespend': (0, T),
              'chain_LS_parent_partner_conflict': (0, T),
              'chain_K_wallet_exclusive_control': (T, 0)}
    for name, (adm, att) in expect.items():
        s = scen[name]
        if s['rule_admits'] != adm or s['attack_succeeded'] != att or s['admitted_and_attacked'] != 0:
            failures.append('scenario %s %s' % (name, s))
    for name, a in res.items():
        for k, v in a.items():
            if v != T:
                failures.append('%s %s %d/%d' % (name, k, v, T))
    if not (weights['L_valid'] and weights['LS_valid']) or weights['LS_minus_L_wu'] <= 0:
        failures.append('weights %s' % weights)

    adv = ['o0', 'a0', 'p']
    zq = {'L_shared_0x42_partner_kills_owner1': z3_kill('a0', adv, 0x42, []),
          'LS_self_0x42_partner_kills_owner1': z3_kill('a1', adv, 0x42, []),
          'MP_0x01_partner_kills_owner': z3_kill(None, adv, 0x01, ['o1', 'p']),
          'LS_owner1_can_retire_own_anchor': z3_kill('a1', ['a1'], 0x42, [])}
    zexp = {'L_shared_0x42_partner_kills_owner1': 'sat',
            'LS_self_0x42_partner_kills_owner1': 'unsat',
            'MP_0x01_partner_kills_owner': 'sat',
            'LS_owner1_can_retire_own_anchor': 'sat'}
    if zq != zexp:
        failures.append('z3 %s' % zq)

    twice = sum(1 for lam in owners if len(lam.signed) != 1)
    if twice:
        failures.append('one-time keys not signed exactly once: %d' % twice)

    report = {
        'proposal': 'SIT-BIP-0413 R7: R6 consensus unchanged; wallet profile W-OTS-SOLO (W-42-SELF, W-OTS-MP, W-OTS-CHAIN-2, W-OTS-FREEZE)',
        'answers': 'Red-Team OTS42-STRAND and OTS42-CHAIN (Turn 1004) under the R6 validator',
        'validator': 'specs/drafts/sit_bip_0413_r6_retire_unanchored_ots.py imported unmodified',
        'consensus_change_vs_R6': 'none',
        'seed': SEED, 'trials': T,
        'results': res, 'rule_scenarios': scen,
        'model_weights': weights, 'z3': zq,
        'owners_total': len(owners), 'owners_not_signed_exactly_once': twice,
        'rule_text': {
            'W-42-SELF': 'sign 0x42 only if vin[k] pays a wallet-held key and its prevout is confirmed or wallet-exclusive; every owner in a multi-owner tx brings its own anchor',
            'W-OTS-MP': 'never sign 0x01 with a one-time key beside an input the wallet does not hold',
            'W-OTS-CHAIN-2': 'pre-sign one-time-key children only on confirmed or wallet-exclusive parents',
            'W-OTS-FREEZE': 'a one-time key never signs a second message; an invalidated spend leaves the coin frozen',
            'withdrawn': 'R5/R6 shared-anchor 0x42 coinjoin claim; Turn 1004 fallback to 0x40/0x41 (retired in R6)'},
        'residual': 'Self-anchored coinjoins cost one extra anchor input and change output per owner. A partner can still re-txid the joint transaction by dropping out, so children are pre-signed only on wallet-exclusive or confirmed parents. Wallet rules are not consensus-enforced; a wallet that signs against a foreign anchor can still be stranded.',
        'scope': 'Real BIP-340 Schnorr and Lamport-SHA256 via unmodified R6/R5/R4; BIP-341 field scope, not byte layout; model weights; abstract Z3 liveness model; no mempool policy.',
        'elapsed_s': round(time.time() - t0, 2),
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True))
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()

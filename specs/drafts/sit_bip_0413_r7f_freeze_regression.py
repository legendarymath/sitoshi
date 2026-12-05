#!/usr/bin/env python3
'''SIT-BIP-0413 R7-F: v0.8 freeze candidate. Consensus = R6, wallet profile = R7.

Directive 9 timebox: R4 (Turn 971) through R7 (Turn 1009) used six revision turns
on this rule, so this file adds no rule. It does three things:
  1. Generalizes the R7 recovery claim from two owners to n = 1..4
     self-anchored owners. Every partner spends its own anchor elsewhere, and
     each victim must rebroadcast its original one-time signature bytes.
  2. Measures the exact weight premium of self-anchoring over a shared anchor.
     R7 left this number pending.
  3. Replays the recorded Red-Team attacks on 0413 (Turns 981 and 1004 plus the
     R7 scenarios) through the unmodified R7/R6 modules as one freeze regression.

Frozen rule set (no structural change unless the Red-Team breaks it):
  Consensus  0x01 full scope; 0x42 = sig||k||0x42, digest adds outpoint(vin[k]),
             A-1 (vin[k] carries a full-scope signature), nVersion >= 2;
             0x40/0x41 fail; external fees go through a 0x83 recipient child.
  Wallet     W-42-SELF, W-OTS-MP, W-OTS-CHAIN-2, W-OTS-FREEZE (R7 text).

Scope as R4-R7: real BIP-340 Schnorr and Lamport-SHA256 stand in for one-time
PQ keys; BIP-341 field scope, not byte layout; model weights; no mempool policy.
'''
import copy, importlib.util, json, os, random, sys, time
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
R7_PATH = os.path.join(HERE, 'sit_bip_0413_r7_self_anchored_ots.py')
SEED = 4141
T_N = int(os.environ.get('OTS_R7F_TRIALS', '8'))
T_REG = int(os.environ.get('OTS_R7F_REG', '16'))
NS = (1, 2, 3, 4)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R7 = load('sit_bip_0413_r7', R7_PATH)
R6, R5, R4 = R7.R6, R7.R5, R7.R4
V = R6.validate_r6


def build_self(rng, owners, n):
    oc = [R5.owner_coin(rng, owners) for _ in range(n)]
    ac = [R5.anchor_coin(rng) for _ in range(n)]
    tx = {'version': 3, 'locktime': rng.randrange(0, 800000),
          'vin': [c for c, _ in oc] + [c for c, _ in ac],
          'vout': [R5.pay(rng) for _ in range(n)] + [R5.change(rng) for _ in range(n)]}
    for i, (_, lam) in enumerate(oc):
        R5.sign42(tx, i, lam, n + i)
    R4.sign_tx(tx, [None] * n + [('schnorr', sk, 0x00) for _, sk in ac])
    return tx, [sk for _, sk in ac]


def build_shared(rng, owners, n):
    oc = [R5.owner_coin(rng, owners) for _ in range(n)]
    a, ask = R5.anchor_coin(rng)
    tx = {'version': 3, 'locktime': rng.randrange(0, 800000),
          'vin': [c for c, _ in oc] + [a],
          'vout': [R5.pay(rng) for _ in range(n)] + [R5.change(rng)]}
    for i, (_, lam) in enumerate(oc):
        R5.sign42(tx, i, lam, n)
    R4.sign_tx(tx, [None] * n + [('schnorr', ask, 0x00)])
    return tx, ask


def self_case(rng, owners, n):
    tx, sks = build_self(rng, owners, n)
    r = {'parent_valid': int(V(tx)[0]), 'victims': n, 'partner_anchor_spends': 0,
         'partner_anchor_spends_valid': 0, 'victim_recovered': 0,
         'victim_sig_verbatim': 0, 'recovery_disjoint': 0, 'w42_self_admits': 0}
    for i in range(n):
        spent = set()
        for j in range(n):
            if j == i:
                continue
            x = {'version': 2, 'locktime': 0, 'vin': [copy.deepcopy(tx['vin'][n + j])],
                 'vout': [R7.rand_out(rng, 49000)]}
            R4.sign_tx(x, [('schnorr', sks[j], 0x00)])
            r['partner_anchor_spends'] += 1
            r['partner_anchor_spends_valid'] += int(V(x)[0])
            spent |= R7.ops(x)
        v = {'version': 3, 'locktime': 0,
             'vin': [copy.deepcopy(tx['vin'][i]), copy.deepcopy(tx['vin'][n + i])],
             'vout': [copy.deepcopy(tx['vout'][i]), copy.deepcopy(tx['vout'][n + i])]}
        R5.set_hint(v, 0, 1)
        R4.sign_tx(v, [None, ('schnorr', sks[i], 0x00)])
        r['victim_recovered'] += int(V(v)[0])
        r['victim_sig_verbatim'] += int(R7.sig_bytes(v['vin'][0]) == R7.sig_bytes(tx['vin'][i]))
        r['recovery_disjoint'] += int(not (R7.ops(v) & spent))
        wallet = {tx['vin'][i]['spk'], tx['vin'][n + i]['spk']}
        r['w42_self_admits'] += int(R7.w42_self(tx['vin'][n + i], wallet))
    tid = R4.txid(tx)
    vs = R6.third_party_variants(tx, rng)
    r['third_party_variants'] = len(vs)
    r['third_party_retxid_valid'] = sum(1 for c in vs if V(c)[0] and R4.txid(c) != tid)
    return r


def shared_case(rng, owners, n):
    tx, ask = build_shared(rng, owners, n)
    r = {'parent_valid': int(V(tx)[0]), 'victims': n, 'w42_self_admits': 0,
         'victim_verbatim_rejected': 0}
    x = {'version': 2, 'locktime': 0, 'vin': [copy.deepcopy(tx['vin'][n])],
         'vout': [R7.rand_out(rng, 49000)]}
    R4.sign_tx(x, [('schnorr', ask, 0x00)])
    r['holder_anchor_spend_valid'] = int(V(x)[0])
    for i in range(n):
        na, nsk = R5.anchor_coin(rng)
        v = {'version': 3, 'locktime': 0, 'vin': [copy.deepcopy(tx['vin'][i]), na],
             'vout': [copy.deepcopy(tx['vout'][i]), R5.change(rng)]}
        R5.set_hint(v, 0, 1)
        R4.sign_tx(v, [None, ('schnorr', nsk, 0x00)])
        r['victim_verbatim_rejected'] += int(V(v) == (False, 'input0'))
        r['w42_self_admits'] += int(R7.w42_self(tx['vin'][n], {tx['vin'][i]['spk']}))
    return r


def add(acc, r):
    for k, v in r.items():
        acc[k] = acc.get(k, 0) + v


def weights(rng, owners):
    ws, wsh, valid = {}, {}, True
    anchor_in_wu = change_out_wu = None
    for n in NS:
        ts, _ = build_self(rng, owners, n)
        th, _ = build_shared(rng, owners, n)
        valid = valid and V(ts)[0] and V(th)[0]
        ws[n], wsh[n] = R6.weight(ts), R6.weight(th)
        if n == 2:
            anchor_in_wu = R4.input_weight(ts['vin'][3])
            change_out_wu = 4 * len(R4.ser_out(ts['vout'][3]))
    prem = {n: ws[n] - wsh[n] for n in NS}
    return {'self_wu': ws, 'shared_wu': wsh, 'premium_wu': prem,
            'self_step_wu': {n: ws[n] - ws[n - 1] for n in NS if n > 1},
            'shared_step_wu': {n: wsh[n] - wsh[n - 1] for n in NS if n > 1},
            'premium_per_extra_owner_wu': prem[2],
            'premium_per_extra_owner_vbytes': round(prem[2] / 4, 2),
            'anchor_input_wu_R4': anchor_in_wu, 'change_output_wu': change_out_wu,
            'linear': all(prem[n] == (n - 1) * prem[2] for n in NS),
            'all_valid': bool(valid)}


def regression(rng, owners):
    table = [('L_shared_anchor_strand', R7.shared_strand, 0, 1),
             ('LS_self_anchor_strand', R7.self_strand, 1, 0),
             ('MP_0x01_partner_doublespend', R7.mp01_strand, 0, 1),
             ('chain_LS_parent_partner_conflict', R7.chain_ls, 0, 1),
             ('chain_K_wallet_exclusive_control', R7.chain_k, 1, 0)]
    out = {name: {'rule_admits': 0, 'attack_succeeded': 0, 'admitted_and_attacked': 0,
                  'expected_admits': adm * T_REG, 'expected_attacks': att * T_REG}
           for name, _, adm, att in table}
    for _ in range(T_REG):
        for name, fn, _, _ in table:
            _r, admits, attacked = fn(rng, owners)
            o = out[name]
            o['rule_admits'] += int(bool(admits))
            o['attack_succeeded'] += int(bool(attacked))
            o['admitted_and_attacked'] += int(bool(admits and attacked))
    retired = {'E_ots40_parent_valid_R6': 0, 'E_reanchor_valid_R6': 0,
               'G_ots41_parent_valid_R6': 0, 'G_reanchor_valid_R6': 0}
    for _ in range(T_REG):
        for cls, tag in (('E_ots40_all_sponsor', 'E'), ('G_ots41_all_sponsor_v3', 'G')):
            tx, o = R4.build(cls, rng)
            owners.extend(o)
            pk = 'E_ots40_parent_valid_R6' if tag == 'E' else 'G_ots41_parent_valid_R6'
            retired[pk] += int(V(tx)[0])
            retired[tag + '_reanchor_valid_R6'] += int(V(R5.reanchor(tx, [0], rng))[0])
    return out, retired


def z3_live(n, victim, mode):
    s = z3.Solver()
    o = [z3.Bool('o%d' % k) for k in range(n)]
    s.add(z3.Not(o[victim]))
    if mode == 'self':
        a = [z3.Bool('a%d' % k) for k in range(n)]
        s.add(z3.Not(a[victim]))
        dead = z3.Or(o[victim], a[victim])
    elif mode == 'shared':
        dead = z3.Or(o[victim], z3.Bool('a_holder'))
    else:
        p = [z3.Bool('p%d' % k) for k in range(n)]
        dead = z3.Or(o + p)
    s.add(dead)
    return str(s.check())


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    owners, failures = [], []
    self_res = {n: {} for n in NS}
    shared_res = {n: {} for n in NS if n >= 2}
    for _ in range(T_N):
        for n in NS:
            add(self_res[n], self_case(rng, owners, n))
            if n >= 2:
                add(shared_res[n], shared_case(rng, owners, n))
    for n, a in self_res.items():
        vic = a['victims']
        if a['parent_valid'] != T_N or vic != n * T_N:
            failures.append('self n=%d parent/victims %s' % (n, a))
        for k in ('victim_recovered', 'victim_sig_verbatim', 'recovery_disjoint', 'w42_self_admits'):
            if a[k] != vic:
                failures.append('self n=%d %s %d/%d' % (n, k, a[k], vic))
        if a['partner_anchor_spends_valid'] != a['partner_anchor_spends']:
            failures.append('self n=%d partner spends %s' % (n, a))
        if a['third_party_retxid_valid'] != 0 or a['third_party_variants'] == 0:
            failures.append('self n=%d third party %s' % (n, a))
    for n, a in shared_res.items():
        if (a['parent_valid'] != T_N or a['holder_anchor_spend_valid'] != T_N
                or a['victim_verbatim_rejected'] != a['victims'] or a['w42_self_admits'] != 0):
            failures.append('shared n=%d %s' % (n, a))

    w = weights(rng, owners)
    if not (w['all_valid'] and w['linear']) or w['premium_wu'][1] != 0 or w['premium_per_extra_owner_wu'] <= 0:
        failures.append('weights %s' % w)

    reg, retired = regression(rng, owners)
    for name, o in reg.items():
        if (o['rule_admits'] != o['expected_admits'] or o['attack_succeeded'] != o['expected_attacks']
                or o['admitted_and_attacked'] != 0):
            failures.append('regression %s %s' % (name, o))
    if any(v != 0 for v in retired.values()):
        failures.append('retired %s' % retired)

    zq = {}
    for n in range(2, 7):
        for mode in ('self', 'shared', 'mp01'):
            res = sorted({z3_live(n, v, mode) for v in range(n)})
            zq['%s_n%d' % (mode, n)] = res[0] if len(res) == 1 else 'mixed'
    for k, v in zq.items():
        want = 'unsat' if k.startswith('self_') else 'sat'
        if v != want:
            failures.append('z3 %s=%s' % (k, v))

    twice = sum(1 for lam in owners if len(lam.signed) != 1)
    if twice:
        failures.append('one-time keys not signed exactly once: %d' % twice)

    report = {
        'proposal': 'SIT-BIP-0413 R7-F: freeze candidate for v0.8 (R6 consensus + R7 wallet profile); no new rule',
        'validator': 'specs/drafts/sit_bip_0413_r7_self_anchored_ots.py (and its R6/R5/R4) imported unmodified',
        'seed': SEED, 'trials_per_n': T_N, 'regression_trials': T_REG,
        'self_anchored_recovery': {str(n): a for n, a in self_res.items()},
        'shared_anchor_control': {str(n): a for n, a in shared_res.items()},
        'model_weights': {k: ({str(i): x for i, x in v.items()} if isinstance(v, dict) else v)
                          for k, v in w.items()},
        'red_team_regression': reg, 'retired_hash_types': retired, 'z3_liveness': zq,
        'owners_total': len(owners), 'owners_not_signed_exactly_once': twice,
        'frozen_rule_set': {
            'consensus': '0x01 full scope; 0x42 sig||k||0x42 with outpoint(vin[k]) in digest, A-1, nVersion>=2; 0x40/0x41 fail; external fee via 0x83 child',
            'wallet': 'W-42-SELF, W-OTS-MP, W-OTS-CHAIN-2, W-OTS-FREEZE (R7 text)',
            'change_policy': 'no structural revision for v0.8 unless the Red-Team demonstrates a new break'},
        'residual': 'Wallet rules are not consensus-enforced. A partner can still re-txid a joint transaction by dropping out, so children are pre-signed only on wallet-exclusive or confirmed parents. Each extra owner pays the measured premium. Lamport-SHA256 stands in for the one-time PQ signature; the premium (anchor input + change output) does not depend on signature size.',
        'scope': 'Real BIP-340 Schnorr and Lamport-SHA256; BIP-341 field scope, not byte layout; model weights; abstract Z3 liveness model; no mempool policy.',
        'elapsed_s': round(time.time() - t0, 2),
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True))
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()

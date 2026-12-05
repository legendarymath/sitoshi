#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0413 R5 (Turn 996): hash type 0x42 and W-OTS-CHAIN.

R5 closes third-party re-anchoring. This audit checks the new liveness cost.
A 0x42 signature commits to one anchor outpoint. Once that outpoint is spent
elsewhere, or the transaction that created it is replaced, the signature can
never validate again. A one-time key cannot sign a second message safely, so
the owner must either reuse the key or leave the coin frozen.

Finding OTS42-STRAND. In R5's own two-owner coinjoin (case L), the anchor
holder can confirm a valid transaction containing only owner 0 and the anchor.
Owner 1's signature is then permanently dead. R5 tested a split only with a
third-party anchor. Control: 0x40 owners recover with their original witness.

Finding OTS42-CHAIN. W-OTS-CHAIN branch (b) allows pre-signing children of a
0x42 parent whose anchor the wallet holds. Any co-input outside the wallet's
control lets someone else conflict the parent: anyone can re-anchor a 0x40
co-input, and a partner can double-spend its own 0x00 input. The holder then
rebuilds the parent under a new txid. Pre-signed children die, and so does any
0x42 spend whose anchor is an output of that parent.

Proposed wallet rules (no consensus change):
  W-42-ANCHOR: sign 0x42 only if the wallet holds the anchor key and the
    anchor prevout is confirmed or created by a wallet-exclusive transaction.
  W-OTS-CHAIN-2: pre-sign a one-time-key child only on a confirmed parent or a
    wallet-exclusive parent (every input wallet-held, none signed 0x40/0x41).
  Owners who do not hold the anchor in a multi-party transaction use 0x40/0x41.

Consequence model: exact WOTS+ (n=16, w=16, len=35) forgery probability after
two signatures under one key, computed by DP. The DP is checked against brute
force on a 2-byte instance. Lamport-256 is shown for comparison. The model
uses real BIP-340 Schnorr and Lamport-SHA256 through the unmodified R5/R4
modules. It checks BIP-341 field scope, not byte layout or mempool policy.
'''
import copy, hashlib, importlib.util, json, math, os, random, statistics, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
R5_PATH = os.path.join(REPO, 'specs', 'drafts', 'sit_bip_0413_r5_committed_anchor_ots.py')
SEED = 4138
T = int(os.environ.get('OTS42_STRAND_TRIALS', '16'))
PAIRS = int(os.environ.get('OTS42_WOTS_PAIRS', '4096'))


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R5 = load(R5_PATH, 'sit_bip_0413_r5')
R4 = R5.R4


def spend(tx, j, kind):
    o = tx['vout'][j]
    return {'txid': R4.txid(tx), 'vout': j, 'seq': 0xfffffffd, 'amount': o['value'],
            'spk': o['spk'], 'kind': kind, 'witness': []}


def ops(tx):
    return {(i['txid'], i['vout']) for i in tx['vin']}


def is_ots40(i):
    w = i['witness']
    return i['kind'] == 'pq' and len(w) == 1 and len(w[0]) == R5.LLEN + 1 and w[0][-1] in (0x40, 0x41)


def wallet_exclusive(tx, wallet):
    return all(i['spk'] in wallet and not is_ots40(i) for i in tx['vin'])


def presign_ok(parent, wallet, confirmed=False):
    return confirmed or wallet_exclusive(parent, wallet)


def sign42_ok(anchor, wallet, anchor_parent=None):
    if anchor['spk'] not in wallet:
        return False
    return anchor_parent is None or wallet_exclusive(anchor_parent, wallet)


def strand42(rng, owners):
    l, ask = R5.build_l(rng, owners)
    lam0, lam1 = owners[-2], owners[-1]
    r = {'parent_valid': R5.validate_r5(l)[0]}
    s = {'version': 3, 'locktime': l['locktime'],
         'vin': [copy.deepcopy(l['vin'][0]), copy.deepcopy(l['vin'][2])],
         'vout': [copy.deepcopy(l['vout'][0]), R4.out(45000, R4.tr_spk(rng.randbytes(32)))]}
    R5.set_hint(s, 0, 1)
    R4.sign_tx(s, [None, ('schnorr', ask, 0x00)])
    r['holder_strand_valid'] = R5.validate_r5(s)[0]
    r['strand_spends_anchor'] = (l['vin'][2]['txid'], l['vin'][2]['vout']) in ops(s)
    r['owner0_signed_once'] = len(lam0.signed) == 1
    na, nsk = R5.anchor_coin(rng)
    v = {'version': 3, 'locktime': 0, 'vin': [copy.deepcopy(l['vin'][1]), na],
         'vout': [copy.deepcopy(l['vout'][1]), R5.change(rng)]}
    R5.set_hint(v, 0, 1)
    R4.sign_tx(v, [None, ('schnorr', nsk, 0x00)])
    r['victim_old_witness_rejected'] = R5.validate_r5(v) == (False, 'input0')
    R5.sign42(v, 0, lam1, 1)
    r['victim_resign_valid'] = R5.validate_r5(v)[0]
    r['victim_key_signed_twice'] = len(lam1.signed) == 2
    diff = bin(R4.b2i(lam1.signed[0]) ^ R4.b2i(lam1.signed[1])).count('1')
    wallet = {l['vin'][1]['spk']}
    admits = sign42_ok(l['vin'][2], wallet)
    succeeded = r['holder_strand_valid'] and r['victim_old_witness_rejected']
    return r, admits, succeeded, diff


def strand40(rng, owners):
    i0, l0 = R5.owner_coin(rng, owners)
    i1, l1 = R5.owner_coin(rng, owners)
    i2, ask = R5.anchor_coin(rng)
    tx = {'version': 3, 'locktime': rng.randrange(0, 800000), 'vin': [i0, i1, i2],
          'vout': [R5.pay(rng), R5.pay(rng), R5.change(rng)]}
    R4.sign_tx(tx, [('pq', l0, 0x40), ('pq', l1, 0x40), ('schnorr', ask, 0x00)])
    r = {'parent_valid': R5.validate_r5(tx)[0]}
    s = {'version': 3, 'locktime': tx['locktime'],
         'vin': [copy.deepcopy(tx['vin'][0]), copy.deepcopy(tx['vin'][2])],
         'vout': [copy.deepcopy(tx['vout'][0]), R4.out(45000, R4.tr_spk(rng.randbytes(32)))]}
    R4.sign_tx(s, [None, ('schnorr', ask, 0x00)])
    r['holder_strand_valid'] = R5.validate_r5(s)[0]
    na, nsk = R5.anchor_coin(rng)
    v = {'version': 3, 'locktime': 0, 'vin': [copy.deepcopy(tx['vin'][1]), na],
         'vout': [copy.deepcopy(tx['vout'][1]), R5.change(rng)]}
    R4.sign_tx(v, [None, ('schnorr', nsk, 0x00)])
    r['victim_recovers_verbatim'] = R5.validate_r5(v)[0] and v['vin'][0]['witness'] == tx['vin'][1]['witness']
    r['victim_signed_once'] = len(l1.signed) == 1
    return r, True, not r['victim_recovers_verbatim']


def chain(rng, owners, partner):
    i0, lam0 = R5.owner_coin(rng, owners)
    i1, ask = R5.anchor_coin(rng)
    lamC = R4.Lamport(rng)
    owners.append(lamC)
    csk = rng.randrange(1, R4.N)
    cspk = R4.tr_spk(R4.schnorr_pub(csk))
    vin, vout = [i0, i1], [R4.out(99000, R4.pq_spk(lamC)), R4.out(40000, cspk)]
    signers = [None, ('schnorr', ask, 0x00)]
    psk = None
    if partner == '0x40':
        i2, lamP = R5.owner_coin(rng, owners)
        vin.append(i2); vout.append(R5.pay(rng)); signers.append(('pq', lamP, 0x40))
    elif partner == '0x00':
        i2, psk = R5.anchor_coin(rng, 100000)
        vin.append(i2); vout.append(R5.pay(rng)); signers.append(('schnorr', psk, 0x00))
    P = {'version': 3, 'locktime': rng.randrange(0, 800000), 'vin': vin, 'vout': vout}
    R5.sign42(P, 0, lam0, 1)
    R4.sign_tx(P, signers)
    a2, ask2 = R5.anchor_coin(rng)
    C = {'version': 3, 'locktime': 0, 'vin': [spend(P, 0, 'pq'), a2], 'vout': [R5.pay(rng), R5.change(rng)]}
    R5.sign42(C, 0, lamC, 1)
    R4.sign_tx(C, [None, ('schnorr', ask2, 0x00)])
    iD, lamD = R5.owner_coin(rng, owners)
    D = {'version': 3, 'locktime': 0, 'vin': [iD, spend(P, 1, 'schnorr')],
         'vout': [R5.pay(rng), R4.out(30000, R4.tr_spk(rng.randbytes(32)))]}
    R5.sign42(D, 0, lamD, 1)
    R4.sign_tx(D, [None, ('schnorr', csk, 0x00)])
    r = {'parent_valid': R5.validate_r5(P)[0], 'child_valid': R5.validate_r5(C)[0],
         'anchor_from_parent_valid': R5.validate_r5(D)[0]}
    wallet = {i0['spk'], i1['spk'], R4.pq_spk(lamC), cspk, a2['spk'], iD['spk']}
    admits = presign_ok(P, wallet) and sign42_ok(a2, wallet) and sign42_ok(D['vin'][1], wallet, P)
    r['r5_wots_chain_b_admits'] = sign42_ok(i1, wallet)
    if partner == '0x40':
        Xs = [R5.reanchor(P, [2], rng)]
    elif partner == '0x00':
        X = {'version': 2, 'locktime': 0, 'vin': [copy.deepcopy(P['vin'][2])],
             'vout': [R4.out(99000, R4.tr_spk(rng.randbytes(32)))]}
        R4.sign_tx(X, [('schnorr', psk, 0x00)])
        Xs = [X]
    else:
        Xs = [R5.reanchor(P, [0], rng), R5.reanchor(P, [0], rng, retarget=True)]
    conflict = any(R5.validate_r5(X)[0] and (ops(X) & ops(P)) for X in Xs)
    r['conflict_valid'] = conflict
    succeeded = False
    if conflict:
        Pp = {'version': 3, 'locktime': P['locktime'],
              'vin': [copy.deepcopy(P['vin'][0]), copy.deepcopy(P['vin'][1])],
              'vout': [copy.deepcopy(P['vout'][0]), copy.deepcopy(P['vout'][1])]}
        R4.sign_tx(Pp, [None, ('schnorr', ask, 0x00)])
        r['rebuilt_parent_valid'] = R5.validate_r5(Pp)[0]
        r['rebuilt_txid_changed'] = R4.txid(Pp) != R4.txid(P)
        Cp = copy.deepcopy(C)
        Cp['vin'][0]['txid'] = R4.txid(Pp)
        R4.sign_tx(Cp, [None, ('schnorr', ask2, 0x00)])
        Dp = copy.deepcopy(D)
        Dp['vin'][1]['txid'] = R4.txid(Pp)
        R4.sign_tx(Dp, [None, ('schnorr', csk, 0x00)])
        r['child_stale_rejected'] = R5.validate_r5(Cp) == (False, 'input0')
        r['anchor_owner_stale_rejected'] = R5.validate_r5(Dp) == (False, 'input0')
        R5.sign42(Cp, 0, lamC, 1)
        R5.sign42(Dp, 0, lamD, 1)
        r['forced_resign_valid'] = R5.validate_r5(Cp)[0] and R5.validate_r5(Dp)[0]
        r['keys_signed_twice'] = len(lamC.signed) == 2 and len(lamD.signed) == 2
        succeeded = r['child_stale_rejected'] and r['anchor_owner_stale_rejected']
    return r, admits, succeeded


# ---------------- WOTS+ two-signature forgery model ----------------

def wparams(nbytes):
    len1 = 2 * nbytes
    len2 = 1
    while 16 ** len2 <= 15 * len1:
        len2 += 1
    return len1, len2


def csum_digits(c, len2):
    return [(c >> (4 * (len2 - 1 - j))) & 15 for j in range(len2)]


def full_digits(dg, len1, len2):
    d = []
    for b in dg:
        d += [b >> 4, b & 15]
    d = d[:len1]
    return d + csum_digits(sum(15 - x for x in d), len2)


def forge_count_exact(mins, len1, len2):
    dist = {0: 1}
    for i in range(len1):
        nd = {}
        for s, c in dist.items():
            for t in range(mins[i], 16):
                nd[s + 15 - t] = nd.get(s + 15 - t, 0) + c
        dist = nd
    return sum(c for s, c in dist.items()
               if all(x >= m for x, m in zip(csum_digits(s, len2), mins[len1:])))


def forge_brute(mins, nbytes, len1, len2):
    n = 0
    for v in range(256 ** nbytes):
        t = full_digits(v.to_bytes(nbytes, 'big'), len1, len2)
        if all(a >= b for a, b in zip(t, mins)):
            n += 1
    return n


L1, L2 = wparams(16)
CD = np.array([csum_digits(c, L2) for c in range(15 * L1 + 1)])


def forge_prob(mins):
    dist = np.array([1.0])
    for i in range(L1):
        dist = np.convolve(dist, np.full(16 - mins[i], 1.0 / 16))
    mask = (CD[:len(dist)] >= np.array(mins[L1:])).all(axis=1)
    return float(dist[mask].sum())


def work_bits(p):
    pn = p - 2.0 * 16.0 ** -L1
    return 128.0 if pn <= 16.0 ** -L1 else min(128.0, -math.log2(pn))


def F(x):
    return hashlib.sha256(b'\x00' + x).digest()[:16]


def wchain(x, s):
    for _ in range(s):
        x = F(x)
    return x


def wdig(msg):
    return full_digits(hashlib.sha256(msg).digest()[:16], L1, L2)


def wots_model(rng):
    out, fails = {}, []
    sl1, sl2 = wparams(2)
    mism = 0
    for _ in range(24):
        a, b = rng.randbytes(2), rng.randbytes(2)
        m = [min(x, y) for x, y in zip(full_digits(a, sl1, sl2), full_digits(b, sl1, sl2))]
        mism += forge_count_exact(m, sl1, sl2) != forge_brute(m, 2, sl1, sl2)
    out['dp_vs_bruteforce_n2_mismatches'] = mism
    if mism:
        fails.append('dp brute mismatch %d' % mism)
    one = forge_count_exact(full_digits(rng.randbytes(16), L1, L2), L1, L2)
    out['n16_one_signature_forgeable_digests'] = one
    if one != 1:
        fails.append('one-sig baseline %d' % one)
    msgs = [(rng.randbytes(32), rng.randbytes(32)) for _ in range(PAIRS)]
    works, lam, best = [], [], None
    for k, (m1, m2) in enumerate(msgs):
        d1, d2 = wdig(m1), wdig(m2)
        mins = [min(x, y) for x, y in zip(d1, d2)]
        if k < 6:
            ex = forge_count_exact(mins, L1, L2) / 16 ** L1
            if abs(forge_prob(mins) - ex) > 1e-9 * ex:
                fails.append('float vs exact pair %d' % k)
        w = work_bits(forge_prob(mins))
        works.append(w)
        if best is None or w < best[0]:
            best = (w, k)
        h1 = hashlib.sha256(m1).digest(); h2 = hashlib.sha256(m2).digest()
        lam.append(256 - bin(int.from_bytes(h1, 'big') ^ int.from_bytes(h2, 'big')).count('1'))
    ws = sorted(works)
    out['wots_n16_w16_two_sig_work_bits'] = {
        'pairs': PAIRS, 'median': round(statistics.median(ws), 2),
        'p10': round(ws[PAIRS // 10], 2), 'p90': round(ws[9 * PAIRS // 10], 2), 'min': round(ws[0], 2),
        'frac_le_32': round(sum(w <= 32 for w in ws) / PAIRS, 4),
        'frac_le_64': round(sum(w <= 64 for w in ws) / PAIRS, 4)}
    out['lamport256_two_sig_work_bits'] = {'median': statistics.median(lam), 'min': min(lam)}
    if not statistics.median(ws) < 64:
        fails.append('wots median not below 64')
    if not statistics.median(lam) >= 100:
        fails.append('lamport median')
    demo = {'selected': 'easiest of %d owner pairs' % PAIRS, 'work_bits': round(best[0], 2), 'attempted': False}
    if best[0] <= 18:
        m1, m2 = msgs[best[1]]
        sk = [rng.randbytes(16) for _ in range(L1 + L2)]
        pk = [wchain(s, 15) for s in sk]
        d1, d2 = wdig(m1), wdig(m2)
        s1 = [wchain(s, x) for s, x in zip(sk, d1)]
        s2 = [wchain(s, x) for s, x in zip(sk, d2)]
        mins = [min(x, y) for x, y in zip(d1, d2)]
        src = [a if x <= y else b for a, b, x, y in zip(s1, s2, d1, d2)]
        cap = int(2 ** (best[0] + 4))
        demo.update({'attempted': True, 'cap': cap, 'found': False})
        for ctr in range(cap):
            msg = b'attacker-tx-' + ctr.to_bytes(8, 'big')
            t = wdig(msg)
            if all(a >= b for a, b in zip(t, mins)):
                forged = [wchain(s, a - b) for s, a, b in zip(src, t, mins)]
                ok = all(wchain(f, 15 - a) == p for f, a, p in zip(forged, t, pk))
                demo.update({'found': True, 'tries': ctr + 1, 'forgery_verifies': ok,
                             'distinct_from_signed': msg not in (m1, m2)})
                if not ok:
                    fails.append('forgery failed to verify')
                break
    out['real_wots_forgery_demo'] = demo
    return out, fails


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    owners, failures, res = [], [], {}
    scen = {}

    def tally(name, r, admits, succ):
        a = res.setdefault(name, {})
        for k, v in r.items():
            a[k] = a.get(k, 0) + bool(v)
        s = scen.setdefault(name, {'rule_admits': 0, 'attack_succeeded': 0, 'admitted_and_attacked': 0})
        s['rule_admits'] += admits
        s['attack_succeeded'] += succ
        s['admitted_and_attacked'] += admits and succ

    diffs = []
    for _ in range(T):
        r, a, s, d = strand42(rng, owners); tally('L_0x42_holder_strand', r, a, s); diffs.append(d)
        r, a, s = strand40(rng, owners); tally('L_0x40_holder_strand_control', r, a, s)
        for p in ('0x40', '0x00', 'none'):
            r, a, s = chain(rng, owners, p)
            tally('chain_partner_' + p, r, a, s)

    for k in ('parent_valid', 'holder_strand_valid', 'strand_spends_anchor', 'owner0_signed_once',
              'victim_old_witness_rejected', 'victim_resign_valid', 'victim_key_signed_twice'):
        if res['L_0x42_holder_strand'].get(k) != T:
            failures.append('strand42 %s' % k)
    for k in ('parent_valid', 'holder_strand_valid', 'victim_recovers_verbatim', 'victim_signed_once'):
        if res['L_0x40_holder_strand_control'].get(k) != T:
            failures.append('strand40 %s' % k)
    for p in ('0x40', '0x00'):
        for k in ('parent_valid', 'child_valid', 'anchor_from_parent_valid', 'r5_wots_chain_b_admits',
                  'conflict_valid', 'rebuilt_parent_valid', 'rebuilt_txid_changed', 'child_stale_rejected',
                  'anchor_owner_stale_rejected', 'forced_resign_valid', 'keys_signed_twice'):
            if res['chain_partner_' + p].get(k) != T:
                failures.append('chain %s %s' % (p, k))
    rn = res['chain_partner_none']
    if rn.get('conflict_valid', 0) != 0 or rn.get('child_valid') != T or rn.get('anchor_from_parent_valid') != T:
        failures.append('wallet-exclusive control %s' % rn)
    for name, s in scen.items():
        if s['admitted_and_attacked']:
            failures.append('rule admits attacked scenario %s' % name)
    for name in ('L_0x42_holder_strand', 'chain_partner_0x40', 'chain_partner_0x00'):
        if scen[name]['attack_succeeded'] != T or scen[name]['rule_admits'] != 0:
            failures.append('rule/attack %s %s' % (name, scen[name]))
    for name in ('L_0x40_holder_strand_control', 'chain_partner_none'):
        if scen[name]['rule_admits'] != T or scen[name]['attack_succeeded'] != 0:
            failures.append('control %s %s' % (name, scen[name]))
    twice = sum(1 for l in owners if len(l.signed) == 2)
    over = sum(1 for l in owners if len(l.signed) > 2)
    if twice != 5 * T or over:
        failures.append('reuse count %d (want %d) over %d' % (twice, 5 * T, over))

    wots, wf = wots_model(rng)
    failures += wf
    report = {
        'audit': 'SIT-BIP-0413 R5 (Turn 996) hash type 0x42, A-1 and W-OTS-CHAIN',
        'validator': 'specs/drafts/sit_bip_0413_r5_committed_anchor_ots.py imported unmodified',
        'seed': SEED, 'trials': T, 'results': res, 'rule_scenarios': scen,
        'strand_victim_lamport_digest_hamming_median': statistics.median(diffs),
        'one_time_keys_forced_to_sign_twice': twice,
        'forgery_model': wots,
        'findings': {
            'R5_third_party_claims': 'confirmed: third-party re-anchor rejected; wallet-exclusive 0x42 parent admits no conflicting tx',
            'OTS42-STRAND': 'OPEN: in case L the anchor holder confirms {owner0, anchor}; owner1 0x42 signature is dead forever; recovery needs a second one-time signature',
            'OTS42-CHAIN': 'OPEN: W-OTS-CHAIN(b) admits 0x42 parents with a 0x40 co-input (anyone can conflict) or a foreign 0x00 co-input (partner can); rebuilt parent re-txids, killing pre-signed children and 0x42 spends anchored on its outputs',
            'R5_coinjoin_split_claim': 'holds only against third parties; the anchor holder can split',
            '0x40_contrast': 'stranded 0x40 owner recovers with its original witness: position-free signatures are liveness-robust',
            'scheme_scope': 'stateless SLH-DSA tolerates a second signature; Winternitz-class one-time keys (the cheap 0413 profiles) do not'},
        'required_for_R6': [
            'W-42-ANCHOR: sign 0x42 only with a wallet-held anchor whose prevout is confirmed or wallet-exclusive',
            'W-OTS-CHAIN-2: pre-sign one-time children only on confirmed or wallet-exclusive parents (no 0x40/0x41, no foreign inputs)',
            'drop the 0x42 multi-owner coinjoin claim; owners without the anchor key sign 0x40/0x41',
            'state that a one-time key whose signed spend is invalidated is frozen, never re-signed'],
        'scope': 'Real BIP-340 Schnorr and Lamport-SHA256 via unmodified R5/R4; BIP-341 field scope; no mempool policy; WOTS+ model uses SHA-256 truncated chains without tweaks; forgery work counts hash-to-digest trials.',
        'elapsed_s': round(time.time() - t0, 2),
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True))
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()

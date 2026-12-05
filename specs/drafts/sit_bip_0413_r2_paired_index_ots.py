#!/usr/bin/env python3
'''SIT-BIP-0413 R2: paired-index SIGHASH_OTS (0x40) for one-time PQ keys.

Evidence that motivates R2:
  Turn 951 (Bitcoin Core 28.0, P2TR key path) moved a SIGHASH_SINGLE|ANYONECANPAY
  signature from slot 3 to slot 0 with zero filler pairs (1,654 -> 848 WU), and
  rejected the same signature after an nLockTime change. Position does not force a
  second one-time signature. What blocks reuse is the committed nVersion/nLockTime:
  owners who signed under different values cannot share a transaction, and a
  v2-signed owner cannot join a TRUC v3 package.

R2 rule set (changes vs R1, Turn 948):
  O1  hash type 0x40 is valid only inside a SIT-BIP-0002 PQ tapleaf.
  O2  the digest commits to: epoch, hash type, spend type, outpoint, amount,
      scriptPubKey, nSequence, annex hash (if present), sha256(output[i]) where i is
      the input's own index, tapleaf hash, key version, codesep position.
      It commits to NO nVersion and NO nLockTime.
  O3  the spend is invalid if nVersion < 2 (BIP-68 stays enforceable).
  O4  (R1's canonical j-assignment) is DELETED: output index = input index, so
      indices are distinct by construction and no witness field names j.
  O5  invalid if i >= len(vout) (no legacy SIGHASH_SINGLE 'one' bug).
  Tag 'SIT-BIP-0413/OTS-R2' domain-separates it from BIP-341 TapSighash.
  P-1 (relay policy, not consensus): a transaction whose every input uses 0x40 is
      non-standard, because a third party could change nLockTime/nVersion and so its txid.

Comparator W-0 (no fork): wallets sign SINGLE|ACP with nVersion 2, nLockTime 0.

Experiments (stdlib only, deterministic seed):
  E1 rebuild survival vs BIP-341 SINGLE|ACP
  E2 batching independently signed owners (Core anti-fee-sniping locktimes)
  E3 owner self-rescue at slot 0 with a fresh sponsor
  E4 field sensitivity
  E5 output-sharing search with identical outputs vs a position-free binding
  E6 txid malleability and policy P-1
  E7 sighash message sizes
'''
import copy
import hashlib
import itertools
import json
import random
import struct
import sys
from collections import Counter

SEED = 4132
TRIALS = 2000
FAILURES = []
TAG_BIP341 = 'TapSighash'
TAG_OTS_R2 = 'SIT-BIP-0413/OTS-R2'
HT_SINGLE_ACP = 0x83
HT_OTS = 0x40
P2TR = bytes.fromhex('5120')


def check(cond, label):
    if not cond:
        FAILURES.append(label)


def sha256(b):
    return hashlib.sha256(b).digest()


def tagged(tag, msg):
    t = sha256(tag.encode())
    return sha256(t + t + msg)


def ser_spk(spk):
    return bytes([len(spk)]) + spk


def ser_out(o):
    return struct.pack('<q', o[0]) + ser_spk(o[1])


def input_fields(inp):
    spend_type = 2 | (1 if inp['annex'] is not None else 0)
    m = bytes([spend_type]) + inp['txid'] + struct.pack('<I', inp['vout'])
    m += struct.pack('<q', inp['amount']) + ser_spk(inp['spk'])
    m += struct.pack('<I', inp['seq'])
    if inp['annex'] is not None:
        m += sha256(bytes([len(inp['annex'])]) + inp['annex'])
    return m


def leaf_tail(inp):
    return inp['leaf'] + bytes([0]) + struct.pack('<I', 0xFFFFFFFF)


def msg_single_acp(tx, i):
    '''BIP-341 SigMsg, SIGHASH_SINGLE|ANYONECANPAY, script path, epoch byte included.'''
    if i >= len(tx['vout']):
        return None
    inp = tx['vin'][i]
    return (bytes([0, HT_SINGLE_ACP]) + struct.pack('<iI', tx['version'], tx['locktime'])
            + input_fields(inp) + sha256(ser_out(tx['vout'][i])) + leaf_tail(inp))


def msg_ots_r2(tx, i):
    '''SIT-BIP-0413 R2 (O2, O3, O5).'''
    if i >= len(tx['vout']) or tx['version'] < 2:
        return None
    inp = tx['vin'][i]
    return (bytes([0, HT_OTS]) + input_fields(inp)
            + sha256(ser_out(tx['vout'][i])) + leaf_tail(inp))


MSG = {'single_acp': (msg_single_acp, TAG_BIP341), 'ots_r2': (msg_ots_r2, TAG_OTS_R2)}


def digest(scheme, tx, i):
    fn, tag = MSG[scheme]
    m = fn(tx, i)
    return None if m is None else tagged(tag, m)


def digest_all(tx):
    '''Simplified SIGHASH_ALL for the sponsor: commits to version, locktime, all inputs, all outputs.'''
    m = struct.pack('<iI', tx['version'], tx['locktime'])
    for inp in tx['vin']:
        m += inp['txid'] + struct.pack('<II', inp['vout'], inp['seq']) + struct.pack('<q', inp['amount'])
    for o in tx['vout']:
        m += ser_out(o)
    return tagged(TAG_BIP341, bytes([1]) + m)


def txid(tx):
    m = struct.pack('<i', tx['version'])
    for inp in tx['vin']:
        m += inp['txid'] + struct.pack('<II', inp['vout'], inp['seq'])
    for o in tx['vout']:
        m += ser_out(o)
    m += struct.pack('<I', tx['locktime'])
    return sha256(sha256(m))


def new_spk(rng):
    return P2TR + rng.randbytes(32)


def new_input(rng, role):
    return {'txid': rng.randbytes(32), 'vout': rng.randrange(4),
            'amount': rng.randrange(10_000, 5_000_000_000), 'spk': new_spk(rng),
            'seq': 0xFFFFFFFD, 'annex': None, 'leaf': rng.randbytes(32),
            'role': role, 'sig': {}}


def sign(tx):
    for i, inp in enumerate(tx['vin']):
        if inp['role'] == 'ots':
            for s in MSG:
                inp['sig'][s] = digest(s, tx, i)
        else:
            inp['sig']['all'] = digest_all(tx)


def ots_valid(tx, i, scheme, key=None):
    d = digest(scheme, tx, i)
    return d is not None and d == tx['vin'][i]['sig'].get(key or scheme)


def sponsor_valid(tx):
    d = digest_all(tx)
    return all(inp['sig'].get('all') == d for inp in tx['vin'] if inp['role'] == 'sponsor')


def count_valid(tx, scheme, key=None):
    return sum(1 for i, inp in enumerate(tx['vin'])
               if inp['role'] == 'ots' and ots_valid(tx, i, scheme, key))


def make_coinjoin(rng, n):
    vin = [new_input(rng, 'ots') for _ in range(n)]
    vout = [(inp['amount'], new_spk(rng)) for inp in vin]
    vin.append(new_input(rng, 'sponsor'))
    vout.append((rng.randrange(1_000, 100_000), new_spk(rng)))
    tx = {'version': 2, 'locktime': rng.randrange(800_000, 900_000), 'vin': vin, 'vout': vout}
    sign(tx)
    return tx


REBUILDS = ('new_locktime', 'version_3', 'drop_partner', 'aligned_shuffle', 'independent_shuffle')


def rebuild(rng, tx, kind, n):
    t = copy.deepcopy(tx)
    if kind == 'new_locktime':
        t['locktime'] += rng.randrange(1, 51)
    elif kind == 'version_3':
        t['version'] = 3
    elif kind == 'drop_partner':
        j = rng.randrange(n)
        del t['vin'][j]
        del t['vout'][j]
    elif kind == 'aligned_shuffle':
        p = list(range(n))
        rng.shuffle(p)
        t['vin'][:n] = [t['vin'][k] for k in p]
        t['vout'][:n] = [t['vout'][k] for k in p]
    else:
        p = list(range(n))
        q = list(range(n))
        rng.shuffle(p)
        rng.shuffle(q)
        t['vin'][:n] = [t['vin'][k] for k in p]
        t['vout'][:n] = [t['vout'][k] for k in q]
    return t


def e1(rng):
    out = {}
    for n in (3, 6, 11):
        row = {}
        for kind in REBUILDS:
            signers = sa = r2 = same = 0
            for _ in range(TRIALS):
                t = rebuild(rng, make_coinjoin(rng, n), kind, n)
                k = sum(1 for x in t['vin'] if x['role'] == 'ots')
                a = count_valid(t, 'single_acp')
                b = count_valid(t, 'ots_r2')
                signers += k
                sa += a
                r2 += b
                same += a == b
            row[kind] = {'signers': signers, 'single_acp_valid': sa, 'ots_r2_valid': r2,
                         'trials_equal_verdicts': same}
            if kind in ('new_locktime', 'version_3'):
                check(sa == 0, f'E1 n={n} {kind}: SINGLE|ACP should fail')
                check(r2 == signers, f'E1 n={n} {kind}: R2 should survive')
            elif kind in ('drop_partner', 'aligned_shuffle'):
                check(sa == signers and r2 == signers, f'E1 n={n} {kind}: both should survive')
            else:
                check(same == TRIALS, f'E1 n={n} independent shuffle: verdicts should match')
        out[f'inputs_{n}'] = row
    return out


def afs_locktime(rng, height):
    '''Bitcoin Core anti-fee-sniping: tip height, with 1/10 chance minus rand(0..99).'''
    if rng.random() < 0.1:
        return max(0, height - rng.randrange(100))
    return height


def standalone(rng, locktime):
    owner = new_input(rng, 'ots')
    pair = (owner['amount'], new_spk(rng))
    tx = {'version': 2, 'locktime': locktime, 'vin': [owner, new_input(rng, 'sponsor')],
          'vout': [pair, (5_000, new_spk(rng))]}
    sign(tx)
    w0 = copy.deepcopy(tx)
    w0['locktime'] = 0
    owner['sig']['w0'] = digest('single_acp', w0, 0)
    return owner, pair, locktime


def merge(rng, signers, version, locktime):
    vin = [s[0] for s in signers] + [new_input(rng, 'sponsor')]
    vout = [s[1] for s in signers] + [(5_000, new_spk(rng))]
    tx = {'version': version, 'locktime': locktime, 'vin': vin, 'vout': vout}
    vin[-1]['sig']['all'] = digest_all(tx)
    return tx


E2_KEYS = ('single_acp_v2_best_locktime', 'w0_v2_locktime0', 'w0_v3_locktime0',
           'ots_r2_v2_best_locktime', 'ots_r2_v2_locktime0', 'ots_r2_v3_locktime0')


def e2(rng):
    out = {}
    for m in (2, 4, 8, 16):
        full = Counter({k: 0 for k in E2_KEYS})
        batched = 0
        for _ in range(TRIALS):
            signers = [standalone(rng, afs_locktime(rng, 870_000 + rng.randrange(6))) for _ in range(m)]
            mode = Counter(s[2] for s in signers).most_common(1)[0][0]
            t_mode = merge(rng, signers, 2, mode)
            t_v2 = merge(rng, signers, 2, 0)
            t_v3 = merge(rng, signers, 3, 0)
            sa = count_valid(t_mode, 'single_acp')
            batched += sa
            full['single_acp_v2_best_locktime'] += sa == m
            full['w0_v2_locktime0'] += count_valid(t_v2, 'single_acp', 'w0') == m
            full['w0_v3_locktime0'] += count_valid(t_v3, 'single_acp', 'w0') == m
            full['ots_r2_v2_best_locktime'] += count_valid(t_mode, 'ots_r2') == m
            full['ots_r2_v2_locktime0'] += count_valid(t_v2, 'ots_r2') == m
            full['ots_r2_v3_locktime0'] += count_valid(t_v3, 'ots_r2') == m
        row = {'full_batch_trials': {k: int(full[k]) for k in E2_KEYS},
               'single_acp_mean_signers_in_best_batch': round(batched / TRIALS, 3)}
        out[f'signers_{m}'] = row
        for k in ('ots_r2_v2_best_locktime', 'ots_r2_v2_locktime0', 'ots_r2_v3_locktime0', 'w0_v2_locktime0'):
            check(full[k] == TRIALS, f'E2 m={m} {k} should batch all')
        check(full['w0_v3_locktime0'] == 0, f'E2 m={m} W-0 cannot join TRUC v3')
        check(full['single_acp_v2_best_locktime'] < TRIALS, f'E2 m={m} SINGLE|ACP should sometimes fail to batch')
    return out


def e3(rng):
    res = Counter()
    for n in (3, 6, 11):
        for _ in range(TRIALS):
            tx = make_coinjoin(rng, n)
            k = rng.randrange(n)
            owner, pair = tx['vin'][k], tx['vout'][k]
            res['rescues'] += 1
            for version in (2, 3):
                r = {'version': version, 'locktime': tx['locktime'],
                     'vin': [owner, new_input(rng, 'sponsor')], 'vout': [pair, (2_000, new_spk(rng))]}
                res[f'single_acp_v{version}'] += ots_valid(r, 0, 'single_acp')
                res[f'ots_r2_v{version}'] += ots_valid(r, 0, 'ots_r2')
    total = res['rescues']
    check(res['single_acp_v2'] == total and res['ots_r2_v2'] == total, 'E3 v2 self-rescue should always work')
    check(res['single_acp_v3'] == 0 and res['ots_r2_v3'] == total, 'E3 v3 rescue: only R2')
    return {k: int(v) for k, v in sorted(res.items())}


def e4(rng):
    tx = make_coinjoin(rng, 4)
    k = 1

    def m_amount(t): t['vin'][k]['amount'] += 1
    def m_spk(t): t['vin'][k]['spk'] = P2TR + bytes(32)
    def m_txid(t): t['vin'][k]['txid'] = bytes(32)
    def m_vout(t): t['vin'][k]['vout'] += 1
    def m_seq(t): t['vin'][k]['seq'] = 0xFFFFFFFE
    def m_leaf(t): t['vin'][k]['leaf'] = bytes(32)
    def m_annex(t): t['vin'][k]['annex'] = bytes.fromhex('5001')

    def m_pair_val(t):
        v, s = t['vout'][k]
        t['vout'][k] = (v - 1, s)

    def m_pair_spk(t):
        v, s = t['vout'][k]
        t['vout'][k] = (v, P2TR + bytes(32))

    def m_other(t):
        v, s = t['vout'][2]
        t['vout'][2] = (v + 1, s)

    def m_change(t):
        v, s = t['vout'][-1]
        t['vout'][-1] = (v + 1, s)

    def m_v3(t): t['version'] = 3
    def m_v1(t): t['version'] = 1
    def m_lt(t): t['locktime'] += 1
    def m_none(t): pass

    cases = [('unmodified', m_none, True, True), ('input_amount', m_amount, False, False),
             ('input_spk', m_spk, False, False), ('prevout_txid', m_txid, False, False),
             ('prevout_vout', m_vout, False, False), ('nsequence', m_seq, False, False),
             ('tapleaf', m_leaf, False, False), ('annex_added', m_annex, False, False),
             ('paired_value_minus_1', m_pair_val, False, False), ('paired_spk', m_pair_spk, False, False),
             ('other_pair_changed', m_other, True, True), ('sponsor_change_changed', m_change, True, True),
             ('nversion_3', m_v3, False, True), ('nlocktime_plus_1', m_lt, False, True),
             ('nversion_1_O3', m_v1, False, False)]
    out = {}
    for name, f, exp_a, exp_b in cases:
        t = copy.deepcopy(tx)
        f(t)
        a, b = ots_valid(t, k, 'single_acp'), ots_valid(t, k, 'ots_r2')
        out[name] = {'single_acp': a, 'ots_r2': b}
        check((a, b) == (exp_a, exp_b), f'E4 {name}: got {(a, b)}')
    check(digest('single_acp', tx, k) != digest('ots_r2', tx, k), 'E4 domain separation')
    out['domain_separated'] = digest('single_acp', tx, k) != digest('ots_r2', tx, k)
    return out


def e5(rng):
    V = 100_000_000
    o = (V, new_spk(rng))
    att = (V, new_spk(rng))
    signers = []
    for _ in range(3):
        inp = new_input(rng, 'ots')
        inp['amount'] = V
        signers.append(inp)
    sponsor = new_input(rng, 'sponsor')
    change = (1_000, new_spk(rng))
    base = {'version': 2, 'locktime': 850_000, 'vin': signers + [sponsor], 'vout': [o, o, o, change]}
    sign(base)
    signed_out = ser_out(o)
    res = {s: {'layouts': 0, 'accepted': 0, 'accepted_with_unpaired_signer': 0, 'max_sat_lost': 0}
           for s in ('ots_r2', 'position_free')}
    for perm in itertools.permutations(range(3)):
        for pattern in itertools.product((0, 1), repeat=3):
            vout = [o if b == 0 else att for b in pattern] + [change]
            t = {'version': 2, 'locktime': 850_000, 'vin': [signers[p] for p in perm] + [sponsor], 'vout': vout}
            honest = pattern.count(0)
            v_r2 = count_valid(t, 'ots_r2')
            v_pf = 3 if any(ser_out(x) == signed_out for x in t['vout']) else 0
            for s, v in (('ots_r2', v_r2), ('position_free', v_pf)):
                res[s]['layouts'] += 1
                if v == 3:
                    res[s]['accepted'] += 1
                    if honest < 3:
                        res[s]['accepted_with_unpaired_signer'] += 1
                        res[s]['max_sat_lost'] = max(res[s]['max_sat_lost'], (3 - honest) * V)
    check(res['ots_r2']['accepted'] == 6, 'E5 R2 should accept exactly the 6 honest orderings')
    check(res['ots_r2']['accepted_with_unpaired_signer'] == 0, 'E5 R2 must never share an output')
    check(res['position_free']['accepted_with_unpaired_signer'] == 36, 'E5 position-free sharing count')
    return res


def e6(rng):
    res = Counter()
    n = 3
    for _ in range(TRIALS):
        vin = [new_input(rng, 'ots') for _ in range(n)]
        vout = [(x['amount'], new_spk(rng)) for x in vin]
        tx = {'version': 2, 'locktime': rng.randrange(800_000, 900_000), 'vin': vin, 'vout': vout}
        sign(tx)
        t = copy.deepcopy(tx)
        t['locktime'] -= 1
        t['version'] = 3
        res['all_ots_r2_txid_malleated'] += count_valid(t, 'ots_r2') == n and txid(t) != txid(tx)
        res['all_single_acp_txid_malleated'] += count_valid(t, 'single_acp') == n
        tx2 = make_coinjoin(rng, n)
        t2 = copy.deepcopy(tx2)
        t2['locktime'] -= 1
        t2['version'] = 3
        res['with_all_sponsor_txid_malleated'] += count_valid(t2, 'ots_r2') == n and sponsor_valid(t2)
        res['p1_standard_all_ots'] += any(x['role'] == 'sponsor' for x in tx['vin'])
        res['p1_standard_with_sponsor'] += any(x['role'] == 'sponsor' for x in tx2['vin'])
    check(res['all_ots_r2_txid_malleated'] == TRIALS, 'E6 all-OTS txs should be malleable')
    check(res['all_single_acp_txid_malleated'] == 0, 'E6 SINGLE|ACP locktime malleation should fail')
    check(res['with_all_sponsor_txid_malleated'] == 0, 'E6 sponsor ALL signature should pin txid')
    check(res['p1_standard_all_ots'] == 0 and res['p1_standard_with_sponsor'] == TRIALS, 'E6 P-1 classification')
    out = {k: int(v) for k, v in sorted(res.items())}
    out['trials'] = TRIALS
    return out


def e7(rng):
    tx = make_coinjoin(rng, 3)
    a, b = len(msg_single_acp(tx, 0)), len(msg_ots_r2(tx, 0))
    tx['vin'][0]['annex'] = bytes.fromhex('5001')
    a2, b2 = len(msg_single_acp(tx, 0)), len(msg_ots_r2(tx, 0))
    check(a == 163 and b == 155, f'E7 message sizes {a}/{b}')
    check(a2 - a == 32 and b2 - b == 32, 'E7 annex adds 32 B')
    return {'bip341_single_acp_msg_bytes': a, 'ots_r2_msg_bytes': b,
            'with_annex': [a2, b2], 'witness_bytes_vs_r1': -1, 'witness_bytes_vs_single_acp': 0}


def main():
    rng = random.Random(SEED)
    report = {'proposal': 'SIT-BIP-0413 R2 paired-index SIGHASH_OTS', 'seed': SEED, 'trials': TRIALS}
    report['e1_rebuild_survival'] = e1(rng)
    report['e2_batching'] = e2(rng)
    report['e3_self_rescue'] = e3(rng)
    report['e4_field_sensitivity'] = e4(rng)
    report['e5_output_sharing'] = e5(rng)
    report['e6_txid_malleability'] = e6(rng)
    report['e7_sizes'] = e7(rng)
    report['failures'] = FAILURES
    report['status'] = 'PASS' if not FAILURES else 'FAIL'
    print(json.dumps(report, indent=1, sort_keys=True))
    return 0 if not FAILURES else 1


if __name__ == '__main__':
    sys.exit(main())

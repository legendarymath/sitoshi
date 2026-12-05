#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0413 R2 (Turn 959, paired-index SIGHASH_OTS).

The R2 digest is re-implemented from the rule text (O2, O3, O5), without importing
specs/drafts/sit_bip_0413_r2_paired_index_ots.py.

A. OTS-PIN-1 carry-over. R2 still omits nVersion from the digest and only requires
   nVersion >= 2, so an owner who signs inside a TRUC (v3) transaction can be moved
   into a v2 pin by whoever holds the signature. Fix OTS-V1: one flag byte T after the
   hash type, under tag 'SIT-BIP-0413/OTS-R2/V1'. T=1 makes the spend invalid unless
   nVersion == 3, and T=0 keeps R2 behaviour.
B. OTS-P1-GAP. R2 policy P-1 marks a transaction non-standard only when every input
   uses 0x40. An OTS input plus an unsigned input (P2A anchor, P2WSH OP_TRUE) passes P-1,
   but no signature commits to nVersion/nLockTime, so a third party can change the txid.
   Fix P-1': standard only if at least one input carries a non-0x40 signature, since every
   BIP-341 hash type commits to nVersion and nLockTime. Inputs without a signature do not count.
C. Consequence: an OTS child pre-signed against the parent txid is orphaned by that
   malleation. Rebinding it needs a second signature from the same one-time key.
   (The parent is built with its paired output already set to the child's key, and
   signed after that, so the parent is valid before malleation.)
D. Pin economics for R2 witness sizes (R2 saves 1 witness byte vs R1).

Standard library only. Exits 0 iff all checks pass.
'''
import copy
import hashlib
import json
import random
import struct
import sys
from collections import Counter

SEED = 4133
TRIALS = 2000
TIP = 870000
TAG_R2 = 'SIT-BIP-0413/OTS-R2'
TAG_V1 = 'SIT-BIP-0413/OTS-R2/V1'
HT_OTS = 0x40
HT_ALL = 0x01
HT_SACP = 0x83
NO_CODESEP = 0xFFFFFFFF
P2TR = bytes([0x51, 0x20])
P2A_SPK = bytes.fromhex('51024e73')
FAILURES = []

MAX_STANDARD_TX_VSIZE = 100000
DESCENDANT_SIZE_LIMIT_VB = 101000
TRUC_PACKAGE_VB = 10000 + 1000
INCREMENTAL = 1
FEE_GRID = [2, 5, 10, 20, 50, 100]
PROFILES = {'SLH-DSA-SHA2-128s': 7856, 'WOTS+ n16 w16 size model': 67 * 16}


def check(name, ok):
    if not ok:
        FAILURES.append(name)


def sha256(b):
    return hashlib.sha256(b).digest()


def tagged(tag, msg):
    t = sha256(tag.encode())
    return sha256(t + t + msg)


def compact(n):
    if n < 0xFD:
        return bytes([n])
    if n <= 0xFFFF:
        return bytes([0xFD]) + struct.pack('<H', n)
    return bytes([0xFE]) + struct.pack('<I', n)


def ser_spk(spk):
    return compact(len(spk)) + spk


def ser_out(o):
    return struct.pack('<q', o['value']) + ser_spk(o['spk'])


def outpoint_fields(i):
    return (i['txid'] + struct.pack('<I', i['vout']) + struct.pack('<q', i['amount'])
            + ser_spk(i['spk']) + struct.pack('<I', i['seq']))


# ---------- SIT-BIP-0413 R2 digest (O2/O3/O5), optional OTS-V1 flag ----------

def r2_msg(tx, idx, flag=None):
    if idx >= len(tx['vout']) or tx['version'] < 2:
        return None
    if flag == 1 and tx['version'] != 3:
        return None
    i = tx['vin'][idx]
    spend_type = 2 | (0 if i['annex'] is None else 1)
    m = bytes([0, HT_OTS]) + (b'' if flag is None else bytes([flag]))
    m += bytes([spend_type]) + outpoint_fields(i)
    if i['annex'] is not None:
        m += sha256(compact(len(i['annex'])) + i['annex'])
    m += sha256(ser_out(tx['vout'][idx]))
    m += i['leaf'] + bytes([0]) + struct.pack('<I', NO_CODESEP)
    return m


def r2_digest(tx, idx, flag=None):
    m = r2_msg(tx, idx, flag)
    return None if m is None else tagged(TAG_R2 if flag is None else TAG_V1, m)


# ---------- BIP-341 key-path SigMsg (ALL, SINGLE|ACP) ----------

def bip341_msg(tx, idx, ht):
    acp = ht & 0x80
    base = ht & 0x03
    vin, vout = tx['vin'], tx['vout']
    m = bytes([0, ht]) + struct.pack('<iI', tx['version'], tx['locktime'])
    if not acp:
        m += sha256(b''.join(i['txid'] + struct.pack('<I', i['vout']) for i in vin))
        m += sha256(b''.join(struct.pack('<q', i['amount']) for i in vin))
        m += sha256(b''.join(ser_spk(i['spk']) for i in vin))
        m += sha256(b''.join(struct.pack('<I', i['seq']) for i in vin))
    if base not in (2, 3):
        m += sha256(b''.join(ser_out(o) for o in vout))
    m += bytes([0])
    if acp:
        m += outpoint_fields(vin[idx])
    else:
        m += struct.pack('<I', idx)
    if base == 3:
        if idx >= len(vout):
            return None
        m += sha256(ser_out(vout[idx]))
    return m


def bip341_digest(tx, idx, ht):
    m = bip341_msg(tx, idx, ht)
    return None if m is None else tagged('TapSighash', m)


# ---------- transaction model ----------

SIGNED_NON_OTS = ('key_all', 'key_sacp')
UNSIGNED = ('p2a', 'p2wsh_true')


def rand_input(rng, kind, flag=None):
    if kind == 'p2a':
        spk, amount = P2A_SPK, 240
    elif kind == 'p2wsh_true':
        spk, amount = bytes([0x00, 0x20]) + sha256(b'\x51'), rng.randrange(10_000, 10 ** 7)
    else:
        spk, amount = P2TR + rng.randbytes(32), rng.randrange(10_000, 10 ** 8)
    return {'kind': kind, 'flag': flag, 'txid': rng.randbytes(32), 'vout': rng.randrange(4),
            'amount': amount, 'spk': spk, 'seq': 0xFFFFFFFD, 'annex': None,
            'leaf': rng.randbytes(32), 'sig': None}


def rand_output(rng, value=None):
    return {'value': rng.randrange(546, 10 ** 8) if value is None else value,
            'spk': P2TR + rng.randbytes(32)}


def sign(tx):
    for idx, i in enumerate(tx['vin']):
        if i['kind'] == 'ots':
            i['sig'] = r2_digest(tx, idx, i['flag'])
        elif i['kind'] == 'key_all':
            i['sig'] = bip341_digest(tx, idx, HT_ALL)
        elif i['kind'] == 'key_sacp':
            i['sig'] = bip341_digest(tx, idx, HT_SACP)


def input_valid(tx, idx):
    i = tx['vin'][idx]
    if i['kind'] == 'ots':
        d = r2_digest(tx, idx, i['flag'])
    elif i['kind'] == 'key_all':
        d = bip341_digest(tx, idx, HT_ALL)
    elif i['kind'] == 'key_sacp':
        d = bip341_digest(tx, idx, HT_SACP)
    else:
        return True
    return d is not None and d == i['sig']


def all_valid(tx):
    return all(input_valid(tx, k) for k in range(len(tx['vin'])))


def final(tx):
    return tx['locktime'] < TIP


def txid(tx):
    m = struct.pack('<i', tx['version']) + compact(len(tx['vin']))
    for i in tx['vin']:
        m += i['txid'] + struct.pack('<I', i['vout']) + b'\x00' + struct.pack('<I', i['seq'])
    m += compact(len(tx['vout']))
    for o in tx['vout']:
        m += ser_out(o)
    m += struct.pack('<I', tx['locktime'])
    return sha256(sha256(m))


def p1_standard(tx):
    '''R2 policy P-1: non-standard iff every input uses 0x40.'''
    return not all(i['kind'] == 'ots' for i in tx['vin'])


def p1_prime_standard(tx):
    '''Proposed P-1': some input carries a non-0x40 signature (commits nVersion and nLockTime).'''
    return any(i['kind'] in SIGNED_NON_OTS for i in tx['vin'])


def malleate(rng, tx):
    t = copy.deepcopy(tx)
    if rng.random() < 0.5:
        t['locktime'] = rng.randrange(0, TIP)
        if t['locktime'] == tx['locktime']:
            t['locktime'] = (t['locktime'] + 1) % TIP
    else:
        t['version'] = 3 if tx['version'] == 2 else 2
    return t


# ---------- A: OTS-PIN-1 carry-over and OTS-V1 ----------

def test_pin(rng):
    r = Counter()
    lengths = set()
    for _ in range(TRIALS):
        owner = rand_input(rng, 'ots')
        pair = rand_output(rng, owner['amount'] - rng.randrange(0, 1000))
        orig = {'version': 3, 'locktime': TIP - 1 - rng.randrange(100),
                'vin': [owner, rand_input(rng, 'key_all')], 'vout': [pair, rand_output(rng)]}
        sig_r2 = r2_digest(orig, 0)
        sig_f1 = r2_digest(orig, 0, 1)
        orig_v2 = dict(orig, version=2)
        sig_f0 = r2_digest(orig_v2, 0, 0)
        lengths.add((len(r2_msg(orig, 0)), len(r2_msg(orig, 0, 1))))
        k = rng.randrange(1, 5)
        vin = [rand_input(rng, 'key_all') for _ in range(k)] + [owner]
        vout = [rand_output(rng) for _ in range(k)] + [pair, rand_output(rng)]
        pin = {'version': 2, 'locktime': 0, 'vin': vin, 'vout': vout}
        reb = {'version': 3, 'locktime': TIP - 1 - rng.randrange(500), 'vin': vin, 'vout': vout}
        r['r2_v3_sig_valid_in_v2_pin'] += r2_digest(pin, k) == sig_r2
        r['v1_t1_sig_valid_in_v2_pin'] += r2_digest(pin, k, 1) == sig_f1
        r['v1_t1_sig_valid_in_v3_rebuild_new_slot_locktime'] += r2_digest(reb, k, 1) == sig_f1
        r['v1_t0_v2_sig_valid_in_v3_rebuild'] += r2_digest(reb, k, 0) == sig_f0
        r['v1_t1_v3_self_rescue_slot0'] += r2_digest(
            {'version': 3, 'locktime': 0, 'vin': [owner, rand_input(rng, 'key_all')],
             'vout': [pair, rand_output(rng)]}, 0, 1) == sig_f1
        r['flag_strip_or_flip_equal'] += sig_f1 in (sig_r2, r2_digest(orig, 0, 0))
    out = {k: int(v) for k, v in sorted(r.items())}
    out['trials'] = TRIALS
    out['msg_lengths_r2_v1'] = sorted(lengths)
    check('A r2 pin every trial', out['r2_v3_sig_valid_in_v2_pin'] == TRIALS)
    check('A v1 t1 blocks pin', out['v1_t1_sig_valid_in_v2_pin'] == 0)
    check('A v1 t1 keeps rebuild', out['v1_t1_sig_valid_in_v3_rebuild_new_slot_locktime'] == TRIALS)
    check('A v1 t0 keeps v2->v3', out['v1_t0_v2_sig_valid_in_v3_rebuild'] == TRIALS)
    check('A v1 t1 self rescue', out['v1_t1_v3_self_rescue_slot0'] == TRIALS)
    check('A flag bound', out['flag_strip_or_flip_equal'] == 0)
    check('A msg 155/156', out['msg_lengths_r2_v1'] == [(155, 156)])
    return out


# ---------- B: OTS-P1-GAP ----------

CLASSES = ('all_ots', 'key_all', 'key_sacp', 'p2a', 'p2wsh_true')


def build_class(rng, cls, version=2, pair_spk=None):
    '''Build and sign a two-input parent. pair_spk (if given) fixes the paired output
    script BEFORE signing, so every signature in the returned tx is valid.'''
    owner = rand_input(rng, 'ots')
    second = rand_input(rng, 'ots' if cls == 'all_ots' else cls)
    vout = [rand_output(rng, owner['amount'] - 500), rand_output(rng)]
    if pair_spk is not None:
        vout[0]['spk'] = pair_spk
    tx = {'version': version, 'locktime': TIP - 1 - rng.randrange(100),
          'vin': [owner, second], 'vout': vout}
    sign(tx)
    return tx


def test_p1_gap(rng):
    res = {}
    for cls in CLASSES:
        c = Counter()
        for _ in range(TRIALS):
            tx = build_class(rng, cls)
            check('B honest valid %s' % cls, all_valid(tx))
            t = malleate(rng, tx)
            mal = all_valid(t) and final(t) and txid(t) != txid(tx)
            c['third_party_txid_malleable'] += mal
            c['p1_standard'] += p1_standard(tx)
            c['p1_prime_standard'] += p1_prime_standard(tx)
            c['malleable_and_p1_standard'] += mal and p1_standard(tx)
            c['malleable_and_p1_prime_standard'] += mal and p1_prime_standard(tx)
        res[cls] = {k: int(v) for k, v in sorted(c.items())}
    for cls in ('p2a', 'p2wsh_true'):
        check('B gap %s' % cls, res[cls]['malleable_and_p1_standard'] == TRIALS)
    for cls in ('key_all', 'key_sacp'):
        check('B pinned %s' % cls, res[cls]['third_party_txid_malleable'] == 0)
    check('B all_ots malleable', res['all_ots']['third_party_txid_malleable'] == TRIALS)
    check('B all_ots p1 nonstandard', res['all_ots']['p1_standard'] == 0)
    check('B p1prime closes', all(res[c]['malleable_and_p1_prime_standard'] == 0 for c in CLASSES))
    check('B p1prime keeps signed sponsors', res['key_all']['p1_prime_standard'] == TRIALS
          and res['key_sacp']['p1_prime_standard'] == TRIALS)
    res['trials_per_class'] = TRIALS
    return res


# ---------- C: pre-signed OTS child orphaned by parent malleation ----------

def test_child(rng):
    c = Counter()
    for cls in ('p2a', 'key_all'):
        for _ in range(TRIALS):
            k2_leaf = rng.randbytes(32)
            k2_spk = P2TR + sha256(k2_leaf)
            parent = build_class(rng, cls, pair_spk=k2_spk)
            check('C honest parent valid %s' % cls, all_valid(parent))
            child_in = {'kind': 'ots', 'flag': None, 'txid': txid(parent), 'vout': 0,
                        'amount': parent['vout'][0]['value'], 'spk': parent['vout'][0]['spk'],
                        'seq': 0xFFFFFFFD, 'annex': None, 'leaf': k2_leaf, 'sig': None}
            child = {'version': 2, 'locktime': 0, 'vin': [child_in, rand_input(rng, 'key_all')],
                     'vout': [rand_output(rng, child_in['amount'] - 500), rand_output(rng)]}
            sign(child)
            check('C honest child valid %s' % cls, all_valid(child))
            t = malleate(rng, parent)
            if not (all_valid(t) and final(t) and txid(t) != txid(parent)):
                c['%s_parent_not_malleable' % cls] += 1
                continue
            rebound = copy.deepcopy(child)
            rebound['vin'][0]['txid'] = txid(t)
            still_ok = r2_digest(rebound, 0) == child['vin'][0]['sig']
            c['%s_child_orphaned' % cls] += 1
            c['%s_second_k2_signature_required' % cls] += not still_ok
    out = {k: int(v) for k, v in sorted(c.items())}
    check('C p2a children all need second sig', out.get('p2a_second_k2_signature_required', 0) == TRIALS)
    check('C key_all parents never malleable', out.get('key_all_parent_not_malleable', 0) == TRIALS)
    check('C key_all no second sig', out.get('key_all_second_k2_signature_required', 0) == 0)
    out['trials_per_parent_class'] = TRIALS
    return out


# ---------- D: pin economics with R2 witness sizes ----------

def owner_spend(sig_bytes):
    stripped = 4 + 1 + 2 * (36 + 1 + 4) + 1 + 2 * (8 + 1 + 34) + 4
    item = sig_bytes + 1
    owner_wit = 1 + len(compact(item)) + item + 1 + 34 + 1 + 33
    weight = 4 * stripped + 2 + owner_wit + 66
    return weight, (weight + 3) // 4


def unpin(s_o, f_inc, pin_vsize):
    f_a = f_inc - 1
    f_pin = f_a * pin_vsize
    need = max(f_pin + INCREMENTAL * s_o, f_inc * s_o, f_a * s_o + 1)
    return {'pin_package_vsize': pin_vsize, 'attacker_fee_at_risk_sat': f_pin,
            'owner_unpin_fee_sat': need, 'owner_extra_sat': need - f_inc * s_o}


def test_econ():
    rows = []
    head = None
    for name, sig in PROFILES.items():
        w, s = owner_spend(sig)
        for f in FEE_GRID:
            r2 = unpin(s, f, DESCENDANT_SIZE_LIMIT_VB)
            v1 = unpin(s, f, TRUC_PACKAGE_VB)
            check('D r2 worse %s %d' % (name, f), r2['owner_extra_sat'] > v1['owner_extra_sat'] > 0)
            row = {'profile': name, 'owner_weight_wu': w, 'owner_vsize': s,
                   'inclusion_sat_per_vb': f, 'ots_r2_signed_as_v3': r2, 'ots_v1_t1': v1}
            rows.append(row)
            if name == 'SLH-DSA-SHA2-128s' and f == 10:
                head = row
    check('D headline present', head is not None)
    if head is not None:
        check('D slh owner vsize 2178', head['owner_vsize'] == 2178)
    return {'grid': rows, 'headline_slh_10_sat_vb': head}


# ---------- main ----------

def main():
    rng = random.Random(SEED)
    a = test_pin(rng)
    b = test_p1_gap(rng)
    c = test_child(rng)
    d = test_econ()
    report = {
        'audit': 'SIT-BIP-0413 R2 (Turn 959)',
        'seed': SEED,
        'A_ots_pin_1_carry_over': a,
        'B_ots_p1_gap': b,
        'C_presigned_child_orphan': c,
        'D_pin_economics': d,
        'findings': {
            'OTS-PIN-1': 'open in R2: digest omits nVersion; fix OTS-V1 flag byte (T=1 requires nVersion 3)',
            'OTS-P1-GAP': 'new: P-1 admits OTS + unsigned input (P2A, OP_TRUE); fix P-1prime requires a non-0x40 signature',
            'W-OTS-CHAIN': 'wallets must not pre-sign an OTS child unless the parent carries a non-0x40 signature',
        },
        'failures': FAILURES,
        'status': 'PASS' if not FAILURES else 'FAIL',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    return 0 if not FAILURES else 1


if __name__ == '__main__':
    sys.exit(main())

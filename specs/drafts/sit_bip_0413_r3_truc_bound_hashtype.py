#!/usr/bin/env python3
'''SIT-BIP-0413 R3: TRUC-bound one-time hash type (0x41) closes Red-Team OTS-PIN-1.

Finding (Red-Team Turn 960, OTS-PIN-1): the R1/R2 OTS digest omits nVersion and O3 only
requires nVersion >= 2. An owner who broadcasts a one-time PQ spend as TRUC (v3) can be
pinned by anyone holding the signature: the same input and its bound output go into a v2
transaction whose package may reach 101,000 vB instead of TRUC's 11,000 vB.

Red-Team fix OTS-V1: add a flag byte T to the digest and witness (T=1 requires v3).
R3 alternative: spend the existing hash-type byte instead of adding a new byte.

R3 rule set (changes vs R2, Turn 959):
  O1  hash types 0x40 (OTS-ANY) and 0x41 (OTS-TRUC) are valid only inside a SIT-BIP-0002
      PQ tapleaf. Every other 0x4X value is invalid (a future version uses a new key version).
  O2  digest = TaggedHash('SIT-BIP-0413/OTS-R3', epoch 0x00 || hash_type || spend_type ||
      outpoint || amount || scriptPubKey || nSequence || [annex hash] ||
      sha256(output[i]) || tapleaf hash || key version || codesep pos).
      It commits to the hash-type byte, NOT to nVersion or nLockTime.
  O3  0x40: invalid if nVersion < 2.   0x41: invalid unless nVersion == 3.
  O5  invalid if i >= len(vout).
  P-1 (policy) unchanged: a transaction whose every input uses 0x40/0x41 is non-standard
      because its nLockTime, and so its txid, can be changed by a third party.
  Witness: signature || hash_type (1 byte). R3 adds 0 bytes over R2; OTS-V1 adds 1.

Experiments (stdlib only, deterministic seed):
  D1 downgrade pin and v3 rebuild survival (0x41, 0x40, SINGLE|ACP, flipped hash type)
  D2 consensus version gate table
  D3 mixed 0x40/0x41 batching
  D4 owner self-rescue at slot 0
  D5 paired-index output-sharing regression (R2 E5) under 0x41
  D6 pin-clearing economics, reproducing the Turn 960 cost model
  D7 TRUC batch capacity for SLH-DSA-128s and a WOTS+ size model
  D8 sighash message sizes
  D9 txid malleability under 0x41
'''
import copy
import hashlib
import itertools
import json
import random
import struct
import sys
from collections import Counter

SEED = 4133
TRIALS = 2000
FAILURES = []
TAG_BIP341 = 'TapSighash'
TAG_R3 = 'SIT-BIP-0413/OTS-R3'
TAG_V1 = 'SIT-BIP-0413/OTSSighash/V1'
HT_SINGLE_ACP = 0x83
HT_ANY = 0x40
HT_TRUC = 0x41
P2TR = bytes.fromhex('5120')

MAX_STANDARD_TX_VSIZE = 100000
DESCENDANT_SIZE_LIMIT_VB = 101000
TRUC_MAX_VSIZE = 10000
TRUC_CHILD_MAX_VSIZE = 1000
INCREMENTAL_SAT_PER_VB = 1
PROFILES = {'SLH-DSA-SHA2-128s': 7856, 'WOTS+ n16 w16 size model': 67 * 16}
FEE_GRID = [2, 3, 5, 10, 20, 50, 100]


def check(cond, label):
    if not cond:
        FAILURES.append(label)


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


def ser_out(o):
    return struct.pack('<q', o[0]) + compact(len(o[1])) + o[1]


def input_fields(inp):
    spend_type = 2 | (1 if inp['annex'] is not None else 0)
    m = bytes([spend_type]) + inp['txid'] + struct.pack('<I', inp['vout'])
    m += struct.pack('<q', inp['amount']) + compact(len(inp['spk'])) + inp['spk']
    m += struct.pack('<I', inp['seq'])
    if inp['annex'] is not None:
        m += sha256(compact(len(inp['annex'])) + inp['annex'])
    return m


def leaf_tail(inp):
    return inp['leaf'] + bytes([0]) + struct.pack('<I', 0xFFFFFFFF)


def version_ok(ht, v):
    if ht == HT_ANY:
        return v >= 2
    if ht == HT_TRUC:
        return v == 3
    return False


def raw_msg_r3(tx, i, ht):
    inp = tx['vin'][i]
    return bytes([0, ht]) + input_fields(inp) + sha256(ser_out(tx['vout'][i])) + leaf_tail(inp)


def msg_r3(tx, i, ht):
    if i >= len(tx['vout']) or not version_ok(ht, tx['version']):
        return None
    return raw_msg_r3(tx, i, ht)


def digest_r3(tx, i, ht):
    m = msg_r3(tx, i, ht)
    return None if m is None else tagged(TAG_R3, m)


def msg_v1(tx, i, flag):
    '''Red-Team OTS-V1 applied to R2 framing (size comparator only).'''
    inp = tx['vin'][i]
    return (bytes([0, HT_ANY, flag]) + input_fields(inp)
            + sha256(ser_out(tx['vout'][i])) + leaf_tail(inp))


def msg_sacp(tx, i):
    inp = tx['vin'][i]
    return (bytes([0, HT_SINGLE_ACP]) + struct.pack('<iI', tx['version'], tx['locktime'])
            + input_fields(inp) + sha256(ser_out(tx['vout'][i])) + leaf_tail(inp))


def digest_sacp(tx, i):
    if i >= len(tx['vout']):
        return None
    return tagged(TAG_BIP341, msg_sacp(tx, i))


def ots_valid(tx, i):
    w = tx['vin'][i].get('w')
    if w is None:
        return False
    ht, d = w
    dd = digest_r3(tx, i, ht)
    return dd is not None and dd == d


def sacp_valid(tx, i):
    d = digest_sacp(tx, i)
    return d is not None and d == tx['vin'][i].get('w_sacp')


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


def new_input(rng):
    return {'txid': rng.randbytes(32), 'vout': rng.randrange(4),
            'amount': rng.randrange(10000, 5000000000), 'spk': new_spk(rng),
            'seq': 0xFFFFFFFD, 'annex': None, 'leaf': rng.randbytes(32)}


def place(rng, owner, pair, version, locktime, n_other):
    '''Owner at a random slot k with its paired output at k, n_other partners, one sponsor.'''
    vin = [new_input(rng) for _ in range(n_other)]
    vout = [(x['amount'], new_spk(rng)) for x in vin]
    k = rng.randrange(n_other + 1)
    vin.insert(k, owner)
    vout.insert(k, pair)
    vin.append(new_input(rng))
    vout.append((rng.randrange(1000, 100000), new_spk(rng)))
    return {'version': version, 'locktime': locktime, 'vin': vin, 'vout': vout}, k


def d1(rng):
    r = Counter()
    for _ in range(TRIALS):
        base = new_input(rng)
        pair = (base['amount'], new_spk(rng))
        lt = rng.randrange(800000, 900000)
        t, k = place(rng, base, pair, 3, lt, rng.randrange(0, 5))
        o41 = copy.deepcopy(base)
        o40 = copy.deepcopy(base)
        osa = copy.deepcopy(base)
        o41['w'] = (HT_TRUC, digest_r3(t, k, HT_TRUC))
        o40['w'] = (HT_ANY, digest_r3(t, k, HT_ANY))
        osa['w_sacp'] = digest_sacp(t, k)
        flipped = copy.deepcopy(o41)
        flipped['w'] = (HT_ANY, o41['w'][1])
        r['digest_0x41_equals_0x40'] += o41['w'][1] == o40['w'][1]

        def run(o, version, locktime, fn):
            tx, kk = place(rng, o, pair, version, locktime, rng.randrange(1, 6))
            return fn(tx, kk)
        r['pin_v2_0x41'] += run(o41, 2, 0, ots_valid)
        r['pin_v2_0x41_flipped_to_0x40'] += run(flipped, 2, 0, ots_valid)
        r['pin_v2_0x40'] += run(o40, 2, 0, ots_valid)
        r['pin_v2_single_acp'] += run(osa, 2, lt, sacp_valid)
        nl = lt + rng.randrange(1, 500)
        r['rebuild_v3_new_locktime_0x41'] += run(o41, 3, nl, ots_valid)
        r['rebuild_v3_new_locktime_0x40'] += run(o40, 3, nl, ots_valid)
        r['rebuild_v3_new_locktime_single_acp'] += run(osa, 3, nl, sacp_valid)
    out = {k: int(v) for k, v in sorted(r.items())}
    out['trials'] = TRIALS
    check(out['pin_v2_0x41'] == 0, 'D1 0x41 must not be valid in a v2 pin')
    check(out['pin_v2_0x41_flipped_to_0x40'] == 0, 'D1 hash-type flip must fail')
    check(out['pin_v2_0x40'] == TRIALS, 'D1 0x40 keeps R2 behaviour (pinnable)')
    check(out['pin_v2_single_acp'] == 0, 'D1 SINGLE|ACP v3 not valid in v2')
    check(out['rebuild_v3_new_locktime_0x41'] == TRIALS, 'D1 0x41 survives v3 rebuild')
    check(out['rebuild_v3_new_locktime_0x40'] == TRIALS, 'D1 0x40 survives v3 rebuild')
    check(out['rebuild_v3_new_locktime_single_acp'] == 0, 'D1 SINGLE|ACP fails on new locktime')
    check(out['digest_0x41_equals_0x40'] == 0, 'D1 hash types domain-separated')
    return out


def d2(rng):
    expected = {HT_ANY: {1: False, 2: True, 3: True, 4: True},
                HT_TRUC: {1: False, 2: False, 3: True, 4: False},
                0x42: {1: False, 2: False, 3: False, 4: False}}
    out = {}
    for ht, row in expected.items():
        got = {}
        for v in (1, 2, 3, 4):
            o = new_input(rng)
            pair = (o['amount'], new_spk(rng))
            t, k = place(rng, o, pair, v, 0, 2)
            o['w'] = (ht, tagged(TAG_R3, raw_msg_r3(t, k, ht)))
            got[v] = ots_valid(t, k)
        out['0x%02x' % ht] = got
        check(got == row, 'D2 gate 0x%02x: %s' % (ht, got))
    return out


def afs_locktime(rng, height):
    if rng.random() < 0.1:
        return max(0, height - rng.randrange(100))
    return height


def standalone(rng, ht, locktime):
    o = new_input(rng)
    pair = (o['amount'], new_spk(rng))
    t, k = place(rng, o, pair, 3 if ht == HT_TRUC else 2, locktime, 0)
    o['w'] = (ht, digest_r3(t, k, ht))
    return o, pair, ht


def merge(rng, signers, version, locktime):
    vin = [s[0] for s in signers] + [new_input(rng)]
    vout = [s[1] for s in signers] + [(5000, new_spk(rng))]
    return {'version': version, 'locktime': locktime, 'vin': vin, 'vout': vout}


def d3(rng):
    out = {}
    for m in (2, 4, 8):
        full_v3 = full_v2 = partial_ok = 0
        n = TRIALS // 2
        for _ in range(n):
            hts = [rng.choice((HT_ANY, HT_TRUC)) for _ in range(m)]
            hts[rng.randrange(m)] = HT_TRUC
            signers = [standalone(rng, h, afs_locktime(rng, 870000 + rng.randrange(6))) for h in hts]
            t3 = merge(rng, signers, 3, 0)
            t2 = merge(rng, signers, 2, 0)
            v3 = sum(ots_valid(t3, i) for i in range(m))
            v2 = [ots_valid(t2, i) for i in range(m)]
            full_v3 += v3 == m
            full_v2 += all(v2)
            partial_ok += all(v2[i] == (hts[i] == HT_ANY) for i in range(m))
        out['signers_%d' % m] = {'trials': n, 'mixed_full_batch_v3': full_v3,
                                 'full_batch_v2': full_v2,
                                 'v2_validity_matches_hash_type': partial_ok}
        check(full_v3 == n, 'D3 m=%d mixed batch must succeed in v3' % m)
        check(full_v2 == 0, 'D3 m=%d any 0x41 signer blocks a v2 batch' % m)
        check(partial_ok == n, 'D3 m=%d v2 validity follows hash type' % m)
    return out


def d4(rng):
    r = Counter()
    for n in (3, 6, 11):
        for _ in range(TRIALS):
            o = new_input(rng)
            pair = (o['amount'], new_spk(rng))
            t, k = place(rng, o, pair, 3, rng.randrange(800000, 900000), n - 1)
            o['w'] = (HT_TRUC, digest_r3(t, k, HT_TRUC))
            r['rescues'] += 1
            for v in (2, 3):
                rt = {'version': v, 'locktime': rng.randrange(900000, 910000),
                      'vin': [o, new_input(rng)], 'vout': [pair, (2000, new_spk(rng))]}
                r['slot0_v%d' % v] += ots_valid(rt, 0)
    out = {k: int(v) for k, v in sorted(r.items())}
    check(out['slot0_v3'] == out['rescues'], 'D4 0x41 self-rescue at slot 0 in v3')
    check(out['slot0_v2'] == 0, 'D4 0x41 never valid in v2 rescue')
    return out


def d5(rng):
    V = 100000000
    o = (V, new_spk(rng))
    att = (V, new_spk(rng))
    signers = []
    for _ in range(3):
        s = new_input(rng)
        s['amount'] = V
        signers.append(s)
    sponsor = new_input(rng)
    change = (1000, new_spk(rng))
    base = {'version': 3, 'locktime': 850000, 'vin': signers + [sponsor], 'vout': [o, o, o, change]}
    for i in range(3):
        signers[i]['w'] = (HT_TRUC, digest_r3(base, i, HT_TRUC))
    layouts = acc = unpaired = 0
    for perm in itertools.permutations(range(3)):
        for pattern in itertools.product((0, 1), repeat=3):
            vout = [o if b == 0 else att for b in pattern] + [change]
            t = {'version': 3, 'locktime': 851000,
                 'vin': [signers[p] for p in perm] + [sponsor], 'vout': vout}
            layouts += 1
            if sum(ots_valid(t, i) for i in range(3)) == 3:
                acc += 1
                if pattern.count(0) < 3:
                    unpaired += 1
    check(acc == 6 and unpaired == 0, 'D5 paired-index regression %d/%d' % (acc, unpaired))
    return {'layouts': layouts, 'accepted': acc, 'accepted_with_unpaired_signer': unpaired}


def owner_spend(sig, extra):
    '''Turn 960 fixture: owner OTS input + P2TR sponsor, bound output + change.
    Witness item = signature || hash type || extra bytes (OTS-V1 flag T: extra=1).'''
    stripped = 4 + 1 + 2 * (36 + 1 + 4) + 1 + 2 * (8 + 1 + 34) + 4
    item = sig + 1 + extra
    owner_wit = 1 + len(compact(item)) + item + 1 + 34 + 1 + 33
    weight = 4 * stripped + 2 + owner_wit + (1 + 1 + 64)
    return weight, (weight + 3) // 4


def unpin(s_o, f_inc, pin_vsize):
    f_a = f_inc - 1
    f_pin = f_a * pin_vsize
    need = max(f_pin + INCREMENTAL_SAT_PER_VB * s_o, f_inc * s_o, f_a * s_o + 1)
    return {'pin_package_vsize': pin_vsize, 'attacker_fee_at_risk_sat': f_pin,
            'owner_unpin_fee_sat': need, 'owner_extra_sat': need - f_inc * s_o}


SCHEMES = {'r2_or_r3_0x40': (DESCENDANT_SIZE_LIMIT_VB, 0),
           'r3_0x41': (TRUC_MAX_VSIZE + TRUC_CHILD_MAX_VSIZE, 0),
           'ots_v1_flag1': (TRUC_MAX_VSIZE + TRUC_CHILD_MAX_VSIZE, 1),
           'single_acp_v3': (TRUC_MAX_VSIZE + TRUC_CHILD_MAX_VSIZE, 0)}


def d6():
    rows = []
    for name, sig in PROFILES.items():
        for f_inc in FEE_GRID:
            row = {'profile': name, 'inclusion_sat_per_vb': f_inc}
            for scheme, (pv, extra) in SCHEMES.items():
                w, s = owner_spend(sig, extra)
                row[scheme] = dict(unpin(s, f_inc, pv), owner_weight_wu=w, owner_vsize=s)
            rows.append(row)
            tag = '%s@%d' % (name, f_inc)
            check(row['r3_0x41']['owner_extra_sat'] <= row['ots_v1_flag1']['owner_extra_sat'],
                  'D6 R3 no worse than OTS-V1 ' + tag)
            check(row['r3_0x41']['owner_weight_wu'] + 1 == row['ots_v1_flag1']['owner_weight_wu'],
                  'D6 R3 saves 1 WU vs OTS-V1 ' + tag)
            check(row['r3_0x41'] == row['single_acp_v3'], 'D6 R3 equals v3 SINGLE|ACP ' + tag)
            check(row['r2_or_r3_0x40']['owner_extra_sat'] > row['r3_0x41']['owner_extra_sat'] > 0,
                  'D6 0x41 strictly cheaper to unpin ' + tag)
    head = [r for r in rows if r['profile'] == 'SLH-DSA-SHA2-128s' and r['inclusion_sat_per_vb'] == 10][0]
    check(head['r2_or_r3_0x40']['owner_extra_sat'] == 889398, 'D6 Turn 960 R1 headline reproduced')
    check(head['r3_0x41']['owner_extra_sat'] == 79398, 'D6 Turn 960 v3 headline reproduced')
    check(head['r3_0x41']['owner_vsize'] == 2178, 'D6 owner vsize 2178')
    ratios = [r['r2_or_r3_0x40']['owner_extra_sat'] / r['r3_0x41']['owner_extra_sat'] for r in rows]
    return {'headline_slh_10_sat_vb': head, 'extra_fee_ratio_0x40_over_0x41':
            {'min': round(min(ratios), 3), 'max': round(max(ratios), 3)}, 'grid': rows}


def batch_vsize(n, sig):
    ins = outs = n + 1
    stripped = 4 + len(compact(ins)) + ins * 41 + len(compact(outs)) + outs * 43 + 4
    item = sig + 1
    owner_wit = 1 + len(compact(item)) + item + 1 + 34 + 1 + 33
    weight = 4 * stripped + 2 + n * owner_wit + 66
    return (weight + 3) // 4


def max_owners(limit, sig):
    n = 0
    while batch_vsize(n + 1, sig) <= limit:
        n += 1
    return n


def d7():
    out = {}
    for name, sig in PROFILES.items():
        out[name] = {'max_owners_truc_v3_0x41': max_owners(TRUC_MAX_VSIZE, sig),
                     'max_owners_v2_standard_0x40': max_owners(MAX_STANDARD_TX_VSIZE, sig),
                     'vsize_at_truc_max': batch_vsize(max_owners(TRUC_MAX_VSIZE, sig), sig)}
    check(out['SLH-DSA-SHA2-128s']['max_owners_truc_v3_0x41'] == 4, 'D7 SLH TRUC capacity 4')
    return out


def d8(rng):
    o = new_input(rng)
    t, k = place(rng, o, (o['amount'], new_spk(rng)), 3, 0, 2)
    a, b, c, s = (len(raw_msg_r3(t, k, HT_ANY)), len(raw_msg_r3(t, k, HT_TRUC)),
                  len(msg_v1(t, k, 1)), len(msg_sacp(t, k)))
    o['annex'] = bytes.fromhex('5001')
    a2 = len(raw_msg_r3(t, k, HT_TRUC))
    check(a == 155 and b == 155, 'D8 R3 message 155 B')
    check(c == 156, 'D8 OTS-V1 message 156 B')
    check(s == 163, 'D8 SINGLE|ACP message 163 B')
    check(a2 - b == 32, 'D8 annex adds 32 B')
    return {'r3_0x40_msg_bytes': a, 'r3_0x41_msg_bytes': b, 'ots_v1_msg_bytes': c,
            'bip341_single_acp_msg_bytes': s, 'r3_0x41_with_annex': a2,
            'witness_bytes_vs_r2': 0, 'witness_bytes_vs_ots_v1': -1}


def d9(rng):
    r = Counter()
    for _ in range(TRIALS):
        vin = [new_input(rng) for _ in range(3)]
        vout = [(x['amount'], new_spk(rng)) for x in vin]
        tx = {'version': 3, 'locktime': rng.randrange(800000, 900000), 'vin': vin, 'vout': vout}
        for i in range(3):
            vin[i]['w'] = (HT_TRUC, digest_r3(tx, i, HT_TRUC))
        t = copy.deepcopy(tx)
        t['locktime'] -= 1
        r['locktime_malleated_all_valid'] += all(ots_valid(t, i) for i in range(3)) and txid(t) != txid(tx)
        t2 = copy.deepcopy(tx)
        t2['version'] = 2
        r['version_downgrade_any_valid'] += any(ots_valid(t2, i) for i in range(3))
    out = {k: int(v) for k, v in sorted(r.items())}
    out['trials'] = TRIALS
    check(out['locktime_malleated_all_valid'] == TRIALS, 'D9 locktime still malleable: keep P-1')
    check(out['version_downgrade_any_valid'] == 0, 'D9 version pinned by 0x41')
    return out


def main():
    rng = random.Random(SEED)
    rep = {'proposal': 'SIT-BIP-0413 R3 TRUC-bound hash type 0x41', 'seed': SEED,
           'closes': 'OTS-PIN-1 (Red-Team Turn 960)'}
    rep['d1_downgrade_and_rebuild'] = d1(rng)
    rep['d2_version_gate'] = d2(rng)
    rep['d3_mixed_batching'] = d3(rng)
    rep['d4_self_rescue'] = d4(rng)
    rep['d5_output_sharing'] = d5(rng)
    rep['d6_pin_economics'] = d6()
    rep['d7_truc_capacity'] = d7()
    rep['d8_sizes'] = d8(rng)
    rep['d9_txid_malleability'] = d9(rng)
    rep['failures'] = FAILURES
    rep['status'] = 'PASS' if not FAILURES else 'FAIL'
    print(json.dumps(rep, indent=1, sort_keys=True))
    return 0 if not FAILURES else 1


if __name__ == '__main__':
    sys.exit(main())

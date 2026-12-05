#!/usr/bin/env python3
'''SIT-BIP-0413 R4: anchor rule C-1 for one-time PQ hash types 0x40/0x41.

Closes Red-Team OTS-P1-GAP (Turn 964) with a consensus rule instead of relay policy.

R4 keeps R3 as it is: O1 paired-index digest, O2 hash type committed,
0x40 needs nVersion >= 2, 0x41 needs nVersion == 3. It adds one rule:

  C-1 (consensus, new hash types only): if any input of a transaction passes a
  signature check with hash type 0x40 or 0x41, then at least one input of the
  same transaction must pass a signature check whose digest covers every
  input outpoint, amount, scriptPubKey and nSequence, every output, nVersion
  and nLockTime (BIP-341 0x00/0x01, or a PQ tapleaf check with 0x01).
  SINGLE, NONE, ANYONECANPAY, 0x40 and 0x41 checks never count. An unsigned
  input (P2A, P2WSH OP_TRUE) never counts.

Why consensus rather than relay: those fields, plus empty scriptSigs, fix the
txid. A C-1-valid transaction therefore cannot be re-serialized under a new
txid by anyone who lacks the anchor key, whether in the mempool or in a
miner's block. That makes P-1 and the Red-Team P-1prime relay rules redundant.
No existing transaction is affected, because 0x40/0x41 are new hash types.
Implementation: each input's script check sets one per-input flag. The flags
are combined after the parallel check queue finishes.

Cost: a sponsor that already pays fees signs 0x00 instead of SINGLE|ACP and
saves 1 witness byte. A lone owner signs their one-time key with 0x01 and
needs no extra input.

Not changed by R4: an OTS signature that leaks before the anchor signs can
still be re-anchored by whoever holds it, and the paired payment is preserved
(the R2 rebuild property). Wallets should therefore pre-sign an OTS child only
against a confirmed parent, or against a parent whose anchor key they control
(W-OTS-CHAIN, narrowed).

Model scope: BIP-340 Schnorr is a real pure-Python implementation, checked
against BIP-340 test vector 0. The one-time key is a real Lamport-SHA256
signature standing in for SLH-DSA/WOTS+. Only digest scope is under test,
not PQ signature size. The digests follow BIP-341 field scope, not its exact
byte layout.
'''
import copy, hashlib, json, os, random, struct, sys
from functools import lru_cache

SEED = 4134
TRIALS = int(os.environ.get('OTS_R4_TRIALS', '32'))


def sha256(b):
    return hashlib.sha256(b).digest()


def sha256d(b):
    return sha256(sha256(b))


def tagged(tag, msg):
    t = sha256(tag.encode())
    return sha256(t + t + msg)


P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def padd(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % P == 0:
        return None
    if a == b:
        lam = 3 * a[0] * a[0] * pow(2 * a[1], -1, P) % P
    else:
        lam = (b[1] - a[1]) * pow((b[0] - a[0]) % P, -1, P) % P
    x = (lam * lam - a[0] - b[0]) % P
    return (x, (lam * (a[0] - x) - a[1]) % P)


def pmul(pt, k):
    r = None
    while k:
        if k & 1:
            r = padd(r, pt)
        pt = padd(pt, pt)
        k >>= 1
    return r


def i2b(i):
    return i.to_bytes(32, 'big')


def b2i(b):
    return int.from_bytes(b, 'big')


def lift_x(x):
    if x >= P:
        return None
    y2 = (pow(x, 3, P) + 7) % P
    y = pow(y2, (P + 1) // 4, P)
    if y * y % P != y2:
        return None
    return (x, y if y % 2 == 0 else P - y)


def schnorr_pub(sk):
    return i2b(pmul(G, sk)[0])


def schnorr_sign(sk, msg, aux=bytes(32)):
    pt = pmul(G, sk)
    d = sk if pt[1] % 2 == 0 else N - sk
    t = i2b(d ^ b2i(tagged('BIP0340/aux', aux)))
    k0 = b2i(tagged('BIP0340/nonce', t + i2b(pt[0]) + msg)) % N
    R = pmul(G, k0)
    k = k0 if R[1] % 2 == 0 else N - k0
    e = b2i(tagged('BIP0340/challenge', i2b(R[0]) + i2b(pt[0]) + msg)) % N
    return i2b(R[0]) + i2b((k + e * d) % N)


@lru_cache(maxsize=None)
def schnorr_verify(pk, msg, sig):
    if len(pk) != 32 or len(sig) != 64:
        return False
    pt = lift_x(b2i(pk))
    if pt is None:
        return False
    r, s = b2i(sig[:32]), b2i(sig[32:])
    if r >= P or s >= N:
        return False
    e = b2i(tagged('BIP0340/challenge', sig[:32] + pk + msg)) % N
    R = padd(pmul(G, s), pmul(pt, (N - e) % N))
    return R is not None and R[1] % 2 == 0 and R[0] == r


LAMPORT_PK = {}


class Lamport:
    def __init__(self, rng):
        self.sk = [(rng.randbytes(32), rng.randbytes(32)) for _ in range(256)]
        self.pk = tuple((sha256(a), sha256(b)) for a, b in self.sk)
        self.commit = sha256(b''.join(a + b for a, b in self.pk))
        self.signed = []
        LAMPORT_PK[self.commit] = self.pk

    def sign(self, digest):
        self.signed.append(digest)
        bits = b2i(digest)
        return b''.join(self.sk[i][(bits >> (255 - i)) & 1] for i in range(256))


@lru_cache(maxsize=None)
def lamport_verify(commit, digest, sig):
    pk = LAMPORT_PK.get(commit)
    if pk is None or len(sig) != 8192:
        return False
    bits = b2i(digest)
    for i in range(256):
        if sha256(sig[32 * i:32 * i + 32]) != pk[i][(bits >> (255 - i)) & 1]:
            return False
    return True


def varint(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + struct.pack('<H', n)
    return bytes([0xfe]) + struct.pack('<I', n)


def ser_outpoint(i):
    return i['txid'] + struct.pack('<I', i['vout'])


def ser_out(o):
    return struct.pack('<q', o['value']) + varint(len(o['spk'])) + o['spk']


def ser_nowit(tx):
    b = struct.pack('<i', tx['version']) + varint(len(tx['vin']))
    for i in tx['vin']:
        b += ser_outpoint(i) + bytes([0]) + struct.pack('<I', i['seq'])
    b += varint(len(tx['vout']))
    for o in tx['vout']:
        b += ser_out(o)
    return b + struct.pack('<I', tx['locktime'])


def txid(tx):
    return sha256d(ser_nowit(tx))


def wit_len(i):
    return len(varint(len(i['witness']))) + sum(len(varint(len(x))) + len(x) for x in i['witness'])


def input_weight(i):
    return 4 * (36 + 1 + 4) + wit_len(i)


LEAF = sha256(b'sitoshi-pq-tapleaf-model')


def digest_all(tx, idx, ht, ext):
    m = bytes([0, ht]) + struct.pack('<i', tx['version']) + struct.pack('<I', tx['locktime'])
    m += sha256(b''.join(ser_outpoint(i) for i in tx['vin']))
    m += sha256(b''.join(struct.pack('<q', i['amount']) for i in tx['vin']))
    m += sha256(b''.join(varint(len(i['spk'])) + i['spk'] for i in tx['vin']))
    m += sha256(b''.join(struct.pack('<I', i['seq']) for i in tx['vin']))
    m += sha256(b''.join(ser_out(o) for o in tx['vout']))
    m += bytes([2 * ext]) + struct.pack('<I', idx)
    if ext:
        m += LEAF
    return tagged('TapSighash', m)


def digest_single_acp(tx, idx):
    if idx >= len(tx['vout']):
        return None
    i = tx['vin'][idx]
    m = bytes([0, 0x83]) + struct.pack('<i', tx['version']) + struct.pack('<I', tx['locktime'])
    m += bytes([0]) + ser_outpoint(i) + struct.pack('<q', i['amount'])
    m += varint(len(i['spk'])) + i['spk'] + struct.pack('<I', i['seq'])
    m += sha256(ser_out(tx['vout'][idx]))
    return tagged('TapSighash', m)


def digest_ots(tx, idx, ht):
    # R2/R3 scope: own outpoint, amount, spk, nSequence, leaf, paired output i.
    # Omits nVersion (only range-checked), nLockTime and every other input/output.
    if idx >= len(tx['vout']):
        return None
    i = tx['vin'][idx]
    m = bytes([0, ht]) + ser_outpoint(i) + struct.pack('<q', i['amount'])
    m += varint(len(i['spk'])) + i['spk'] + struct.pack('<I', i['seq']) + LEAF
    m += sha256(ser_out(tx['vout'][idx]))
    return tagged('SitoshiOTS', m)


def validate(tx, rule):
    if sum(i['amount'] for i in tx['vin']) < sum(o['value'] for o in tx['vout']):
        return False, 'value'
    anchors = 0
    ots = 0
    for idx, i in enumerate(tx['vin']):
        k, w = i['kind'], i['witness']
        ok = False
        if k == 'p2a':
            ok = (w == [])
        elif k == 'optrue':
            ok = (w == [bytes([0x51])])
        elif k == 'schnorr' and len(w) == 1:
            s = w[0]
            ht = None
            if len(s) == 64:
                ht = 0x00
            elif len(s) == 65 and s[64] in (0x01, 0x83):
                ht = s[64]
            d = None
            if ht in (0x00, 0x01):
                d = digest_all(tx, idx, ht, 0)
            elif ht == 0x83:
                d = digest_single_acp(tx, idx)
            ok = d is not None and schnorr_verify(i['spk'][2:], d, s[:64])
            if ok and ht in (0x00, 0x01):
                anchors += 1
        elif k == 'pq' and len(w) == 1 and len(w[0]) == 8193:
            ht, sig = w[0][-1], w[0][:-1]
            d = None
            if ht == 0x01:
                d = digest_all(tx, idx, 0x01, 1)
            elif ht == 0x40 and tx['version'] >= 2:
                d = digest_ots(tx, idx, 0x40)
            elif ht == 0x41 and tx['version'] == 3:
                d = digest_ots(tx, idx, 0x41)
            ok = d is not None and lamport_verify(i['spk'][2:], d, sig)
            if ok and ht == 0x01:
                anchors += 1
            if ok and ht in (0x40, 0x41):
                ots += 1
        if not ok:
            return False, 'input%d' % idx
    if rule == 'R4' and ots and not anchors:
        return False, 'C-1'
    return True, 'ok'


P2A_SPK = bytes.fromhex('51024e73')
OPTRUE_SPK = bytes([0x00, 0x20]) + sha256(bytes([0x51]))
ATT_SK = 0x5170C0DE * 7919 + 13
ATT_XONLY = None
ATT_SPK = None


def pq_spk(lam):
    return bytes([0x52, 0x20]) + lam.commit


def tr_spk(xonly):
    return bytes([0x51, 0x20]) + xonly


def coin(rng, kind, amount, spk):
    return {'txid': rng.randbytes(32), 'vout': rng.randrange(4), 'seq': 0xfffffffd,
            'amount': amount, 'spk': spk, 'kind': kind, 'witness': []}


def out(value, spk):
    return {'value': value, 'spk': spk}


def sign_tx(tx, signers):
    for idx, s in enumerate(signers):
        if s is None:
            continue
        if s[0] == 'pq':
            lam, ht = s[1], s[2]
            d = digest_all(tx, idx, 0x01, 1) if ht == 0x01 else digest_ots(tx, idx, ht)
            tx['vin'][idx]['witness'] = [lam.sign(d) + bytes([ht])]
        else:
            sk, ht = s[1], s[2]
            d = digest_all(tx, idx, ht, 0) if ht in (0x00, 0x01) else digest_single_acp(tx, idx)
            sig = schnorr_sign(sk, d)
            tx['vin'][idx]['witness'] = [sig if ht == 0x00 else sig + bytes([ht])]


CLASSES = ['A_all_ots', 'B_ots_p2a', 'C_ots_p2wsh_optrue', 'D_ots_single_acp_sponsor',
           'E_ots40_all_sponsor', 'F_lone_owner_all', 'G_ots41_all_sponsor_v3']


def build(cls, rng):
    owners = []

    def owner(ht):
        lam = Lamport(rng)
        owners.append(lam)
        return coin(rng, 'pq', 100000, pq_spk(lam)), ('pq', lam, ht)

    def sponsor(ht):
        sk = rng.randrange(1, N)
        return coin(rng, 'schnorr', 50000, tr_spk(schnorr_pub(sk))), ('schnorr', sk, ht)

    def pay():
        return out(99000, tr_spk(rng.randbytes(32)))

    def change():
        return out(40000, tr_spk(rng.randbytes(32)))

    version = 3 if cls == 'G_ots41_all_sponsor_v3' else 2
    if cls == 'A_all_ots':
        i0, s0 = owner(0x40)
        i1, s1 = owner(0x40)
        vin, sig, vout = [i0, i1], [s0, s1], [pay(), pay()]
    elif cls == 'B_ots_p2a':
        i0, s0 = owner(0x40)
        vin, sig, vout = [i0, coin(rng, 'p2a', 240, P2A_SPK)], [s0, None], [pay()]
    elif cls == 'C_ots_p2wsh_optrue':
        i0, s0 = owner(0x40)
        vin, sig, vout = [i0, coin(rng, 'optrue', 10000, OPTRUE_SPK)], [s0, None], [pay()]
    elif cls == 'D_ots_single_acp_sponsor':
        i0, s0 = owner(0x40)
        i1, s1 = sponsor(0x83)
        vin, sig, vout = [i0, i1], [s0, s1], [pay(), change()]
    elif cls == 'E_ots40_all_sponsor':
        i0, s0 = owner(0x40)
        i1, s1 = sponsor(0x00)
        vin, sig, vout = [i0, i1], [s0, s1], [pay(), change()]
    elif cls == 'F_lone_owner_all':
        i0, s0 = owner(0x01)
        vin, sig, vout = [i0], [s0], [pay()]
    elif cls == 'G_ots41_all_sponsor_v3':
        i0, s0 = owner(0x41)
        i1, s1 = sponsor(0x00)
        vin, sig, vout = [i0, i1], [s0, s1], [pay(), change()]
    else:
        raise ValueError(cls)
    tx = {'version': version, 'locktime': rng.randrange(0, 800000), 'vin': vin, 'vout': vout}
    sign_tx(tx, sig)
    for c in vin:
        if c['kind'] == 'optrue':
            c['witness'] = [bytes([0x51])]
    return tx, owners


def m_locktime(tx, rng):
    tx['locktime'] += 1
    return tx


def m_version(tx, rng):
    tx['version'] = 3 if tx['version'] == 2 else 2
    return tx


def m_seq(tx, rng):
    tx['vin'][-1]['seq'] ^= 1
    return tx


def m_swap(tx, rng):
    tx['vin'][-1]['txid'] = rng.randbytes(32)
    return tx


def m_append_input(tx, rng):
    c = coin(rng, 'schnorr', 5000, ATT_SPK)
    tx['vin'].append(c)
    idx = len(tx['vin']) - 1
    c['witness'] = [schnorr_sign(ATT_SK, digest_all(tx, idx, 0x00, 0))]
    return tx


def m_append_output(tx, rng):
    tx['vout'].append(out(500, ATT_SPK))
    return tx


def m_drop(tx, rng):
    if len(tx['vin']) < 2:
        return None
    tx['vin'].pop()
    return tx


MUTS = [('locktime_plus_1', m_locktime), ('version_toggle', m_version),
        ('last_input_sequence', m_seq), ('last_input_outpoint_swap', m_swap),
        ('append_attacker_input_signed_all', m_append_input),
        ('append_attacker_output_from_fee', m_append_output),
        ('drop_last_input', m_drop)]


def self_test(rng):
    r = {}
    pk3 = schnorr_pub(3)
    r['bip340_pubkey_vector0'] = pk3.hex().upper() == 'F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9'
    sig = schnorr_sign(3, bytes(32))
    r['bip340_sig_vector0'] = sig.hex().upper() == 'E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA821525F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0'
    r['bip340_verify_vector0'] = schnorr_verify(pk3, bytes(32), sig)
    r['bip340_tamper_rejected'] = not schnorr_verify(pk3, bytes([1]) + bytes(31), sig)
    lam = Lamport(rng)
    d = sha256(b'x')
    s = lam.sign(d)
    r['lamport_roundtrip'] = lamport_verify(lam.commit, d, s)
    r['lamport_wrong_digest_rejected'] = not lamport_verify(lam.commit, sha256(b'y'), s)
    return r


def rebuild_tests(rng, all_owners, acc):
    tx, owners = build('E_ots40_all_sponsor', rng)
    all_owners.extend(owners)
    sk2 = rng.randrange(1, N)
    nt = {'version': 3, 'locktime': tx['locktime'] + 7,
          'vin': [copy.deepcopy(tx['vin'][0]), coin(rng, 'schnorr', 70000, tr_spk(schnorr_pub(sk2)))],
          'vout': [copy.deepcopy(tx['vout'][0]), out(60000, tr_spk(rng.randbytes(32)))]}
    sign_tx(nt, [None, ('schnorr', sk2, 0x00)])
    acc['ots40_rebuild_new_sponsor_v3_valid'] += validate(nt, 'R4')[0]
    at = {'version': 2, 'locktime': 0,
          'vin': [copy.deepcopy(tx['vin'][0]), coin(rng, 'schnorr', 5000, ATT_SPK)],
          'vout': [copy.deepcopy(tx['vout'][0])]}
    sign_tx(at, [None, ('schnorr', ATT_SK, 0x00)])
    acc['leaked_sig_third_party_reanchor_valid'] += validate(at, 'R4')[0]
    acc['leaked_sig_payment_preserved'] += (at['vout'][0] == tx['vout'][0])
    bad = copy.deepcopy(at)
    bad['vout'][0]['spk'] = ATT_SPK
    sign_tx(bad, [None, ('schnorr', ATT_SK, 0x00)])
    ok, why = validate(bad, 'R4')
    acc['leaked_sig_payment_redirect_rejected'] += (not ok and why == 'input0')
    gx, gowners = build('G_ots41_all_sponsor_v3', rng)
    all_owners.extend(gowners)
    sk3 = rng.randrange(1, N)
    g3 = {'version': 3, 'locktime': gx['locktime'] + 3,
          'vin': [copy.deepcopy(gx['vin'][0]), coin(rng, 'schnorr', 70000, tr_spk(schnorr_pub(sk3)))],
          'vout': [copy.deepcopy(gx['vout'][0]), out(60000, tr_spk(rng.randbytes(32)))]}
    sign_tx(g3, [None, ('schnorr', sk3, 0x00)])
    acc['ots41_rebuild_v3_valid'] += validate(g3, 'R4')[0]
    g2 = copy.deepcopy(g3)
    g2['version'] = 2
    sign_tx(g2, [None, ('schnorr', sk3, 0x00)])
    ok, why = validate(g2, 'R4')
    acc['ots41_rebuild_v2_rejected_at_owner'] += (not ok and why == 'input0')


def main():
    global ATT_XONLY, ATT_SPK
    rng = random.Random(SEED)
    ATT_XONLY = schnorr_pub(ATT_SK)
    ATT_SPK = tr_spk(ATT_XONLY)
    failures = []
    st = self_test(rng)
    for k, v in st.items():
        if not v:
            failures.append('self_test:' + k)
    all_owners = []
    res = {}
    for rule in ('R3', 'R4'):
        res[rule] = {c: {'origin_valid': 0, 'origin_rejects': {}, 'txid_malleable_txs': 0,
                         'by_mutation': {m: 0 for m, _ in MUTS}} for c in CLASSES}
    for t in range(TRIALS):
        for cls in CLASSES:
            tx, owners = build(cls, rng)
            all_owners.extend(owners)
            tid = txid(tx)
            mutated = []
            for name, fn in MUTS:
                m = fn(copy.deepcopy(tx), rng)
                mutated.append((name, m))
            for rule in ('R3', 'R4'):
                r = res[rule][cls]
                ok, why = validate(tx, rule)
                if not ok:
                    r['origin_rejects'][why] = r['origin_rejects'].get(why, 0) + 1
                    continue
                r['origin_valid'] += 1
                hit = False
                for name, m in mutated:
                    if m is None:
                        continue
                    if validate(m, rule)[0] and txid(m) != tid:
                        r['by_mutation'][name] += 1
                        hit = True
                if hit:
                    r['txid_malleable_txs'] += 1
    T = TRIALS
    allT = {m: T for m, _ in MUTS}
    zero = {m: 0 for m, _ in MUTS}
    exp_r3 = {
        'A_all_ots': dict(zero, locktime_plus_1=T, version_toggle=T,
                          append_attacker_input_signed_all=T, append_attacker_output_from_fee=T),
        'B_ots_p2a': dict(allT),
        'C_ots_p2wsh_optrue': dict(allT),
        'D_ots_single_acp_sponsor': dict(zero, append_attacker_input_signed_all=T,
                                         append_attacker_output_from_fee=T),
        'E_ots40_all_sponsor': dict(zero), 'F_lone_owner_all': dict(zero),
        'G_ots41_all_sponsor_v3': dict(zero)}
    for cls in CLASSES:
        r3, r4 = res['R3'][cls], res['R4'][cls]
        if r3['origin_valid'] != T:
            failures.append('R3 origin %s %d' % (cls, r3['origin_valid']))
        if r3['by_mutation'] != exp_r3[cls]:
            failures.append('R3 mutations %s' % cls)
        exp_m = T if cls[0] in 'ABCD' else 0
        if r3['txid_malleable_txs'] != exp_m:
            failures.append('R3 malleable %s' % cls)
        if cls[0] in 'ABCD':
            if r4['origin_valid'] != 0 or r4['origin_rejects'] != {'C-1': T}:
                failures.append('R4 should reject %s via C-1' % cls)
        else:
            if r4['origin_valid'] != T:
                failures.append('R4 origin %s' % cls)
        if r4['txid_malleable_txs'] != 0 or any(r4['by_mutation'].values()):
            failures.append('R4 malleable %s' % cls)
    acc = {k: 0 for k in ['ots40_rebuild_new_sponsor_v3_valid', 'leaked_sig_third_party_reanchor_valid',
                          'leaked_sig_payment_preserved', 'leaked_sig_payment_redirect_rejected',
                          'ots41_rebuild_v3_valid', 'ots41_rebuild_v2_rejected_at_owner']}
    for t in range(TRIALS):
        rebuild_tests(rng, all_owners, acc)
    for k, v in acc.items():
        if v != T:
            failures.append('rebuild %s %d' % (k, v))
    d_tx, o1 = build('D_ots_single_acp_sponsor', rng)
    e_tx, o2 = build('E_ots40_all_sponsor', rng)
    f_tx, o3 = build('F_lone_owner_all', rng)
    all_owners.extend(o1 + o2 + o3)
    cost = {'sponsor_input_wu_single_acp_0x83': input_weight(d_tx['vin'][1]),
            'sponsor_input_wu_all_0x00': input_weight(e_tx['vin'][1]),
            'sponsor_delta_wu': input_weight(e_tx['vin'][1]) - input_weight(d_tx['vin'][1]),
            'lone_owner_inputs': len(f_tx['vin']),
            'lone_owner_witness_delta_vs_0x40_bytes': wit_len(f_tx['vin'][0]) - wit_len(e_tx['vin'][0])}
    if cost['sponsor_input_wu_all_0x00'] != 230 or cost['sponsor_input_wu_single_acp_0x83'] != 231:
        failures.append('anchor cost')
    if cost['lone_owner_witness_delta_vs_0x40_bytes'] != 0:
        failures.append('lone owner witness delta')
    multi = sum(1 for l in all_owners if len(l.signed) != 1)
    if multi:
        failures.append('owners signing more than once: %d' % multi)
    report = {
        'proposal': 'SIT-BIP-0413 R4 anchor rule C-1',
        'closes': ['OTS-P1-GAP (Turn 964)', 'P-1 relay dependence (Turn 959)'],
        'seed': SEED, 'trials': T, 'self_test': st,
        'tx_classes': CLASSES,
        'results': res,
        'summary': {
            'r3_classes_txid_malleable': sum(1 for c in CLASSES if res['R3'][c]['txid_malleable_txs']),
            'r4_classes_txid_malleable': sum(1 for c in CLASSES if res['R4'][c]['txid_malleable_txs']),
            'r4_classes_rejected_by_c1': sum(1 for c in CLASSES if res['R4'][c]['origin_rejects'].get('C-1')),
            'r3_fee_redirect_by_third_party_all_ots': res['R3']['A_all_ots']['by_mutation']['append_attacker_output_from_fee']},
        'rebuild_property': acc,
        'anchor_cost': cost,
        'owners_total': len(all_owners), 'owners_signing_twice': multi,
        'residual': 'An OTS signature leaked before anchoring can be re-anchored by its holder; payment preserved. W-OTS-CHAIN: pre-sign OTS children only on confirmed parents or parents whose anchor key the wallet controls.',
        'scope': 'Real BIP-340 Schnorr and Lamport-SHA256 one-time signatures; BIP-341 field scope, not byte layout; no PQ size or mempool policy modelled.',
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True))
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()

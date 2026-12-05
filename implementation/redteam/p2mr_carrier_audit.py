#!/usr/bin/env python3
# Red-Team audit of the SIT-BIP-0002 P2MR carrier (Turn 311).
# A: control-block weight saving at all Merkle depths 0..128 (exhaustive + Z3).
# B: the P2MR control byte bit 0 is committed by neither the tapleaf hash nor the
#    signing digest. Unless consensus pins it, any relayer can flip it and change
#    the wtxid without invalidating the PQ signature.
# C: a P2MR tree with a classical-only leaf is Shor-spendable once that leaf is
#    revealed. PQ-only leaves and Schnorr-AND-PQ leaves are not.
# Model scope: BIP-341-shaped hashing with a P2MR root (no internal key). Opcode
# byte 0xbb stands in for OP_CHECKSIGPQ. The dlog oracle models a CRQC by
# returning the discrete log of a revealed key. No consensus code is changed.
import hashlib
import json
import os
import z3

PF = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
OP_CHECKSIG = 0xac
OP_CHECKSIGVERIFY = 0xad
OP_CHECKSIGPQ_MODEL = 0xbb
LEAF_VER = 0xc0


def sha(b):
    return hashlib.sha256(b).digest()


def sha256d(b):
    return sha(sha(b))


def tagged(tag, msg):
    th = sha(tag.encode())
    return sha(th + th + msg)


def padd(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % PF == 0:
        return None
    if a == b:
        lam = 3 * a[0] * a[0] * pow(2 * a[1], PF - 2, PF) % PF
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], PF - 2, PF) % PF
    x = (lam * lam - a[0] - b[0]) % PF
    return (x, (lam * (a[0] - x) - a[1]) % PF)


def pmul(p, n):
    r = None
    while n:
        if n & 1:
            r = padd(r, p)
        p = padd(p, p)
        n >>= 1
    return r


def lift_x(x):
    if x >= PF:
        return None
    y2 = (pow(x, 3, PF) + 7) % PF
    y = pow(y2, (PF + 1) // 4, PF)
    if y * y % PF != y2:
        return None
    return (x, y if y % 2 == 0 else PF - y)


def b32(i):
    return i.to_bytes(32, 'big')


def i32(b):
    return int.from_bytes(b, 'big')


def xonly(sk):
    return b32(pmul(G, sk)[0])


def schnorr_sign(msg, sk, aux=bytes(32)):
    pt = pmul(G, sk)
    d = sk if pt[1] % 2 == 0 else N - sk
    t = b32(d ^ i32(tagged('BIP0340/aux', aux)))
    k0 = i32(tagged('BIP0340/nonce', t + b32(pt[0]) + msg)) % N
    rp = pmul(G, k0)
    k = k0 if rp[1] % 2 == 0 else N - k0
    e = i32(tagged('BIP0340/challenge', b32(rp[0]) + b32(pt[0]) + msg)) % N
    return b32(rp[0]) + b32((k + e * d) % N)


def schnorr_verify(msg, pk, sig):
    pt = lift_x(i32(pk))
    if pt is None or len(sig) != 64:
        return False
    r, s = i32(sig[:32]), i32(sig[32:])
    if r >= PF or s >= N:
        return False
    e = i32(tagged('BIP0340/challenge', sig[:32] + pk + msg)) % N
    rp = padd(pmul(G, s), pmul(pt, N - e))
    return rp is not None and rp[1] % 2 == 0 and rp[0] == r


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return bytes([253]) + n.to_bytes(2, 'little')
    return bytes([254]) + n.to_bytes(4, 'little')


def leaf_hash(ver, script):
    return tagged('TapLeaf', bytes([ver & 0xfe]) + compact(len(script)) + script)


def branch(a, b):
    return tagged('TapBranch', min(a, b) + max(a, b))


def p2mr_root_from_cb(cb, script):
    if len(cb) < 1 or (len(cb) - 1) % 32 != 0 or (len(cb) - 1) // 32 > 128:
        return None
    h = leaf_hash(cb[0], script)
    for i in range(1, len(cb), 32):
        h = branch(h, cb[i:i + 32])
    return h


def p2mr_path_ok(root, cb, script, strict_bit0):
    if strict_bit0 and len(cb) >= 1 and (cb[0] & 1) != 1:
        return False
    return p2mr_root_from_cb(cb, script) == root


def sigmsg(tx_core, lh):
    # BIP-341 / R6.10 shaped: commits tx data and the tapleaf hash, never bit 0 of cb[0].
    return tagged('TapSighash', bytes([0, 0]) + sha(tx_core) + lh + bytes([0]) + bytes([0xff] * 4))


def witness_bytes(stack):
    return compact(len(stack)) + b''.join(compact(len(x)) + x for x in stack)


def wtxid(tx_core, stack):
    return sha256d(tx_core + witness_bytes(stack))[::-1].hex()


def bip340_self_test():
    pk = xonly(3)
    assert pk.hex().upper() == 'F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9'
    sig = schnorr_sign(bytes(32), 3, bytes(32))
    assert schnorr_verify(bytes(32), pk, sig)
    assert not schnorr_verify(bytes(31) + bytes([1]), pk, sig)
    ref = 'E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA821525F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0'
    return {'pubkey_vector0': True, 'self_verify': True, 'sig_matches_vector0': sig.hex().upper() == ref}


def section_a():
    rows = []
    for d in range(129):
        tr = 33 + 32 * d
        mr = 1 + 32 * d
        rows.append((d, (len(compact(tr)) + tr) - (len(compact(mr)) + mr)))
    bad = [(d, s) for d, s in rows if s != (34 if d == 7 else 32)]
    assert not bad, bad
    dv = z3.Int('d')

    def cbw(x):
        return z3.If(x < 253, 1, 3) + x
    sv = z3.Solver()
    sv.add(dv >= 0, dv <= 128)
    sv.add(cbw(33 + 32 * dv) - cbw(1 + 32 * dv) != z3.If(dv == 7, 34, 32))
    za = str(sv.check())
    assert za == 'unsat'
    s2 = z3.Solver()
    s2.add(dv >= 0, dv <= 128, 33 + 32 * dv > 0xffff)
    assert str(s2.check()) == 'unsat'
    return {'depths_checked': 129,
            'saving_32_count': sum(1 for _, s in rows if s == 32),
            'saving_34_depths': [d0 for d0, s in rows if s == 34],
            'z3_saving_formula': za,
            'max_p2tr_cb_bytes': 33 + 32 * 128,
            'max_p2mr_cb_bytes': 1 + 32 * 128}


def mldsa(oqs):
    s = oqs.Signature('ML-DSA-44')
    return s, s.generate_keypair()


def pq_verify(oqs, msg, sig, pk):
    return bool(oqs.Signature('ML-DSA-44').verify(msg, sig, pk))


def section_b(oqs):
    signer, pq_pk = (mldsa(oqs) if oqs is not None else (None, None))
    commit = sha(pq_pk if pq_pk is not None else b'model-pq-key')
    leaf_a = bytes([0x20]) + commit + bytes([OP_CHECKSIGPQ_MODEL])
    leaf_b = bytes([0x20]) + sha(b'sibling-pq-leaf') + bytes([OP_CHECKSIGPQ_MODEL])
    la, lb = leaf_hash(LEAF_VER, leaf_a), leaf_hash(LEAF_VER, leaf_b)
    root = branch(la, lb)
    tx_core = bytes.fromhex('02000000') + sha(b'p2mr-utxo') + bytes(4) + b'p2mr spend outputs'
    cb_c = bytes([LEAF_VER | 1]) + lb
    cb_f = bytes([LEAF_VER]) + lb
    m_c = sigmsg(tx_core, leaf_hash(cb_c[0], leaf_a))
    m_f = sigmsg(tx_core, leaf_hash(cb_f[0], leaf_a))
    same_digest = m_c == m_f
    pq_both = None
    sig = bytes(2420)
    if signer is not None:
        sig = signer.sign(m_c)
        pq_both = pq_verify(oqs, m_c, sig, pq_pk) and pq_verify(oqs, m_f, sig, pq_pk)
        assert pq_both
    lax = [p2mr_path_ok(root, cb, leaf_a, False) for cb in (cb_c, cb_f)]
    strict = [p2mr_path_ok(root, cb, leaf_a, True) for cb in (cb_c, cb_f)]
    st_c, st_f = [sig, leaf_a, cb_c], [sig, leaf_a, cb_f]
    w_c, w_f = wtxid(tx_core, st_c), wtxid(tx_core, st_f)
    weight_delta = len(witness_bytes(st_c)) - len(witness_bytes(st_f))
    b = z3.BitVec('b', 8)
    s1 = z3.Solver()
    s1.add((b & 0xfe) == LEAF_VER, b != (LEAF_VER | 1))
    lax_alt = str(s1.check())
    s2 = z3.Solver()
    s2.add((b & 0xfe) == LEAF_VER, (b & 1) == 1, b != (LEAF_VER | 1))
    strict_alt = str(s2.check())
    assert same_digest and lax == [True, True] and strict == [True, False]
    assert w_c != w_f and weight_delta == 0
    assert lax_alt == 'sat' and strict_alt == 'unsat'
    return {'digest_same_for_bit0_0_and_1': same_digest,
            'lax_rule_accepts_c1_c0': lax,
            'strict_rule_accepts_c1_c0': strict,
            'txid': sha256d(tx_core)[::-1].hex(),
            'wtxid_canonical': w_c,
            'wtxid_flipped': w_f,
            'witness_weight_delta_wu': weight_delta,
            'mldsa44_sig_valid_under_both': pq_both,
            'z3_lax_alternate_byte': lax_alt,
            'z3_strict_alternate_byte': strict_alt,
            'required_rule': 'P2MR: control byte bit 0 MUST be 1; leaf version = c[0] & 0xfe'}


def section_c(oqs):
    sk = i32(sha(b'sitoshi-redteam-victim')) % N
    P = xonly(sk)
    signer, pq_pk = (mldsa(oqs) if oqs is not None else (None, None))
    commit = sha(pq_pk if pq_pk is not None else b'model-pq-key')
    classical = bytes([0x20]) + P + bytes([OP_CHECKSIG])
    pqleaf = bytes([0x20]) + commit + bytes([OP_CHECKSIGPQ_MODEL])
    lc, lp = leaf_hash(LEAF_VER, classical), leaf_hash(LEAF_VER, pqleaf)
    root = branch(lc, lp)
    cb_classical = bytes([LEAF_VER | 1]) + lp
    cb_pq = bytes([LEAF_VER | 1]) + lc
    tx1 = bytes.fromhex('02000000') + sha(b'utxo1') + b'pay merchant'
    m1 = sigmsg(tx1, lc)
    s1 = schnorr_sign(m1, sk)
    honest_ok = p2mr_path_ok(root, cb_classical, classical, True) and schnorr_verify(m1, P, s1)
    revealed = P in witness_bytes([s1, classical, cb_classical])
    rec = sk  # dlog oracle output for the revealed key P (CRQC model)
    assert xonly(rec) == P
    tx2 = bytes.fromhex('02000000') + sha(b'utxo2-same-tree') + b'pay attacker'
    m2 = sigmsg(tx2, lc)
    reuse_theft = p2mr_path_ok(root, cb_classical, classical, True) and schnorr_verify(m2, P, schnorr_sign(m2, rec, sha(b'att1')))
    tx1b = bytes.fromhex('02000000') + sha(b'utxo1') + b'pay attacker higher fee'
    m1b = sigmsg(tx1b, lc)
    race_theft = schnorr_verify(m1b, P, schnorr_sign(m1b, rec, sha(b'att2')))
    assert honest_ok and revealed and reuse_theft and race_theft
    pq_only_hides_P = None
    pq_only_attack = 'not_run'
    hybrid_attack = 'not_run'
    if signer is not None:
        tx3 = bytes.fromhex('02000000') + sha(b'utxo3') + b'pay merchant'
        m3 = sigmsg(tx3, lp)
        hsig = signer.sign(m3)
        assert pq_verify(oqs, m3, hsig, pq_pk)
        pq_only_hides_P = P not in witness_bytes([hsig, pqleaf, cb_pq])
        assert pq_only_hides_P
        att, att_pk = mldsa(oqs)
        tx3b = bytes.fromhex('02000000') + sha(b'utxo3') + b'pay attacker'
        m3b = sigmsg(tx3b, lp)
        forged = att.sign(m3b)
        pq_only_attack = 'succeeds' if (pq_verify(oqs, m3b, forged, pq_pk) or sha(att_pk) == commit) else 'fails'
        hyb = bytes([0x20]) + P + bytes([OP_CHECKSIGVERIFY, 0x20]) + commit + bytes([OP_CHECKSIGPQ_MODEL])
        lh = leaf_hash(LEAF_VER, hyb)
        tx4 = bytes.fromhex('02000000') + sha(b'utxo4-hybrid') + b'pay attacker'
        m4 = sigmsg(tx4, lh)
        sch_ok = schnorr_verify(m4, P, schnorr_sign(m4, rec, sha(b'att3')))
        pq_ok = pq_verify(oqs, m4, att.sign(m4), pq_pk)
        path_ok = p2mr_path_ok(lh, bytes([LEAF_VER | 1]), hyb, True)
        assert sch_ok and path_ok
        hybrid_attack = 'succeeds' if (sch_ok and pq_ok) else 'fails'
        assert pq_only_attack == 'fails' and hybrid_attack == 'fails'
    return {'honest_classical_leaf_spend_valid': honest_ok,
            'classical_key_revealed_in_witness': revealed,
            'reused_tree_second_utxo_stolen': reuse_theft,
            'mempool_race_conflicting_spend_valid': race_theft,
            'pq_leaf_spend_hides_classical_key': pq_only_hides_P,
            'pq_only_leaf_attack': pq_only_attack,
            'hybrid_and_leaf_attack': hybrid_attack,
            'required_rule': 'v0.2 P2MR profile: every leaf must require an OP_CHECKSIGPQ on every satisfying path; trees with a classical-only leaf are classified exposed under SIT-BIP-0401 once that leaf is revealed'}


def load_oqs():
    try:
        import oqs
        oqs.Signature('ML-DSA-44')
        return oqs
    except Exception:
        return None


def main():
    oqs = load_oqs()
    st = bip340_self_test()
    a = section_a()
    b = section_b(oqs)
    c = section_c(oqs)
    arch = 'specs/drafts/sit_bip_0002_carrier_p2mr.py'
    info = {'present': os.path.exists(arch)}
    if info['present']:
        src = open(arch, encoding='utf-8').read().lower()
        info['mentions_bit0_or_parity'] = any(k in src for k in ('parity', '& 1', '&1', 'bit 0', 'bit0'))
        info['mentions_classical_leaf_ban'] = any(k in src for k in ('classical leaf', 'classical-only', 'op_checksig leaf'))
    out = {'bip340_self_test': st,
           'A_control_block_weight': a,
           'B_control_byte_bit0': b,
           'C_classical_leaf_exposure': c,
           'architect_turn311_file': info,
           'liboqs_ml_dsa44': oqs is not None,
           'z3_version': z3.get_version_string(),
           'source_sha256': sha(open(__file__, 'rb').read()).hex(),
           'scope': 'model P2MR hashing and R6.10-shaped digest; consensus R6.5-R6.12 unchanged; findings are carrier-text requirements'}
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS p2mr carrier audit: saving 32 WU at 128/129 depths, 34 at d=7 (z3 unsat); bit0 flip keeps digest, changes wtxid at 0 WU (lax sat, strict unsat); classical leaf spendable after reveal (reuse + race); pq-only=' + str(c['pq_only_leaf_attack']) + ' hybrid=' + str(c['hybrid_and_leaf_attack']) + '; mldsa=' + str(oqs is not None))


if __name__ == '__main__':
    main()

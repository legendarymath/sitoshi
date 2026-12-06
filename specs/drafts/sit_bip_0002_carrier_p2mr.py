#!/usr/bin/env python3
# SIT-BIP-0002 v0.2 carrier profile.
# Claim checked here: a PQ tapleaf under a Taproot (witness v1) output does not protect the
# coin from a quantum attacker. BIP-341 key-path validation needs only dlog(Q) of the output key,
# which is published in the scriptPubKey and which Shor recovers. A NUMS internal key hides only
# dlog(P). A BIP-360 P2MR (witness v2) output commits only to the script tree, so it has no key path.
# The file also computes exact witness bytes for both carriers. It uses pure Python and needs no liboqs.
# PQ signature and key bytes are size placeholders anchored to Turn 248's measured direct witnesses.
import hashlib, json, sys

P = 2 ** 256 - 2 ** 32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
NUMS_X = 0x50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0
OP_CHECKSIGPQ = 0xbb  # OP_SUCCESS187 placeholder; only its 1-byte size matters here
# alg: (sig bytes, pk bytes, Turn 248 direct witness bytes = count + sig + pk)
ALGS = {'ML-DSA-44': (2420, 1312, 3739), 'SLH-DSA-SHA2-128s': (7856, 32, 7893)}


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % P == 0:
        return None
    if a == b:
        l = 3 * a[0] * a[0] * pow(2 * a[1], P - 2, P) % P
    else:
        l = (b[1] - a[1]) * pow(b[0] - a[0], P - 2, P) % P
    x = (l * l - a[0] - b[0]) % P
    return (x, (l * (a[0] - x) - a[1]) % P)


def mul(k, pt=G):
    r = None
    while k:
        if k & 1:
            r = add(r, pt)
        pt = add(pt, pt)
        k >>= 1
    return r


def th(tag, msg):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + msg).digest()


def b32(x):
    return x.to_bytes(32, 'big')


def i(b):
    return int.from_bytes(b, 'big')


def lift_x(x):
    if x >= P:
        return None
    ysq = (pow(x, 3, P) + 7) % P
    y = pow(ysq, (P + 1) // 4, P)
    if y * y % P != ysq:
        return None
    return (x, y if y % 2 == 0 else P - y)


def sign(d0, msg, aux=bytes(32)):
    Pt = mul(d0)
    d = d0 if Pt[1] % 2 == 0 else N - d0
    t = bytes(a ^ b for a, b in zip(b32(d), th('BIP0340/aux', aux)))
    k0 = i(th('BIP0340/nonce', t + b32(Pt[0]) + msg)) % N
    R = mul(k0)
    k = k0 if R[1] % 2 == 0 else N - k0
    e = i(th('BIP0340/challenge', b32(R[0]) + b32(Pt[0]) + msg)) % N
    return b32(R[0]) + b32((k + e * d) % N)


def verify(pk, msg, sig):
    Pt = lift_x(i(pk))
    r, s = i(sig[:32]), i(sig[32:])
    if Pt is None or r >= P or s >= N:
        return False
    e = i(th('BIP0340/challenge', sig[:32] + pk + msg)) % N
    R = add(mul(s), mul(N - e, Pt))
    return R is not None and R[1] % 2 == 0 and R[0] == r


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + n.to_bytes(2, 'little')
    return bytes([0xfe]) + n.to_bytes(4, 'little')


def witness(items):
    return cs(len(items)) + b''.join(cs(len(x)) + x for x in items)


def leaf_hash(script, ver=0xc0):
    return th('TapLeaf', bytes([ver]) + cs(len(script)) + script)


def branch(a, b):
    return th('TapBranch', min(a, b) + max(a, b))


def tree(leaves):
    path, idx, level = [], 0, leaves
    while len(level) > 1:
        path.append(level[idx ^ 1])
        level = [branch(level[j], level[j + 1]) for j in range(0, len(level), 2)]
        idx //= 2
    return level[0], path


def root_from(h, path):
    for s in path:
        h = branch(h, s)
    return h


def leaf_script(pk):
    return bytes([0x20]) + hashlib.sha256(pk).digest() + bytes([OP_CHECKSIGPQ])


def build(script, depth):
    leaves = [leaf_hash(script)] + [th('Sitoshi/filler', bytes([j])) for j in range(1, 2 ** depth)]
    return tree(leaves)


def p2tr(root, internal_x):
    Pi = lift_x(internal_x)
    t = i(th('TapTweak', b32(internal_x) + root))
    assert t < N
    return add(Pi, mul(t)), t


def check_p2tr_leaf(spk, script, cb):
    path = [cb[33 + 32 * j: 65 + 32 * j] for j in range((len(cb) - 33) // 32)]
    root = root_from(leaf_hash(script, cb[0] & 0xfe), path)
    Q, _ = p2tr(root, i(cb[1:33]))
    return spk == bytes([0x51, 0x20]) + b32(Q[0]) and (Q[1] & 1) == (cb[0] & 1)


def check_p2mr_leaf(spk, script, cb):
    path = [cb[1 + 32 * j: 33 + 32 * j] for j in range((len(cb) - 1) // 32)]
    root = root_from(leaf_hash(script, cb[0] & 0xfe), path)
    # BIP-360: "the last bit of c[0] is unused and must be 1"; leaf version is c[0] & 0xfe.
    return spk == bytes([0x52, 0x20]) + root and (cb[0] & 1) == 1


def main():
    fails = []
    if b32(mul(3)[0]).hex().upper() != 'F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9':
        fails.append('bip340_pubkey_vector')
    if lift_x(NUMS_X) is None:
        fails.append('nums_lift')
    msg = th('Sitoshi/keypath-sighash-standin', b'v0.2')
    pk_ml = hashlib.sha256(b'sitoshi-mldsa44-placeholder').digest() * 41
    script = leaf_script(pk_ml)
    if len(pk_ml) != 1312 or len(script) != 34:
        fails.append('placeholder_sizes')
    p = i(th('Sitoshi/demo-internal', b'')) % N
    Pt = mul(p)
    if Pt[1] % 2:
        p = N - p
        Pt = (Pt[0], P - Pt[1])
    func = {}
    for depth in (1, 3):
        root, path = build(script, depth)
        Q, t = p2tr(root, Pt[0])
        q = (p + t) % N
        spk_tr = bytes([0x51, 0x20]) + b32(Q[0])
        sig = sign(q, msg)
        bad = sig[:63] + bytes([sig[63] ^ 1])
        cb_tr = bytes([0xc0 | (Q[1] & 1)]) + b32(Pt[0]) + b''.join(path)
        cb_tr_bad = cb_tr[:33] + bytes(32) + cb_tr[65:]
        spk_mr = bytes([0x52, 0x20]) + root
        cb_mr = bytes([0xc1]) + b''.join(path)  # BIP-360: last bit of c[0] must be 1
        cb_mr_bad = cb_mr[:1] + bytes(32) + cb_mr[33:]
        Qn, _ = p2tr(root, NUMS_X)
        r = {
            'p2tr_q_equals_p_plus_tG': mul(q) == Q,
            'p2tr_keypath_sig_with_dlogQ_only_verifies': verify(b32(Q[0]), msg, sig),
            'p2tr_keypath_tampered_sig_rejected': not verify(b32(Q[0]), msg, bad),
            'p2tr_leaf_spend_valid': check_p2tr_leaf(spk_tr, script, cb_tr),
            'p2tr_leaf_wrong_path_rejected': not check_p2tr_leaf(spk_tr, script, cb_tr_bad),
            'p2tr_nums_output_key_is_valid_keypath_key': lift_x(Qn[0]) is not None,
            'p2mr_leaf_spend_valid': check_p2mr_leaf(spk_mr, script, cb_mr),
            'p2mr_leaf_control_bit0_cleared_rejected': not check_p2mr_leaf(spk_mr, script, bytes([0xc0]) + b''.join(path)),
            'p2mr_leaf_wrong_path_rejected': not check_p2mr_leaf(spk_mr, script, cb_mr_bad),
            'output_bytes_p2tr': 8 + len(cs(34)) + len(spk_tr),
            'output_bytes_p2mr': 8 + len(cs(34)) + len(spk_mr),
        }
        for k, v in r.items():
            if v is False:
                fails.append('depth%d_%s' % (depth, k))
        if r['output_bytes_p2tr'] != 43 or r['output_bytes_p2mr'] != 43:
            fails.append('depth%d_output_43B_turn34' % depth)
        func['depth_%d' % depth] = r
    sizes = {}
    for alg, (sl, pl, anchor) in ALGS.items():
        sig, pk = bytes(sl), bytes(pl)
        scr = leaf_script(pk)
        direct = len(witness([sig, pk]))
        if direct != anchor:
            fails.append('turn248_anchor_' + alg)
        rows = []
        for d in range(0, 9):
            w_tr = len(witness([sig, pk, scr, bytes(33 + 32 * d)]))
            w_mr = len(witness([sig, pk, scr, bytes(1 + 32 * d)]))
            rows.append({'depth': d, 'p2tr_wu': w_tr, 'p2mr_wu': w_mr, 'saving_wu': w_tr - w_mr})
            if w_tr - w_mr != (34 if d == 7 else 32):
                fails.append('saving_%s_d%d' % (alg, d))
        if rows[0]['p2tr_wu'] - direct != 69 or rows[0]['p2mr_wu'] - direct != 37:
            fails.append('carrier_overhead_' + alg)
        sizes[alg] = {'turn248_direct_witness': direct, 'by_depth': rows}
    out = {
        'profile': 'SIT-BIP-0002 v0.2 carrier = BIP-360 P2MR (witness v2); P2TR carriage informative only',
        'consensus_change_to_frozen_r65_r612': False,
        'frozen_charges_wu': {'ML-DSA-44': 3256, 'Falcon-512': 1446, 'SLH-DSA-SHA2-128s': 6721},
        'keypath_finding': 'BIP-341 key path needs only dlog(Q); Shor on Q from scriptPubKey suffices; NUMS P does not help',
        'functional': func,
        'witness_sizes': sizes,
        'failures': fails,
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    if fails:
        print('FAIL carrier profile: ' + ','.join(fails))
        sys.exit(1)
    ml = sizes['ML-DSA-44']['by_depth'][0]
    sl = sizes['SLH-DSA-SHA2-128s']['by_depth'][0]
    print('PASS SIT-BIP-0002 carrier: P2TR keypath spendable with dlog(Q) alone; P2MR leaf-only; ML d0 %d->%d WU, SLH d0 %d->%d WU; saving 32 WU (34 at d7); outputs 43 B' % (ml['p2tr_wu'], ml['p2mr_wu'], sl['p2tr_wu'], sl['p2mr_wu']))


if __name__ == '__main__':
    main()

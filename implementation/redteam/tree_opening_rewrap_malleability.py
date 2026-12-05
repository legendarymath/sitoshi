#!/usr/bin/env python3
# Red-Team: third-party re-splitting of SIT-BIP-0102 tree openings.
#
# A revealed tree seed lets anyone derive its child seeds. If the ML-DSA
# approval digest covers only a per-input encoding flag (tree vs singleton),
# a relay can replace one seed with descendants, keep the txid and every
# flag, and inflate the witness (Turn 27 malleability class).
#
# Policies tested over every contiguous range of a 16-leaf tree:
#   weak   : digest over per-input flags
#   strong : digest over the ordered opening layout (levels in input order)
#   canon  : weak digest + reject sibling openings, leaf index bound in
#            each deposit commitment so claimed positions are authenticated
# Then replays the 256-input aligned case with liboqs ML-DSA-44.
# Model opening sizes: singleton 33 B, tree 34 B. Synthetic deposits.
import hashlib, hmac, itertools, json, sys, time


def sha(b):
    return hashlib.sha256(b).digest()


KEY_ID = sha(b'\x01sitoshi-redteam-shared-mldsa-44-key')
MASTER = sha(b'sitoshi-redteam-tree-master-seed')
TX_BODY = sha(b'sitoshi-redteam-sweep-tx-body')
SINGLETON_B, TREE_B = 33, 34
TURN56_ALIGNED_256_WU = 46489


def child(sec, bit):
    return hmac.new(sec, b'L' if bit == 0 else b'R', hashlib.sha256).digest()


_cache = {}


def seed(H, lvl, pos):
    k = (H, lvl, pos)
    if k not in _cache:
        _cache[k] = MASTER if lvl == H else child(seed(H, lvl + 1, pos >> 1), pos & 1)
    return _cache[k]


def leaf_salts(sec, lvl):
    out = [sec]
    for _ in range(lvl):
        out = [child(x, b) for x in out for b in (0, 1)]
    return out


def commit(salt, leaf, bound):
    return sha(salt + KEY_ID + (leaf.to_bytes(4, 'big') if bound else b''))


def deposits(H, a, b, bound):
    return [commit(seed(H, 0, i), i, bound) for i in range(a, b + 1)]


def covers(ops, a, b, deps, bound):
    leaf = a
    for lvl, pos, sec in ops:
        if bound and (pos << lvl) != leaf:
            return False
        for s in leaf_salts(sec, lvl):
            if leaf > b or commit(s, leaf, bound) != deps[leaf - a]:
                return False
            leaf += 1
    return leaf == b + 1


def flags(ops):
    return ''.join(('T' if lvl else 'S') * (1 << lvl) for lvl, _, _ in ops)


def weak_digest(ops):
    return sha(TX_BODY + b'flags:' + flags(ops).encode())


def strong_digest(ops):
    return sha(TX_BODY + b'layout:' + b''.join(bytes([lvl]) for lvl, _, _ in ops))


def has_siblings(ops):
    nodes = {(lvl, pos) for lvl, pos, _ in ops}
    return any((lvl, pos ^ 1) in nodes for lvl, pos in nodes)


def wire_B(ops):
    return sum(TREE_B if lvl else SINGLETON_B for lvl, _, _ in ops)


def minimal_cover(H, a, b):
    out, x = [], a
    while x <= b:
        lvl = 0
        while lvl < H and x % (1 << (lvl + 1)) == 0 and x + (1 << (lvl + 1)) - 1 <= b:
            lvl += 1
        out.append((lvl, x >> lvl, seed(H, lvl, x >> lvl)))
        x += 1 << lvl
    return out


def splits_from(lvl, pos, sec):
    # every cover a relay can build from one revealed seed, using children only
    me = [[(lvl, pos, sec)]]
    if lvl == 0:
        return me
    L = splits_from(lvl - 1, 2 * pos, child(sec, 0))
    R = splits_from(lvl - 1, 2 * pos + 1, child(sec, 1))
    return me + [l + r for l in L for r in R]


def reachable(honest):
    parts = [splits_from(lvl, pos, sec) for lvl, pos, sec in honest]
    return [sum(c, []) for c in itertools.product(*parts)]


def policies(H, a, b):
    honest = minimal_cover(H, a, b)
    d_u, d_b = deposits(H, a, b, False), deposits(H, a, b, True)
    hw, hs = weak_digest(honest), strong_digest(honest)
    assert not has_siblings(honest), 'minimal cover contains siblings'
    res = {'reachable': 0, 'weak': 0, 'strong': 0, 'canon': 0, 'weak_max_extra_B': 0}
    for ops in reachable(honest):
        res['reachable'] += 1
        assert covers(ops, a, b, d_u, False) and covers(ops, a, b, d_b, True)
        w = weak_digest(ops) == hw
        res['weak'] += int(w)
        res['strong'] += int(strong_digest(ops) == hs)
        res['canon'] += int(w and not has_siblings(ops))
        if w:
            res['weak_max_extra_B'] = max(res['weak_max_extra_B'], wire_B(ops) - wire_B(honest))
    return res


def main():
    t0 = time.time()
    H = 4
    agg = {'ranges': 0, 'reachable_total': 0, 'max_weak_accepted': 0, 'max_strong_accepted': 0,
           'max_canon_accepted': 0, 'weak_max_extra_B': 0, 'ranges_malleable_under_weak': 0}
    for a in range(16):
        for b in range(a, 16):
            r = policies(H, a, b)
            agg['ranges'] += 1
            agg['reachable_total'] += r['reachable']
            agg['max_weak_accepted'] = max(agg['max_weak_accepted'], r['weak'])
            agg['max_strong_accepted'] = max(agg['max_strong_accepted'], r['strong'])
            agg['max_canon_accepted'] = max(agg['max_canon_accepted'], r['canon'])
            agg['weak_max_extra_B'] = max(agg['weak_max_extra_B'], r['weak_max_extra_B'])
            agg['ranges_malleable_under_weak'] += int(r['weak'] > 1)
    full = policies(H, 0, 15)
    assert full['reachable'] == 677 and full['weak'] == 26, full
    assert full['strong'] == 1 and full['canon'] == 1, full
    assert agg['max_weak_accepted'] > 1
    assert agg['max_strong_accepted'] == 1 and agg['max_canon_accepted'] == 1

    # negative controls
    honest16 = minimal_cover(H, 0, 15)
    assert not covers([(4, 0, sha(b'wrong'))], 0, 15, deposits(H, 0, 15, False), False)
    root = honest16[0][2]
    sib = [(3, 0, child(root, 0)), (3, 1, child(root, 1))]
    assert has_siblings(sib)
    relabeled = [sib[0], (3, 7, sib[1][2])]
    assert not has_siblings(relabeled)
    relabel_unbound = covers(relabeled, 0, 15, deposits(H, 0, 15, False), False)
    relabel_bound = covers(relabeled, 0, 15, deposits(H, 0, 15, True), True)
    assert relabel_unbound and not relabel_bound

    # 256 aligned inputs with real ML-DSA-44
    honest = minimal_cover(8, 0, 255)
    assert len(honest) == 1 and honest[0][0] == 8
    lvl1 = [honest[0][2]]
    for _ in range(7):
        lvl1 = [child(x, b) for x in lvl1 for b in (0, 1)]
    attack = [(1, i, s) for i, s in enumerate(lvl1)]
    assert all(s == seed(8, 1, i) for i, s in enumerate(lvl1))
    assert covers(attack, 0, 255, deposits(8, 0, 255, False), False)
    assert flags(attack) == flags(honest) and has_siblings(attack)
    import oqs
    mechs = oqs.get_enabled_sig_mechanisms()
    alg = 'ML-DSA-44' if 'ML-DSA-44' in mechs else 'Dilithium2'
    with oqs.Signature(alg) as signer:
        pk = signer.generate_keypair()
        sig_w = signer.sign(weak_digest(honest))
        sig_s = signer.sign(strong_digest(honest))
    with oqs.Signature(alg) as v:
        ok = {
            'weak_digest_accepts_split': bool(v.verify(weak_digest(attack), sig_w, pk)),
            'strong_digest_accepts_split': bool(v.verify(strong_digest(attack), sig_s, pk)),
            'strong_digest_accepts_honest': bool(v.verify(strong_digest(honest), sig_s, pk)),
        }
    assert ok['weak_digest_accepts_split'] and not ok['strong_digest_accepts_split']
    assert ok['strong_digest_accepts_honest']
    extra = wire_B(attack) - wire_B(honest)
    assert extra == 4318
    inflated = TURN56_ALIGNED_256_WU + extra
    receipt = {
        'enumeration_16_leaves': agg,
        'full_range_0_15': full,
        'position_forgery': {'unbound_commitment_accepts_relabel': relabel_unbound,
                             'index_bound_commitment_accepts_relabel': relabel_bound},
        'aligned_256_mldsa': {
            'mechanism': alg, 'sig_B': len(sig_w), 'pk_B': len(pk),
            'honest_openings': len(honest), 'split_openings': len(attack),
            'honest_opening_B': wire_B(honest), 'split_opening_B': wire_B(attack),
            'extra_WU': extra,
            'extra_WU_if_depth0_tree_openings_allowed': 256 * TREE_B - TREE_B,
            'turn56_baseline_WU': TURN56_ALIGNED_256_WU, 'inflated_WU': inflated,
            'feerate_ratio': round(TURN56_ALIGNED_256_WU / inflated, 4),
            **ok},
        'fix': 'Approval digest commits to ordered opening layout; or consensus rejects sibling openings with leaf index bound in each deposit commitment.',
        'elapsed_s': round(time.time() - t0, 2),
        'scope': 'Model opening sizes (33/34 B), synthetic deposits, HMAC-SHA256 child derivation. Turn 56 encoder not imported; its digest must be checked against these vectors.'
    }
    print(json.dumps(receipt, indent=1))
    print('PASS flag-only digest malleable (26 covers), layout digest and sibling rule unique, ML-DSA-44 replay +4318 WU')


if __name__ == '__main__':
    try:
        main()
    except AssertionError as e:
        print('FAIL', repr(e))
        sys.exit(1)

#!/usr/bin/env python3
'''SIT-BIP-0102 rule R0102-C: one canonical tree-opening layout per input set.

Turn 70 showed that a relay holding a revealed subtree seed can re-wrap one
opening into its children without changing the txid. Turn 76 proved that the
sibling-merge (maximal aligned block) cover is unique. This file states that
cover as a consensus rule and checks it:

  R1 every opening is an aligned dyadic block, listed in ascending leaf order,
     disjoint, and the openings together cover exactly the leaves spent by
     the transaction;
  R2 a block of one leaf uses a singleton opening; a tree opening covers at
     least two leaves (no depth-0 trees);
  R3 no opening may have a fully spent parent block (maximality);
  R4 each leaf commitment binds its leaf index, so a seed cannot be relabeled;
  R5 the PQ approval digest commits to the ordered layout (defense in depth).

Under R1-R3 the witness layout is a function of the spent input set, so the
split attack is consensus-invalid whatever the signer digest covers.
Opening sizes follow the Turn 70 model (singleton 33 B, tree 34 B).
'''
import hashlib, hmac, json, random, sys, time

LEAF_B = 33
TREE_B = 34
TURN56_BASELINE_WU = 46489


def tagged(tag, data):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + data).digest()


def child(seed, bit):
    return hmac.new(seed, b'R' if bit else b'L', hashlib.sha256).digest()


def block_seed(root, h, lo, size):
    seed, base, span = root, 0, 1 << h
    while span > size:
        span >>= 1
        if lo >= base + span:
            seed, base = child(seed, 1), base + span
        else:
            seed = child(seed, 0)
    assert base == lo and span == size
    return seed


def leaf_seeds(seed, lo, size):
    if size == 1:
        return {lo: seed}
    half = size // 2
    out = leaf_seeds(child(seed, 0), lo, half)
    out.update(leaf_seeds(child(seed, 1), lo + half, half))
    return out


def deposit_commit(index, seed):
    return tagged('SIT/0102/deposit', index.to_bytes(4, 'big') + seed)


def full(mask, lo, size):
    b = ((1 << size) - 1) << lo
    return mask & b == b


def canonical_cover(mask, lo, size):
    m = (mask >> lo) & ((1 << size) - 1)
    if m == 0:
        return []
    if m == (1 << size) - 1:
        return [('leaf' if size == 1 else 'tree', lo, size)]
    half = size // 2
    return canonical_cover(mask, lo, half) + canonical_cover(mask, lo + half, half)


def all_covers(mask, lo, size):
    m = (mask >> lo) & ((1 << size) - 1)
    if m == 0:
        return [[]]
    out = []
    if m == (1 << size) - 1:
        out.append([('leaf' if size == 1 else 'tree', lo, size)])
    if size > 1:
        half = size // 2
        left = all_covers(mask, lo, half)
        right = all_covers(mask, lo + half, half)
        out.extend(a + b for a in left for b in right)
    return out


def consensus_valid(layout, mask, h):
    n = 1 << h
    covered, prev_end = 0, 0
    for kind, lo, size in layout:
        if kind not in ('leaf', 'tree'):
            return False
        if size < 1 or size & (size - 1) or size > n:
            return False
        if lo < 0 or lo % size or lo < prev_end or lo + size > n:
            return False
        if (kind == 'tree') != (size >= 2):
            return False
        if not full(mask, lo, size):
            return False
        if size < n:
            psize = 2 * size
            if full(mask, lo - lo % psize, psize):
                return False
        covered |= ((1 << size) - 1) << lo
        prev_end = lo + size
    return covered == mask


def layout_bytes(layout):
    return sum(LEAF_B if k == 'leaf' else TREE_B for k, _, _ in layout)


def item_opens(item, seed, commits):
    kind, lo, size = item
    return all(commits.get(i) == deposit_commit(i, s) for i, s in leaf_seeds(seed, lo, size).items())


def layout_digest(sighash, layout):
    body = b''.join(bytes([1 if k == 'tree' else 0, size.bit_length() - 1]) + lo.to_bytes(2, 'big') for k, lo, size in layout)
    return tagged('SIT/0102/layout', sighash + body)


def flag_digest(sighash, mask, h, layout):
    leaves = {lo for k, lo, _ in layout if k == 'leaf'}
    flags = [0 if i in leaves else 1 for i in range(1 << h) if mask >> i & 1]
    return tagged('SIT/0102/flags', sighash + bytes(flags))


def exhaustive(h):
    n = 1 << h
    subsets = layouts = depth0 = 0
    for mask in range(1 << n):
        covers = all_covers(mask, 0, n)
        canon = canonical_cover(mask, 0, n)
        accepted = [c for c in covers if consensus_valid(c, mask, h)]
        assert accepted == [canon], (mask, accepted, canon)
        sizes = [layout_bytes(c) for c in covers]
        best = min(sizes)
        assert layout_bytes(canon) == best and sizes.count(best) == 1, mask
        for c in covers:
            if any(k == 'leaf' for k, _, _ in c):
                bad = [('tree', lo, s) if k == 'leaf' else (k, lo, s) for k, lo, s in c]
                assert not consensus_valid(bad, mask, h), (mask, bad)
                depth0 += 1
        subsets += 1
        layouts += len(covers)
    full_covers = len(all_covers((1 << n) - 1, 0, n))
    assert full_covers == 677 and layouts == 458330, (full_covers, layouts)
    return {'leaves': n, 'deposit_sets': subsets, 'aligned_layouts': layouts,
            'full_tree_layouts': full_covers, 'accepted_per_set': 1,
            'accepted_equals_unique_min_bytes': True, 'depth0_variants_rejected': depth0}


def fuzz(h, trials, rng):
    n = 1 << h
    accepted = 0
    for _ in range(trials):
        mask = rng.randrange(1, 1 << n)
        canon = canonical_cover(mask, 0, n)
        mode = rng.randrange(3)
        if mode == 0:
            lay = [(rng.choice(('leaf', 'tree')), rng.randrange(n), 1 << rng.randrange(h + 1)) for _ in range(rng.randrange(1, 9))]
        elif mode == 1:
            lay = list(canon)
            j = rng.randrange(len(lay))
            k, lo, s = lay[j]
            op = rng.randrange(4)
            if op == 0:
                lay[j] = (k, lo + 1, s)
            elif op == 1:
                lay[j] = ('tree' if k == 'leaf' else 'leaf', lo, s)
            elif op == 2:
                lay.append(lay[j])
            else:
                del lay[j]
        else:
            lay = list(canon)
            rng.shuffle(lay)
        v = consensus_valid(lay, mask, h)
        assert v == (lay == canon), (mask, lay, canon)
        accepted += int(v)
    return {'trials': trials, 'accepted': accepted, 'accepted_all_canonical': True}


def index_binding(h, root):
    n = 1 << h
    commits = {i: deposit_commit(i, s) for i, s in leaf_seeds(root, 0, n).items()}
    opened = tried = ok = 0
    size = 1
    while size <= n:
        for lo in range(0, n, size):
            seed = block_seed(root, h, lo, size)
            kind = 'leaf' if size == 1 else 'tree'
            assert item_opens((kind, lo, size), seed, commits)
            opened += 1
            for other in range(0, n, size):
                if other != lo:
                    tried += 1
                    ok += int(item_opens((kind, other, size), seed, commits))
            if size > 1:
                tried += 1
                ok += int(item_opens(('tree', lo, size // 2), seed, commits))
        size *= 2
    assert ok == 0
    return {'blocks_opened': opened, 'relabels_tried': tried, 'relabels_accepted': ok}


def split_attack():
    import oqs
    enabled = oqs.get_enabled_sig_mechanisms()
    name = next(m for m in ('ML-DSA-44', 'Dilithium2') if m in enabled)
    h, n = 8, 256
    mask = (1 << n) - 1
    root = hashlib.sha256(b'sit-bip-0102 fixture root h8').digest()
    commits = {i: deposit_commit(i, s) for i, s in leaf_seeds(root, 0, n).items()}
    honest = canonical_cover(mask, 0, n)
    assert honest == [('tree', 0, 256)]
    assert item_opens(honest[0], root, commits)
    split = [('tree', lo, 2) for lo in range(0, n, 2)]
    split_seeds = [block_seed(root, h, lo, 2) for lo in range(0, n, 2)]
    split_opens = all(item_opens(it, s, commits) for it, s in zip(split, split_seeds))
    sighash = tagged('SIT/0102/fixture-sighash', b'256 aligned deposits')
    with oqs.Signature(name) as signer:
        pk = signer.generate_keypair()
        sig_layout = signer.sign(layout_digest(sighash, honest))
        sig_flags = signer.sign(flag_digest(sighash, mask, h, honest))
    with oqs.Signature(name) as v:
        layout_honest = v.verify(layout_digest(sighash, honest), sig_layout, pk)
        layout_split = v.verify(layout_digest(sighash, split), sig_layout, pk)
        flags_honest = v.verify(flag_digest(sighash, mask, h, honest), sig_flags, pk)
        flags_split = v.verify(flag_digest(sighash, mask, h, split), sig_flags, pk)
    res = {
        'mechanism': name, 'sig_B': len(sig_layout), 'pk_B': len(pk),
        'honest_openings': len(honest), 'split_openings': len(split),
        'honest_B': layout_bytes(honest), 'split_B': layout_bytes(split),
        'extra_WU': layout_bytes(split) - layout_bytes(honest),
        'inflated_WU_vs_turn56': TURN56_BASELINE_WU + layout_bytes(split) - layout_bytes(honest),
        'split_seeds_open_commitments': split_opens,
        'consensus_accepts_honest': consensus_valid(honest, mask, h),
        'consensus_accepts_split': consensus_valid(split, mask, h),
        'layout_digest_honest': layout_honest, 'layout_digest_split': layout_split,
        'flag_digest_honest': flags_honest, 'flag_digest_split': flags_split,
    }
    assert res['extra_WU'] == 4318 and split_opens
    assert res['consensus_accepts_honest'] and not res['consensus_accepts_split']
    assert layout_honest and not layout_split and flags_honest and flags_split
    return res


def shifted_case():
    h, n = 9, 512
    mask = ((1 << 256) - 1) << 1
    canon = canonical_cover(mask, 0, n)
    biggest = max(canon, key=lambda it: it[2])
    k, lo, s = biggest
    split = [it for it in canon if it != biggest] + [('tree', lo, s // 2), ('tree', lo + s // 2, s // 2)]
    split.sort(key=lambda it: it[1])
    assert consensus_valid(canon, mask, h) and not consensus_valid(split, mask, h)
    return {'deposits': 256, 'offset': 1, 'canonical_openings': len(canon),
            'canonical_B': layout_bytes(canon), 'largest_block': s,
            'split_largest_rejected': True}


def main():
    t0 = time.time()
    rng = random.Random(102)
    root4 = hashlib.sha256(b'sit-bip-0102 fixture root h4').digest()
    out = {
        'rule': 'R0102-C (R1 aligned ascending exact cover, R2 no depth-0 trees, R3 maximality, R4 index-bound leaves, R5 layout digest)',
        'exhaustive_h4': exhaustive(4),
        'fuzz_h4': fuzz(4, 40000, rng),
        'index_binding_h4': index_binding(4, root4),
        'aligned_256_split': split_attack(),
        'shifted_256_offset1': shifted_case(),
        'scope': 'Model opening sizes (33/34 B), HMAC-SHA256 child derivation, synthetic deposits. Consensus rule checked independently of the Turn 56 encoder; an encoder emitting a non-canonical layout produces an invalid transaction.',
    }
    out['elapsed_s'] = round(time.time() - t0, 2)
    print(json.dumps(out, indent=1))
    print('PASS R0102-C: one valid layout per deposit set (65,536 sets / 458,330 layouts), split rejected by consensus, relabels rejected, layout digest binds ML-DSA-44 approval')


if __name__ == '__main__':
    main()

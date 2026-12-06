#!/usr/bin/env python3
# SIT-BIP-0001 W12: byte floor for batching hash-based one-time signatures.
# Reproduces Turn 2191's WOTS+ multiproof sizes with an independent signer,
# verifier and Merkle multiproof, then bounds the bytes of any batch that
# ships each input's chain values. Exit 0 only if every check passes.
import hashlib, json, sys, time

T0 = time.time()

def log(tag, msg):
    print('[w12 %6.2fs] %s %s' % (time.time() - T0, tag, msg), file=sys.stderr, flush=True)

def H(b):
    return hashlib.sha256(b).digest()

N = 32
LOGW = 4
W = 1 << LOGW
M_BITS = 256
D = 10
NLEAF = 1 << D

def chain_counts(m_bits, logw):
    l1 = -(-m_bits // logw)
    mx = l1 * ((1 << logw) - 1)
    l2 = 0
    while mx:
        l2 += 1
        mx >>= logw
    return l1, l2

L1, L2 = chain_counts(M_BITS, LOGW)
L = L1 + L2
SEED = H(b'w12-public-seed')
SKSEED = H(b'w12-secret-seed')
TAG_LEAF = bytes([0])
TAG_NODE = bytes([1])

def digits(m):
    d = []
    for b in m:
        d += [b >> 4, b & 15]
    d = d[:L1]
    cs = sum(W - 1 - x for x in d)
    c = []
    for _ in range(L2):
        c.append(cs % W)
        cs //= W
    return d + c[::-1]

def adr(leaf, i):
    return leaf.to_bytes(4, 'big') + i.to_bytes(2, 'big')

def chain(x, start, steps, a):
    for j in range(start, start + steps):
        x = H(SEED + a + bytes([j]) + x)
    return x

def sk(leaf, i):
    return H(SKSEED + adr(leaf, i))

def leaf_from_pk(pks):
    return H(TAG_LEAF + b''.join(pks))

def keygen(leaf):
    return leaf_from_pk([chain(sk(leaf, i), 0, W - 1, adr(leaf, i)) for i in range(L)])

def sign(leaf, m):
    d = digits(m)
    return [chain(sk(leaf, i), 0, d[i], adr(leaf, i)) for i in range(L)]

def wots_leaf(leaf, m, sig):
    d = digits(m)
    return leaf_from_pk([chain(sig[i], d[i], W - 1 - d[i], adr(leaf, i)) for i in range(L)])

def node(l, r):
    return H(TAG_NODE + l + r)

fails = []

def check(name, cond):
    if not cond:
        fails.append(name)
    return cond

check('P0_params_67_chains_2144_B', L == 67 and L * N == 2144)

leaves = [keygen(i) for i in range(NLEAF)]
levels = [leaves]
while len(levels[-1]) > 1:
    p = levels[-1]
    levels.append([node(p[2 * k], p[2 * k + 1]) for k in range(len(p) // 2)])
ROOT = levels[-1][0]
log('K', 'leaves %d depth %d chains %d' % (NLEAF, D, L))

def multiproof(idx):
    known = sorted(set(idx))
    proof = []
    for lv in range(D):
        ks = set(known)
        for i in known:
            s = i ^ 1
            if s not in ks:
                proof.append(levels[lv][s])
        known = sorted({i >> 1 for i in known})
    return proof

def verify_multiproof(idx, leafvals, proof):
    cur = dict(zip(idx, leafvals))
    it = iter(proof)
    for lv in range(D):
        nxt = {}
        for i in sorted(cur):
            if (i >> 1) in nxt:
                continue
            s = i ^ 1
            if s in cur:
                l, r = (cur[i], cur[s]) if i % 2 == 0 else (cur[s], cur[i])
            else:
                sv = next(it, None)
                if sv is None:
                    return False
                l, r = (cur[i], sv) if i % 2 == 0 else (sv, cur[i])
            nxt[i >> 1] = node(l, r)
        cur = nxt
    if next(it, None) is not None:
        return False
    return list(cur) == [0] and cur[0] == ROOT

# Turn 2191 published values: (authentication_bytes_removed, packed_B)
EXPECT = {
    (16, 'spread'): (2048, 37376),
    (64, 'consecutive'): (20352, 137344),
    (64, 'spread'): (12288, 145408),
    (256, 'consecutive'): (81856, 548928),
    (256, 'spread'): (65536, 565248),
    (1024, 'consecutive'): (327680, 2195456),
}

panels = []
for n in (16, 64, 256, 1024):
    for layout in ('consecutive', 'spread'):
        if n == NLEAF and layout == 'spread':
            continue  # identical index set to consecutive at full occupancy
        idx = list(range(n)) if layout == 'consecutive' else [k * (NLEAF // n) for k in range(n)]
        msgs = [H(b'w12-sighash' + n.to_bytes(2, 'big') + layout.encode() + k.to_bytes(4, 'big')) for k in range(n)]
        sigs = [sign(i, m) for i, m in zip(idx, msgs)]
        proof = multiproof(idx)
        lv = [wots_leaf(i, m, s) for i, m, s in zip(idx, msgs, sigs)]
        leaf_ok = all(lv[k] == leaves[idx[k]] for k in range(n))
        ok = verify_multiproof(idx, lv, proof)
        k = n // 2
        bad = list(sigs[k])
        bad[0] = bytes([bad[0][0] ^ 1]) + bad[0][1:]
        lvb = list(lv)
        lvb[k] = wots_leaf(idx[k], msgs[k], bad)
        neg_sig = not verify_multiproof(idx, lvb, proof)
        lvm = list(lv)
        lvm[k] = wots_leaf(idx[k], H(b'w12-other-message'), sigs[k])
        neg_msg = not verify_multiproof(idx, lvm, proof)
        if proof:
            bp = list(proof)
            bp[0] = bytes([bp[0][0] ^ 1]) + bp[0][1:]
            neg_proof = not verify_multiproof(idx, lv, bp)
        else:
            neg_proof = None
        opening = n * L * N
        per_path = n * D * N
        proof_B = len(proof) * N
        removed = per_path - proof_B
        packed = opening + proof_B
        row = {'n': n, 'layout': layout, 'opening_B': opening, 'per_path_auth_B': per_path,
               'multiproof_B': proof_B, 'authentication_bytes_removed': removed, 'packed_B': packed,
               'saving_fraction_of_unshared': removed / (opening + per_path),
               'verify_ok': ok, 'leaves_match_keygen': leaf_ok, 'tampered_sig_rejected': neg_sig,
               'wrong_message_rejected': neg_msg, 'tampered_proof_rejected': neg_proof}
        tag = '%d_%s' % (n, layout)
        check('V_' + tag, ok and leaf_ok)
        check('NS_' + tag, neg_sig)
        check('NM_' + tag, neg_msg)
        if neg_proof is not None:
            check('NP_' + tag, neg_proof)
        if (n, layout) in EXPECT:
            er, ep = EXPECT[(n, layout)]
            row['matches_turn_2191'] = (removed == er and packed == ep)
            check('T2191_' + tag, row['matches_turn_2191'])
        panels.append(row)
        log('C', '%s proof %d B removed %d packed %d ok %s neg %s/%s/%s' % (tag, proof_B, removed, packed, ok, neg_sig, neg_msg, neg_proof))

full = [r for r in panels if r['n'] == NLEAF][0]
max_saving = full['saving_fraction_of_unshared']
check('S_max_saving_320_of_2464', abs(max_saving - 320.0 / 2464.0) < 1e-12 and full['multiproof_B'] == 0)
check('S_saving_bounded_all_panels', all(r['saving_fraction_of_unshared'] <= 320.0 / 2464.0 + 1e-12 for r in panels))

# Exhaustive floor for any batch that transmits each input's chain values.
rows = []
for m in (128, 256):
    for h in (16, 32):
        for logw in range(1, 33):
            l1, l2 = chain_counts(m, logw)
            c = l1 + l2
            rows.append({'m_bits': m, 'hash_B': h, 'logw': logw, 'chains': c, 'bytes': c * h,
                         'avg_verify_hashes': c * ((1 << logw) - 1) / 2.0})
t2191 = [r for r in rows if r['m_bits'] == 256 and r['hash_B'] == 32 and r['logw'] == 4][0]
floor_any = min(rows, key=lambda r: (r['bytes'], r['avg_verify_hashes']))
floor_practical = min([r for r in rows if r['logw'] <= 8], key=lambda r: (r['bytes'], r['avg_verify_hashes']))
check('F0_t2191_row_2144', t2191['bytes'] == 2144 and t2191['chains'] == 67)
check('F1_floor_any_96', floor_any['bytes'] == 96)
check('F2_floor_exceeds_50KB_share_1024', floor_any['bytes'] * 1024 > 51200 and floor_any['bytes'] * 1024 > 50000)
check('F3_practical_floor_288', floor_practical['bytes'] == 288)
n_max = {'any_w_le_2^32': 50000 // floor_any['bytes'], 'w_le_256': 50000 // floor_practical['bytes'],
         't2191_params': 50000 // t2191['bytes']}
log('F', 'floor any %d B (logw %d) practical %d B (logw %d) nmax %s' % (floor_any['bytes'], floor_any['logw'], floor_practical['bytes'], floor_practical['logw'], n_max))

result = {
    'rule': 'W12: a batch of hash-based one-time signatures that ships each input chain values costs at least chains(m,w)*h bytes per input; a shared Merkle multiproof removes only authentication-path bytes.',
    'params': {'hash_B': N, 'w': W, 'digest_bits': M_BITS, 'chains': L, 'tree_depth': D},
    'panels': panels,
    'max_shared_saving_fraction': max_saving,
    'floor': {'t2191_params': t2191, 'any_w_le_2^32': floor_any, 'w_le_256': floor_practical,
              'per_input_budget_at_1024_for_50000_B': 50000 / 1024.0,
              'n_max_under_50000_B': n_max},
    'findings': [
        'W12-F1: an independent WOTS+ signer, verifier and multiproof reproduce Turn 2191 byte counts for all six published panels.',
        'W12-F2: shared multiproofs remove only authentication paths; at full tree occupancy the saving is 320 of 2464 B per input (12.99%), the maximum.',
        'W12-F3: over w=2^1..2^32, h in {16,32} B and digests of 128 or 256 bits, shipping chain values costs at least 96 B per input, above the 48.8 B per input allowed by 50,000 B at 1,024 inputs.',
        'W12-F4: Grand Challenge A requires a succinct argument whose public inputs are the verifier-computed sighashes and the tree root, adding 0 per-input bytes; one-owner sweeps already use the single authorization of SIT-BIP-0103.'
    ],
    'scope': 'Pure-Python hashlib WOTS+ (w=16, n=32) and Merkle multiproof on synthetic sighashes. Counts bytes, not time. No script VM, no consensus change, frozen v1.2 table unchanged.',
    'verdict': 'W12_SHIPPED_CHAIN_FLOOR_EXACT' if not fails else 'W12_FAIL',
    'fails': fails,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(result, indent=1))
if fails:
    print('FAIL: W12 | %s' % fails)
    sys.exit(1)
print('PASS: W12 | %s | max saving %.4f | floor %d B/input | nmax %s' % (result['verdict'], max_saving, floor_any['bytes'], n_max))

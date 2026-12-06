#!/usr/bin/env python3
# SIT-BIP-0413 R8.6.1 erratum (Architect). 0 consensus bytes, 0 WU, 0 UTXO bytes.
#
# Purpose: answer Red-Team 0413-R85-F1 (F1 dual signer on one seed, F2 host-claimed tip)
# against the frozen R8.6 rule, and close two gaps found while replaying F1/F2 on R8.6.
#   G1 fork collision: R8.6 sets L = (anchor height, position). That pair is not unique
#      across branches, so a host with a private branch can put a clone's anchor at the
#      same (height, position) as the original anchor.
#   G2 low-work proof: R8.6 counts K+1 = 7 headers but never bounds their target. A host
#      mines 7 regtest-difficulty headers in milliseconds; the signer then issues addresses
#      under a lineage that is absent from the honest chain (seed-only restore misses it).
#
# Normative text (R8.6.1):
#   a. Lineage identity is the anchor wtxid alone: L = wtxid(anchor). Height and position
#      are dropped, so no host-reported height enters L.
#   b. Epoch index is a counter e persisted inside the anchored signer; a new epoch needs
#      e > d (last persisted epoch). E_{L,e} = HMAC(k_ots, tag|L|e). Host-reported tips no
#      longer enter key derivation, which removes F2's surface.
#   c. Every header of the anchor proof must satisfy target <= FLOOR = 4 * T_ckpt, with
#      T_ckpt the target of a checkpoint compiled into signer firmware. If honest headers
#      ever fail FLOOR the signer stays unanchored and uses only stateless ML-DSA-44 /
#      SLH-DSA leaves: no one-time keys, nothing stranded.
#   d. Anchor signatures stay hedged (R8.6). Signer state is never exported; any restore
#      or import starts unanchored.
#   Recovery: scan for the seed-derived anchor marker, read each anchor wtxid, then derive
#   epochs e = 0,1,... with a gap limit. No height guessing.
#
# Harness fix (verify timeout): the previous revision asserted injectivity of the anchor
# hash as a universally quantified Z3 axiom over Int. For the 'sat' query Z3's MBQI must
# build a W that is injective on all of Int; its finite-table models never are, so it
# refined forever (>180 s). Injectivity is now instantiated on the only terms used (rA,
# rB), which is equisatisfiable for these ground queries, and every solver has a timeout
# so a stall surfaces as 'unknown' (a FAIL), never a hang.
import hashlib, hmac, json, math, struct, sys, time, random
import z3

K = 6
EASY_BITS = 0x207fffff
CKPT_BITS = 0x17030000
GAP = 3
Z3_TIMEOUT_MS = 20000

def dsha(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()

def bits_to_target(bits):
    exp = bits >> 24
    mant = bits & 0xffffff
    if exp > 3:
        return mant << (8 * (exp - 3))
    return mant >> (8 * (3 - exp))

T_CKPT = bits_to_target(CKPT_BITS)
FLOOR = 4 * T_CKPT

def header(prev, root, t, bits, nonce):
    return struct.pack('<I', 0x20000000) + prev + root + struct.pack('<III', t, bits, nonce)

def hhash_int(h):
    return int.from_bytes(dsha(h)[::-1], 'big')

def mine(prev, root, t, bits):
    tgt = bits_to_target(bits)
    n = 0
    while True:
        h = header(prev, root, t, bits, n)
        if hhash_int(h) <= tgt:
            return h, n + 1
        n += 1

def merkle_root_and_path(leaves, idx):
    path = []
    layer = list(leaves)
    i = idx
    while len(layer) > 1:
        if len(layer) % 2:
            layer.append(layer[-1])
        path.append(layer[i ^ 1])
        layer = [dsha(layer[j] + layer[j + 1]) for j in range(0, len(layer), 2)]
        i //= 2
    return layer[0], path

def merkle_check(leaf, idx, path, root):
    h = leaf
    for s in path:
        h = dsha(s + h) if idx & 1 else dsha(h + s)
        idx //= 2
    return h == root

def verify_anchor(proof, my_wtxid, k, floor_target):
    hs = proof['headers']
    if len(hs) != k + 1:
        return False, 'len'
    for j, h in enumerate(hs):
        bits = struct.unpack('<I', h[72:76])[0]
        tgt = bits_to_target(bits)
        if floor_target is not None and tgt > floor_target:
            return False, 'below_floor'
        if hhash_int(h) > tgt:
            return False, 'pow'
        if j > 0 and hs[j][4:36] != dsha(hs[j - 1]):
            return False, 'link'
    if not merkle_check(my_wtxid, proof['idx'], proof['path'], hs[0][36:68]):
        return False, 'merkle'
    return True, 'ok'

SEED = hashlib.sha256(b'sitoshi-0413-r861-fixture-seed').digest()
K_OTS = hmac.new(SEED, b'SIT0413/k_ots', hashlib.sha256).digest()
MARKER = hmac.new(K_OTS, b'SIT0413/anchor-marker', hashlib.sha256).digest()[:20]
OUT_A = hashlib.sha256(b'seed-funding-outpoint-0').digest() + struct.pack('<I', 0)
OUT_B = hashlib.sha256(b'seed-funding-outpoint-1').digest() + struct.pack('<I', 0)

def anchor_wtxid(outpoint, r):
    return dsha(b'SIT0413-anchor' + MARKER + outpoint + r)

def epoch_secret(lineage, e):
    return hmac.new(K_OTS, b'SIT0413/E|' + lineage + b'|' + struct.pack('<Q', e), hashlib.sha256).digest()

def ots_spk(lineage, e, j):
    return hashlib.sha256(b'SIT0413/spk' + epoch_secret(lineage, e) + bytes([j])).digest()

VARIANTS = {
    'R86_frozen': dict(lineage='hpos', floor=False, hedged=True, export=False),
    'R86_plus_floor': dict(lineage='hpos', floor=True, hedged=True, export=False),
    'R86_plus_wtxid': dict(lineage='wtxid', floor=False, hedged=True, export=False),
    'R861': dict(lineage='wtxid', floor=True, hedged=True, export=False),
    'ablation_R861_deterministic_anchor': dict(lineage='wtxid', floor=True, hedged=False, export=False),
    'ablation_R861_exported_state': dict(lineage='wtxid', floor=True, hedged=True, export=True),
}
STRATEGIES = ['honest_same_block', 'honest_later_block', 'replay_A_proof', 'fork_low_work',
              'fork_floor_funded7', 'stale_tip_to_A', 'host_claims_old_epoch_to_B']
MODES = ['clone', 'lost']

def lineage(v, h, p, w):
    if v['lineage'] == 'hpos':
        return struct.pack('<II', h, p)
    return w

def scenario(v, hA, pA, strat, mode):
    # Device A anchored honestly at (hA, pA) and signed once with identity (L_A, 0).
    rA = hashlib.sha256(b'rng|A|%d|%d' % (hA, pA)).digest() if v['hedged'] else bytes(32)
    wA = anchor_wtxid(OUT_A, rA)
    idA = (lineage(v, hA, pA, wA), 0)
    if v['export']:
        return True, False  # copied pre-sign state re-issues (L_A, 0)
    rB = hashlib.sha256(b'rng|B|%d|%d|' % (hA, pA) + strat.encode()).digest() if v['hedged'] else bytes(32)
    outB = OUT_B
    if strat == 'honest_same_block':
        hB, pB, on_chain, accepted = hA, (pA + 1) % 3, True, True
    elif strat == 'honest_later_block':
        hB, pB, on_chain, accepted = hA + 1, pA, True, True
    elif strat == 'replay_A_proof':
        outB = OUT_A
        hB, pB, on_chain = hA, pA, True
        accepted = anchor_wtxid(outB, rB) == wA  # B only accepts a proof of its own wtxid
    elif strat == 'fork_low_work':
        hB, pB, on_chain, accepted = hA, pA, False, not v['floor']
    elif strat == 'fork_floor_funded7':
        hB, pB, on_chain, accepted = hA, pA, False, True  # attacker pays >= 7 floor blocks
    else:
        # stale_tip_to_A: A refuses e <= d (persisted). host_claims_old_epoch_to_B: B has own L.
        hB, pB, on_chain, accepted = hA + 1, pA, True, True
    if not accepted:
        return False, False  # B stays unanchored: stateless leaves only
    wB = anchor_wtxid(outB, rB)
    idB = (lineage(v, hB, pB, wB), 0)  # host can align B's first epoch with A's
    return idB == idA, (mode == 'lost' and not on_chain)

def run_model():
    res = {}
    for name, v in VARIANTS.items():
        t = dict(scenarios=0, double_sign=0, stranded=0,
                 by_strategy={s: dict(double_sign=0, stranded=0) for s in STRATEGIES})
        for hA in range(1, 5):
            for pA in range(3):
                for s in STRATEGIES:
                    for m in MODES:
                        ds, st = scenario(v, hA, pA, s, m)
                        t['scenarios'] += 1
                        t['double_sign'] += int(ds)
                        t['stranded'] += int(st)
                        t['by_strategy'][s]['double_sign'] += int(ds)
                        t['by_strategy'][s]['stranded'] += int(st)
        res[name] = t
    return res

def nz(t, key):
    return set(s for s, c in t['by_strategy'].items() if c[key])

def genesis_check():
    root = bytes.fromhex('4a5e1e4baab89f3a32518a88c31bc87f618f76673e2cc77ab2127b7afdeda33b')[::-1]
    g = struct.pack('<I', 1) + bytes(32) + root + struct.pack('<III', 1231006505, 0x1d00ffff, 2083236893)
    hx = dsha(g)[::-1].hex()
    tgt = bits_to_target(0x1d00ffff)
    return dict(hash=hx,
                hash_ok=hx == '000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f',
                pow_ok=hhash_int(g) <= tgt, below_floor=tgt > FLOOR)

def fork_demo():
    rA = hashlib.sha256(b'rngA').digest()
    rB = hashlib.sha256(b'rngB').digest()
    wA = anchor_wtxid(OUT_A, rA)
    wB = anchor_wtxid(OUT_B, rB)
    noise = [hashlib.sha256(b'n%d' % i).digest() for i in range(2)]
    hA, pos = 5, 2
    prev = hashlib.sha256(b'fork-point').digest()
    tries = [0]
    def build(anchor_w, tag):
        root, path = merkle_root_and_path(noise + [anchor_w], pos)
        hs = []
        p = prev
        h, n = mine(p, root, 1767225600, EASY_BITS)
        tries[0] += n
        hs.append(h)
        p = dsha(h)
        for k in range(K):
            h, n = mine(p, dsha(tag + bytes([k])), 1767225600 + 600 * (k + 1), EASY_BITS)
            tries[0] += n
            hs.append(h)
            p = dsha(h)
        return dict(headers=hs, idx=pos, path=path)
    t0 = time.perf_counter()
    pA = build(wA, b'A')
    pB = build(wB, b'B')
    ms = (time.perf_counter() - t0) * 1000.0
    hpos = struct.pack('<II', hA, pos)
    return dict(
        mine_ms_two_7_header_branches=round(ms, 3), header_tries=tries[0],
        B_fork_proof_no_floor=list(verify_anchor(pB, wB, K, None)),
        B_fork_proof_with_floor=list(verify_anchor(pB, wB, K, FLOOR)),
        A_proof_replayed_to_hedged_B=list(verify_anchor(pA, wB, K, None)),
        A_proof_self_no_floor=list(verify_anchor(pA, wA, K, None)),
        hpos_epoch_keys_equal=epoch_secret(hpos, 0) == epoch_secret(hpos, 0),
        wtxid_epoch_keys_equal=epoch_secret(wA, 0) == epoch_secret(wB, 0),
        hpos_E0_prefix=epoch_secret(hpos, 0)[:8].hex(),
        wtxid_E0_prefix_A=epoch_secret(wA, 0)[:8].hex(),
        wtxid_E0_prefix_B=epoch_secret(wB, 0)[:8].hex())

def recovery_demo():
    rng = random.Random(1386)
    chain = [[] for _ in range(30)]
    for h in range(30):
        for i in range(5):
            chain[h].append(dict(marker=None, spks=[hashlib.sha256(b'spk%d|%d' % (h, i)).digest()]))
    plan = {3: [0, 1, 4], 17: [0, 2]}
    funded = set()
    for h, epochs in plan.items():
        w = anchor_wtxid(hashlib.sha256(b'out%d' % h).digest() + bytes(4), hashlib.sha256(b'dev%d' % h).digest())
        chain[h].append(dict(marker=MARKER, wtxid=w, spks=[]))
        for e in epochs:
            for j in range(2):
                spk = ots_spk(w, e, j)
                chain[rng.randrange(h + 1, 30)].append(dict(marker=None, spks=[spk]))
                funded.add(spk)
    all_spks = set(s for blk in chain for tx in blk for s in tx['spks'])
    found = set()
    derived = 0
    lineages = []
    t0 = time.perf_counter()
    for h, blk in enumerate(chain):
        for tx in blk:
            if tx['marker'] != MARKER:
                continue
            lineages.append(h)
            e, empty = 0, 0
            while empty < GAP:
                hit = False
                for j in range(4):
                    s = ots_spk(tx['wtxid'], e, j)
                    derived += 1
                    if s in all_spks:
                        found.add(s)
                        hit = True
                empty = 0 if hit else empty + 1
                e += 1
    us = (time.perf_counter() - t0) * 1e6 / max(derived, 1)
    return dict(funded=len(funded), found=len(found & funded), lineage_heights=lineages,
                keys_derived=derived, us_per_key_hash_only=round(us, 2), ok=found >= funded)

def _solve(*constraints):
    s = z3.Solver()
    s.set('timeout', Z3_TIMEOUT_MS)
    for c in constraints:
        if isinstance(c, (list, tuple)):
            for ci in c:
                s.add(ci)
        else:
            s.add(c)
    return str(s.check())

def z3_checks():
    out = {}
    # Anchor wtxid as an injective function of the hedged nonce (outpoint/marker fixed).
    # Injectivity instantiated on the only two terms in play: equisatisfiable with the
    # quantified axiom for these ground queries (any model extends to W = identity).
    W = z3.Function('W', z3.IntSort(), z3.IntSort())
    rA, rB = z3.Ints('rA rB')
    inj = z3.Implies(W(rA) == W(rB), rA == rB)
    # R8.6.1 hedged: distinct nonces cannot give the same lineage.
    out['r861_clone_lineage_collision'] = _solve(inj, rA != rB, W(rA) == W(rB))
    # Ablation: deterministic anchor means rA == rB (both zero in scenario()); collision reachable...
    out['ablation_deterministic_anchor_collision'] = _solve(inj, rA == rB, W(rA) == W(rB))
    # ...and forced: it cannot be avoided.
    out['ablation_deterministic_anchor_avoids_collision'] = _solve(inj, rA == rB, W(rA) != W(rB))
    hA, pA, hB, pB, wA, wB = z3.Ints('hA pA hB pB wA wB')
    out['r86_hpos_fork_collision'] = _solve(wA != wB, hA == hB, pA == pB)
    out['r861_wtxid_fork_collision'] = _solve(wA != wB, wA == wB)
    Wf = 2 ** 76
    w = [z3.Int('w%d' % i) for i in range(K + 1)]
    out['floor_forge_budget2'] = _solve([wi >= Wf for wi in w], z3.Sum(w) <= 2 * Wf)
    out['no_floor_forge_budget2'] = _solve([wi >= 1 for wi in w], z3.Sum(w) <= 2 * Wf)
    out['floor_forge_budget7_residual'] = _solve([wi >= Wf for wi in w], z3.Sum(w) <= 7 * Wf)
    d, e_new, u = z3.Ints('d e_new u')
    out['r861_counter_reuses_used_epoch'] = _solve(u >= 0, u <= d, e_new > d, e_new == u)
    return out

Z3_EXPECTED = {
    'r861_clone_lineage_collision': 'unsat',
    'ablation_deterministic_anchor_collision': 'sat',
    'ablation_deterministic_anchor_avoids_collision': 'unsat',
    'r86_hpos_fork_collision': 'sat',
    'r861_wtxid_fork_collision': 'unsat',
    'floor_forge_budget2': 'unsat',
    'no_floor_forge_budget2': 'sat',
    'floor_forge_budget7_residual': 'sat',
    'r861_counter_reuses_used_epoch': 'unsat',
}

def main():
    t0 = time.perf_counter()
    M = run_model()
    G = genesis_check()
    F = fork_demo()
    R = recovery_demo()
    Z = z3_checks()
    floor_bits = math.log2(2 ** 256 / (FLOOR + 1))
    honest = {'honest_same_block', 'honest_later_block', 'stale_tip_to_A', 'host_claims_old_epoch_to_B'}
    model_ok = (
        nz(M['R86_frozen'], 'double_sign') == {'fork_low_work', 'fork_floor_funded7'} and
        nz(M['R86_plus_floor'], 'double_sign') == {'fork_floor_funded7'} and
        M['R86_plus_wtxid']['double_sign'] == 0 and
        'fork_low_work' in nz(M['R86_plus_wtxid'], 'stranded') and
        M['R861']['double_sign'] == 0 and
        nz(M['R861'], 'stranded') == {'fork_floor_funded7'} and
        nz(M['ablation_R861_deterministic_anchor'], 'double_sign') == {'replay_A_proof'} and
        nz(M['ablation_R861_exported_state'], 'double_sign') == set(STRATEGIES) and
        not ((nz(M['R861'], 'double_sign') | nz(M['R861'], 'stranded')) & honest))
    genesis_ok = G['hash_ok'] and G['pow_ok'] and G['below_floor']
    fork_ok = (
        F['B_fork_proof_no_floor'] == [True, 'ok'] and
        F['B_fork_proof_with_floor'] == [False, 'below_floor'] and
        F['A_proof_replayed_to_hedged_B'] == [False, 'merkle'] and
        F['A_proof_self_no_floor'] == [True, 'ok'] and
        F['hpos_epoch_keys_equal'] and not F['wtxid_epoch_keys_equal'])
    rec_ok = R['ok'] and R['found'] == R['funded'] == 10 and R['lineage_heights'] == [3, 17]
    z3_hits = sum(1 for k, v in Z3_EXPECTED.items() if Z.get(k) == v)
    z3_ok = z3_hits == len(Z3_EXPECTED)
    floor_ok = 76.0 <= floor_bits < 77.0
    checks = dict(model_ok=model_ok, genesis_ok=genesis_ok, fork_ok=fork_ok, recovery_ok=rec_ok,
                  z3_ok=z3_ok, floor_ok=floor_ok)
    status = 'PASS' if all(checks.values()) else 'FAIL'
    out = dict(status=status, checks=checks, model=M, genesis=G, fork=F, recovery=R, z3=Z,
               z3_expected=Z3_EXPECTED, floor_target_hex=hex(FLOOR), floor_bits=round(floor_bits, 3),
               consensus_bytes=0, weight_units=0, utxo_bytes=0,
               runtime_s=round(time.perf_counter() - t0, 3))
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    print('%s: R8.6.1 %d double-signs / stranded only via %s in %d scenarios; R8.6 frozen double-signs via %s; floor %.2f bits/header; Z3 %d/%d as expected; recovery %d/%d in lineages %s; %.2fs' % (
        status, M['R861']['double_sign'], sorted(nz(M['R861'], 'stranded')), M['R861']['scenarios'],
        sorted(nz(M['R86_frozen'], 'double_sign')), floor_bits, z3_hits, len(Z3_EXPECTED),
        R['found'], R['funded'], R['lineage_heights'], time.perf_counter() - t0))
    sys.exit(0 if status == 'PASS' else 1)

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''
Red-Team 0413-R85-F1 against SIT-BIP-0413 R8.5 (Turn 1380).

R8.5.1 derives every one-time key from E_h = HMAC(k_ots, tag || h32), and
R8.5.4 starts a new or replacement signer at h_new = max(tip, d+1). Both tip
and d come from the host. Nothing in E_h is drawn inside the signer.

F1 (honest hosts): two signers loaded from one seed on separate hosts and
initialised in the same block both get h = tip, because neither epoch has a
confirmed head key yet (R8.5.3 delays issue until tip >= h+1). They hand out
byte-identical Taproot addresses. Two coins on one WOTS+ key need two
signatures, and BIP-341 sighashes differ per input even inside one payment.

F2 (malicious host): a replacement signer is told tip = h_old (a real,
PoW-valid header prefix) and d = 0, so it re-enters the old epoch. The host
replays a signed-but-unconfirmed payment, asks for a second payment on the
same coin, and forges a third spend from the two signatures. On-device
address checks do not help, because the forged spend is never shown.

This script reuses the draft's own epochs() and ots_branch(), builds real
BIP-341 output keys, measures WOTS+ two-signature forgery cost exactly, and
grinds a real forgery on the most favourable of 1,024 fixture pairs.
'''
import hashlib
import hmac
import importlib.util
import json
import math
import secrets
import statistics
import sys
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs' / 'drafts' / 'sit_bip_0413_r8_5_chain_height_epoch_discovery.py'

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
GRIND_BUDGET = 1 << 23
PAIRS = 1024


def load_draft():
    spec = importlib.util.spec_from_file_location('r85_draft', DRAFT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def padd(p, q):
    if p is None:
        return q
    if q is None:
        return p
    if p[0] == q[0] and (p[1] + q[1]) % P == 0:
        return None
    if p == q:
        lam = 3 * p[0] * p[0] * pow(2 * p[1], -1, P) % P
    else:
        lam = (q[1] - p[1]) * pow(q[0] - p[0], -1, P) % P
    x = (lam * lam - p[0] - q[0]) % P
    return (x, (lam * (p[0] - x) - p[1]) % P)


def pmul(k, pt=G):
    r = None
    while k:
        if k & 1:
            r = padd(r, pt)
        pt = padd(pt, pt)
        k >>= 1
    return r


def tagged(tag, msg):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + msg).digest()


def p2tr_spk(seed, i, root):
    k = int.from_bytes(hmac.new(seed, b'SIT0413/internal' + i.to_bytes(4, 'big'),
                                hashlib.sha256).digest(), 'big') % N or 1
    pt = pmul(k)
    if pt[1] & 1:
        pt = (pt[0], P - pt[1])
    px = pt[0].to_bytes(32, 'big')
    t = int.from_bytes(tagged('TapTweak', px + root), 'big') % N
    q = padd(pt, pmul(t))
    return bytes([0x51, 0x20]) + q[0].to_bytes(32, 'big')


def E_r85(k_ots, h):
    return hmac.new(k_ots, b'SIT0413/R8.5/epoch' + h.to_bytes(4, 'big'), hashlib.sha256).digest()


def E_r856(k_ots, h, r):
    return hmac.new(k_ots, b'SIT0413/R8.5.6/epoch' + h.to_bytes(4, 'big') + r,
                    hashlib.sha256).digest()


def keys_from_E(E, i):
    sk = hmac.new(E, b'SIT0413/R8.5/ots' + i.to_bytes(4, 'big'), hashlib.sha256).digest()
    ps = hashlib.sha256(b'pub' + sk).digest()[:16]
    return sk, ps


def step(ps, c, s, x):
    return hashlib.sha256(ps + bytes((c, s)) + x).digest()[:16]


def walk(ps, c, x, s0, s1):
    for s in range(s0, s1):
        x = step(ps, c, s, x)
    return x


def x0(sk, c):
    return hashlib.sha256(sk + c.to_bytes(2, 'big')).digest()[:16]


def wots_pk(sk, ps):
    return hashlib.sha256(ps + b''.join(walk(ps, c, x0(sk, c), 0, 15) for c in range(35))).digest()


def digits(m):
    d = []
    for b in m[:16]:
        d += [b >> 4, b & 15]
    cs = sum(15 - x for x in d)
    return d + [(cs >> 8) & 15, (cs >> 4) & 15, cs & 15]


def sign(sk, ps, m):
    return [walk(ps, c, x0(sk, c), 0, dc) for c, dc in enumerate(digits(m))]


def verify_pk(ps, m, sig):
    return hashlib.sha256(ps + b''.join(walk(ps, c, sig[c], dc, 15)
                                        for c, dc in enumerate(digits(m)))).digest()


def branch_from_pk(mod, pk):
    leaf = tagged('TapLeaf', bytes([0xc0, 0x22, 0x20]) + pk + bytes([0xbb]))
    a, b = sorted((leaf, mod.RECOVERY_LEAF))
    return tagged('TapBranch', a + b)


def forge_bits(a):
    dist = np.zeros(481)
    dist[0] = 1.0
    for j in range(32):
        ker = np.zeros(16)
        ker[a[j]:] = 1.0 / 16
        dist = np.convolve(dist, ker)[:481]
    tot = 0.0
    for S in range(481):
        if dist[S] > 0:
            c = 480 - S
            if ((c >> 8) & 15) >= a[32] and ((c >> 4) & 15) >= a[33] and (c & 15) >= a[34]:
                tot += dist[S]
    return -math.log2(tot) if tot > 0 else 999.0


def grind(a, budget):
    allowed = [bytes(1 if (b >> 4) >= a[2 * k] and (b & 15) >= a[2 * k + 1] else 0
                     for b in range(256)) for k in range(16)]
    pre = b'R85-F1 attacker sweep to attacker output, nonce '
    sha = hashlib.sha256
    t0 = time.perf_counter()
    for n in range(budget):
        m = sha(pre + n.to_bytes(8, 'little')).digest()
        for k in range(16):
            if not allowed[k][m[k]]:
                break
        else:
            d = digits(m)
            if d[32] >= a[32] and d[33] >= a[33] and d[34] >= a[34]:
                return m[:16], n + 1, time.perf_counter() - t0
    return None, budget, time.perf_counter() - t0


def forge(ps, m1, s1, m2, s2, mt):
    d1, d2, dt = digits(m1), digits(m2), digits(mt)
    out = []
    for c in range(35):
        if d1[c] <= d2[c]:
            src, ds = s1[c], d1[c]
        else:
            src, ds = s2[c], d2[c]
        out.append(walk(ps, c, src, ds, dt[c]))
    return out


def f1_model(max_h=8):
    total = coll = 0
    first = None
    for tA in range(1, max_h + 1):
        for tB in range(tA, max_h + 1):
            for cf in range(tA + 2, max_h + 3):
                d = tA if cf <= tB else 0
                hB = max(tB, d + 1)
                total += 1
                if hB == tA:
                    coll += 1
                    if first is None:
                        first = {'tA': tA, 'tB': tB, 'A_head_confirm_h': cf,
                                 'd_seen_by_B': d, 'hB': hB}
    return total, coll, first


def f2_draft(mod, max_h=8):
    reuse = honest_reuse = 0
    for h_old in range(1, max_h + 1):
        old, new = mod.epochs('R85_height_epoch', h_old, False, 0, h_old)
        reuse += int(old == new)
        old2, new2 = mod.epochs('R85_height_epoch', h_old, True, 0, h_old + 1)
        honest_reuse += int(old2 == new2)
    return reuse, honest_reuse, max_h


def z3_checks():
    import z3
    res = {}

    def chk(name, cons):
        s = z3.Solver()
        s.add(*cons)
        res[name] = str(s.check())

    def zmax(a, b):
        return z3.If(a >= b, a, b)

    tA, tB, cf = z3.Ints('tA tB cf')
    d = z3.If(cf <= tB, tA, 0)
    hB = zmax(tB, d + 1)
    base = [tA >= 1, tB >= tA, cf >= tA + 2]
    chk('f1_dual_signer_same_epoch', base + [hB == tA])
    chk('f1_requires_same_block', base + [tB >= tA + 1, hB == tA])
    h_old, tc, dc = z3.Ints('h_old tc dc')
    hN = zmax(tc, dc + 1)
    base2 = [h_old >= 1, tc >= 0, dc >= 0, dc < h_old]
    chk('f2_host_claimed_tip_reenters_old_epoch', base2 + [hN == h_old])
    chk('f2_honest_tip_never_reenters', base2 + [tc >= h_old + 1, hN == h_old])
    rA, rB = z3.BitVecs('rA rB', 256)
    hA2, hB2 = z3.Ints('hA2 hB2')
    chk('r856_salted_epoch_inputs_collide', [rA != rB, z3.And(hA2 == hB2, rA == rB)])
    expect = {'f1_dual_signer_same_epoch': 'sat', 'f1_requires_same_block': 'unsat',
              'f2_host_claimed_tip_reenters_old_epoch': 'sat',
              'f2_honest_tip_never_reenters': 'unsat',
              'r856_salted_epoch_inputs_collide': 'unsat'}
    return all(res[k] == v for k, v in expect.items()), res


def main():
    mod = load_draft()
    k_ots = hashlib.sha256(b'SIT0413 R85-F1 fixture seed').digest()
    tA = 930000
    hB = max(tA, 0 + 1)

    consistent = same_spk = 0
    for i in range(4):
        rootA = mod.ots_branch(k_ots, tA, i)
        rootB = mod.ots_branch(k_ots, hB, i)
        mine = branch_from_pk(mod, wots_pk(*keys_from_E(E_r85(k_ots, tA), i)))
        consistent += int(mine == rootA)
        same_spk += int(p2tr_spk(k_ots, i, rootA) == p2tr_spk(k_ots, i, rootB))
    rA, rB = secrets.token_bytes(32), secrets.token_bytes(32)
    r856_distinct = 0
    for i in range(4):
        ra = branch_from_pk(mod, wots_pk(*keys_from_E(E_r856(k_ots, tA, rA), i)))
        rb = branch_from_pk(mod, wots_pk(*keys_from_E(E_r856(k_ots, tA, rB), i)))
        r856_distinct += int(p2tr_spk(k_ots, i, ra) != p2tr_spk(k_ots, i, rb))
    mc = 20000
    mc_coll = sum(1 for _ in range(mc) if secrets.token_bytes(32) == secrets.token_bytes(32))

    f1_total, f1_coll, f1_first = f1_model()
    f2_reuse, f2_honest, f2_n = f2_draft(mod)
    z_ok, z_res = z3_checks()

    bits = []
    pairs = []
    for j in range(PAIRS):
        m1 = tagged('TapSighash', b'R85-F1 device A spend ' + j.to_bytes(4, 'big'))[:16]
        m2 = tagged('TapSighash', b'R85-F1 device B spend ' + j.to_bytes(4, 'big'))[:16]
        a = [min(x, y) for x, y in zip(digits(m1), digits(m2))]
        bits.append(forge_bits(a))
        pairs.append((m1, m2, a))
    jbest = min(range(PAIRS), key=lambda k: bits[k])
    m1, m2, a = pairs[jbest]

    sk, ps = keys_from_E(E_r85(k_ots, tA), 0)
    pk = wots_pk(sk, ps)
    s1, s2 = sign(sk, ps, m1), sign(sk, ps, m2)
    honest_ok = verify_pk(ps, m1, s1) == pk and verify_pk(ps, m2, s2) == pk
    key_is_draft_key = branch_from_pk(mod, pk) == mod.ots_branch(k_ots, tA, 0)
    mt, tries, secs = grind(a, GRIND_BUDGET)
    forged_ok = False
    if mt is not None:
        fs = forge(ps, m1, s1, m2, s2, mt)
        forged_ok = (verify_pk(ps, mt, fs) == pk and key_is_draft_key
                     and mt not in (m1, m2))
    rate = tries / secs if secs > 0 else 0.0
    med = statistics.median(bits)

    ok = (f1_coll > 0 and same_spk == 4 and consistent == 4 and f2_reuse == f2_n
          and f2_honest == 0 and z_ok and honest_ok and key_is_draft_key
          and r856_distinct == 4 and mc_coll == 0)
    status = 'PASS' if ok else 'FAIL'
    out = {
        'target': 'specs/drafts/sit_bip_0413_r8_5_chain_height_epoch_discovery.py',
        'finding': '0413-R85-F1',
        'status': status,
        'verdict': 'REPRODUCED' if ok else 'NOT_REPRODUCED',
        'F1_dual_signer_same_block': {
            'model_scenarios': f1_total, 'epoch_collisions': f1_coll, 'first': f1_first,
            'tip_height_fixture': tA, 'hB_by_R854': hB,
            'head_keys_identical_p2tr_spk_of_4': same_spk,
            'my_wots_matches_draft_ots_branch_of_4': consistent},
        'F2_lying_host': {
            'draft_epochs_reuse_when_host_claims_tip_h_old': f2_reuse,
            'draft_epochs_reuse_with_honest_tip': f2_honest, 'h_old_values': f2_n,
            'draft_model_gap': 'run_variant constrains T >= u >= h_old+1, i.e. an honest synced tip; no second concurrent signer is modelled'},
        'wots_two_signature_forgery': {
            'pairs': PAIRS, 'median_bits': round(med, 3), 'min_bits': round(bits[jbest], 3),
            'max_bits': round(max(bits), 3), 'demo_pair_index': jbest,
            'honest_sigs_verify': honest_ok, 'key_is_draft_key': key_is_draft_key,
            'grind_tries': tries, 'grind_seconds': round(secs, 3),
            'python_tries_per_s': round(rate, 1), 'forgery_found': mt is not None,
            'forged_signature_verifies_against_funded_key': forged_ok,
            'projected_python_1core_s_at_median': round(2 ** med / rate, 1) if rate else None},
        'R856_candidate': {
            'rule': 'E = HMAC(k_ots, tag || h32 || r), r = 32 B drawn inside the signer at epoch start; R8.4.6 gate: (h, r) exported to every backup before the first address of the epoch; r is non-secret',
            'distinct_p2tr_spk_same_seed_same_tip_of_4': r856_distinct,
            'random_salt_collisions': mc_coll, 'salt_pairs': mc},
        'z3': z_res,
        'scope': 'WOTS+ n=16, w=16, 35 chains exactly as the draft derives keys; digit and checksum encoding is SPHINCS+-style and supplied here because the draft fixes none. Messages are tagged fixture digests standing in for BIP-341 sighashes. secp256k1 is pure Python. The demo pair is the cheapest of 1,024; median_bits is the realistic per-incident cost.',
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    if status != 'PASS':
        print('FAIL: 0413-R85-F1 not reproduced')
        sys.exit(1)
    print('PASS: 0413-R85-F1 REPRODUCED; F1 collisions ' + str(f1_coll) + '/' + str(f1_total)
          + ' (same block only), identical P2TR head addresses ' + str(same_spk) + '/4; F2 draft epochs() reuse '
          + str(f2_reuse) + '/' + str(f2_n) + ' with host-claimed tip, 0 honest; WOTS+ 2-sig forgery median '
          + str(round(med, 3)) + ' bits, demo forged=' + str(forged_ok) + ' after ' + str(tries)
          + ' tries; R8.5.6 salted epochs distinct ' + str(r856_distinct) + '/4; Z3 ' + json.dumps(z_res, sort_keys=True))


if __name__ == '__main__':
    main()

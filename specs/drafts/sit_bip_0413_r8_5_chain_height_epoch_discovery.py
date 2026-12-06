#!/usr/bin/env python3
'''
SIT-BIP-0413 R8.5 -- chain-height epochs: seed-recoverable one-time keys
after a lost signer and a stale host backup.

Gap in R8.4 (Turn 1375): one-time keys mix a random 32-byte epoch nonce E
created inside the signer. The recovery leaf is stateless, but its Taproot
control block must carry the sibling one-time leaf hash, and the output key
itself commits to that hash. If the signer is lost and the host backup
predates the outputs, neither can be rebuilt from the seed, so the coins are
stranded.

R8.5 wallet rules (zero consensus bytes):
  R8.5.1 E_h = HMAC-SHA256(k_ots, 'SIT0413/R8.5/epoch' || h32). k_ots is
         derived from the seed inside the signer; h is the block height at
         which the epoch starts. The chain is the epoch clock, and a host
         restore cannot roll it back.
  R8.5.2 The signer keeps h_cur in its rollback-proof store (R8.4) and signs
         one-time keys of epoch h_cur only.
  R8.5.3 Keys of epoch h are issued only once the synced tip is >= h+1.
  R8.5.4 A new or replacement signer starts at h_new = max(tip, d+1), where d
         is the largest epoch height in the backup or found by scanning. The
         host MUST be synced (ablation A1 shows why).
  R8.5.5 Index i >= 4 in an epoch is issued only after one of 0..3 confirms,
         so a head scan of 4 keys per height finds every used epoch.
A seed holder can re-derive old epochs, but that holder can already spend
every coin through the recovery leaf, so third parties gain no attack.
'''
import hashlib
import hmac
import json
import sys
import time
from itertools import combinations_with_replacement

GAP_HEAD = 4
GAP = 20
LOOKAHEAD_R84 = 1
MAX_H = 5
N_NEW = 2
VARIANTS = ('R84_random_nonce', 'C1_counter_epoch', 'C2_height_no_wait',
            'A1_height_stale_tip', 'R85_height_epoch')
WAIT = {'R85_height_epoch', 'A1_height_stale_tip'}


def use_height_sets(h_old, n_old, wait):
    if n_old == 0:
        return [()]
    lo = h_old + (1 if wait else 0)
    if lo > MAX_H:
        return []
    return list(combinations_with_replacement(range(lo, MAX_H + 1), n_old))


def epochs(v, h_old, visible, b, T):
    if v == 'R84_random_nonce':
        return ('rnd', 'old'), ('rnd', 'new')
    if v == 'C1_counter_epoch':
        j_old = 0 if h_old == 0 else 1
        known = {0}
        if h_old <= b or visible:
            known.add(j_old)
        return ('j', j_old), ('j', max(known) + 1)
    known = {0}
    if h_old <= b or visible:
        known.add(h_old)
    d = max(known)
    tip = b if v == 'A1_height_stale_tip' else T
    return ('h', h_old), ('h', max(tip, d + 1))


def recoverable(v, h_old, uses, i, b, T):
    if v == 'R84_random_nonce':
        issued_by_b = sum(1 for u in uses if u <= b)
        return h_old <= b and i < issued_by_b + LOOKAHEAD_R84
    if v == 'C1_counter_epoch':
        return i < GAP
    if h_old <= b:
        return i < GAP
    return b < h_old <= T and i < GAP_HEAD


def scenario(v, h_old, uses, hidden, b, T):
    n_old = len(uses)
    visible = n_old > 0 and not hidden
    old_epoch, new_epoch = epochs(v, h_old, visible, b, T)
    start = n_old if (visible and new_epoch == old_epoch) else 0
    new_keys = {(new_epoch, start + k) for k in range(N_NEW)}
    old_signed = {(old_epoch, i) for i in range(n_old)}
    double = bool(new_keys & old_signed)
    stranded = any(not recoverable(v, h_old, uses, i, b, T) for i in range(n_old))
    return double, stranded


def run_variant(v):
    wait = v in WAIT
    st = {'scenarios': 0, 'double_sign': 0, 'stranded': 0,
          'first_double_sign': None, 'first_stranded': None}
    for h_old in range(0, 4):
        for n_old in range(0, 3):
            for uses in use_height_sets(h_old, n_old, wait):
                for hidden in ((False, True) if n_old else (False,)):
                    u_max = max(uses) if uses else h_old
                    for b in range(0, MAX_H + 1):
                        for T in range(max(h_old, u_max, b), MAX_H + 1):
                            ds, sd = scenario(v, h_old, uses, hidden, b, T)
                            st['scenarios'] += 1
                            w = {'h_old': h_old, 'uses': list(uses), 'hidden': hidden,
                                 'backup_h': b, 'tip': T}
                            if ds:
                                st['double_sign'] += 1
                                if st['first_double_sign'] is None:
                                    st['first_double_sign'] = w
                            if sd:
                                st['stranded'] += 1
                                if st['first_stranded'] is None:
                                    st['first_stranded'] = w
    return st


def z3_checks():
    import z3

    def zmax(a, c):
        return z3.If(a >= c, a, c)

    res = {}

    def chk(name, cons, expect):
        s = z3.Solver()
        s.add(*cons)
        r = str(s.check())
        res[name] = r
        return r == expect

    h_old, u, T, d, b = z3.Ints('h_old u T d b')
    base = [h_old >= 0, d >= 0, b >= 0]
    ok = True
    ok &= chk('r85_new_epoch_differs_from_used_old',
              base + [u >= h_old + 1, T >= u, zmax(T, d + 1) == h_old], 'unsat')
    ok &= chk('ablation_no_one_block_wait',
              base + [u >= h_old, T >= u, zmax(T, d + 1) == h_old], 'sat')
    ok &= chk('ablation_stale_tip',
              base + [u >= h_old + 1, T >= u, h_old > b, d <= b,
                      zmax(b, d + 1) == h_old], 'sat')
    K = 5
    e = [z3.Int('e%d' % i) for i in range(K)]
    Ts = [z3.Int('T%d' % i) for i in range(K)]
    ds = [z3.Int('d%d' % i) for i in range(K)]
    chain = [e[0] >= 0]
    chain_weak = [e[0] >= 0]
    for i in range(1, K):
        chain += [Ts[i] >= e[i - 1] + 1, ds[i] >= 0, e[i] == zmax(Ts[i], ds[i] + 1)]
        chain_weak += [Ts[i] >= e[i - 1], ds[i] >= 0, ds[i] < e[i - 1],
                       e[i] == zmax(Ts[i], ds[i] + 1)]
    collide = z3.Or([e[i] == e[j] for i in range(K) for j in range(i + 1, K)])
    ok &= chk('chain_5_epochs_pairwise_distinct', chain + [collide], 'unsat')
    ok &= chk('ablation_chain_no_wait', chain_weak + [e[0] >= 1, collide], 'sat')
    return ok, res


def tagged_hash(tag, msg):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + msg).digest()


RECOVERY_LEAF = tagged_hash('TapLeaf', bytes([0xc0, 0x22, 0x20]) +
                            hashlib.sha256(b'fixture recovery key commitment').digest() +
                            bytes([0xac]))


def ots_branch(k_ots, h, i):
    E = hmac.new(k_ots, b'SIT0413/R8.5/epoch' + h.to_bytes(4, 'big'), hashlib.sha256).digest()
    sk = hmac.new(E, b'SIT0413/R8.5/ots' + i.to_bytes(4, 'big'), hashlib.sha256).digest()
    pub_seed = hashlib.sha256(b'pub' + sk).digest()[:16]
    ends = []
    for c in range(35):
        x = hashlib.sha256(sk + c.to_bytes(2, 'big')).digest()[:16]
        for s in range(15):
            x = hashlib.sha256(pub_seed + bytes((c, s)) + x).digest()[:16]
        ends.append(x)
    pk = hashlib.sha256(pub_seed + b''.join(ends)).digest()
    leaf = tagged_hash('TapLeaf', bytes([0xc0, 0x22, 0x20]) + pk + bytes([0xbb]))
    a, c2 = sorted((leaf, RECOVERY_LEAF))
    return tagged_hash('TapBranch', a + c2)


def scan_demo(k_ots):
    planted = {(3, 0), (3, 2), (11, 1)}
    chain = {ots_branch(k_ots, h, i) for (h, i) in planted}
    other = hashlib.sha256(b'other wallet').digest()
    chain |= {ots_branch(other, h, i) for h in range(17) for i in range(2)}
    b, tip = 0, 16
    found_epochs = set()
    derived = 0
    for h in range(b + 1, tip + 1):
        for i in range(GAP_HEAD):
            derived += 1
            if ots_branch(k_ots, h, i) in chain:
                found_epochs.add(h)
    found = set()
    for h in sorted(found_epochs):
        for i in range(GAP):
            derived += 1
            if ots_branch(k_ots, h, i) in chain:
                found.add((h, i))
    return found == planted, sorted(found_epochs), derived


def main():
    results = {v: run_variant(v) for v in VARIANTS}
    expect = {
        'R84_random_nonce': lambda s: s['double_sign'] == 0 and s['stranded'] > 0,
        'C1_counter_epoch': lambda s: s['double_sign'] > 0 and s['stranded'] == 0,
        'C2_height_no_wait': lambda s: s['double_sign'] > 0 and s['stranded'] == 0,
        'A1_height_stale_tip': lambda s: s['double_sign'] > 0 and s['stranded'] == 0,
        'R85_height_epoch': lambda s: s['double_sign'] == 0 and s['stranded'] == 0,
    }
    model_ok = all(expect[v](results[v]) for v in VARIANTS)
    z_ok, z_res = z3_checks()

    k_ots = hashlib.sha256(b'SIT0413 R8.5 fixture seed').digest()
    domain_ok = (ots_branch(k_ots, 5, 0) != ots_branch(k_ots, 6, 0) and
                 ots_branch(k_ots, 5, 0) == ots_branch(k_ots, 5, 0) and
                 ots_branch(k_ots, 5, 0) != ots_branch(k_ots, 5, 1))
    scan_ok, scan_epochs, scan_derived = scan_demo(k_ots)
    n = 1500
    t0 = time.perf_counter()
    for i in range(n):
        ots_branch(k_ots, 1000 + i // 4, i % 4)
    per_key_s = (time.perf_counter() - t0) / n
    proj = {name: round(per_key_s * GAP_HEAD * blocks, 2) for name, blocks in
            (('window_1008_blocks_s', 1008), ('window_4320_blocks_s', 4320),
             ('window_52560_blocks_s', 52560))}

    status = 'PASS' if (model_ok and z_ok and domain_ok and scan_ok) else 'FAIL'
    out = {
        'spec': 'SIT-BIP-0413 R8.5 chain-height epochs (loop 5/6)',
        'status': status,
        'model': results,
        'model_expectations_met': model_ok,
        'z3': z_res,
        'scan_demo': {'ok': scan_ok, 'found_epochs': scan_epochs, 'keys_derived': scan_derived},
        'domain_separation_ok': domain_ok,
        'python_us_per_candidate_key_hash_only': round(per_key_s * 1e6, 1),
        'recovery_scan_projection_python_hash_only': proj,
        'scope': ('Timing covers WOTS+ (n=16,w=16) key generation plus the TapLeaf and TapBranch '
                  'hashes in pure Python. It excludes the secp256k1 output-key tweak. The '
                  'opcode byte 0xbb is a placeholder. A1 shows that R8.5.4 depends on a synced host. '
                  'Consensus bytes are unchanged.'),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    if status != 'PASS':
        print('FAIL: R8.5 expectations not met')
        sys.exit(1)
    r = results
    print('PASS: R8.5 0 double-signs / 0 stranded in ' + str(r['R85_height_epoch']['scenarios']) +
          ' scenarios; R84 stranded ' + str(r['R84_random_nonce']['stranded']) +
          '; C1 double-sign ' + str(r['C1_counter_epoch']['double_sign']) +
          '; C2 double-sign ' + str(r['C2_height_no_wait']['double_sign']) +
          '; A1 stale-tip double-sign ' + str(r['A1_height_stale_tip']['double_sign']) +
          '; Z3 ' + json.dumps(z_res, sort_keys=True) +
          '; scan found epochs ' + str(scan_epochs) + ' with ' + str(scan_derived) +
          ' keys; ' + str(round(per_key_s * 1e6, 1)) + ' us/key (Python, hash only)')


if __name__ == '__main__':
    main()

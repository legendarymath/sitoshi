#!/usr/bin/env python3
'''SIT commit-reveal CR-R2 (canonical): opaque 43-byte commitments, a 144..2016
block maturity window and a committed P2A anchor (CR-R2a, from Red-Team Turn 259).

Rule (restricts spends of hashed-key legacy outputs after activation; soft fork):
  commitment output : value 0, scriptPubKey OP_RETURN PUSH32 c  (43 serialized bytes)
  c                 = TaggedHash('SitoshiCR/R2/commit', K || outpoint || sha_outputs)
  K                 = public key or script preimage revealed by the protected spend
  sha_outputs       = SHA256 of the spend's serialized outputs (BIP341 encoding)
  valid iff (a) the spend's outputs contain a P2A anchor (OP_1 PUSH2 0x4e73), and
            (b) some commitment entry for c confirmed at height hc with
                h - 2016 <= hc <= h - 144, where h is the spend's block height.
No priority order and no per-outpoint state: conflicting openings settle by UTXO rules.
Exposed-key outputs (P2PK, P2TR key path, reused P2PKH) remain unprotected: disclosed.
'''
import hashlib, json, random, sys
from fractions import Fraction
from z3 import Int, Solver

MATURITY = 144
EXPIRY = 2016
TAG = b'SitoshiCR/R2/commit'
P2A_SCRIPT = bytes([0x51, 0x02, 0x4E, 0x73])
OP_RETURN, PUSH32 = 0x6A, 0x20


def sha256(b):
    return hashlib.sha256(b).digest()


def tagged_hash(tag, msg):
    t = sha256(tag)
    return sha256(t + t + msg)


def ser_output(value, spk):
    assert len(spk) < 0xFD
    return value.to_bytes(8, 'little') + bytes([len(spk)]) + spk


def sha_outputs(outputs):
    return sha256(b''.join(ser_output(v, s) for v, s in outputs))


def outpoint(txid, vout):
    return txid + vout.to_bytes(4, 'little')


def commitment(K, op, outputs):
    return tagged_hash(TAG, K + op + sha_outputs(outputs))


def commitment_output(c):
    return (0, bytes([OP_RETURN, PUSH32]) + c)


def parse_commitment(value, spk):
    if value != 0 or len(spk) != 34 or spk[0] != OP_RETURN or spk[1] != PUSH32:
        return None
    return spk[2:]


def has_anchor(outputs):
    return any(s == P2A_SCRIPT for _, s in outputs)


def bump(d, k, h, n):
    e = d.setdefault(k, {})
    e[h] = e.get(h, 0) + n
    assert e[h] >= 0
    if e[h] == 0:
        del e[h]
    if not e:
        del d[k]


class Index:
    '''Incremental commitment index with block undo. After connecting tip t it
    holds exactly the entries confirmed at heights [t-2015, t].'''

    def __init__(self):
        self.entries = {}
        self.adds_at = {}
        self.undo = []
        self.tip = -1

    def connect(self, outs):
        h = self.tip + 1
        adds = [c for c in (parse_commitment(v, s) for v, s in outs) if c is not None]
        for c in adds:
            bump(self.entries, c, h, 1)
        old = h - EXPIRY
        pruned = []
        if old >= 0:
            pruned = list(self.adds_at[old])
            for c in pruned:
                bump(self.entries, c, old, -1)
        self.adds_at[h] = adds
        self.undo.append((h, adds, old, pruned))
        self.tip = h

    def disconnect(self):
        h, adds, old, pruned = self.undo.pop()
        assert h == self.tip
        for c in adds:
            bump(self.entries, c, h, -1)
        for c in pruned:
            bump(self.entries, c, old, 1)
        del self.adds_at[h]
        self.tip -= 1


def replay(chain):
    t = len(chain) - 1
    entries = {}
    for h in range(max(0, t - (EXPIRY - 1)), t + 1):
        for v, s in chain[h]:
            c = parse_commitment(v, s)
            if c is not None:
                bump(entries, c, h, 1)
    return entries


def window_valid(entries, c, h):
    return any(h - EXPIRY <= hh <= h - MATURITY for hh in entries.get(c, {}))


def brute_valid(chain, c, h):
    lo, hi = max(0, h - EXPIRY), min(len(chain) - 1, h - MATURITY)
    for hh in range(lo, hi + 1):
        for v, s in chain[hh]:
            if parse_commitment(v, s) == c:
                return True
    return False


def protected_spend_valid(entries, tip, K, op, outputs):
    if not has_anchor(outputs):
        return False
    return window_valid(entries, commitment(K, op, outputs), tip + 1)


def build(commits, tip, reorg=None):
    by_h = {}
    for h, out in commits:
        by_h.setdefault(h, []).append(out)
    chain = [by_h.get(h, []) for h in range(tip + 1)]
    idx = Index()
    for blk in chain:
        idx.connect(blk)
    if reorg is not None:
        depth, repl = reorg
        rb = {}
        for h, out in repl:
            rb.setdefault(h, []).append(out)
        for _ in range(depth):
            idx.disconnect()
            chain.pop()
        for h in range(tip - depth + 1, tip + 1):
            chain.append(rb.get(h, []))
            idx.connect(chain[-1])
    assert idx.entries == replay(chain)
    return idx


def vectors():
    K = bytes([2]) + sha256(b'owner-key')
    K2 = bytes([3]) + sha256(b'other-key')
    op = outpoint(sha256(b'funding'), 0)
    op2 = outpoint(sha256(b'funding'), 1)
    dest = (99000, bytes([0x00, 0x14]) + sha256(b'owner-dest')[:20])
    tdest = (99000, bytes([0x00, 0x14]) + sha256(b'thief-dest')[:20])
    anchor = (0, P2A_SCRIPT)
    outs = [dest, anchor]
    touts = [tdest, anchor]
    noanchor = [dest]
    c = commitment(K, op, outs)
    co = commitment_output(c)
    ct = commitment_output(commitment(K, op, touts))
    S = 3000
    H = S - 200
    noise = []
    for i in range(20):
        noise.append((S - 100 - i, commitment_output(commitment(K2, op, [(i, bytes([0x51])), anchor]))))
        noise.append((S - 50 - i, commitment_output(sha256(bytes([i])))))
        noise.append((S - 300 - i, (1, co[1])))
    cases = [
        ('age_144_mature', [(S - 144, co)], S - 1, None, K, op, outs, True),
        ('age_143_immature', [(S - 143, co)], S - 1, None, K, op, outs, False),
        ('age_2016_last_valid', [(S - 2016, co)], S - 1, None, K, op, outs, True),
        ('age_2017_expired', [(S - 2017, co)], S - 1, None, K, op, outs, False),
        ('no_commitment', [], S - 1, None, K, op, outs, False),
        ('immature_plus_mature', [(S - 10, co), (S - 500, co)], S - 1, None, K, op, outs, True),
        ('expired_plus_immature', [(S - 2100, co), (S - 5, co)], S - 1, None, K, op, outs, False),
        ('redirected_outputs', [(S - 500, co)], S - 1, None, K, op, touts, False),
        ('wrong_outpoint', [(S - 500, co)], S - 1, None, K, op2, outs, False),
        ('wrong_key_preimage', [(S - 500, co)], S - 1, None, K2, op, outs, False),
        ('anchor_missing_even_if_committed', [(S - 500, commitment_output(commitment(K, op, noanchor)))], S - 1, None, K, op, noanchor, False),
        ('nonzero_value_carrier_not_indexed', [(S - 500, (1, co[1]))], S - 1, None, K, op, outs, False),
        ('push31_carrier_not_indexed', [(S - 500, (0, bytes([OP_RETURN, 0x1F]) + c[:31]))], S - 1, None, K, op, outs, False),
        ('griefer_noise_owner_unaffected', [(S - 300, co)] + noise, S - 1, None, K, op, outs, True),
        ('owner_opening_at_broadcast', [(H + 1 - 150, co)], H, None, K, op, outs, True),
        ('thief_commit_after_broadcast_E143', [(H + 1 - 150, co), (H + 1, ct)], H + 143, None, K, op, touts, False),
        ('thief_commit_after_broadcast_E144', [(H + 1 - 150, co), (H + 1, ct)], H + 144, None, K, op, touts, True),
        ('reorg_removes_commitment', [(S - 200, co)], S - 1, (250, []), K, op, outs, False),
        ('reorg_reincludes_commitment', [(S - 200, co)], S - 1, (250, [(S - 180, co)]), K, op, outs, True),
        ('reorg_moves_commitment_immature', [(S - 200, co)], S - 1, (250, [(S - 100, co)]), K, op, outs, False),
    ]
    out = []
    for name, commits, tip, reorg, k, o, q, expect in cases:
        idx = build(commits, tip, reorg)
        got = protected_spend_valid(idx.entries, tip, k, o, q)
        out.append({'name': name, 'spend_height': tip + 1, 'expected': expect, 'result': got})
    return out


def rand_block(rng, pool):
    outs = []
    for _ in range(rng.randint(0, 3)):
        r = rng.random()
        c = rng.choice(pool)
        if r < 0.6:
            outs.append(commitment_output(c))
        elif r < 0.75:
            outs.append((1, bytes([OP_RETURN, PUSH32]) + c))
        elif r < 0.85:
            outs.append((0, bytes([OP_RETURN, 0x1F]) + c[:31]))
        else:
            outs.append((5000, bytes([0x00, 0x14]) + c[:20]))
    return outs


def differential(seed=20261205, steps=3400):
    rng = random.Random(seed)
    pool = [sha256(b'pool' + bytes([i])) for i in range(8)]
    idx = Index()
    chain = []
    checks = reorgs = deep = mism = 0
    for step in range(steps):
        deep_now = step > 0 and step % 1100 == 0 and len(chain) > 2100
        if deep_now or (chain and rng.random() < 0.03):
            depth = 2050 if deep_now else min(len(chain), rng.randint(1, 40))
            for _ in range(depth):
                idx.disconnect()
                chain.pop()
            for _ in range(depth + 1):
                chain.append(rand_block(rng, pool))
                idx.connect(chain[-1])
            reorgs += 1
            deep += 1 if deep_now else 0
            check = True
        else:
            chain.append(rand_block(rng, pool))
            idx.connect(chain[-1])
            check = step % 37 == 0
        if check:
            checks += 1
            t = len(chain) - 1
            if idx.entries != replay(chain):
                mism += 1
            for e in idx.entries.values():
                assert min(e) >= t - (EXPIRY - 1)
            for c in pool:
                if window_valid(idx.entries, c, t + 1) != brute_valid(chain, c, t + 1):
                    mism += 1
    return {'steps': steps, 'checks': checks, 'reorgs': reorgs, 'deep_reorgs_2050': deep,
            'final_height': len(chain) - 1, 'mismatches': mism}


def z3_theft(mode):
    H, oc, ct, st = Int('H'), Int('oc'), Int('ct'), Int('st')
    s = Solver()
    s.add(oc >= 0, H + 1 - oc >= MATURITY, H + 1 - oc <= EXPIRY)
    s.add(ct >= 0, st - ct >= MATURITY, st - ct <= EXPIRY, st >= H + 1)
    E = st - 1 - H
    if mode == 'hashed_le':
        s.add(ct >= H + 1, E <= MATURITY - 1)
    elif mode == 'hashed_eq':
        s.add(ct >= H + 1, E == MATURITY)
    elif mode == 'exposed_zero':
        s.add(E == 0)
    else:
        raise ValueError(mode)
    return str(s.check())


def d_min(q):
    r = q / (1 - q)
    d, v = 0, Fraction(1)
    while v > Fraction(1, 10 ** 6):
        v *= r
        d += 1
    return d


def main():
    co_len = len(ser_output(0, bytes([OP_RETURN, PUSH32]) + bytes(32)))
    anchor_len = len(ser_output(0, P2A_SCRIPT))
    assert co_len == 43 and anchor_len == 13
    rt_open_vb, rt_anchor_open_vb = 1047, 1060
    assert rt_open_vb + anchor_len == rt_anchor_open_vb

    vec = vectors()
    bad = [v['name'] for v in vec if v['result'] != v['expected']]
    assert not bad, bad
    assert len(vec) >= 20

    diff = differential()
    assert diff['mismatches'] == 0 and diff['deep_reorgs_2050'] >= 1 and diff['reorgs'] >= 50

    z = {'hashed_theft_E_le_143': z3_theft('hashed_le'),
         'hashed_theft_E_eq_144': z3_theft('hashed_eq'),
         'exposed_key_theft_E_0': z3_theft('exposed_zero')}
    assert z == {'hashed_theft_E_le_143': 'unsat', 'hashed_theft_E_eq_144': 'sat',
                 'exposed_key_theft_E_0': 'sat'}, z

    qs = [Fraction(1, 10), Fraction(2, 10), Fraction(3, 10), Fraction(4, 10), Fraction(9, 20)]
    dmins = [d_min(q) for q in qs]
    assert dmins == [7, 10, 17, 35, 69] and max(dmins) <= MATURITY
    qmax = 10 ** (-6 / MATURITY)
    assert abs(qmax - 0.9085) < 5e-4

    per_block = 1000000 // co_len
    entries = per_block * EXPIRY
    assert per_block == 23255 and entries == 46882080
    index_bytes = entries * 36

    report = {
        'rule': 'CR-R2 + CR-R2a anchor',
        'constants': {'maturity': MATURITY, 'expiry': EXPIRY, 'tag': TAG.decode()},
        'wire': {'commitment_output_bytes': co_len, 'anchor_output_bytes': anchor_len,
                 'opening_witness_overhead_bytes': 0,
                 'redteam_open_vb': rt_open_vb, 'redteam_anchor_open_vb': rt_anchor_open_vb},
        'vectors': vec,
        'differential': diff,
        'z3': z,
        'reveal_depth_dmin_q10_20_30_40_45': dmins,
        'censor_qmax_at_144': round(qmax, 5),
        'index_bound': {'per_block': per_block, 'entries': entries, 'entry_bytes': 36, 'bytes': index_bytes},
        'residual': 'exposed-key outputs unprotected; TRUC anchor pinning regtest replay open (T-REDTEAM-CR-R1O-ANCHOR-PIN-01)',
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
    }
    print(json.dumps(report, indent=1))
    print('PASS CR-R2: vectors=%d diff checks=%d reorgs=%d deep=%d mismatches=0 z3=%s dmin=%s qmax=%.4f index=%d entries/%d B'
          % (len(vec), diff['checks'], diff['reorgs'], diff['deep_reorgs_2050'], list(z.values()), dmins, qmax, entries, index_bytes))
    return 0


if __name__ == '__main__':
    sys.exit(main())

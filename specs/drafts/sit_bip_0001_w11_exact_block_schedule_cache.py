#!/usr/bin/env python3
# SIT-BIP-0001 W11: reuse SHA-256 message schedules across TapSighash inputs only when keyed by the
# exact 64 bytes of the block. Builds on W10 (Turn 2186): block-boundary chaining values keyed by
# hash_type. Turn 2171 proposed reusing the final block's schedule (34 -> 19 expansions at 16 inputs).
# RT-FSR (Turn 2184) argued a (tapleaf, codesep) key splits consensus; its gate never ran. W11 keys a
# per-thread LRU schedule cache (cap 8) by the block bytes themselves. The schedule is a function of
# the block, so every hit is correct whatever the eviction order. Implementation rule, 0 consensus
# bytes; frozen v1.2 table unchanged.
# Fix vs first W11 attempt: rt_spx rand_path draws a fresh random tapleaf per input, so the coarse
# (tapleaf, codesep) key never repeated inside a transaction and the N1 control was never exercised
# (0 predicted, 0 broken). Half of the corpus transactions now spend one shared leaf from every input
# (the RT-FSR scenario); the shared leaf is derived without touching the corpus RNG.
import importlib.util, json, os, random, struct, sys, time
from collections import OrderedDict

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
W10P = os.path.join(HERE, 'sit_bip_0001_w10_block_boundary_sighash_midstate.py')
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}
CAPS = [0, 1, 2, 8, None]
RULE_CAP = 8
FAILS = []
W = None


def log(m):
    print('[w11 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def check(name, cond):
    if not cond:
        FAILS.append(name)
    return bool(cond)


def load_w10():
    spec = importlib.util.spec_from_file_location('w10_target', W10P)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def schedule(blk):
    rotr, M = W.rotr, W.M32
    w = list(struct.unpack('>16I', blk))
    for i in range(16, 64):
        a, b = w[i - 15], w[i - 2]
        s0 = rotr(a, 7) ^ rotr(a, 18) ^ (a >> 3)
        s1 = rotr(b, 17) ^ rotr(b, 19) ^ (b >> 10)
        w.append((w[i - 16] + s0 + w[i - 7] + s1) & M)
    return tuple(w)


def rounds(st, w):
    K, rotr, M = W.K, W.rotr, W.M32
    a, b, c, d, e, f, g, h = st
    for i in range(64):
        t1 = (h + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ((e & f) ^ ((~e) & g)) + K[i] + w[i]) & M
        t2 = ((rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))) & M
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M, c, b, a, (t1 + t2) & M
    return tuple((x + y) & M for x, y in zip(st, (a, b, c, d, e, f, g, h)))


class SchedCache:
    # LRU keyed by the exact 64 block bytes. cap None = unbounded, cap 0 = no cache.
    def __init__(self, cap):
        self.cap, self.d = cap, OrderedDict()
        self.hits = self.misses = self.final_hits = self.peak = 0

    def get(self, blk, final):
        if self.cap == 0:
            self.misses += 1
            return schedule(blk)
        w = self.d.get(blk)
        if w is not None:
            self.d.move_to_end(blk)
            self.hits += 1
            self.final_hits += final
            return w
        w = schedule(blk)
        self.misses += 1
        self.d[blk] = w
        if self.cap is not None and len(self.d) > self.cap:
            self.d.popitem(last=False)
        self.peak = max(self.peak, len(self.d))
        return w


def padded_blocks(entry, pre, tail):
    st, n = entry
    rest = pre[n:] + tail
    tot = 64 + n + len(rest)
    m = rest + bytes([0x80]) + bytes((55 - tot) % 64) + struct.pack('>Q', tot * 8)
    return st, [m[i:i + 64] for i in range(0, len(m), 64)]


def w11_digest(entry, pre, tail, cache):
    st, blks = padded_blocks(entry, pre, tail)
    for j, b in enumerate(blks):
        st = rounds(st, cache.get(b, j == len(blks) - 1))
    return struct.pack('>8I', *st), len(blks)


def coarse_digest(entry, pre, tail, store, key):
    # Negative control: final-block schedule cached under a key coarser than the block bytes.
    st, blks = padded_blocks(entry, pre, tail)
    for b in blks[:-1]:
        st = rounds(st, schedule(b))
    last = blks[-1]
    if key not in store:
        store[key] = (last, schedule(last))
    cb, w = store[key]
    st = rounds(st, w)
    return struct.pack('>8I', *st), cb != last


def part_selftest():
    rng = random.Random(11)
    bad = 0
    for _ in range(256):
        st = tuple(rng.getrandbits(32) for _ in range(8))
        blk = rng.randbytes(64)
        bad += rounds(st, schedule(blk)) != W.compress(st, blk)
    check('S0_schedule_rounds_equal_compress', bad == 0)
    log('S schedule+rounds vs compress 256 blocks mismatches %d' % bad)
    return {'blocks': 256, 'mismatches': bad}


def part_corpus(rt, rng, n_tx):
    s = {'transactions': n_tx, 'inputs': 0, 'w10_mismatch': 0, 'compressions_w10': 0, 'build_compressions': 0,
         'shared_leaf_transactions': 0, 'shared_leaf_inputs': 0,
         'per_input_block_count_changed': 0, 'mismatch': {str(c): 0 for c in CAPS},
         'hits': {str(c): 0 for c in CAPS}, 'misses': {str(c): 0 for c in CAPS},
         'final_hits': {str(c): 0 for c in CAPS}, 'peak_entries': {str(c): 0 for c in CAPS},
         'n1_mismatch': 0, 'n1_predicted': 0, 'n1_exact': True,
         'n1_mismatch_shared_leaf': 0, 'n1_mismatch_independent_leaf': 0,
         'n3_mismatch': 0, 'n3_predicted': 0, 'n3_exact': True}
    for t in range(n_tx):
        nin, nout = rng.randrange(1, 25), rng.randrange(1, 25)
        tx = rt.rand_tx(rng, nin, nout)
        paths = [rt.rand_path(rng, i, nout) for i in range(nin)]
        shared = (t % 2 == 1)
        if shared:
            # RT-FSR scenario: every input spends the same tapscript leaf. Derived, not drawn from rng,
            # so the rest of the corpus is byte-identical to the leaf-independent stream.
            sleaf = rt.sha(b'w11-shared-leaf' + struct.pack('<I', t))
            paths = [(ht, dict(p, leaf=sleaf)) for ht, p in paths]
            s['shared_leaf_transactions'] += 1
            s['shared_leaf_inputs'] += nin
        parts = [rt.sigmsg_parts(tx, i, ht, p) for i, (ht, p) in enumerate(paths)]
        refs = [rt.sha(rt.TAG2 + a + b) for a, b in parts]
        w10c, n1s, n3s = {}, {}, {}
        caches = {c: SchedCache(c) for c in CAPS}
        for i in range(nin):
            ht, p = paths[i]
            pre, tail = parts[i]
            if ht not in w10c:
                w10c[ht] = W.build(pre)
                s['build_compressions'] += w10c[ht][1] // 64
            d10, n10 = W.w10_digest(w10c[ht], pre, tail)
            s['inputs'] += 1
            s['w10_mismatch'] += d10 != refs[i]
            s['compressions_w10'] += n10
            for c in CAPS:
                d, n = w11_digest(w10c[ht], pre, tail, caches[c])
                s['mismatch'][str(c)] += d != refs[i]
                s['per_input_block_count_changed'] += n != n10
            d, p1 = coarse_digest(w10c[ht], pre, tail, n1s, (p.get('leaf'), p.get('codesep')))
            m1 = d != refs[i]
            s['n1_mismatch'] += m1
            s['n1_predicted'] += p1
            s['n1_exact'] = s['n1_exact'] and (m1 == p1)
            if shared:
                s['n1_mismatch_shared_leaf'] += m1
            else:
                s['n1_mismatch_independent_leaf'] += m1
            d, p3 = coarse_digest(w10c[ht], pre, tail, n3s, (ht, pre[-1]))
            m3 = d != refs[i]
            s['n3_mismatch'] += m3
            s['n3_predicted'] += p3
            s['n3_exact'] = s['n3_exact'] and (m3 == p3)
        for c in CAPS:
            k = str(c)
            s['hits'][k] += caches[c].hits
            s['misses'][k] += caches[c].misses
            s['final_hits'][k] += caches[c].final_hits
            s['peak_entries'][k] = max(s['peak_entries'][k], caches[c].peak)
    h = s['hits']
    s['expansions_w10'] = s['compressions_w10'] + s['build_compressions']
    s['expansions_w11'] = {k: s['misses'][k] + s['build_compressions'] for k in s['misses']}
    check('C0_w10_still_exact', s['w10_mismatch'] == 0)
    check('C1_shared_leaf_transactions_present', s['shared_leaf_transactions'] > 0 and s['shared_leaf_inputs'] > 1000)
    check('W1_zero_mismatch_every_cap', all(v == 0 for v in s['mismatch'].values()) and s['inputs'] > 4000)
    check('W2_compressions_unchanged', s['per_input_block_count_changed'] == 0)
    check('W3_cap0_no_hits_misses_equal_compressions', h['0'] == 0 and s['misses']['0'] == s['compressions_w10'])
    check('W4_lru_hits_monotone_in_cap', h['0'] <= h['1'] <= h['2'] <= h['8'] <= h['None'])
    check('W5_peak_le_cap', all(s['peak_entries'][str(c)] <= c for c in CAPS if c))
    check('W6_rule_cap_saves_work', h[str(RULE_CAP)] > 0)
    check('N1_leaf_codesep_key_exact_and_breaks', s['n1_exact'] and s['n1_mismatch'] > 0)
    check('N1b_independent_leaves_never_collide', s['n1_mismatch_independent_leaf'] == 0)
    check('N3_hashtype_spendtype_key_exact_and_breaks', s['n3_exact'] and s['n3_mismatch'] > 0)
    log('C inputs %d (shared-leaf tx %d, inputs %d) mis %s | exp w10 %d -> w11 %s | hits %s final %s | '
        'n1 %d/%d (shared %d indep %d) n3 %d/%d' % (
            s['inputs'], s['shared_leaf_transactions'], s['shared_leaf_inputs'], s['mismatch'],
            s['expansions_w10'], s['expansions_w11'], h, s['final_hits'],
            s['n1_mismatch'], s['n1_predicted'], s['n1_mismatch_shared_leaf'], s['n1_mismatch_independent_leaf'],
            s['n3_mismatch'], s['n3_predicted']))
    return s


def part_batch(rt):
    out = {}
    leaf = rt.sha(b'w11-batch-leaf')
    for n in (16, 64):
        rng = random.Random(2171 + n)
        tx = rt.rand_tx(rng, n, 2)
        path = {'kind': 'script', 'leaf': leaf, 'codesep': 0xffffffff, 'annex': None}
        row = {}
        for c in (0, 1, 2, RULE_CAP):
            cache, entry, bad = SchedCache(c), None, 0
            for i in range(n):
                pre, tail = rt.sigmsg_parts(tx, i, 0x00, path)
                if entry is None:
                    entry = W.build(pre)
                d, _ = w11_digest(entry, pre, tail, cache)
                bad += d != rt.ref_digest(tx, i, 0x00, path)
            row[str(c)] = {'expansions': cache.misses + entry[1] // 64, 'mismatches': bad}
        out[str(n)] = row
    ok = (out['16']['0']['expansions'] == 34 and out['64']['0']['expansions'] == 130 and
          out['16'][str(RULE_CAP)]['expansions'] == 19 and out['64'][str(RULE_CAP)]['expansions'] == 67 and
          out['16']['2']['expansions'] == 19 and
          all(v['mismatches'] == 0 for r in out.values() for v in r.values()))
    check('B1_t2171_34_to_19_and_130_to_67', ok)
    log('B batch %s' % json.dumps(out))
    return out


def part_split(rt):
    import oqs
    rng = random.Random(21840)
    tx = rt.rand_tx(rng, 2, 2)
    leaf = rt.sha(b'w11-split-leaf')
    p0 = {'kind': 'script', 'leaf': leaf, 'codesep': 0xffffffff, 'annex': None}
    p1 = {'kind': 'script', 'leaf': leaf, 'codesep': 0xffffffff, 'annex': bytes([0x50, 0x11, 0x22])}
    pre0, tail0 = rt.sigmsg_parts(tx, 0, 0x00, p0)
    pre1, tail1 = rt.sigmsg_parts(tx, 1, 0x00, p1)
    entry = W.build(pre0)
    cache, store = SchedCache(RULE_CAP), {}
    w0 = w11_digest(entry, pre0, tail0, cache)[0]
    w1 = w11_digest(entry, pre1, tail1, cache)[0]
    coarse_digest(entry, pre0, tail0, store, (leaf, 0xffffffff))
    c1, predicted = coarse_digest(entry, pre1, tail1, store, (leaf, 0xffffffff))
    ref0, ref1 = rt.ref_digest(tx, 0, 0x00, p0), rt.ref_digest(tx, 1, 0x00, p1)
    with oqs.Signature('ML-DSA-44') as s:
        pk = s.generate_keypair()
        honest = s.sign(ref1)
        forged = s.sign(c1)
        out = {'w11_input0_exact': w0 == ref0, 'w11_annexed_input1_exact': w1 == ref1,
               'coarse_key_digest_wrong': c1 != ref1 and predicted,
               'honest_annexed_accepted_by_w11': bool(s.verify(w1, honest, pk)),
               'honest_annexed_rejected_by_coarse_key': not bool(s.verify(c1, honest, pk)),
               'coarse_forgery_accepted_by_coarse_key': bool(s.verify(c1, forged, pk)),
               'coarse_forgery_rejected_by_w11': not bool(s.verify(w1, forged, pk))}
        sig_b = len(honest)
    check('X1_leaf_codesep_key_splits_w11_does_not', all(out.values()))
    out['sig_B'] = sig_b
    log('X split %s' % json.dumps(out))
    return out


def part_z3():
    import z3
    b1 = [z3.BitVec('a%d' % i, 32) for i in range(16)]
    b2 = [z3.BitVec('b%d' % i, 32) for i in range(16)]

    def sch(b):
        w = list(b)
        for i in range(16, 64):
            s0 = z3.RotateRight(w[i - 15], 7) ^ z3.RotateRight(w[i - 15], 18) ^ z3.LShR(w[i - 15], 3)
            s1 = z3.RotateRight(w[i - 2], 17) ^ z3.RotateRight(w[i - 2], 19) ^ z3.LShR(w[i - 2], 10)
            w.append(w[i - 16] + s0 + w[i - 7] + s1)
        return w
    s1, s2 = sch(b1), sch(b2)
    z = z3.Solver()
    z.add(z3.Or([x != y for x, y in zip(b1, b2)]))
    z.add(z3.And([x == y for x, y in zip(s1, s2)]))
    r1 = str(z.check())
    z2 = z3.Solver()
    z2.add(z3.And([b1[i] == b2[i] for i in range(14)]))
    z2.add(z3.Or([x != y for x, y in zip(s1, s2)]))
    r2 = str(z2.check())
    check('Z1_distinct_blocks_share_schedule_unsat', r1 == 'unsat')
    check('Z2_key_without_length_words_collides_sat', r2 == 'sat')
    log('Z distinct blocks same schedule %s | 56-byte key collides %s' % (r1, r2))
    return {'distinct_blocks_same_schedule': r1, 'key_over_first_56_bytes_collides': r2}


def main():
    global W
    W = load_w10()
    rt = W.load_rtspx()
    W.TAG_STATE = W.compress(W.H0, rt.TAG2)
    res = {'gate': 'SIT-BIP-0001 W11', 'builds_on': ['W10 T2186', 'T2171', 'RT-FSR T2184', 'RT-SPX T2175']}
    res['selftest'] = part_selftest()
    res['anchor'] = rt.part_anchor(random.Random(2175))
    check('R0_rtspx_anchor_clean', (not rt.FAILS) and res['anchor']['mismatches'] == 0)
    res['corpus'] = part_corpus(rt, random.Random(2187), 500)
    res['batch'] = part_batch(rt)
    res['z3'] = part_z3()
    res['split_mldsa44'] = part_split(rt)
    check('F_frozen_table', FROZEN == {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105})
    res['frozen_v1_2'] = FROZEN
    entry_b = 64 + 64 * 4
    res['memory'] = {'entry_B': entry_b, 'per_thread_B': entry_b * RULE_CAP,
                     'per_block_16_threads_B': entry_b * RULE_CAP * 16, 'w10_states_B': 128}
    c, b, x, zr = res['corpus'], res['batch'], res['split_mldsa44'], res['z3']
    res['rule'] = ('W11 (implementation, 0 consensus bytes): on top of W10, a verifier MAY reuse a SHA-256 message '
                   'schedule for any TapSighash block only when looked up by the exact 64 bytes of that block. '
                   'Each script-check thread keeps an LRU cache of at most 8 schedules (320 B per entry, 2,560 B), '
                   'cleared per transaction. Keys derived from fewer bytes (tapleaf, codesep, hash_type, '
                   'spend_type, or the block without its length words) are forbidden.')
    res['findings'] = [
        'W11-F1: exact-byte keys gave %s digest mismatches by cap over %d inputs (%d transactions, %d with a shared leaf).' % (
            json.dumps(c['mismatch']), c['inputs'], c['transactions'], c['shared_leaf_transactions']),
        'W11-F2: schedule expansions %d (W10) -> %s by cap; compressions unchanged; hits on final blocks %s.' % (
            c['expansions_w10'], json.dumps(c['expansions_w11']), json.dumps(c['final_hits'])),
        'W11-F3: SIGHASH_DEFAULT shared-leaf batch reproduces T2171: 16 inputs %d -> %d, 64 inputs %d -> %d at cap 8; cap 1 gives %d (needs cap >= 2).' % (
            b['16']['0']['expansions'], b['16']['8']['expansions'], b['64']['0']['expansions'],
            b['64']['8']['expansions'], b['16']['1']['expansions']),
        'W11-N1: RT-FSR key (tapleaf, codesep) broke on exactly the %d predicted inputs (%d in shared-leaf transactions, %d with independent leaves); (hash_type, spend_type) on exactly %d.' % (
            c['n1_predicted'], c['n1_mismatch_shared_leaf'], c['n1_mismatch_independent_leaf'], c['n3_predicted']),
        'W11-X: same leaf, second input annexed: honest ML-DSA-44 signature (%d B) accepted under W11 and rejected under the (tapleaf, codesep) key; a signature over the coarse digest is accepted by the coarse key and rejected by W11.' % x['sig_B'],
        'W11-Z: z3 says distinct blocks with equal schedules is %s; a key over the first 56 bytes collides: %s.' % (
            zr['distinct_blocks_same_schedule'], zr['key_over_first_56_bytes_collides'])]
    res['scope'] = ('Pure-Python SHA-256 split into schedule and rounds, checked against W10 compress and the RT-SPX '
                    'BIP341 reference (Core v27.1 vectors via RT-OTS2c). Counts schedule expansions, not time. No '
                    'script VM, no native timing, no Bitcoin Core integration.')
    res['verdict'] = 'W11_EXACT_BLOCK_SCHEDULE_CACHE' if not FAILS else 'W11_FAIL'
    res['fails'] = FAILS
    res['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(res, indent=1))
    if FAILS:
        print('FAIL: W11 | %s | failed %s' % (res['verdict'], FAILS))
        sys.exit(1)
    print('PASS: W11 | %s | inputs %d mis 0 | exp %d -> %d (cap 8) | batch16 %d -> %d | n1 %d/%d n3 %d/%d' % (
        res['verdict'], c['inputs'], c['expansions_w10'], c['expansions_w11'][str(RULE_CAP)],
        b['16']['0']['expansions'], b['16'][str(RULE_CAP)]['expansions'],
        c['n1_mismatch'], c['n1_predicted'], c['n3_mismatch'], c['n3_predicted']))


if __name__ == '__main__':
    main()

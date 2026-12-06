#!/usr/bin/env python3
# RT-FSR: when may BIP341 TapSighash inputs share the final SHA-256 message schedule?
# Turn 2171 reuses the 64-word schedule of the last padded block across matching inputs.
# Its code compares the full 64 final-block bytes, which is exact. A verifier that keys the
# reuse by message fields instead (tapleaf tail and codesep, as the T2171 tail_keys suggest)
# is wrong on mixed transactions: depending on hash_type and spend_type, the final block can
# also carry the input index, spent-output data, part of a transaction hash, or only padding.
# This gate reuses the RT-SPX BIP341 builder (anchored to RT-OTS2b and Core v27.1 vectors),
# checks its own pure-Python SHA-256 against hashlib, replays mixed transactions through five
# cache keys, maps the final block of all 28 (hash_type, spend_type) classes, reproduces the
# T2171 work counts, and shows the consensus split with real ML-DSA-44 signatures.
import copy, json, os, random, struct, sys, time, importlib.util

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
SPX_PATH = os.path.join(HERE, 'rt_spx_shared_sighash_prefix_key_gate.py')
FAILS = []


def log(m):
    print('[rt-fsr %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def check(name, cond):
    if not cond:
        FAILS.append(name)
    return bool(cond)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


SPX = load(SPX_PATH, 'rt_spx_target')
sha = SPX.sha
TAG2 = SPX.TAG2
HT_ALL = SPX.HT_ALL
MASK = 0xffffffff
IV = (0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19)
K = tuple(int(w, 16) for w in ('428a2f98 71374491 b5c0fbcf e9b5dba5 3956c25b 59f111f1 923f82a4 ab1c5ed5 '
                               'd807aa98 12835b01 243185be 550c7dc3 72be5d74 80deb1fe 9bdc06a7 c19bf174 '
                               'e49b69c1 efbe4786 0fc19dc6 240ca1cc 2de92c6f 4a7484aa 5cb0a9dc 76f988da '
                               '983e5152 a831c66d b00327c8 bf597fc7 c6e00bf3 d5a79147 06ca6351 14292967 '
                               '27b70a85 2e1b2138 4d2c6dfc 53380d13 650a7354 766a0abb 81c2c92e 92722c85 '
                               'a2bfe8a1 a81a664b c24b8b70 c76c51a3 d192e819 d6990624 f40e3585 106aa070 '
                               '19a4c116 1e376c08 2748774c 34b0bcb5 391c0cb3 4ed8aa4a 5b9cca4f 682e6ff3 '
                               '748f82ee 78a5636f 84c87814 8cc70208 90befffa a4506ceb bef9a3f7 c67178f2').split())
check('K0_sha256_constants', len(K) == 64)


def rotr(v, a):
    return ((v >> a) | (v << (32 - a))) & MASK


def expand(block):
    w = list(struct.unpack('>16I', block))
    for i in range(16, 64):
        x, y = w[i - 15], w[i - 2]
        s0 = rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3)
        s1 = rotr(y, 17) ^ rotr(y, 19) ^ (y >> 10)
        w.append((w[i - 16] + s0 + w[i - 7] + s1) & MASK)
    return w


def compress(state, sched):
    a, b, c, d, e, f, g, h = state
    for k, x in zip(K, sched):
        ch = (e & f) ^ (~e & g)
        mj = (a & b) ^ (a & c) ^ (b & c)
        t1 = h + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ch + k + x
        t2 = (rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + mj
        a, b, c, d, e, f, g, h = (t1 + t2) & MASK, a, b, c, (d + t1) & MASK, e, f, g
    return tuple((o + n) & MASK for o, n in zip(state, (a, b, c, d, e, f, g, h)))


TAG_STATE = compress(IV, expand(TAG2))


def blocks_of(body):
    # body = SigMsg bytes after the 64-byte TapSighash tag block (epoch byte included).
    n = 64 + len(body)
    p = body + bytes([0x80]) + bytes((55 - n) % 64) + struct.pack('>Q', 8 * n)
    assert len(p) % 64 == 0
    return [p[i:i + 64] for i in range(0, len(p), 64)]


def state_before_final(bl):
    st = TAG_STATE
    for b in bl[:-1]:
        st = compress(st, expand(b))
    return st


def digest_of(st, sched):
    return struct.pack('>8I', *compress(st, sched))


def spend_type(p):
    return 2 * (p['kind'] == 'script') + (1 if p['annex'] is not None else 0)


def f_leaf(p):
    return p['leaf'] if p['kind'] == 'script' else b''


def f_sep(p):
    return p['codesep'] if p['kind'] == 'script' else None


KEYS = (
    ('exact_final_block', lambda fb, ht, p: fb),
    ('t2171_tail_fields', lambda fb, ht, p: (f_leaf(p)[17:], f_sep(p))),
    ('leaf_codesep', lambda fb, ht, p: (f_leaf(p), f_sep(p))),
    ('leaf_codesep_ht_spend', lambda fb, ht, p: (f_leaf(p), f_sep(p), ht, spend_type(p))),
)


def part_selftest(rng):
    bad = 0
    for n in range(0, 320):
        body = rng.randbytes(n)
        bl = blocks_of(body)
        if digest_of(state_before_final(bl), expand(bl[-1])) != sha(TAG2 + body):
            bad += 1
    check('H1_pure_sha256_matches_hashlib', bad == 0)
    log('H sha256 self-test lengths 320 bad %d' % bad)
    return {'lengths': 320, 'mismatches': bad}


def part_anchor():
    before = len(SPX.FAILS)
    a = SPX.part_anchor(random.Random(21841))
    check('A1_rtspx_builder_anchor_to_ots2b', len(SPX.FAILS) == before and a['mismatches'] == 0)
    return a


def final_block(tx, idx, ht, p):
    pre, tail = SPX.sigmsg_parts(tx, idx, ht, p)
    body = pre + tail
    bl = blocks_of(body)
    return bl[-1], max(0, len(body) - 64 * (len(bl) - 1)), len(bl)


def part_layout(rng):
    tx = SPX.rand_tx(rng, 8, 8)
    rows = []
    for ht in HT_ALL:
        for kind in ('script', 'key'):
            for ax in (False, True):
                p = {'kind': kind, 'leaf': sha(b'layout-leaf'), 'codesep': 0xffffffff,
                     'annex': bytes([0x50, 0x01]) if ax else None}
                base, msg_b, nb = final_block(tx, 3, ht, p)
                dep = []
                if final_block(tx, 4, ht, p)[0] != base:
                    dep.append('input')
                tx2 = copy.deepcopy(tx)
                tx2['outs'][3] = (tx2['outs'][3][0] + 1, tx2['outs'][3][1])
                if final_block(tx2, 3, ht, p)[0] != base:
                    dep.append('outputs')
                if ax and final_block(tx, 3, ht, dict(p, annex=bytes([0x50, 0x02])))[0] != base:
                    dep.append('annex')
                if kind == 'script':
                    if final_block(tx, 3, ht, dict(p, leaf=sha(b'other-leaf')))[0] != base:
                        dep.append('leaf')
                    if final_block(tx, 3, ht, dict(p, codesep=7))[0] != base:
                        dep.append('codesep')
                rows.append({'hash_type': '0x%02x' % ht, 'spend_type': spend_type(p), 'blocks_after_tag': nb,
                             'message_bytes_in_final_block': msg_b, 'final_block_depends_on': dep})
    classes = set((r['hash_type'], r['spend_type']) for r in rows)
    leaf_only = ['%s/%d' % (r['hash_type'], r['spend_type']) for r in rows if r['final_block_depends_on'] == ['leaf', 'codesep']]
    with_input = ['%s/%d' % (r['hash_type'], r['spend_type']) for r in rows if 'input' in r['final_block_depends_on']]
    padding_only = ['%s/%d' % (r['hash_type'], r['spend_type']) for r in rows if r['message_bytes_in_final_block'] == 0]
    check('L1_28_classes', len(rows) == 28 and len(classes) == 28)
    check('L2_some_classes_leaf_codesep_only', len(leaf_only) >= 1)
    check('L3_some_classes_carry_input_bytes', len(with_input) >= 1)
    log('L classes %d leaf_codesep_only %d carry_input %d padding_only %d' % (
        len(classes), len(leaf_only), len(with_input), len(padding_only)))
    return {'rows': rows, 'leaf_codesep_only': leaf_only, 'carry_input': with_input, 'padding_only': padding_only}


def rand_path_pool(rng, idx, nout, leaves):
    ht = rng.choice([h for h in HT_ALL if (h & 3) != 3 or idx < nout])
    return ht, {'kind': 'script' if rng.random() < 0.85 else 'key',
                'leaf': rng.choice(leaves),
                'codesep': 0xffffffff if rng.random() < 0.8 else 7,
                'annex': (bytes([0x50]) + rng.randbytes(rng.randrange(0, 40))) if rng.random() < 0.2 else None}


def part_corpus(rng, n_tx=700):
    names = [k for k, _ in KEYS] + ['one_entry_prev_block']
    s = {'transactions': n_tx, 'inputs': 0, 'sha_impl_mismatch': 0, 'baseline_final_expansions': 0}
    for n in names:
        s[n + '_wrong'] = 0
        s[n + '_predicted'] = 0
        s[n + '_exact'] = True
        s[n + '_expansions'] = 0
    by_class = {}
    for _ in range(n_tx):
        nin, nout = rng.randrange(1, 17), rng.randrange(1, 17)
        tx = SPX.rand_tx(rng, nin, nout)
        leaves = [sha(b'pool' + rng.randbytes(8)) for _ in range(2)]
        paths = [rand_path_pool(rng, i, nout, leaves) for i in range(nin)]
        caches = {k: {} for k, _ in KEYS}
        prev = None
        for i, (ht, p) in enumerate(paths):
            pre, tail = SPX.sigmsg_parts(tx, i, ht, p)
            ref = sha(TAG2 + pre + tail)
            bl = blocks_of(pre + tail)
            fb = bl[-1]
            st = state_before_final(bl)
            own = expand(fb)
            s['baseline_final_expansions'] += 1
            if digest_of(st, own) != ref:
                s['sha_impl_mismatch'] += 1
            for name, fn in KEYS:
                key = fn(fb, ht, p)
                c = caches[name]
                if key not in c:
                    c[key] = (fb, own)
                    s[name + '_expansions'] += 1
                cfb, csched = c[key]
                wrong = digest_of(st, csched) != ref
                pred = cfb != fb
                s[name + '_wrong'] += int(wrong)
                s[name + '_predicted'] += int(pred)
                if wrong != pred:
                    s[name + '_exact'] = False
                if wrong and name == 'leaf_codesep_ht_spend':
                    cl = '0x%02x/%d' % (ht, spend_type(p))
                    by_class[cl] = by_class.get(cl, 0) + 1
            if prev is None or prev[0] != fb:
                prev = (fb, own)
                s['one_entry_prev_block_expansions'] += 1
            s['one_entry_prev_block_wrong'] += int(digest_of(st, prev[1]) != ref)
        s['inputs'] += nin
    s['leaf_codesep_ht_spend_wrong_by_class'] = dict(sorted(by_class.items()))
    check('C0_sha_impl_zero_mismatch', s['sha_impl_mismatch'] == 0)
    check('C1_exact_key_zero_wrong', s['exact_final_block_wrong'] == 0 and s['exact_final_block_predicted'] == 0)
    check('C2_one_entry_exact_compare_zero_wrong', s['one_entry_prev_block_wrong'] == 0)
    for n in ('t2171_tail_fields', 'leaf_codesep', 'leaf_codesep_ht_spend'):
        check('C3_%s_exact_and_breaks' % n, s[n + '_exact'] and s[n + '_wrong'] > 0)
    check('C4_exact_key_saves_expansions', s['exact_final_block_expansions'] < s['baseline_final_expansions'])
    log('C inputs %d exact %d wrong | tail_fields %d | leaf_codesep %d | +ht+spend %d | exp %d -> %d' % (
        s['inputs'], s['exact_final_block_wrong'], s['t2171_tail_fields_wrong'], s['leaf_codesep_wrong'],
        s['leaf_codesep_ht_spend_wrong'], s['baseline_final_expansions'], s['exact_final_block_expansions']))
    return s


def batch_work(tx, paths):
    # RT-SPX prefix midstates keyed by (hash_type, spend_type); final schedule keyed by 64 bytes.
    exp = comp = 0
    pref, fcache = {}, {}
    ok = True
    for i, (ht, p) in enumerate(paths):
        pre, tail = SPX.sigmsg_parts(tx, i, ht, p)
        body = pre + tail
        bl = blocks_of(body)
        sh = len(pre) // 64
        k = (ht, spend_type(p))
        if k not in pref:
            st = TAG_STATE
            for b in bl[:sh]:
                exp += 1
                comp += 1
                st = compress(st, expand(b))
            pref[k] = st
        st = pref[k]
        for b in bl[sh:-1]:
            exp += 1
            comp += 1
            st = compress(st, expand(b))
        fb = bl[-1]
        if fb not in fcache:
            exp += 1
            fcache[fb] = expand(fb)
        comp += 1
        ok = ok and digest_of(st, fcache[fb]) == sha(TAG2 + body)
    return exp, comp, ok


def part_work():
    rows = []
    leaf = sha(b'work-leaf')
    other = sha(b'work-leaf-2')
    p = {'kind': 'script', 'leaf': leaf, 'codesep': 0xffffffff, 'annex': None}
    q = dict(p, leaf=other)
    expect = {1: (4, 4), 16: (19, 34), 64: (67, 130)}
    good = True
    for n in (1, 16, 64):
        tx = SPX.rand_tx(random.Random(2171 + n), n, n)
        e, c, ok = batch_work(tx, [(0x00, p)] * n)
        rows.append({'panel': 'default one leaf', 'inputs': n, 'expansions': e, 'compressions': c, 'digests_ok': ok})
        good = good and ok and (e, c) == expect[n]
    tx = SPX.rand_tx(random.Random(2190), 16, 16)
    e, c, ok = batch_work(tx, [(0x00, p if i % 2 else q) for i in range(16)])
    rows.append({'panel': 'default alternating leaves', 'inputs': 16, 'expansions': e, 'compressions': c, 'digests_ok': ok})
    good = good and ok and (e, c) == (20, 34)
    combos = [(ht, kind, ax) for ht in HT_ALL for kind in ('script', 'key') for ax in (False, True)]
    tx = SPX.rand_tx(random.Random(2191), len(combos), len(combos))
    paths = [(ht, {'kind': kind, 'leaf': leaf, 'codesep': 0xffffffff, 'annex': bytes([0x50, i]) if ax else None})
             for i, (ht, kind, ax) in enumerate(combos)]
    e, c, ok = batch_work(tx, paths)
    rows.append({'panel': 'one input per class', 'inputs': len(combos), 'expansions': e, 'compressions': c, 'digests_ok': ok})
    good = good and ok
    check('W1_t2171_counts_and_digests', good)
    log('W ' + ' | '.join('%s n=%d %d/%d %s' % (r['panel'], r['inputs'], r['expansions'], r['compressions'], r['digests_ok']) for r in rows))
    return rows


def part_split():
    import oqs
    rng = random.Random(21840)
    tx = SPX.rand_tx(rng, 2, 2)
    leaf = sha(b'rtfsr-leaf')
    p0 = {'kind': 'script', 'leaf': leaf, 'codesep': 0xffffffff, 'annex': None}
    p1 = dict(p0, annex=bytes([0x50, 0x01, 0x02]))
    cache = {}
    naive, exact, refs = [], [], []
    for i, p in enumerate((p0, p1)):
        pre, tail = SPX.sigmsg_parts(tx, i, 0x00, p)
        bl = blocks_of(pre + tail)
        st = state_before_final(bl)
        fb = bl[-1]
        key = (leaf[17:], p['codesep'])
        if key not in cache:
            cache[key] = expand(fb)
        naive.append(digest_of(st, cache[key]))
        exact.append(digest_of(st, expand(fb)))
        refs.append(SPX.ref_digest(tx, i, 0x00, p))
    check('S0_digest_setup', naive[0] == refs[0] and exact[1] == refs[1] and naive[1] != refs[1])
    ref, nv, ex = refs[1], naive[1], exact[1]
    with oqs.Signature('ML-DSA-44') as s:
        pk = s.generate_keypair()
        sig_ref = s.sign(ref)
        sig_nv = s.sign(nv)
        out = {'input': 1, 'hash_type': '0x00', 'annex': True,
               'honest_signature': {'bip341_reference': bool(s.verify(ref, sig_ref, pk)),
                                    'field_keyed_cache': bool(s.verify(nv, sig_ref, pk)),
                                    'exact_block_cache': bool(s.verify(ex, sig_ref, pk))},
               'wrong_digest_signature': {'bip341_reference': bool(s.verify(ref, sig_nv, pk)),
                                          'field_keyed_cache': bool(s.verify(nv, sig_nv, pk)),
                                          'exact_block_cache': bool(s.verify(ex, sig_nv, pk))},
               'sig_B': len(sig_ref)}
    h, d = out['honest_signature'], out['wrong_digest_signature']
    check('S1_honest_rejected_by_field_key', h['bip341_reference'] and h['exact_block_cache'] and not h['field_keyed_cache'])
    check('S2_invalid_accepted_by_field_key', d['field_keyed_cache'] and not d['bip341_reference'] and not d['exact_block_cache'])
    log('S honest ref/field/exact %s/%s/%s | wrong ref/field/exact %s/%s/%s' % (
        h['bip341_reference'], h['field_keyed_cache'], h['exact_block_cache'],
        d['bip341_reference'], d['field_keyed_cache'], d['exact_block_cache']))
    return out


def main():
    rng = random.Random(2184)
    res = {'gate': 'RT-FSR', 'target': 'implementation/formal/release_bip341_final_schedule_reuse_z3.py (T2171)'}
    res['sha256_selftest'] = part_selftest(rng)
    res['anchor'] = part_anchor()
    res['layout'] = part_layout(rng)
    res['corpus'] = part_corpus(rng)
    res['work'] = part_work()
    res['split_mldsa44'] = part_split()
    c, L = res['corpus'], res['layout']
    res['verdict'] = 'RTFSR_FIELD_KEY_SPLITS_EXACT_BLOCK_KEY_SAFE' if not FAILS else 'RTFSR_FAIL'
    res['findings'] = [
        'RTFSR-F1: keying the reused final schedule by tapleaf tail and codesep (the T2171 tail_keys) gave the wrong digest on %d of %d mixed-transaction inputs; full (leaf, codesep) gave %d; adding hash_type and spend_type still gave %d. Every count matched the prediction (cached final block differs from the input final block) exactly.' % (
            c['t2171_tail_fields_wrong'], c['inputs'], c['leaf_codesep_wrong'], c['leaf_codesep_ht_spend_wrong']),
        'RTFSR-F2 (consensus split): with real ML-DSA-44 signatures, a (leaf, codesep)-keyed verifier rejects an honest annexed SIGHASH_DEFAULT spend and accepts a signature over a digest that BIP341 rejects.',
        'RTFSR-R1 (required implementation rule, 0 consensus bytes): reuse a final-block message schedule only when the 64 padded final-block bytes are equal. This key gave 0 wrong digests over %d inputs and cut final-block expansions from %d to %d. The T2171 code already compares the full block and conforms; its tail_keys bookkeeping must not become the cache key.' % (
            c['inputs'], c['baseline_final_expansions'], c['exact_final_block_expansions']),
        'RTFSR-N1: T2171 counts reproduce with RT-SPX prefix keys (16 inputs: 19 expansions / 34 compressions; 64 inputs: 67 / 130). Of 28 classes, %d have a final block fixed by (leaf, codesep), %d carry input-specific bytes, %d are padding only.' % (
            len(L['leaf_codesep_only']), len(L['carry_input']), len(L['padding_only']))]
    res['scope'] = 'Digest construction and SHA-256 schedule reuse only. BIP341 builder from RT-SPX, anchored through RT-OTS2b sigmsg_digest (Core v27.1 vectors via RT-OTS2c). Work counts are operation counts, not native CPU time. No script VM or block replay. Frozen v1.2 table unchanged.'
    res['fails'] = FAILS
    res['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(res, indent=1))
    if FAILS:
        print('FAIL: RT-FSR | %s | failed %s' % (res['verdict'], FAILS))
        sys.exit(1)
    print('PASS: RT-FSR | %s | exact 0/%d | tail_fields %d | +ht+spend %d | exp %d->%d' % (
        res['verdict'], c['inputs'], c['t2171_tail_fields_wrong'], c['leaf_codesep_ht_spend_wrong'],
        c['baseline_final_expansions'], c['exact_final_block_expansions']))


if __name__ == '__main__':
    main()

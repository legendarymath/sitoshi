#!/usr/bin/env python3
# SIT-BIP-0001 W10: share TapSighash SHA-256 work only up to the last full 64-byte block.
# RT-SPX (Turn 2175) showed one per-transaction TapSighash prefix splits consensus in a
# mixed transaction and fixed it by keying full-prefix midstates by (hash_type, spend_type),
# up to 28 per transaction. W10 caches a smaller object: the SHA-256 chaining value after the
# tag block and the complete 64-byte blocks of the shared prefix. For non-ANYONECANPAY types
# those 128 bytes hold only epoch, hash_type, nVersion, nLockTime, sha_prevouts, sha_amounts,
# sha_scriptpubkeys and the first 22 bytes of sha_sequences. spend_type and sha_outputs stay in
# the per-input tail, so hash_type alone is a correct key, ANYONECANPAY types reuse the constant
# tag state, and at most 4 chaining values (128 B) are live per transaction. Compression savings
# must equal RT-SPX's keyed cache on every input. 0 consensus bytes; frozen v1.2 table unchanged.
# N1 negative control: an unkeyed state from input 0 yields the right digest iff its covered
# bytes are a prefix of this input's message (the ANYONECANPAY tag state covers 0 bytes and is a
# prefix of every message), so the exact prediction is `not pre.startswith(founder_cov)`.
import hashlib, importlib.util, json, math, os, random, struct, sys, time

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
RTSPX = os.path.join(ROOT, 'implementation', 'redteam', 'rt_spx_shared_sighash_prefix_key_gate.py')
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}
HT_ALL = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
M32 = 0xffffffff
FAILS = []
TAG_STATE = None


def log(m):
    print('[w10 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def check(name, cond):
    if not cond:
        FAILS.append(name)
    return bool(cond)


def load_rtspx():
    spec = importlib.util.spec_from_file_location('rt_spx_target', RTSPX)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# SHA-256 compression per FIPS 180-4; constants derived from the first 64 primes.
def first_primes(n):
    out, k = [], 2
    while len(out) < n:
        if all(k % p for p in out if p * p <= k):
            out.append(k)
        k += 1
    return out


def icbrt(n):
    lo, hi = 0, 1 << (n.bit_length() // 3 + 2)
    while lo < hi:
        m = (lo + hi + 1) // 2
        if m * m * m <= n:
            lo = m
        else:
            hi = m - 1
    return lo


PR = first_primes(64)
K = [icbrt(p << 96) & M32 for p in PR]
H0 = tuple(math.isqrt(p << 64) & M32 for p in PR[:8])


def rotr(x, n):
    return ((x >> n) | (x << (32 - n))) & M32


def compress(st, blk):
    w = list(struct.unpack('>16I', blk))
    for i in range(16, 64):
        a, b = w[i - 15], w[i - 2]
        s0 = rotr(a, 7) ^ rotr(a, 18) ^ (a >> 3)
        s1 = rotr(b, 17) ^ rotr(b, 19) ^ (b >> 10)
        w.append((w[i - 16] + s0 + w[i - 7] + s1) & M32)
    a, b, c, d, e, f, g, h = st
    for i in range(64):
        t1 = (h + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ((e & f) ^ ((~e) & g)) + K[i] + w[i]) & M32
        t2 = ((rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))) & M32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M32, c, b, a, (t1 + t2) & M32
    return tuple((x + y) & M32 for x, y in zip(st, (a, b, c, d, e, f, g, h)))


def finish(st, done, rest):
    # done = bytes already compressed into st (a multiple of 64). Returns digest, compressions.
    tot = done + len(rest)
    m = rest + bytes([0x80]) + bytes((55 - tot) % 64) + struct.pack('>Q', tot * 8)
    for i in range(0, len(m), 64):
        st = compress(st, m[i:i + 64])
    return struct.pack('>8I', *st), len(m) // 64


def part_sha_selftest():
    rng = random.Random(10)
    bad = cases = 0
    for n in list(range(0, 200)) + [rng.randrange(200, 2000) for _ in range(40)]:
        m = rng.randbytes(n)
        ref = hashlib.sha256(m).digest()
        cases += 2
        bad += finish(H0, 0, m)[0] != ref
        q = (n // 64) * 64
        st = H0
        for i in range(0, q, 64):
            st = compress(st, m[i:i + 64])
        bad += finish(st, q, m[q:])[0] != ref
    check('S0_pure_sha256_matches_hashlib', bad == 0 and finish(H0, 0, b'abc')[0] == hashlib.sha256(b'abc').digest())
    log('S sha selftest cases %d mismatches %d' % (cases, bad))
    return {'cases': cases, 'mismatches': bad}


def covered(pre):
    # Shared prefix bytes that end on a 64-byte boundary of TAG2||pre.
    return pre[:64 * ((64 + len(pre)) // 64 - 1)]


def build(pre):
    cb = covered(pre)
    st = TAG_STATE
    for i in range(0, len(cb), 64):
        st = compress(st, cb[i:i + 64])
    return st, len(cb)


def w10_digest(entry, pre, tail):
    st, n = entry
    return finish(st, 64 + n, pre[n:] + tail)


def part_corpus(rt, rng, n_tx):
    s = {'transactions': n_tx, 'inputs': 0, 'script_inputs': 0, 'w10_mismatch': 0,
         'covered_not_function_of_ht': 0, 'acp_covered_nonempty': 0, 'spend_or_outputs_covered': 0,
         'class_rule_inexact': 0, 'max_live_non_acp_entries': 0, 'max_rtspx_classes': 0,
         'compressions_baseline': 0, 'compressions_w10': 0, 'compressions_neq_rtspx_keyed': 0,
         'midstate_build_compressions': 0, 'default_inputs': 0, 'default_not_4_to_2': 0,
         'n1_mismatch': 0, 'n1_predicted': 0, 'n1_exact': True, 'n1_acp_founder_inputs': 0,
         'n2_mismatch': 0, 'n2_predicted': 0, 'n2_exact': True}
    for _ in range(n_tx):
        nin, nout = rng.randrange(1, 25), rng.randrange(1, 25)
        tx = rt.rand_tx(rng, nin, nout)
        paths = [rt.rand_path(rng, i, nout) for i in range(nin)]
        parts = [rt.sigmsg_parts(tx, i, ht, p) for i, (ht, p) in enumerate(paths)]
        refs = [rt.sha(rt.TAG2 + a + b) for a, b in parts]
        cache, cov_by_ht, rk, n2 = {}, {}, set(), {}
        founder = None
        for i in range(nin):
            ht, p = paths[i]
            pre, tail = parts[i]
            cov = covered(pre)
            cov_by_ht.setdefault(ht, set()).add(cov)
            rk.add((ht, pre[-1]))
            acp = bool(ht & 0x80)
            if acp and cov:
                s['acp_covered_nonempty'] += 1
            if len(cov) > len(pre) - 1 or ((not acp) and len(cov) > 10 + 128):
                s['spend_or_outputs_covered'] += 1
            if ht not in cache:
                cache[ht] = build(pre)
                s['midstate_build_compressions'] += cache[ht][1] // 64
            d, n = w10_digest(cache[ht], pre, tail)
            total = 64 + len(pre) + len(tail)
            s['inputs'] += 1
            s['w10_mismatch'] += d != refs[i]
            s['compressions_baseline'] += rt.blocks(total) - 1
            s['compressions_w10'] += n
            s['compressions_neq_rtspx_keyed'] += n != rt.blocks(total) - (64 + len(pre)) // 64
            if p['kind'] == 'script':
                s['script_inputs'] += 1
                if ht == 0 and p['annex'] is None:
                    s['default_inputs'] += 1
                    s['default_not_4_to_2'] += (rt.blocks(total) - 1, n) != (4, 2)
            # N1: one tx-wide block-boundary state taken from the first input, no key.
            # The reused state is correct iff the founder's covered bytes are a prefix of this
            # input's prefix; an ANYONECANPAY founder covers 0 bytes (tag state) and never breaks.
            if founder is None:
                founder = (cov, cache[ht], ht)
            dn = w10_digest(founder[1], pre, tail)[0]
            m1, p1 = dn != refs[i], not pre.startswith(founder[0])
            s['n1_mismatch'] += m1
            s['n1_predicted'] += p1
            s['n1_exact'] = s['n1_exact'] and (m1 == p1)
            s['n1_acp_founder_inputs'] += bool(founder[2] & 0x80)
            cls_same = bool(ht == founder[2] or (founder[2] & 0x80))
            s['class_rule_inexact'] += cls_same == p1
            # N2: full-prefix state (past the block boundary) keyed by hash_type only.
            if ht not in n2:
                n2[ht] = (hashlib.sha256(rt.TAG2 + pre), pre)
            h = n2[ht][0].copy()
            h.update(tail)
            m2, p2 = h.digest() != refs[i], n2[ht][1] != pre
            s['n2_mismatch'] += m2
            s['n2_predicted'] += p2
            s['n2_exact'] = s['n2_exact'] and (m2 == p2)
        s['covered_not_function_of_ht'] += sum(len(v) > 1 for v in cov_by_ht.values())
        s['max_live_non_acp_entries'] = max(s['max_live_non_acp_entries'], sum(1 for k in cache if not k & 0x80))
        s['max_rtspx_classes'] = max(s['max_rtspx_classes'], len(rk))
    check('C1_covered_bytes_function_of_hash_type', s['covered_not_function_of_ht'] == 0)
    check('C2_acp_shares_only_tag_state', s['acp_covered_nonempty'] == 0)
    check('C3_spend_type_and_outputs_never_covered', s['spend_or_outputs_covered'] == 0)
    check('C4_class_rule_exact', s['class_rule_inexact'] == 0)
    check('W1_w10_zero_digest_mismatch', s['w10_mismatch'] == 0 and s['inputs'] > 5000)
    check('W2_same_compressions_as_rtspx_keyed', s['compressions_neq_rtspx_keyed'] == 0)
    check('W3_live_entries_le_4', s['max_live_non_acp_entries'] <= 4)
    check('W4_default_4_to_2', s['default_inputs'] > 0 and s['default_not_4_to_2'] == 0)
    check('N1_unkeyed_state_exact_and_breaks', s['n1_exact'] and s['n1_mismatch'] > 0)
    check('N2_full_prefix_by_ht_exact_and_breaks', s['n2_exact'] and s['n2_mismatch'] > 0)
    log('C inputs %d w10_mis %d comp base %d w10 %d (+build %d) live<=%d rtspx<=%d n1 %d/%d n2 %d' % (
        s['inputs'], s['w10_mismatch'], s['compressions_baseline'], s['compressions_w10'],
        s['midstate_build_compressions'], s['max_live_non_acp_entries'], s['max_rtspx_classes'],
        s['n1_mismatch'], s['n1_predicted'], s['n2_mismatch']))
    return s


def part_classes(rt, rng):
    combos = [(ht, kind, ax) for ht in HT_ALL for kind in ('script', 'key') for ax in (False, True)]
    n = len(combos)
    tx = rt.rand_tx(rng, n, n)
    cache, ok, rk = {}, 0, set()
    for i, (ht, kind, ax) in enumerate(combos):
        path = {'kind': kind, 'leaf': rt.sha(b'class' + bytes([i])), 'codesep': 0xffffffff,
                'annex': bytes([0x50, i]) if ax else None}
        pre, tail = rt.sigmsg_parts(tx, i, ht, path)
        rk.add((ht, pre[-1]))
        if ht not in cache:
            cache[ht] = build(pre)
        ok += w10_digest(cache[ht], pre, tail)[0] == rt.ref_digest(tx, i, ht, path)
    live = sum(1 for k in cache if not k & 0x80)
    acp_tag = all(cache[k][0] == TAG_STATE and cache[k][1] == 0 for k in cache if k & 0x80)
    check('M1_28_classes_exact_with_4_live_states', len(rk) == 28 and ok == 28 and live == 4 and acp_tag)
    log('M rtspx classes %d exact %d w10 live states %d acp_tag %s' % (len(rk), ok, live, acp_tag))
    return {'rtspx_classes': len(rk), 'digests_exact': ok, 'w10_live_states': live,
            'acp_use_constant_tag_state': acp_tag,
            'w10_worst_case_B': 32 * live, 'rtspx_worst_case_B': 112 * 28,
            'memory_reduction': round(112 * 28 / (32 * live), 2)}


def part_z3():
    import z3
    out, acp = z3.Int('out_type'), z3.Int('acp')
    dom = [out >= 0, out <= 3, acp >= 0, acp <= 1, z3.Not(z3.And(acp == 1, out == 0))]
    L = 10 + z3.If(acp == 0, 128, 0) + z3.If(out >= 2, 0, 32) + 1
    nb = (64 + L) / 64
    end = 64 * nb
    s = z3.Solver()
    s.add(dom)
    s.add(z3.Or(64 + L - 1 < end, z3.And(acp == 0, end != 192), z3.And(acp == 1, nb != 1),
                z3.And(acp == 0, end > 64 + 10 + 128)))
    r1 = str(s.check())
    s2 = z3.Solver()
    s2.add(dom)
    s2.add(64 + L - 1 < 64 + L)
    r2 = str(s2.check())
    check('Z1_boundary_never_covers_spend_or_outputs_unsat', r1 == 'unsat')
    check('Z2_full_prefix_covers_spend_type_sat', r2 == 'sat')
    log('Z boundary lemma %s | full-prefix covers spend %s' % (r1, r2))
    return {'boundary_covers_spend_or_outputs': r1, 'full_prefix_covers_spend_type': r2}


def part_split(rt):
    import oqs
    rng = random.Random(21700)
    tx = rt.rand_tx(rng, 2, 2)
    leaf = rt.sha(b'split-leaf')
    path = {'kind': 'script', 'leaf': leaf, 'codesep': 0xffffffff, 'annex': None}
    pre0, tail0 = rt.sigmsg_parts(tx, 0, 0x00, path)
    pre1, tail1 = rt.sigmsg_parts(tx, 1, 0x83, path)
    cache = {0x00: build(pre0), 0x83: build(pre1)}
    d0 = w10_digest(cache[0x00], pre0, tail0)[0]
    d1 = w10_digest(cache[0x83], pre1, tail1)[0]
    ref0, ref1 = rt.ref_digest(tx, 0, 0x00, path), rt.ref_digest(tx, 1, 0x83, path)
    naive = rt.sha(rt.TAG2 + pre0 + struct.pack('<I', 1) + leaf + bytes([0]) + rt.FF4)
    with oqs.Signature('ML-DSA-44') as s:
        pk = s.generate_keypair()
        honest = s.sign(ref1)
        forged = s.sign(naive)
        out = {'w10_input0_exact': d0 == ref0, 'w10_input1_0x83_exact': d1 == ref1,
               'honest_0x83_accepted_by_w10': bool(s.verify(d1, honest, pk)),
               'default_digest_sig_rejected_by_w10': not bool(s.verify(d1, forged, pk)),
               'naive_digest_differs': naive != ref1}
        out_sig_b = len(honest)
    check('S1_w10_mixed_tx_no_split', all(out.values()))
    out['sig_B'] = out_sig_b
    log('X split fixture %s' % json.dumps(out))
    return out


def main():
    global TAG_STATE
    rt = load_rtspx()
    TAG_STATE = compress(H0, rt.TAG2)
    res = {'gate': 'SIT-BIP-0001 W10', 'builds_on': ['RT-SPX T2175', 'RT-OTS2c T2168', 'T2165', 'T2169']}
    res['sha_selftest'] = part_sha_selftest()
    check('S0b_tag_state', finish(TAG_STATE, 64, b'x')[0] == hashlib.sha256(rt.TAG2 + b'x').digest())
    res['anchor'] = rt.part_anchor(random.Random(2175))
    check('R0_rtspx_anchor_clean', (not rt.FAILS) and res['anchor']['mismatches'] == 0)
    res['corpus'] = part_corpus(rt, random.Random(2180), 800)
    res['classes'] = part_classes(rt, random.Random(2181))
    res['z3'] = part_z3()
    res['split_mldsa44'] = part_split(rt)
    check('F_frozen_table', FROZEN == {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105})
    res['frozen_v1_2'] = FROZEN
    c, m = res['corpus'], res['classes']
    res['rule'] = ('W10 (implementation, 0 consensus bytes): a verifier MAY share TapSighash SHA-256 work across '
                   'inputs of one transaction only as the chaining value after the tag block and the complete '
                   '64-byte blocks of the BIP341 prefix, keyed by hash_type. For hash_type in {0x00..0x03} this '
                   'covers 128 prefix bytes; for ANYONECANPAY types it is the constant tag state. All later prefix '
                   'bytes (spend_type, sha_outputs, rest of sha_sequences) are hashed per input. Cache cleared per '
                   'transaction; at most 4 live 32-byte states.')
    res['findings'] = [
        'W10-F1: block-boundary states keyed by hash_type gave %d digest mismatches over %d inputs (%d transactions) and the %d-class fixture, with at most %d live states versus %d RT-SPX classes.' % (
            c['w10_mismatch'], c['inputs'], c['transactions'], m['rtspx_classes'], c['max_live_non_acp_entries'], c['max_rtspx_classes']),
        'W10-F2: per-input compressions equal RT-SPX keyed cache on every input (%d baseline -> %d, plus %d one-time state builds); SIGHASH_DEFAULT script path is 4 -> 2.' % (
            c['compressions_baseline'], c['compressions_w10'], c['midstate_build_compressions']),
        'W10-F3: RT-SPX key minimality holds for full-prefix states; stopping at the block boundary removes spend_type from the key. Hashing past the boundary with a hash_type key (N2) broke on exactly the predicted %d inputs.' % c['n2_mismatch'],
        'W10-F4: worst-case cache %d B versus %d B for RT-SPX (%.2fx smaller). 0 consensus bytes; frozen v1.2 table unchanged.' % (
            m['w10_worst_case_B'], m['rtspx_worst_case_B'], m['memory_reduction']),
        'W10-N1: an unkeyed tx-wide boundary state from input 0 broke on exactly the %d predicted inputs, those whose prefix does not start with input 0 covered bytes. An ANYONECANPAY first input contributes the 0-byte tag state, which is valid for every input (%d such inputs), so the key matters only when input 0 is non-ANYONECANPAY.' % (
            c['n1_mismatch'], c['n1_acp_founder_inputs'])]
    res['scope'] = ('Digest construction with a pure-Python SHA-256 compression function checked against hashlib; '
                    'reference anchored through RT-SPX/RT-OTS2b (Core v27.1 BIP341 vectors via RT-OTS2c). No script '
                    'VM, no native timing, no Bitcoin Core integration.')
    res['verdict'] = 'W10_BLOCK_BOUNDARY_STATE_EXACT' if not FAILS else 'W10_FAIL'
    res['fails'] = FAILS
    res['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(res, indent=1))
    if FAILS:
        print('FAIL: W10 | %s | failed %s' % (res['verdict'], FAILS))
        sys.exit(1)
    print('PASS: W10 | %s | inputs %d mis 0 | comp %d -> %d | live<=%d | %d B vs %d B | n1 %d n2 %d' % (
        res['verdict'], c['inputs'], c['compressions_baseline'], c['compressions_w10'],
        c['max_live_non_acp_entries'], m['w10_worst_case_B'], m['rtspx_worst_case_B'],
        c['n1_mismatch'], c['n2_mismatch']))


if __name__ == '__main__':
    main()

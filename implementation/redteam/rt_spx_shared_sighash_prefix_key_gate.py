#!/usr/bin/env python3
# RT-SPX: which BIP341 inputs may share one TapSighash SHA-256 midstate?
# Turns 2165/2169 hash a 171-byte prefix once per transaction and copy the state for
# every input. Their fixtures use only SIGHASH_DEFAULT, script path, no annex and no
# executed OP_CODESEPARATOR. The prefix contains hash_type (byte 1) and spend_type (its
# last byte), and its length depends on ANYONECANPAY/NONE/SINGLE. A verifier that reuses
# one prefix across a mixed transaction computes the wrong digest. This gate measures
# that exactly, shows the consensus split with real ML-DSA-44 signatures, and checks
# that a cache keyed by (hash_type, spend_type) reproduces the BIP341 digest.
import hashlib, importlib.util, json, os, random, struct, sys, time

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OTS2B = os.path.join(HERE, 'rt_ots2b_fee_bump_digest_invariance_gate.py')
BENCH = os.path.join(ROOT, 'benchmarks', 'pq_batch_tapsighash_prefix_state.json')
HT_ALL = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
FF4 = bytes([0xff]) * 4
FAILS = []


def log(m):
    print('[rt-spx %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def check(name, cond):
    if not cond:
        FAILS.append(name)
    return bool(cond)


def sha(b):
    return hashlib.sha256(b).digest()


TAG2 = sha(b'TapSighash') * 2


def cs(n):
    if n < 0xfd:
        return bytes([n])
    return bytes([0xfd]) + struct.pack('<H', n)


def ser_script(s):
    return cs(len(s)) + s


def ser_out(o):
    return struct.pack('<q', o[0]) + ser_script(o[1])


def ser_outpoint(i):
    return i['txid'] + struct.pack('<I', i['vout'])


def sigmsg_parts(tx, idx, ht, path):
    # BIP341 SigMsg (+ BIP342 extension), split at the first input-specific field.
    assert ht in HT_ALL
    out_type, acp = ht & 3, bool(ht & 0x80)
    ins, outs = tx['ins'], tx['outs']
    ext = 1 if path['kind'] == 'script' else 0
    annex = path['annex']
    pre = bytes([0, ht]) + struct.pack('<i', tx['version']) + struct.pack('<I', tx['locktime'])
    if not acp:
        pre += sha(b''.join(ser_outpoint(i) for i in ins))
        pre += sha(b''.join(struct.pack('<q', i['amount']) for i in ins))
        pre += sha(b''.join(ser_script(i['spk']) for i in ins))
        pre += sha(b''.join(struct.pack('<I', i['seq']) for i in ins))
    if out_type not in (2, 3):
        pre += sha(b''.join(ser_out(o) for o in outs))
    pre += bytes([2 * ext + (1 if annex is not None else 0)])
    i = ins[idx]
    if acp:
        tail = ser_outpoint(i) + struct.pack('<q', i['amount']) + ser_script(i['spk']) + struct.pack('<I', i['seq'])
    else:
        tail = struct.pack('<I', idx)
    if annex is not None:
        tail += sha(ser_script(annex))
    if out_type == 3:
        assert idx < len(outs)
        tail += sha(ser_out(outs[idx]))
    if ext:
        tail += path['leaf'] + bytes([0]) + struct.pack('<I', path['codesep'])
    return pre, tail


def ref_digest(tx, idx, ht, path):
    pre, tail = sigmsg_parts(tx, idx, ht, path)
    return sha(TAG2 + pre + tail)


def p2tr(tag):
    return bytes([0x51, 0x20]) + sha(tag)


def rand_tx(rng, nin, nout):
    salt = rng.randbytes(8)
    ins = [{'txid': sha(b'in' + salt + struct.pack('<I', k)), 'vout': rng.randrange(4),
            'amount': rng.randrange(546, 10 ** 8), 'spk': p2tr(b'spk' + salt + struct.pack('<I', k)),
            'seq': rng.choice([0xffffffff, 0xfffffffd, 0xfffffffe, rng.getrandbits(32)])} for k in range(nin)]
    outs = [(rng.randrange(330, 10 ** 8), p2tr(b'out' + salt + struct.pack('<I', k))) for k in range(nout)]
    return {'version': rng.choice([1, 2, 3]), 'locktime': rng.choice([0, rng.getrandbits(32)]),
            'ins': ins, 'outs': outs}


def rand_path(rng, idx, nout):
    ht = rng.choice([h for h in HT_ALL if (h & 3) != 3 or idx < nout])
    return ht, {'kind': 'script' if rng.random() < 0.85 else 'key',
                'leaf': sha(b'leaf' + rng.randbytes(8)),
                'codesep': 0xffffffff if rng.random() < 0.8 else rng.randrange(0, 200),
                'annex': (bytes([0x50]) + rng.randbytes(rng.randrange(0, 40))) if rng.random() < 0.2 else None}


def load_ots2b():
    spec = importlib.util.spec_from_file_location('rt_ots2b_target', OTS2B)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def part_anchor(rng):
    # Tie this reference to RT-OTS2b sigmsg_digest, which RT-OTS2c matched to Core v27.1 vectors.
    mod = load_ots2b()
    cases = mism = 0
    types = set()
    for _ in range(400):
        nin, nout = rng.randrange(1, 13), rng.randrange(1, 13)
        tx = rand_tx(rng, nin, nout)
        for idx in range(nin):
            for ht in HT_ALL:
                if (ht & 3) == 3 and idx >= nout:
                    continue
                leaf = sha(b'anchor' + rng.randbytes(8))
                path = {'kind': 'script', 'leaf': leaf, 'codesep': 0xffffffff, 'annex': None}
                cases += 1
                types.add(ht)
                if ref_digest(tx, idx, ht, path) != mod.sigmsg_digest(tx, idx, ht, leaf):
                    mism += 1
    check('A1_ots2b_anchor_zero_mismatch', mism == 0)
    check('A2_ots2b_anchor_all_types', types == set(HT_ALL))
    check('A3_ots2b_anchor_cases', cases >= 5000)
    log('A anchor cases %d mismatches %d' % (cases, mism))
    return {'cases': cases, 'mismatches': mism, 'hash_types': ['0x%02x' % t for t in sorted(types)]}


def coarse_cache(keys, parts, refs, coarse):
    # One midstate per coarse class; predicted wrong iff the full key differs from the class founder.
    cache, first = {}, {}
    mis = pred = 0
    exact = True
    for i, k in enumerate(keys):
        c = coarse(k)
        if c not in cache:
            cache[c] = hashlib.sha256(TAG2 + parts[i][0])
            first[c] = k
        h = cache[c].copy()
        h.update(parts[i][1])
        m = h.digest() != refs[i]
        p = first[c] != k
        mis += m
        pred += p
        exact = exact and (m == p)
    return mis, pred, exact


def part_corpus(rng, n_tx=3000):
    s = {'transactions': n_tx, 'inputs': 0, 'script_inputs': 0, 'key_prefix_not_unique': 0,
         'key_not_minimal': 0, 'max_classes_seen': 0,
         'naive_default_mismatch': 0, 'naive_default_predicted': 0, 'naive_default_exact': True}
    variants = (('keyed', lambda k: k), ('drop_spend', lambda k: k[0]),
                ('drop_ht', lambda k: k[1]), ('naive_first', lambda k: 0))
    for name, _ in variants:
        s[name + '_mismatch'] = 0
        s[name + '_predicted'] = 0
        s[name + '_exact'] = True
    for _ in range(n_tx):
        nin, nout = rng.randrange(1, 25), rng.randrange(1, 25)
        tx = rand_tx(rng, nin, nout)
        paths = [rand_path(rng, i, nout) for i in range(nin)]
        parts = [sigmsg_parts(tx, i, ht, p) for i, (ht, p) in enumerate(paths)]
        refs = [sha(TAG2 + a + b) for a, b in parts]
        keys = [(paths[i][0], parts[i][0][-1]) for i in range(nin)]
        s['inputs'] += nin
        bykey = {}
        for k, (pre, _) in zip(keys, parts):
            bykey.setdefault(k, set()).add(pre)
        s['key_prefix_not_unique'] += sum(len(v) > 1 for v in bykey.values())
        reps = [next(iter(v)) for v in bykey.values()]
        s['key_not_minimal'] += len(set(reps)) != len(reps)
        s['max_classes_seen'] = max(s['max_classes_seen'], len(bykey))
        for name, fn in variants:
            m, p, e = coarse_cache(keys, parts, refs, fn)
            s[name + '_mismatch'] += m
            s[name + '_predicted'] += p
            s[name + '_exact'] = s[name + '_exact'] and e
        # N-A: the Turn 2165/2169 construction: DEFAULT script-path prefix, fixed 41-byte tail.
        pre_a = sigmsg_parts(tx, 0, 0x00, {'kind': 'script', 'leaf': bytes(32), 'codesep': 0xffffffff, 'annex': None})[0]
        for i, (ht, p) in enumerate(paths):
            if p['kind'] != 'script':
                continue
            s['script_inputs'] += 1
            d = sha(TAG2 + pre_a + struct.pack('<I', i) + p['leaf'] + bytes([0]) + FF4)
            mis_i = d != refs[i]
            pred_i = ht != 0 or p['annex'] is not None or p['codesep'] != 0xffffffff
            s['naive_default_mismatch'] += mis_i
            s['naive_default_predicted'] += pred_i
            if mis_i != pred_i:
                s['naive_default_exact'] = False
    check('K1_keyed_zero_mismatch', s['keyed_mismatch'] == 0)
    check('K2_prefix_is_function_of_key', s['key_prefix_not_unique'] == 0)
    check('K3_key_is_minimal', s['key_not_minimal'] == 0)
    check('K4_max_classes_le_28', s['max_classes_seen'] <= 28)
    check('N1_naive_default_exact_and_breaks', s['naive_default_exact'] and s['naive_default_mismatch'] > 0)
    check('N2_naive_first_exact_and_breaks', s['naive_first_exact'] and s['naive_first_mismatch'] > 0)
    check('C1_drop_spend_exact_and_breaks', s['drop_spend_exact'] and s['drop_spend_mismatch'] > 0)
    check('C2_drop_ht_exact_and_breaks', s['drop_ht_exact'] and s['drop_ht_mismatch'] > 0)
    log('C inputs %d keyed_mis %d naiveA %d/%d naiveB %d drop_spend %d drop_ht %d' % (
        s['inputs'], s['keyed_mismatch'], s['naive_default_mismatch'], s['script_inputs'],
        s['naive_first_mismatch'], s['drop_spend_mismatch'], s['drop_ht_mismatch']))
    return s


def part_classes(rng):
    combos = [(ht, kind, ax) for ht in HT_ALL for kind in ('script', 'key') for ax in (False, True)]
    n = len(combos)
    tx = rand_tx(rng, n, n)
    cache = {}
    ok = 0
    for i, (ht, kind, ax) in enumerate(combos):
        path = {'kind': kind, 'leaf': sha(b'class' + bytes([i])), 'codesep': 0xffffffff,
                'annex': bytes([0x50, i]) if ax else None}
        pre, tail = sigmsg_parts(tx, i, ht, path)
        k = (ht, pre[-1])
        if k not in cache:
            cache[k] = hashlib.sha256(TAG2 + pre)
        h = cache[k].copy()
        h.update(tail)
        ok += h.digest() == sha(TAG2 + pre + tail)
    check('M1_28_classes_all_exact', len(cache) == 28 and ok == 28)
    log('M classes %d exact %d' % (len(cache), ok))
    return {'classes': len(cache), 'digests_exact': ok, 'openssl_sha256_ctx_B': 112,
            'worst_case_cache_B': 112 * len(cache)}


def blocks(n):
    return (n + 9 + 63) // 64


def part_blocks():
    tx = rand_tx(random.Random(7), 16, 16)
    rows = []
    for ht in HT_ALL:
        for ax in (False, True):
            path = {'kind': 'script', 'leaf': bytes(32), 'codesep': 0xffffffff,
                    'annex': bytes([0x50]) if ax else None}
            pre, tail = sigmsg_parts(tx, 0, ht, path)
            total = 64 + len(pre) + len(tail)
            per_input = blocks(total) - 1
            shared = blocks(total) - (64 + len(pre)) // 64
            rows.append({'hash_type': '0x%02x' % ht, 'annex': ax, 'prefix_B': len(pre), 'tail_B': len(tail),
                         'per_input_compressions': per_input, 'shared_compressions': shared,
                         'model_ratio': round(shared / per_input, 4)})
    d = rows[0]
    check('B1_default_model_171_41_4_2', (d['prefix_B'], d['tail_B'], d['per_input_compressions'],
                                          d['shared_compressions']) == (171, 41, 4, 2))
    check('B2_acp_classes_save_nothing', all(r['shared_compressions'] == r['per_input_compressions']
                                             for r in rows if int(r['hash_type'], 16) & 0x80))
    measured = None
    if os.path.isfile(BENCH):
        try:
            data = json.load(open(BENCH))
            measured = {str(p['inputs']): p['median_paired_shared_over_per_input'] for p in data['panels']}
        except Exception as e:
            measured = 'unreadable: %s' % type(e).__name__
    log('B default model ratio %.3f measured T2165 %s' % (d['model_ratio'], measured))
    return {'rows': rows, 'measured_t2165_digest_ratio': measured}


def part_split():
    import oqs
    rng = random.Random(21700)
    tx = rand_tx(rng, 2, 2)
    leaf = sha(b'split-leaf')
    path = {'kind': 'script', 'leaf': leaf, 'codesep': 0xffffffff, 'annex': None}
    ref = ref_digest(tx, 1, 0x83, path)
    pre_a = sigmsg_parts(tx, 0, 0x00, path)[0]
    naive = sha(TAG2 + pre_a + struct.pack('<I', 1) + leaf + bytes([0]) + FF4)
    pre_k, tail_k = sigmsg_parts(tx, 1, 0x83, path)
    keyed = hashlib.sha256(TAG2 + pre_k)
    keyed.update(tail_k)
    keyed = keyed.digest()
    with oqs.Signature('ML-DSA-44') as s:
        pk = s.generate_keypair()
        sig_ref = s.sign(ref)
        sig_naive = s.sign(naive)
        out = {'input': 1, 'declared_hash_type': '0x83', 'digests_differ': ref != naive,
               'honest_0x83_signature': {'bip341_reference': bool(s.verify(ref, sig_ref, pk)),
                                         'naive_tx_prefix': bool(s.verify(naive, sig_ref, pk)),
                                         'keyed_cache': bool(s.verify(keyed, sig_ref, pk))},
               'default_digest_signature_declared_0x83': {'bip341_reference': bool(s.verify(ref, sig_naive, pk)),
                                                          'naive_tx_prefix': bool(s.verify(naive, sig_naive, pk)),
                                                          'keyed_cache': bool(s.verify(keyed, sig_naive, pk))},
               'sig_B': len(sig_ref)}
    h, d = out['honest_0x83_signature'], out['default_digest_signature_declared_0x83']
    check('S1_honest_spend_rejected_by_naive', h['bip341_reference'] and h['keyed_cache'] and not h['naive_tx_prefix'])
    check('S2_invalid_spend_accepted_by_naive', d['naive_tx_prefix'] and not d['bip341_reference'] and not d['keyed_cache'])
    log('S honest ref/naive/keyed %s/%s/%s | forged ref/naive/keyed %s/%s/%s' % (
        h['bip341_reference'], h['naive_tx_prefix'], h['keyed_cache'],
        d['bip341_reference'], d['naive_tx_prefix'], d['keyed_cache']))
    return out


def main():
    rng = random.Random(2170)
    res = {'gate': 'RT-SPX', 'targets': ['implementation/consensus/pq_batch_tapsighash_prefix_state.py (T2165)',
                                         'implementation/consensus/pq_batch_signed_input_cpu.py (T2169)']}
    res['anchor'] = part_anchor(rng)
    res['corpus'] = part_corpus(rng)
    res['classes'] = part_classes(rng)
    res['compressions'] = part_blocks()
    res['split_mldsa44'] = part_split()
    c = res['corpus']
    res['verdict'] = 'RTSPX_NAIVE_PREFIX_SPLITS_KEYED_PREFIX_EXACT' if not FAILS else 'RTSPX_FAIL'
    res['findings'] = [
        'RTSPX-F1: one TapSighash prefix per transaction is wrong for mixed transactions. The T2165/T2169 DEFAULT prefix gave the wrong digest on %d of %d random script-path inputs, exactly those with hash_type other than 0x00, an annex, or an executed OP_CODESEPARATOR. Reusing input 0 prefix instead was wrong on %d of %d inputs, exactly those whose (hash_type, spend_type) differs from input 0.' % (
            c['naive_default_mismatch'], c['script_inputs'], c['naive_first_mismatch'], c['inputs']),
        'RTSPX-F2 (consensus split): with real ML-DSA-44 signatures a naive-prefix verifier rejects an honest 0x83 spend and accepts a signature over the DEFAULT digest that BIP341 rejects. Any key holder can make naive and reference nodes disagree on a block.',
        'RTSPX-R1 (required rule for any spec text or reference verifier that shares prefixes): key midstates by (hash_type, spend_type). The key is necessary and sufficient (0 non-unique, 0 non-minimal over %d inputs), needs at most 28 midstates per transaction, and gave 0 mismatches. ANYONECANPAY classes save 0 compressions and need no cache.' % c['inputs'],
        'RTSPX-N1 (non-blocking for v1.2): the T2165/T2169 measurements stand for their DEFAULT-only fixtures, where the model predicts 4 to 2 compressions per input. 0 consensus bytes change and the frozen v1.2 table is untouched.']
    res['scope'] = 'Digest construction only. Reference anchored through RT-OTS2b sigmsg_digest (Core v27.1 vectors via RT-OTS2c) for script path, no annex; annex, key-path and codesep fields follow BIP341/342 text. No script VM or block replay.'
    res['fails'] = FAILS
    res['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(res, indent=1))
    if FAILS:
        print('FAIL: RT-SPX | %s | failed %s' % (res['verdict'], FAILS))
        sys.exit(1)
    print('PASS: RT-SPX | %s | naiveA %d/%d | keyed 0/%d | classes %d' % (
        res['verdict'], c['naive_default_mismatch'], c['script_inputs'], c['inputs'], res['classes']['classes']))


if __name__ == '__main__':
    main()

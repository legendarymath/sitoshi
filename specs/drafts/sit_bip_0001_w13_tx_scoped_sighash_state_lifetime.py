#!/usr/bin/env python3
# SIT-BIP-0001 W13: cache lifetimes for parallel script checks.
# RT-W10X (Turn 2194) showed that a W10 TapSighash state keyed by hash_type splits consensus
# when it lives in a W9 block-lived per-thread cache; keying by the 128 covered bytes is safe.
# W13 asks whether block lifetime ever pays for a W10 state. For every non-ANYONECANPAY type
# the covered bytes hold sha_prevouts at offsets 10..41, and a valid block never spends one
# outpoint twice, so two transactions share a covered-bytes key only through a SHA-256
# collision. ANYONECANPAY types share the constant tag state, which costs 0 compressions.
# The gate builds adversarial blocks of near-twin transactions that differ only in their
# outpoints (same version, locktime, amounts, scripts, sequences, outputs), replays them under
# three per-thread policies at 6 thread schedules, and requires: 0 wrong digests; 0 cross-
# transaction hits on non-ANYONECANPAY states; identical total compressions for the
# block-lived byte-keyed cache and the transaction-keyed cache. A negative control adds one
# double spend (an invalid block) and must produce cross-transaction hits with 0 wrong digests.
# Rule W13: W10 states are transaction-scoped. Block-lived per-thread caches hold only
# content-addressed objects (W9 prepared keys, W11 exact-64-byte schedules).
# 0 consensus bytes; frozen v1.2 table unchanged.
import hashlib, importlib.util, json, os, random, struct, sys, time

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
W10_PATH = os.path.join(HERE, 'sit_bip_0001_w10_block_boundary_sighash_midstate.py')
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}
POLICIES = ('thread_txchange_ht', 'thread_tx_ht', 'thread_cov')
THREADS = (1, 4, 16)
CHUNKS = (1, 128)
FAILS = []


def log(m):
    print('[w13 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def check(name, cond):
    if not cond:
        FAILS.append(name)
    return bool(cond)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


W10 = load(W10_PATH, 'w10_for_w13')
RT = W10.load_rtspx()
W10.TAG_STATE = W10.compress(W10.H0, RT.TAG2)
BMEMO, DMEMO = {}, {}


def build(pre):
    cov = W10.covered(pre)
    e = BMEMO.get(cov)
    if e is None:
        e = W10.build(pre)
        BMEMO[cov] = e
    return e, cov


def digest(e, pre, tail):
    k = (e[0], e[1], pre, tail)
    d = DMEMO.get(k)
    if d is None:
        d = W10.w10_digest(e, pre, tail)
        DMEMO[k] = d
    return d


def entry(tx, paths):
    parts = [RT.sigmsg_parts(tx, i, ht, p) for i, (ht, p) in enumerate(paths)]
    return {'tx': tx, 'paths': paths, 'parts': parts,
            'refs': [RT.sha(RT.TAG2 + a + b) for a, b in parts]}


def twin_txid(base, tag):
    ins = [dict(i, txid=RT.sha(b'w13-twin' + tag + struct.pack('<I', j))) for j, i in enumerate(base['ins'])]
    return {'version': base['version'], 'locktime': base['locktime'], 'ins': ins, 'outs': list(base['outs'])}


def twin_vout(base, k):
    # Same txids, vouts shifted by 4k (rand_tx vouts are 0..3): distinct outpoints, valid block.
    ins = [dict(i, vout=i['vout'] + 4 * k) for i in base['ins']]
    return {'version': base['version'], 'locktime': base['locktime'], 'ins': ins, 'outs': list(base['outs'])}


def make_block(rng, nbase=6):
    txs = []
    for _ in range(nbase):
        nin, nout = rng.randrange(1, 9), rng.randrange(1, 9)
        base = RT.rand_tx(rng, nin, nout)
        fam = [base, twin_txid(base, rng.randbytes(8)), twin_vout(base, 1), twin_vout(base, 2)]
        for tx in fam:
            txs.append(entry(tx, [RT.rand_path(rng, i, nout) for i in range(nin)]))
    return txs


def outpoints(txs):
    return [(i['txid'], i['vout']) for X in txs for i in X['tx']['ins']]


def jobs_of(txs):
    return [(t, i) for t in range(len(txs)) for i in range(len(txs[t]['parts']))]


def schedule(rng, jobs, T, chunk):
    order = []
    for s in range(0, len(jobs), chunk):
        th = rng.randrange(T)
        order.extend((th, j) for j in jobs[s:s + chunk])
    return order


def new_stats():
    return {'inputs': 0, 'mismatch': 0, 'comp': 0, 'build': 0, 'cross_tx_hits': 0,
            'cross_tx_hits_non_acp': 0, 'cross_tx_saved_comp': 0, 'max_entries': 0,
            'max_nontrivial_states': 0, 'max_cache_bytes': 0}


def run(policy, txs, order, st):
    caches, cur = {}, {}
    for th, (t, i) in order:
        X = txs[t]
        ht = X['paths'][i][0]
        pre, tail = X['parts'][i]
        cov = W10.covered(pre)
        if policy == 'thread_txchange_ht':
            if cur.get(th) != t:
                caches[th], cur[th] = {}, t
            c, key = caches[th], ht
        elif policy == 'thread_tx_ht':
            c, key = caches.setdefault(th, {}), (t, ht)
        else:
            c, key = caches.setdefault(th, {}), cov
        hit = c.get(key)
        if hit is not None:
            e, owner = hit
            if owner != t:
                st['cross_tx_hits'] += 1
                st['cross_tx_hits_non_acp'] += int(not (ht & 0x80))
                st['cross_tx_saved_comp'] += e[1] // 64
        else:
            e, _ = build(pre)
            c[key] = (e, t)
            st['build'] += e[1] // 64
        d, n = digest(e, pre, tail)
        st['inputs'] += 1
        st['mismatch'] += int(d != X['refs'][i])
        st['comp'] += n
        nt = [k for k, v in c.items() if v[0][1] > 0]
        st['max_entries'] = max(st['max_entries'], len(c))
        st['max_nontrivial_states'] = max(st['max_nontrivial_states'], len(nt))
        kb = sum(len(k) for k in nt) if policy == 'thread_cov' else 0
        st['max_cache_bytes'] = max(st['max_cache_bytes'], 32 * len(nt) + kb)


def part_structure(blocks):
    n = bad_len = bad_prev = dup_blocks = 0
    twin_pairs = 0
    for txs in blocks:
        ops = outpoints(txs)
        dup_blocks += int(len(ops) != len(set(ops)))
        seen = {}
        for t, X in enumerate(txs):
            sp = RT.sha(b''.join(RT.ser_outpoint(i) for i in X['tx']['ins']))
            for (ht, p), (pre, tail) in zip(X['paths'], X['parts']):
                if ht & 0x80:
                    continue
                cov = W10.covered(pre)
                n += 1
                bad_len += int(len(cov) != 128)
                bad_prev += int(cov[10:42] != sp)
                outside = cov[:10] + cov[42:]
                owners = seen.setdefault(outside, set())
                twin_pairs += len([o for o in owners if o != t])
                owners.add(t)
    r = {'non_acp_inputs': n, 'covered_len_not_128': bad_len, 'covered_10_42_not_sha_prevouts': bad_prev,
         'blocks_with_repeated_outpoint': dup_blocks, 'cross_tx_pairs_equal_outside_prevouts': twin_pairs}
    check('V1_valid_blocks_no_repeated_outpoint', dup_blocks == 0)
    check('S1_non_acp_cov_128_bytes', n > 0 and bad_len == 0)
    check('S2_cov_bytes_10_42_are_sha_prevouts', bad_prev == 0)
    check('S3_adversarial_twins_present', twin_pairs > 0)
    log('S non-acp %d len!=128 %d prevouts-mismatch %d dup-blocks %d twin pairs %d' % (
        n, bad_len, bad_prev, dup_blocks, twin_pairs))
    return r


def part_schedules(blocks):
    out = {}
    for T in THREADS:
        for ch in CHUNKS:
            cfg = 'T%d_c%d' % (T, ch)
            row = {p: new_stats() for p in POLICIES}
            srng = random.Random('w13-%d-%d' % (T, ch))
            for txs in blocks:
                order = schedule(srng, jobs_of(txs), T, ch)
                for p in POLICIES:
                    run(p, txs, order, row[p])
            out[cfg] = row
            tot = {p: row[p]['comp'] + row[p]['build'] for p in POLICIES}
            log('%s mis %s | cov cross-tx hits %d (non-acp %d, saved %d) | total comp %s | cov max %d B' % (
                cfg, [row[p]['mismatch'] for p in POLICIES], row['thread_cov']['cross_tx_hits'],
                row['thread_cov']['cross_tx_hits_non_acp'], row['thread_cov']['cross_tx_saved_comp'],
                tot, row['thread_cov']['max_cache_bytes']))
    rows = list(out.values())
    check('D1_zero_wrong_digests', all(r[p]['mismatch'] == 0 for r in rows for p in POLICIES))
    check('D2_inputs', rows[0]['thread_cov']['inputs'] > 1000)
    check('X1_no_non_acp_cross_tx_hit', all(r['thread_cov']['cross_tx_hits_non_acp'] == 0 for r in rows))
    check('X2_cross_tx_hits_save_zero', all(r[p]['cross_tx_saved_comp'] == 0 for r in rows for p in POLICIES))
    check('E1_block_cov_equals_tx_keyed_total',
          all(r['thread_cov']['comp'] + r['thread_cov']['build'] == r['thread_tx_ht']['comp'] + r['thread_tx_ht']['build']
              for r in rows))
    check('E2_txchange_never_below_tx_keyed',
          all(r['thread_txchange_ht']['comp'] + r['thread_txchange_ht']['build'] >=
              r['thread_tx_ht']['comp'] + r['thread_tx_ht']['build'] for r in rows))
    check('M1_txchange_le_4_states', all(r['thread_txchange_ht']['max_nontrivial_states'] <= 4 for r in rows))
    summary = {cfg: {p: {k: r[p][k] for k in ('mismatch', 'comp', 'build', 'cross_tx_hits',
                                             'cross_tx_hits_non_acp', 'max_cache_bytes')} for p in POLICIES}
               for cfg, r in out.items()}
    t1 = out['T1_c1']
    return {'inputs_per_schedule': t1['thread_cov']['inputs'],
            'acp_cross_tx_hits_T1': t1['thread_cov']['cross_tx_hits'],
            'cov_cache_max_B_T1': t1['thread_cov']['max_cache_bytes'],
            'txchange_max_states': max(r['thread_txchange_ht']['max_nontrivial_states'] for r in rows),
            'txchange_extra_comp_max': max((r['thread_txchange_ht']['comp'] + r['thread_txchange_ht']['build']) -
                                           (r['thread_tx_ht']['comp'] + r['thread_tx_ht']['build']) for r in rows),
            'per_schedule': summary}


def part_negative(txs):
    src = next(X for X in txs if any(not (ht & 0x80) for ht, _ in X['paths']))
    tx = src['tx']
    ds = {'version': tx['version'], 'locktime': tx['locktime'], 'ins': [dict(i) for i in tx['ins']],
          'outs': [(a + 1, s) for a, s in tx['outs']]}
    bad = list(txs) + [entry(ds, src['paths'])]
    ops = outpoints(bad)
    order = [(0, j) for j in jobs_of(bad)]
    st = {p: new_stats() for p in ('thread_tx_ht', 'thread_cov')}
    for p in st:
        run(p, bad, order, st[p])
    tot = {p: st[p]['comp'] + st[p]['build'] for p in st}
    r = {'repeated_outpoints': len(ops) - len(set(ops)),
         'cov_cross_tx_hits_non_acp': st['thread_cov']['cross_tx_hits_non_acp'],
         'cov_saved_comp': st['thread_cov']['cross_tx_saved_comp'],
         'mismatch': st['thread_cov']['mismatch'] + st['thread_tx_ht']['mismatch'],
         'total_tx_keyed': tot['thread_tx_ht'], 'total_cov': tot['thread_cov']}
    check('N1_double_spend_creates_hits', r['repeated_outpoints'] > 0 and r['cov_cross_tx_hits_non_acp'] > 0)
    check('N2_hits_exact_and_counted', r['mismatch'] == 0 and r['cov_saved_comp'] > 0 and
          tot['thread_tx_ht'] - tot['thread_cov'] == r['cov_saved_comp'])
    log('N %s' % json.dumps(r))
    return r


def part_dense():
    # Computed, not measured: RT-W10X dense block of 444 WU single-input transactions.
    ntx = (4000000 - 320 - 12 - 800) // 444
    r = {'txs_per_block': ntx, 'block_cov_cache_B_one_thread': ntx * (32 + 128),
         'tx_scoped_cache_B': 4 * 32, 'cross_tx_hits_possible_valid_block': 0}
    check('B1_dense_count_matches_rtw10x', ntx == 9006)
    log('B %s' % r)
    return r


def main():
    res = {'gate': 'SIT-BIP-0001 W13', 'targets': ['W9 T2178', 'W10 T2186', 'W11 T2192'],
           'builds_on': ['RT-W10X T2194', 'RT-SPX T2175', 'RT-FSR T2189']}
    res['anchor'] = RT.part_anchor(random.Random(2201))
    check('R0_anchor_clean', (not RT.FAILS) and res['anchor']['mismatches'] == 0)
    rng = random.Random(2198)
    blocks = [make_block(rng) for _ in range(16)]
    res['structure'] = part_structure(blocks)
    res['schedules'] = part_schedules(blocks)
    res['negative'] = part_negative(blocks[0])
    res['dense'] = part_dense()
    check('F_frozen_table', FROZEN == {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105})
    res['frozen_v1_2'] = FROZEN
    s, n, d, st = res['schedules'], res['negative'], res['dense'], res['structure']
    res['rule'] = ('W13 (implementation, 0 consensus bytes): a W10 block-boundary TapSighash state MUST be '
                   'transaction-scoped: per-transaction precomputed data, a per-thread cache cleared when the '
                   'thread moves to another transaction, or keyed by (transaction, hash_type). A verifier MUST NOT '
                   'keep W10 states in a cache that outlives one transaction unless keyed by the full covered bytes, '
                   'and SHOULD NOT do so at all, because in a valid block such a cache gains no hit that saves a '
                   'compression. Block-lived per-thread caches (W9) hold only content-addressed objects: prepared '
                   'PQ keys keyed by the full key bytes, and W11 schedules keyed by the exact 64 final-block bytes.')
    res['findings'] = [
        'W13-F1: in all %d non-ANYONECANPAY inputs, the 128 covered bytes contained sha_prevouts at offsets 10..41; %d cross-transaction pairs of near-twins matched in every other covered byte.' % (
            st['non_acp_inputs'], st['cross_tx_pairs_equal_outside_prevouts']),
        'W13-F2: a block-lived per-thread cache keyed by covered bytes produced 0 non-ANYONECANPAY cross-transaction hits and saved 0 compressions at all 6 schedules; its total equals the (transaction, hash_type) cache exactly. Its %d ANYONECANPAY cross-transaction hits (1 thread) reuse the free tag state.' % s['acp_cross_tx_hits_T1'],
        'W13-F3: the only cross-transaction hit source is a repeated outpoint list. Adding one double spend (an invalid block) gave %d non-ANYONECANPAY hits saving %d compressions, with 0 wrong digests.' % (
            n['cov_cross_tx_hits_non_acp'], n['cov_saved_comp']),
        'W13-F4: a transaction-scoped cache needs at most %d live states (128 B). At 1 thread, the block-lived byte-keyed cache reached %d B on 24-transaction blocks. Scaled to a dense %d-transaction block, that is about %d B for zero hits (computed, not measured).' % (
            s['txchange_max_states'], s['cov_cache_max_B_T1'], d['txs_per_block'], d['block_cov_cache_B_one_thread'])]
    res['scope'] = ('Digest construction and cache scoping with W10 build/covered/w10_digest unmodified and the RT-SPX '
                    'BIP341 builder (Core v27.1 vectors via RT-OTS2b/RT-OTS2c). Thread scheduling is simulated. '
                    'Counts compressions and cache bytes, not time. W11 block-lifetime benefit is not measured here. '
                    'No consensus change; frozen v1.2 table unchanged.')
    res['verdict'] = 'W13_TX_SCOPED_STATE_OPTIMAL' if not FAILS else 'W13_FAIL'
    res['fails'] = FAILS
    res['runtime_s'] = round(time.time() - T0, 2)
    out = {k: v for k, v in res.items() if k != 'schedules'}
    out['schedules'] = {k: v for k, v in s.items() if k != 'per_schedule'}
    print(json.dumps(out, indent=1))
    if FAILS:
        print('FAIL: W13 | %s | failed %s' % (res['verdict'], FAILS))
        sys.exit(1)
    print('PASS: W13 | %s | inputs %d mis 0 | non-acp cross-tx hits 0 | ds hits %d | tx-scope <=%d states | dense block cache %d B' % (
        res['verdict'], s['inputs_per_schedule'], n['cov_cross_tx_hits_non_acp'], s['txchange_max_states'],
        d['block_cov_cache_B_one_thread']))


if __name__ == '__main__':
    main()

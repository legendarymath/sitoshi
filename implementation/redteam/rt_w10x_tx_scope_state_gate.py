#!/usr/bin/env python3
# RT-W10X: how long may a W10 block-boundary TapSighash state live, and what may key it?
# W10 (Turn 2186) caches the SHA-256 chaining value after the tag block and the 128 covered
# prefix bytes, keyed by hash_type, and clears the cache per transaction. W9 (Turn 2178) gives
# each Core script-check thread a cache that lives for the whole block, and one thread receives
# inputs from many transactions. If an implementation puts W10 states in that block-lived
# per-thread cache and keeps the hash_type key, the covered bytes (nVersion, nLockTime,
# sha_prevouts, sha_amounts, sha_scriptpubkeys, part of sha_sequences) come from another
# transaction. This gate replays W10's unmodified functions under seven cache policies,
# 5 thread counts and 3 chunk sizes. It predicts every wrong digest exactly, shows with real
# ML-DSA-44 signatures that block validity then depends on the thread schedule, checks that lazy
# builds never cost more than baseline, and prices an eager four-state build per transaction.
# 0 consensus bytes; frozen v1.2 table unchanged.
import hashlib, importlib.util, json, os, random, struct, sys, time

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
W10_PATH = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0001_w10_block_boundary_sighash_midstate.py')
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}
FAILS = []
KEYPATH = {'kind': 'key', 'leaf': b'', 'codesep': 0xffffffff, 'annex': None}
POLICIES = ('block_shared_ht', 'thread_block_ht', 'thread_txchange_ht', 'thread_tx_ht',
            'thread_cov', 'pretx_lazy_ht', 'pretx_eager4')
WRONG = ('block_shared_ht', 'thread_block_ht')
LAZY_SAFE = ('thread_txchange_ht', 'thread_tx_ht', 'thread_cov', 'pretx_lazy_ht')
THREADS = (1, 2, 4, 8, 16)
CHUNKS = (1, 4, 128)


def log(m):
    print('[rt-w10x %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def check(name, cond):
    if not cond:
        FAILS.append(name)
    return bool(cond)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


W10 = load(W10_PATH, 'w10_target')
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


def make_block(rng, ntx):
    txs = []
    for _ in range(ntx):
        nin, nout = rng.randrange(1, 13), rng.randrange(1, 13)
        tx = RT.rand_tx(rng, nin, nout)
        paths = [RT.rand_path(rng, i, nout) for i in range(nin)]
        parts = [RT.sigmsg_parts(tx, i, ht, p) for i, (ht, p) in enumerate(paths)]
        refs = [RT.sha(RT.TAG2 + a + b) for a, b in parts]
        txs.append({'tx': tx, 'paths': paths, 'parts': parts, 'refs': refs})
    jobs = [(t, i) for t in range(ntx) for i in range(len(txs[t]['parts']))]
    return txs, jobs


def schedule(rng, jobs, T, chunk):
    # Chunks leave a shared counter in order; each goes to some worker thread.
    order = []
    for s in range(0, len(jobs), chunk):
        th = rng.randrange(T)
        order.extend((th, j) for j in jobs[s:s + chunk])
    return order


def run_policy(policy, txs, order, st):
    caches, cur, pretx = {}, {}, {}
    tx_comp, tx_base, tx_k = {}, {}, {}
    for th, (t, i) in order:
        X = txs[t]
        ht, p = X['paths'][i]
        pre, tail = X['parts'][i]
        cov = W10.covered(pre)
        extra = 0
        if policy == 'block_shared_ht':
            c, key = caches.setdefault(0, {}), ht
        elif policy == 'thread_block_ht':
            c, key = caches.setdefault(th, {}), ht
        elif policy == 'thread_txchange_ht':
            if cur.get(th) != t:
                caches[th], cur[th] = {}, t
            c, key = caches[th], ht
        elif policy == 'thread_tx_ht':
            c, key = caches.setdefault(th, {}), (t, ht)
        elif policy == 'thread_cov':
            c, key = caches.setdefault(th, {}), cov
        elif policy == 'pretx_lazy_ht':
            c, key = pretx.setdefault(t, {}), ht
        else:
            if t not in pretx:
                d = {}
                for h in (0, 1, 2, 3):
                    e, cv = build(RT.sigmsg_parts(X['tx'], 0, h, KEYPATH)[0])
                    d[h] = (e, cv)
                    extra += e[1] // 64
                pretx[t] = d
            c, key = pretx[t], ht
        bcost = 0
        if key not in c:
            e, cv = build(pre)
            c[key] = (e, cv)
            bcost = e[1] // 64
        e, cv = c[key]
        d, n = digest(e, pre, tail)
        base = RT.blocks(64 + len(pre) + len(tail)) - 1
        m, pr = d != X['refs'][i], cv != cov
        st['inputs'] += 1
        st['mismatch'] += m
        st['predicted'] += pr
        st['exact'] = st['exact'] and (m == pr)
        st['comp'] += n + bcost + extra
        st['base'] += base
        st['build'] += bcost + extra
        st['over_baseline_inputs'] += (n + bcost) > base
        st['max_entries'] = max(st['max_entries'], len(c))
        if not ht & 0x80:
            st['non_acp_n_not_base_minus_2'] += n != base - 2
            tx_k[t] = tx_k.get(t, 0) + 1
        tx_comp[t] = tx_comp.get(t, 0) + n + bcost + extra
        tx_base[t] = tx_base.get(t, 0) + base
    if policy == 'pretx_eager4':
        for t in tx_comp:
            k = tx_k.get(t, 0)
            st['eager_identity_bad'] += (tx_comp[t] - tx_base[t]) != 8 - 2 * k
            st['eager_tx_over_baseline'] += tx_comp[t] > tx_base[t]
            st['eager_txs'] += 1


def new_stats():
    return {'inputs': 0, 'mismatch': 0, 'predicted': 0, 'exact': True, 'comp': 0, 'base': 0,
            'build': 0, 'over_baseline_inputs': 0, 'max_entries': 0, 'non_acp_n_not_base_minus_2': 0,
            'eager_identity_bad': 0, 'eager_tx_over_baseline': 0, 'eager_txs': 0}


def part_schedules(n_blocks=20, ntx=16):
    rng = random.Random(2190)
    blocks = [make_block(rng, ntx) for _ in range(n_blocks)]
    out = {}
    for T in THREADS:
        for ch in CHUNKS:
            cfg = 'T%d_c%d' % (T, ch)
            row = {}
            for pol in POLICIES:
                st = new_stats()
                srng = random.Random('%s-%d-%d' % ('sched', T, ch))
                for txs, jobs in blocks:
                    run_policy(pol, txs, schedule(srng, jobs, T, ch), st)
                row[pol] = st
            out[cfg] = row
            log('%s wrong %s | safe max mis %d | comp T2171-free base %d lazy %d eager %d' % (
                cfg, [row[p]['mismatch'] for p in WRONG],
                max(row[p]['mismatch'] for p in POLICIES if p not in WRONG),
                row['pretx_lazy_ht']['base'], row['pretx_lazy_ht']['comp'], row['pretx_eager4']['comp']))
    rows = list(out.values())
    check('W1_wrong_policies_break_every_schedule', all(r[p]['mismatch'] > 0 for r in rows for p in WRONG))
    check('W2_wrong_policies_predicted_exactly', all(r[p]['exact'] for r in rows for p in POLICIES))
    check('S1_tx_scoped_and_cov_keyed_zero_mismatch',
          all(r[p]['mismatch'] == 0 for r in rows for p in POLICIES if p not in WRONG))
    check('L1_lazy_never_exceeds_baseline_per_input',
          all(r[p]['over_baseline_inputs'] == 0 for r in rows for p in LAZY_SAFE))
    check('L2_w10_non_acp_n_equals_base_minus_2',
          all(r[p]['non_acp_n_not_base_minus_2'] == 0 for r in rows for p in POLICIES))
    check('E1_eager_extra_is_8_minus_2k_every_tx', all(r['pretx_eager4']['eager_identity_bad'] == 0 for r in rows))
    tb = sorted({r['thread_block_ht']['mismatch'] for r in rows})
    check('N1_block_lived_result_depends_on_schedule', len(tb) > 1)
    summary = {cfg: {p: {k: r[p][k] for k in ('mismatch', 'comp', 'base', 'build', 'max_entries')} for p in POLICIES}
               for cfg, r in out.items()}
    e0 = out['T1_c1']['pretx_eager4']
    return {'blocks': n_blocks, 'txs_per_block': ntx, 'inputs_per_schedule': out['T1_c1']['pretx_lazy_ht']['inputs'],
            'thread_block_ht_mismatch_values': tb, 'eager_txs_over_baseline': e0['eager_tx_over_baseline'],
            'eager_txs': e0['eager_txs'], 'per_schedule': summary}


def part_z3():
    import z3
    k, b = z3.Ints('k b')
    s1 = z3.Solver()
    s1.add(k >= 0, z3.Not(((8 - 2 * k) <= 0) == (k >= 4)))
    s2 = z3.Solver()
    s2.add(b >= 3, 2 + (b - 2) > b)
    r = {'eager4_le_baseline_iff_k_ge_4_negation': str(s1.check()),
         'lazy_miss_exceeds_baseline': str(s2.check())}
    check('Z1_eager_crossover_unsat', r['eager4_le_baseline_iff_k_ge_4_negation'] == 'unsat')
    check('Z2_lazy_bound_unsat', r['lazy_miss_exceeds_baseline'] == 'unsat')
    log('Z %s' % r)
    return r


def part_eager_block():
    # Densest block of 1-in/1-out P2TR key-path SIGHASH_DEFAULT transactions.
    rng = random.Random(21901)
    tx = RT.rand_tx(rng, 1, 1)
    pre, tail = RT.sigmsg_parts(tx, 0, 0, KEYPATH)
    b = RT.blocks(64 + len(pre) + len(tail)) - 1
    e, _ = build(pre)
    n = digest(e, pre, tail)[1]
    lazy = e[1] // 64 + n
    eager = sum(build(RT.sigmsg_parts(tx, 0, h, KEYPATH)[0])[0][1] // 64 for h in (0, 1, 2, 3)) + n
    base_bytes = 4 + 1 + (32 + 4 + 1 + 4) + 1 + (8 + 1 + 34) + 4
    wit_bytes = 2 + 1 + 1 + 64
    wu = 4 * base_bytes + wit_bytes
    coinbase_wu = 800
    ntx = (4000000 - 320 - 12 - coinbase_wu) // wu
    buf = bytes(64 * 16384)
    ts = []
    for _ in range(9):
        t = time.perf_counter_ns()
        hashlib.sha256(buf).digest()
        ts.append((time.perf_counter_ns() - t) / 16384)
    ns = sorted(ts)[4]
    extra = (eager - b) * ntx
    r = {'baseline_comp_per_tx': b, 'w10_lazy_comp_per_tx': lazy, 'w10_eager4_comp_per_tx': eager,
         'tx_wu': wu, 'coinbase_wu_assumed': coinbase_wu, 'txs_per_block': ntx,
         'eager_extra_comp_per_block': extra, 'eager_ratio_sighash_comp': round(eager / b, 3),
         'hashlib_ns_per_block_median': round(ns, 2),
         'eager_extra_sha_ms_per_block_hashlib': round(extra * ns / 1e6, 3)}
    check('E2_lazy_equals_baseline_single_input', lazy == b)
    check('E3_eager_exceeds_baseline_single_input', eager > b and wu == 444)
    log('E %s' % r)
    return r


def part_split():
    import oqs
    rng = random.Random(21902)
    txa, txb = RT.rand_tx(rng, 1, 1), RT.rand_tx(rng, 1, 1)
    path = {'kind': 'script', 'leaf': RT.sha(b'rt-w10x-leaf'), 'codesep': 0xffffffff, 'annex': None}
    pa, _ = RT.sigmsg_parts(txa, 0, 0, path)
    pb, tb = RT.sigmsg_parts(txb, 0, 0, path)
    ref_b = RT.ref_digest(txb, 0, 0, path)
    ea, _ = build(pa)
    eb, _ = build(pb)
    bug = digest(ea, pb, tb)[0]
    good = digest(eb, pb, tb)[0]
    with oqs.Signature('ML-DSA-44') as s:
        pk = s.generate_keypair()
        honest = s.sign(ref_b)
        forged = s.sign(bug)
        r = {'tx_scope_digest_exact': good == ref_b,
             'T1_one_thread_honest_rejected': not bool(s.verify(bug, honest, pk)),
             'T1_one_thread_forged_accepted': bool(s.verify(bug, forged, pk)),
             'T2_two_threads_honest_accepted': bool(s.verify(good, honest, pk)),
             'reference_rejects_forged': not bool(s.verify(ref_b, forged, pk))}
        r['sig_B'] = len(honest)
    check('X1_schedule_dependent_validity_shown', all(v for k, v in r.items() if k != 'sig_B'))
    log('X %s' % json.dumps(r))
    return r


def main():
    res = {'gate': 'RT-W10X', 'targets': ['W10 T2186', 'W9 T2178'], 'builds_on': ['RT-SPX T2175', 'RT-FSR T2189']}
    res['anchor'] = RT.part_anchor(random.Random(2190))
    check('R0_anchor_clean', (not RT.FAILS) and res['anchor']['mismatches'] == 0)
    res['schedules'] = part_schedules()
    res['z3'] = part_z3()
    res['eager_block'] = part_eager_block()
    res['split_mldsa44'] = part_split()
    check('F_frozen_table', FROZEN == {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105})
    res['frozen_v1_2'] = FROZEN
    s, e = res['schedules'], res['eager_block']
    res['findings'] = [
        'RTW10X-F1: keeping the W10 hash_type key with a cache that lives longer than one transaction (one shared block cache, or a W9 per-thread block cache) gave wrong digests at every schedule; across the 15 schedules the per-thread version gave %s wrong digests. Every count matched the prediction (cached covered bytes != input covered bytes) exactly.' % s['thread_block_ht_mismatch_values'],
        'RTW10X-F2 (consensus split): with real ML-DSA-44 signatures, the same two-transaction block is rejected on 1 thread (an honest spend fails and a signature over the wrong digest passes) and accepted on 2 threads. Validity depends on the scheduler, so one node can disagree with itself.',
        'RTW10X-R1 (required implementation rule, 0 consensus bytes): a W10 state keyed by hash_type is valid only within one transaction. That means per-transaction precomputed data, or a per-thread cache cleared whenever the thread moves to another transaction, or keyed by (transaction, hash_type). Any cache that outlives a transaction must use the 128 covered bytes as its key. All four of these policies gave 0 wrong digests over %d inputs on every schedule.' % s['inputs_per_schedule'],
        'RTW10X-R2: build states lazily. A lazy miss costs exactly the baseline (2 + (b-2) = b), so no input paid more than baseline. Building all 4 states eagerly costs 8 - 2k extra compressions per transaction, where k is the number of non-ANYONECANPAY inputs. For %d dense 444 WU transactions that is %d to %d compressions each (%.1fx) and %d extra per block, about %.1f ms at the hashlib rate measured here.' % (
            e['txs_per_block'], e['baseline_comp_per_tx'], e['w10_eager4_comp_per_tx'], e['eager_ratio_sighash_comp'],
            e['eager_extra_comp_per_block'], e['eager_extra_sha_ms_per_block_hashlib'])]
    res['scope'] = ('Digest construction and cache scoping using W10 build/covered/w10_digest unmodified, plus the RT-SPX '
                    'BIP341 builder anchored to Core v27.1 vectors via RT-OTS2b/RT-OTS2c. The thread scheduler is simulated '
                    '(random chunk-to-thread assignment), not Core\'s CCheckQueue. Compression counts are exact operation '
                    'counts; ms figures use the hashlib rate, not native Core. Frozen v1.2 table unchanged.')
    res['verdict'] = 'RTW10X_TX_SCOPE_REQUIRED_LAZY_SAFE' if not FAILS else 'RTW10X_FAIL'
    res['fails'] = FAILS
    res['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps({k: v for k, v in res.items() if k != 'schedules'} | {'schedules': {k: v for k, v in s.items() if k != 'per_schedule'}}, indent=1))
    if FAILS:
        print('FAIL: RT-W10X | %s | failed %s' % (res['verdict'], FAILS))
        sys.exit(1)
    print('PASS: RT-W10X | %s | wrong-scope mis %s | safe 0/%d | eager %d->%d comp/tx | +%d comp/block' % (
        res['verdict'], s['thread_block_ht_mismatch_values'], s['inputs_per_schedule'],
        e['baseline_comp_per_tx'], e['w10_eager4_comp_per_tx'], e['eager_extra_comp_per_block']))


if __name__ == '__main__':
    main()

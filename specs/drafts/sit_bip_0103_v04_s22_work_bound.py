#!/usr/bin/env python3
'''SIT-BIP-0103 v0.4: bounded S22 parent work for the frozen R8 signer (no rule change).

Red-Team Turn 494 found that S22 has no work limit, and Turn 490 measured that the R8 reference code
re-hashes and re-parses a shared parent once per funding input: 64 inputs from one parent cost 7.8x
more than 64 separate parents (3,253,281 vs 418,431 ns).

Red-Team Turn 498 noted that R8's parser (R5.parse5) already refuses any transaction with 253 or
more inputs or outputs, or a script of 253 or more bytes, as 'short record'. One funding transaction
therefore names at most 252 parents, and a parseable parent body has a fixed maximum size
(252 inputs, 252 outputs of 252-byte scripts; recomputed below). The work that remains unbounded
comes from many roots (many funding transactions in one enroll) and from bodies that are hashed
before they fail to parse.

R8 stays frozen. Every S22 outcome is a refusal raised before the signer changes state, and an added
refusal can only remove allowances. This file pins a work profile that a v0.4 signer may apply and
that v0.5 can adopt as clause S23:
  W1  before hashing anything, refuse 'parent work limit' if the funding bodies named by the roots
      exceed 4,000,000 bytes;
  W2  refuse 'parent work limit' if the root funding transactions name more than 1,024 distinct
      parent txids (the same 1,024 bound S19 uses for review depth);
  W3  before hashing any parent, refuse 'parent work limit' if funding bodies plus referenced parent
      bodies exceed 4,000,000 bytes (bodies the host sends that no input references are ignored);
  W4  hash and parse each distinct parent body once.
A funding body that fails its txid or parse check is skipped by W2 and refused by the unchanged S22
loop in R8's order.

Checks:
  A  R8 source and the Turn 490 freeze source are unchanged;
  B  the bounded device reproduces R8's 17-outcome corpus digest and the nine F1-F9 outcomes;
  C  Turn 477 restore attack in none/replay/seed modes and all 720 enroll/approve orders stay at 10,280 sat;
  D  600 random funding layouts: bounded S22 and R8 S22 return the same outcome in every case;
  E  a P=1 mutant flips exactly F4 and F6 (two distinct parents), not F5 (two inputs, one parent);
  F  parser cap, boundaries and costs: 1,024 parents across five roots pass and 1,025 refuse;
     Red-Team's 2,437-parent layout (ten roots) and 1,024 x 100,000-byte bodies refuse before any
     parent is hashed; the largest set of maximum-size parseable parents under 4,000,000 bytes
     passes and one more refuses; shared-parent fan-in at 64/128/252 inputs.

Usage: no arguments runs the full gate. '--diff-shard K' runs 2,000 differential cases with seed
0x50220000 + K and exits non-zero on any mismatch (for external fuzz shards).

Scope: host liboqs ML-DSA-44 keys, synthetic stripped transactions, Python device model. No bitcoind, no hardware.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import random
import statistics
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
FREEZE_PATH = HERE / 'sit_bip_0103_v04_r8_freeze.py'
FREEZE_TURN490_SHA = '79cf01e6310ab4c9fccf5ad88c401d8c9c267a86bd6ae86d033841678311fab1'
MAX_PARENTS = 1024
MAX_BODY_BYTES = 4_000_000
PARSE_MAX = 252
LIMIT = 'parent work limit'
DIFF_SEED = 0x50220000


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


FZ = _load('sit_bip_0103_v04_r8_freeze_for_s22_work', FREEZE_PATH)
R8, R6, R5, R3, S = FZ.R8, FZ.R6, FZ.R5, FZ.R3, FZ.S
Refused, CAP = FZ.Refused, FZ.CAP
stx, txid, pt, salt = FZ.stx, FZ.txid, FZ.pt, FZ.salt
Device8, EXT, TREE = FZ.Device8, FZ.EXT, FZ.TREE


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def work_precheck(roots, funding, funding_parents, max_parents, max_bytes):
    '''W1-W3. Reads lengths before hashing; hashes at most max_bytes of funding bodies, no parents.'''
    fids = []
    for t, _ in roots:
        t = bytes(t)
        if t in funding and t not in fids:
            fids.append(t)
    fbytes = sum(len(funding[t]) for t in fids)
    if fbytes > max_bytes:
        raise Refused(LIMIT)
    refs, seen = [], set()
    for t in fids:
        raw = funding[t]
        if R3.sha256d(raw) != t:
            continue
        try:
            ftx = R5.parse5(raw)
        except Refused:
            continue
        for i in ftx.ins:
            if i[0] not in seen:
                seen.add(i[0])
                refs.append(i[0])
                if len(refs) > max_parents:
                    raise Refused(LIMIT)
    pbytes = sum(len(funding_parents[r]) for r in refs if r in funding_parents)
    if fbytes + pbytes > max_bytes:
        raise Refused(LIMIT)
    return {'funding_bytes': fbytes, 'distinct_parents': len(refs), 'parent_bytes': pbytes}


class Device8W(Device8):
    '''Frozen R8 device with the W1-W4 work profile in front of an outcome-equivalent S22 loop.'''
    max_parents = MAX_PARENTS
    max_bytes = MAX_BODY_BYTES

    def _s22(self, roots, funding, funding_parents, change):
        roots = [(bytes(t), int(v)) for t, v in roots]
        work_precheck(roots, funding, funding_parents, self.max_parents, self.max_bytes)
        d = R8.derivable(self.kh, self.trees)
        cache = {}

        def parent(t):
            if t not in cache:
                praw = funding_parents.get(t)
                if praw is None:
                    cache[t] = 'missing funding parent'
                elif R3.sha256d(praw) != t:
                    cache[t] = 'parent txid'
                else:
                    try:
                        cache[t] = R5.parse5(praw)
                    except Refused as e:
                        cache[t] = str(e)
            return cache[t]

        for t, v in roots:
            raw = funding.get(t)
            if raw is None or R3.sha256d(raw) != t:
                raise Refused('genesis not in funding transaction')
            ftx = R5.parse5(raw)
            if v >= len(ftx.outs):
                raise Refused('genesis not in funding transaction')
            if R5.h(ftx.outs[v][1]) not in d:
                raise Refused('root not derivable')
            for i in ftx.ins:
                p = parent(i[0])
                if isinstance(p, str):
                    raise Refused(p)
                if i[1] >= len(p.outs):
                    raise Refused('missing output')
                if R5.h(p.outs[i[1]][1]) in d:
                    raise Refused('self-funded deposit')
        for s in change:
            if R5.h(bytes(s)) not in d:
                raise Refused('change not derivable')


class TightP1(Device8W):
    max_parents = 1


def outcome(fn):
    r = R8.run(fn)
    return 'pass' if r is None else r


def med_ns(fn, reps):
    fn()
    ts = []
    for _ in range(reps):
        t0 = time.perf_counter_ns()
        fn()
        ts.append(time.perf_counter_ns() - t0)
    return int(statistics.median(ts))


def differential(signer, pk, n, seed):
    kh = S.tagged('key', pk)
    ref, wdev = Device8(signer=signer, pk=pk), Device8W(signer=signer, pk=pk)
    foreign = S.script(kh, salt(R8.FOREIGN, 7))

    def sc(ix):
        return S.script(kh, salt(TREE, ix))

    rng = random.Random(seed)
    counts, mismatches = {}, []
    for case in range(n):
        parents = []
        for j in range(rng.randint(1, 4)):
            outs = []
            for _ in range(rng.randint(1, 3)):
                r = rng.random()
                if r < 0.55:
                    spk = EXT
                elif r < 0.75:
                    spk = sc(rng.randrange(900, 1000))
                elif r < 0.9:
                    spk = sc(1024 + rng.randrange(600))
                else:
                    spk = foreign
                outs.append((1_000, spk))
            tag = b'S22W diff %d %d %d' % (seed, case, j)
            parents.append(stx([hashlib.sha256(tag).digest() + bytes(4)], outs))
        pool = []
        for j, p in enumerate(parents):
            extra = 1 if rng.random() < 0.1 else 0
            pool.extend((j, k) for k in range(len(p.outputs) + extra))
        picks = rng.sample(pool, rng.randint(1, min(4, len(pool))))
        points = [pt(parents[j], k) if k < len(parents[j].outputs)
                  else txid(parents[j]) + k.to_bytes(4, 'little') for j, k in picks]
        r = rng.random()
        root_spk = sc(rng.randrange(900, 1000)) if r < 0.8 else (sc(1024) if r < 0.9 else foreign)
        f = stx(points, [(500, root_spk), (400, EXT)])
        v = 2 if rng.random() < 0.05 else 0
        r = rng.random()
        if r < 0.04:
            funding = {}
        elif r < 0.08:
            funding = {txid(f): parents[0].stripped()}
        else:
            funding = {txid(f): f.stripped()}
        used = sorted({j for j, _ in picks})
        bodies = {txid(parents[j]): parents[j].stripped() for j in used}
        victim = txid(parents[rng.choice(used)])
        r = rng.random()
        if r < 0.12:
            del bodies[victim]
        elif r < 0.2:
            bodies[victim] = FZ.outside(b'S22W relabel %d %d' % (seed, case)).stripped()
        r = rng.random()
        change = {sc(990)} if r < 0.84 else ({sc(1030)} if r < 0.92 else {foreign})
        args = ([(txid(f), v)], funding, bodies, change)
        a = outcome(lambda: ref._s22(*args))
        b = outcome(lambda: wdev._s22(*args))
        if a != b:
            mismatches.append({'case': case, 'r8': a, 'bounded': b})
        counts[b] = counts.get(b, 0) + 1
    return {'cases': n, 'seed': seed, 'mismatch_count': len(mismatches), 'mismatches': mismatches[:5],
            'outcomes': dict(sorted(counts.items()))}


def fan_in(signer, pk):
    kh = S.tagged('key', pk)
    ref, wdev = Device8(signer=signer, pk=pk), Device8W(signer=signer, pk=pk)
    root_spk = S.script(kh, salt(TREE, 975))
    chg = {S.script(kh, salt(TREE, 990))}
    rows = []
    for n, reps in ((64, 7), (128, 5), (PARSE_MAX, 5)):
        q = stx([pt(FZ.outside(b's22w-fan-%d' % n, 1_000 * n + 1_000), 0)], [(1_000, EXT)] * n)
        f = stx([pt(q, k) for k in range(n)], [(500 * n, root_spk)])
        args = ([(txid(f), 0)], {txid(f): f.stripped()}, {txid(q): q.stripped()}, chg)
        o_ref = outcome(lambda: ref._s22(*args))
        o_w = outcome(lambda: wdev._s22(*args))
        assert o_ref == o_w == 'pass', (n, o_ref, o_w)
        r_ns = med_ns(lambda: ref._s22(*args), reps)
        w_ns = med_ns(lambda: wdev._s22(*args), reps)
        rows.append({'inputs_from_one_parent': n, 'parent_body_bytes': len(q.stripped()),
                     'r8_reference_median_ns': r_ns, 'bounded_median_ns': w_ns,
                     'r8_over_bounded': round(r_ns / max(w_ns, 1), 2)})
    return rows


def big_parent(tag):
    '''Largest body parse5 accepts: 252 inputs, 252 outputs of 252-byte non-wallet scripts.'''
    pts = [hashlib.sha256(b'S22W big %s in %d' % (tag, k)).digest() + bytes(4) for k in range(PARSE_MAX)]
    spk = (hashlib.sha256(b'S22W big spk ' + tag).digest() * 8)[:PARSE_MAX]
    return stx(pts, [(1_000, spk)] * PARSE_MAX)


def multi_root(points, per, root_spk):
    fs = []
    for j in range(0, len(points), per):
        chunk = points[j:j + per]
        assert len(chunk) <= PARSE_MAX, len(chunk)
        fs.append(stx(chunk, [(1_000 * len(chunk), root_spk)]))
    return [(txid(f), 0) for f in fs], {txid(f): f.stripped() for f in fs}


def boundaries(signer, pk):
    kh = S.tagged('key', pk)
    ref, wdev = Device8(signer=signer, pk=pk), Device8W(signer=signer, pk=pk)
    root_spk = S.script(kh, salt(TREE, 976))
    chg = {S.script(kh, salt(TREE, 991))}
    out = {}

    big0 = big_parent(b'cap')
    max_body = len(big0.stripped())
    view = R5.parse5(big0.stripped())
    assert len(view.ins) == PARSE_MAX and len(view.outs) == PARSE_MAX
    over_in = stx([bytes(36)] * (PARSE_MAX + 1), [(1_000, EXT)])
    over_out = stx([bytes(36)], [(1_000, EXT)] * (PARSE_MAX + 1))
    o_in = R8.run(lambda: R5.parse5(over_in.stripped()))
    o_out = R8.run(lambda: R5.parse5(over_out.stripped()))
    assert o_in == o_out == 'refused: short record', (o_in, o_out)
    out['parser_cap'] = {'max_inputs': PARSE_MAX, 'max_outputs': PARSE_MAX,
                         'max_parseable_body_bytes': max_body,
                         '253_inputs': o_in, '253_outputs': o_out}

    ps = [FZ.outside(b's22w-count-%d' % k, 2_000) for k in range(MAX_PARENTS + 1)]
    bodies = {txid(p): p.stripped() for p in ps}
    for n in (MAX_PARENTS, MAX_PARENTS + 1):
        roots, funding = multi_root([pt(p, 0) for p in ps[:n]], 205, root_spk)
        args = (roots, funding, bodies, chg)
        out['count_%d' % n] = {'roots': len(roots),
                               'bounded': outcome(lambda: wdev._s22(*args)),
                               'r8': outcome(lambda: ref._s22(*args))}
    assert out['count_1024']['bounded'] == out['count_1024']['r8'] == 'pass', out['count_1024']
    assert out['count_1025']['bounded'] == 'refused: ' + LIMIT, out['count_1025']
    assert out['count_1025']['r8'] == 'pass', out['count_1025']

    fake = [hashlib.sha256(b's22w-rt-%d' % k).digest() for k in range(2437)]
    f1 = stx([t + bytes(4) for t in fake], [(1_000, root_spk)])
    args = ([(txid(f1), 0)], {txid(f1): f1.stripped()}, {}, chg)
    o_w, o_r = outcome(lambda: wdev._s22(*args)), outcome(lambda: ref._s22(*args))
    assert o_w == o_r == 'refused: short record', (o_w, o_r)
    out['redteam_2437_single_tx'] = {'bounded': o_w, 'r8': o_r, 'funding_body_bytes': len(f1.stripped())}

    roots, funding = multi_root([t + bytes(4) for t in fake], 244, root_spk)
    args = (roots, funding, {}, chg)
    o_w, o_r = outcome(lambda: wdev._s22(*args)), outcome(lambda: ref._s22(*args))
    assert o_w == 'refused: ' + LIMIT, o_w
    assert o_r == 'refused: missing funding parent', o_r
    out['redteam_2437_parents_ten_roots'] = {
        'roots': len(roots), 'bounded': o_w, 'r8': o_r,
        'funding_body_bytes': sum(len(v) for v in funding.values()),
        'r8_parent_bytes_if_all_max_size': 2437 * max_body,
        'bounded_refusal_median_ns': med_ns(lambda: outcome(lambda: wdev._s22(*args)), 5)}

    blob = bytes(100_000)
    roots, funding = multi_root([t + bytes(4) for t in fake[:MAX_PARENTS]], 205, root_spk)
    parents = {t: blob for t in fake[:MAX_PARENTS]}
    args = (roots, funding, parents, chg)
    o_w, o_r = outcome(lambda: wdev._s22(*args)), outcome(lambda: ref._s22(*args))
    assert o_w == 'refused: ' + LIMIT, o_w
    assert o_r == 'refused: parent txid', o_r
    out['redteam_1024_x_100000_bytes'] = {
        'roots': len(roots), 'bounded': o_w, 'r8': o_r,
        'referenced_body_bytes': sum(len(v) for v in funding.values()) + MAX_PARENTS * 100_000,
        'bounded_refusal_median_ns': med_ns(lambda: outcome(lambda: wdev._s22(*args)), 5)}

    def fund_len(n):
        return len(stx([bytes(36)] * n, [(1_000, root_spk)]).stripped())

    n_fit = max(n for n in range(1, PARSE_MAX + 1) if fund_len(n) + n * max_body <= MAX_BODY_BYTES)
    assert n_fit < PARSE_MAX, n_fit
    bigs = [big_parent(b'set-%d' % j) for j in range(n_fit + 1)]
    assert all(len(p.stripped()) == max_body for p in bigs)
    pb = {txid(p): p.stripped() for p in bigs}

    f_fit = stx([pt(p, 0) for p in bigs[:n_fit]], [(1_000, root_spk)])
    total_fit = len(f_fit.stripped()) + n_fit * max_body
    assert total_fit <= MAX_BODY_BYTES, total_fit
    args = ([(txid(f_fit), 0)], {txid(f_fit): f_fit.stripped()}, pb, chg)
    o_w, o_r = outcome(lambda: wdev._s22(*args)), outcome(lambda: ref._s22(*args))
    assert o_w == o_r == 'pass', (o_w, o_r)
    out['max_size_parents_fit'] = {'parents': n_fit, 'bounded': o_w, 'r8': o_r,
                                   'total_body_bytes': total_fit,
                                   'bounded_median_ns': med_ns(lambda: wdev._s22(*args), 3),
                                   'r8_median_ns': med_ns(lambda: ref._s22(*args), 3)}

    f_over = stx([pt(p, 0) for p in bigs], [(1_000, root_spk)])
    total_over = len(f_over.stripped()) + (n_fit + 1) * max_body
    assert total_over > MAX_BODY_BYTES, total_over
    args = ([(txid(f_over), 0)], {txid(f_over): f_over.stripped()}, pb, chg)
    o_w, o_r = outcome(lambda: wdev._s22(*args)), outcome(lambda: ref._s22(*args))
    assert o_w == 'refused: ' + LIMIT, o_w
    assert o_r == 'pass', o_r
    out['max_size_parents_one_over'] = {'parents': n_fit + 1, 'bounded': o_w, 'r8': o_r,
                                        'total_body_bytes': total_over,
                                        'bounded_refusal_median_ns': med_ns(lambda: outcome(lambda: wdev._s22(*args)), 3)}
    return out


def diff_shard(k):
    signer, pk = R6.keypair()
    res = differential(signer, pk, 2_000, DIFF_SEED + k)
    print(json.dumps(res, indent=1, sort_keys=True, default=str))
    if res['mismatch_count']:
        print('FAIL S22 work-bound differential shard %d: %d mismatches' % (k, res['mismatch_count']))
        sys.exit(1)
    print('PASS S22 work-bound differential shard %d: %d cases, 0 mismatches' % (k, res['cases']))


def main():
    if len(sys.argv) == 3 and sys.argv[1] == '--diff-shard':
        diff_shard(int(sys.argv[2]))
        return

    fz_src = sha(FREEZE_PATH)
    assert fz_src == FREEZE_TURN490_SHA, ('freeze source changed since Turn 490', fz_src)
    r8_src = sha(FZ.R8_PATH)
    assert r8_src == FZ.R8_TURN485_SHA, ('R8 source changed since Turn 485', r8_src)
    signer, pk = R6.keypair()
    secret = signer.export_secret_key()

    corpus = R8.vectors(Device8W, signer, pk, secret)
    assert set(corpus) == set(R8.EXPECTED), sorted(set(corpus) ^ set(R8.EXPECTED))
    bad = {k: (corpus.get(k), v) for k, v in R8.EXPECTED.items() if corpus.get(k) != v}
    assert not bad, bad
    corpus_digest = hashlib.sha256(FZ.canon(corpus).encode()).hexdigest()
    assert corpus_digest == FZ.R8_CORPUS_SHA, corpus_digest

    fvec = FZ.funding_vectors(Device8W, signer, pk)
    assert fvec == FZ.F, {k: (fvec.get(k), v) for k, v in FZ.F.items() if fvec.get(k) != v}

    restore = {m: R8.run_chain(Device8W, 32, m, signer, pk, secret) for m in ('none', 'replay', 'seed')}
    for m, res in restore.items():
        assert res['realizable_fee_sat'] == CAP, (m, res)
    perm = R8.exhaustive(Device8W, signer, pk)
    assert perm['orders'] == 720 and perm['max_realizable_sat'] == CAP, perm

    diff = differential(signer, pk, 600, DIFF_SEED)
    assert diff['mismatch_count'] == 0, diff

    tight = FZ.funding_vectors(TightP1, signer, pk)
    flipped = sorted(k for k in FZ.F if tight[k] != fvec[k])
    want = sorted(k for k in FZ.F if k.startswith('F4.') or k.startswith('F6.'))
    assert flipped == want, (flipped, want)
    assert all(tight[k] == 'refused: ' + LIMIT for k in flipped), {k: tight[k] for k in flipped}

    fan = fan_in(signer, pk)
    bounds = boundaries(signer, pk)

    result = {
        'schema': 'sitoshi/sit-bip-0103-v04-s22-work-bound/2',
        'frozen_revision': 'R8', 'rule_change': False, 'cap_sat': CAP,
        'freeze_source_sha256': fz_src, 'r8_source_sha256': r8_src,
        'r8_corpus_sha256': corpus_digest, 'r8_corpus_vectors': len(corpus),
        'funding_input_vectors': fvec,
        'restore_attack_realizable_sat': {m: r['realizable_fee_sat'] for m, r in restore.items()},
        'exhaustive_orders': perm,
        'differential': diff,
        'p1_mutant_flips': {k: tight[k] for k in flipped},
        'work_profile': {'W1_W3_max_body_bytes': MAX_BODY_BYTES, 'W2_max_distinct_parents': MAX_PARENTS,
                         'W4': 'each distinct parent hashed and parsed once',
                         'refusal': LIMIT},
        'fan_in': fan,
        'boundaries': bounds,
        'proposed_clause': 'S23 (v0.5): W1-W4 as above; signer-local refusal, no consensus change',
        'scope': 'Host liboqs ML-DSA-44 keys; synthetic stripped transactions; Python device model. No bitcoind, no hardware.',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=str))
    f252 = [r for r in fan if r['inputs_from_one_parent'] == PARSE_MAX][0]
    print('PASS SIT-BIP-0103 v0.4 S22 work bound on frozen R8: corpus %s (%d), F1-F9 unchanged, '
          'restore none/replay/seed %d/%d/%d sat, 720 orders max %d sat, differential 600/0 mismatches, '
          'P=1 flips %d; 1,024 parents pass / 1,025 refuse; max parseable body %d bytes, %d fit / %d refuse; '
          '252-input fan-in R8/bounded %d/%d ns'
          % (corpus_digest[:16], len(corpus), restore['none']['realizable_fee_sat'],
             restore['replay']['realizable_fee_sat'], restore['seed']['realizable_fee_sat'],
             perm['max_realizable_sat'], len(flipped), bounds['parser_cap']['max_parseable_body_bytes'],
             bounds['max_size_parents_fit']['parents'], bounds['max_size_parents_one_over']['parents'],
             f252['r8_reference_median_ns'], f252['bounded_median_ns']))


if __name__ == '__main__':
    main()

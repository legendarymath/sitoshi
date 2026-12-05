#!/usr/bin/env python3
'''SIT-BIP-0103 R9.1 (v0.5): S23-c cross-map body identity, and the single v0.5 Architect gate.

Red-Team Turn 638: R9's body table is keyed by (map, txid). When a funding transaction also funds
another root's funding transaction (exchange batches chained through change), the same bytes sit
in the funding map and in the parent map. R9 charges them twice in W3, so it refuses honest chains
above ~2,000,000 distinct bytes that frozen R8 enrolls, and it hashes them once per map.

R9.1 adds one clause, S23-c. Turn 638's Table9C compares the two copies on every parent lookup.
S22 looks up a funding transaction's parents once per root, so 1,023 roots sharing one chained
parent compare it about 1,000 times. R9.1 decides identity at most once per txid per enroll, so
compared bytes stay below the W1 funding bytes (<= 4,000,000).

Gate: R9, R9-freeze and R5.7-g4 sources pinned; R8 17-outcome corpus and F1-F9 on R9.1; restore
modes and 720 orders; the 9 frozen R9 layouts give R9's outcome, pin, sealed state and hashed
bytes; chained layouts at the R9 and R9.1 cutoffs; a 1,024-root fan-out over one chained parent;
three mutants (no aliasing, no identity cache, alias by txid alone); a 300-enroll R9 differential
and 300 chained enrolls against R8 on fresh seeds; the unchanged R5.7-g4 gate as a subprocess.
Scope: host liboqs ML-DSA-44 keys, synthetic stripped transactions, Python device model.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import random
import subprocess
import sys
import tempfile
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
R9_PATH = HERE / 'sit_bip_0103_r9_s23_enroll_meter.py'
R9_FREEZE_PATH = HERE / 'sit_bip_0103_v05_r9_freeze.py'
G4_PATH = HERE / 'sit_bip_0102_r57_g4_display_freeze.py'
PINS = {
    R9_PATH.name: 'ba1bcd0651a6ec6bbf04aa72e53be9bcd4e35d18adc4c407229aff464afaf567',
    R9_FREEZE_PATH.name: 'a93701486113886febd7173c986c1e2d0eb8bb8e1773cf00d325a1dbaec49205',
    G4_PATH.name: '1482a4e7af1b8d3d143acbf8d8415ff5f6cd72d4c56fffb1187a137ccb605278',
}
G4_REQUIRED = ('W_est 3204 WU', 'boundary quote 321205 / g4 322001 / Core 322001 sat',
               'g4 unsat 96 readback unsat 96', 'g4 below Core 0')
DIFF_SEED = 0x50230638
CHAIN_SEED = 0x0103C91A


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R9 = _load('sit_bip_0103_r9_for_r91', R9_PATH)
FZ, R8, R6, R5, S = R9.FZ, R9.R8, R9.R6, R9.R5, R9.S
Refused, CAP, LIMIT, MAXB = R9.Refused, R9.CAP, R9.LIMIT, R9.MAX_BODY_BYTES
stx, txid, pt, salt, TREE = R9.stx, R9.txid, R9.pt, R9.salt, R9.TREE
Device8, Device9 = R9.Device8, R9.Device9
E = 'enrolled'
LIM = 'refused: ' + LIMIT


class AliasTable(R9.BodyTable):
    '''R9 body table plus S23-c: a parent copy byte-identical to a root-referenced funding body shares its entry.'''

    def __init__(self, funding, parents, fset, mode):
        super().__init__(funding, parents)
        self.fset, self.mode = fset, mode
        self.alias = {}
        self.compared = 0
        self.shared_lookups = 0

    def _same(self, a, b):
        if len(a) != len(b):
            return False
        self.compared += len(a)
        return a == b

    def aliased(self, t):
        if t not in self.fset:
            return False
        if self.mode == 'txid_only':
            return True
        if self.mode != 'no_cache' and t in self.alias:
            return self.alias[t]
        raw, fb = self.maps['p'].get(t), self.maps['f'].get(t)
        r = raw is not None and fb is not None and self._same(raw, fb)
        self.alias[t] = r
        return r

    def get(self, m, t):
        if m == 'p' and self.aliased(t):
            self.shared_lookups += 1
            return R9.BodyTable.get(self, 'f', t)
        return R9.BodyTable.get(self, m, t)


class Device91(Device9):
    '''Frozen R9 device with S23-c (R9.1).'''
    table_mode = 's23c'

    def enroll(self, roots, funding, funding_parents, change, cap=CAP, rule=R5.RULE_ID):
        self.last_table = None
        roots = list(roots)
        if len(roots) > self.root_limit:
            raise Refused('root limit')
        if len(frozenset(change)) > self.change_limit:
            raise Refused('change limit')
        fids, seen = [], set()
        for t, _ in roots:
            t = bytes(t)
            if t in funding and t not in seen:
                seen.add(t)
                fids.append(t)
        fset = frozenset() if self.table_mode == 'off' else frozenset(fids)
        tb = AliasTable(funding, funding_parents, fset, self.table_mode)
        self.last_table = tb
        self._w123c(tb, fids, funding, funding_parents)
        self._s22_once(tb, roots, change)
        return self._r5_once(tb, roots, change, cap, rule)

    def _w123c(self, tb, fids, funding, parents):
        fbytes = sum(len(funding[t]) for t in fids)
        if fbytes > self.max_bytes:
            raise Refused(LIMIT)
        refs, seen = [], set()
        for t in fids:
            e = tb.get('f', t)
            if isinstance(e, R9.Fail):
                continue
            for i in e.ins:
                if i[0] not in seen:
                    seen.add(i[0])
                    refs.append(i[0])
                    if len(refs) > self.max_parents:
                        raise Refused(LIMIT)
        pbytes = sum(len(parents[r]) for r in refs if r in parents and not tb.aliased(r))
        if fbytes + pbytes > self.max_bytes:
            raise Refused(LIMIT)


class Device91Off(Device91):
    table_mode = 'off'


class Device91NoCache(Device91):
    table_mode = 'no_cache'


class Device91TxidOnly(Device91):
    table_mode = 'txid_only'


def run(cls, signer, pk, args):
    dev = cls(signer=signer, pk=pk)
    t0 = time.perf_counter_ns()
    with R9.meter() as m:
        out, dg, sd = R9.attempt(dev, args)
    ns = time.perf_counter_ns() - t0
    r = {'outcome': out, 'pin': dg, 'sealed': sd, 'hashed_bytes': m[0], 'ns': ns}
    tb = getattr(dev, 'last_table', None)
    if tb is not None:
        r['distinct_body_bytes'] = tb.distinct_bytes
        r['compared_bytes'] = getattr(tb, 'compared', 0)
    return r


def same_result(a, b):
    return (a['outcome'], a['pin'], a['sealed']) == (b['outcome'], b['pin'], b['sealed'])


FROZEN_EXPECT = {
    'honest_1024_roots': E, 'roots_1025': 'refused: root limit', 'duplicate_root_x1024': 'refused: root enrolled',
    'parents_1024': E, 'parents_1025': LIM, 'max_size_parents_fit': E, 'max_size_parents_one_over': LIM,
    'change_255': E, 'change_256': 'refused: change limit'}


def frozen_layouts(signer, pk, sc):
    cases = {
        'honest_1024_roots': R9.honest(sc, 1024, b'r91a'),
        'roots_1025': R9.honest(sc, 1025, b'r91b'),
        'duplicate_root_x1024': R9.duplicate(sc, 1024),
        'parents_1024': R9.parent_count(sc, 1024),
        'parents_1025': R9.parent_count(sc, 1025),
        'max_size_parents_fit': R9.max_size(sc, 0)[1],
        'max_size_parents_one_over': R9.max_size(sc, 1)[1],
        'change_255': R9.change_count(sc, 255),
        'change_256': R9.change_count(sc, 256)}
    out = {}
    for name, args in cases.items():
        a = run(Device9, signer, pk, args)
        b = run(Device91, signer, pk, args)
        assert a['outcome'] == FROZEN_EXPECT[name], (name, a['outcome'])
        assert same_result(a, b), (name, a['outcome'], b['outcome'])
        assert a['hashed_bytes'] == b['hashed_bytes'], (name, a['hashed_bytes'], b['hashed_bytes'])
        assert b.get('compared_bytes', 0) == 0, (name, b.get('compared_bytes'))
        out[name] = {'outcome': b['outcome'], 'hashed_bytes': b['hashed_bytes']}
    return out


def fill_spk(tag, j):
    return (hashlib.sha256(b'R9.1 fill %s %d' % (tag, j)).digest() * 8)[:252]


def chain(sc, k, fill, tag, link=-1):
    e = FZ.outside(b'r91-chain-' + tag)
    prev, fs = pt(e, 0), []
    for j in range(k):
        spk = fill_spk(tag, j)
        f = stx([prev], [(1_000, sc(100 + j)), (50_000, spk)] + [(546, spk)] * fill)
        fs.append(f)
        prev = pt(f, 0 if j == link else 1)
    return e, fs


def chain_args(sc, e, fs):
    roots = [(txid(f), 0) for f in fs]
    funding = {txid(f): f.stripped() for f in fs}
    parents = {txid(e): e.stripped()}
    for f in fs[:-1]:
        parents[txid(f)] = f.stripped()
    return roots, funding, parents, {sc(990)}


def chained_layouts(signer, pk, sc):
    _, probe = chain(sc, 1, 250, b'probe')
    s = len(probe[0].stripped())
    kmax = MAXB // s + 2
    e, fs = chain(sc, kmax, 250, b'cut')
    eb = len(e.stripped())
    assert all(len(f.stripped()) == s for f in fs)
    k_r9 = max(k for k in range(1, kmax + 1) if (2 * k - 1) * s + eb <= MAXB)
    k_c = max(k for k in range(1, kmax + 1) if k * s + eb <= MAXB)
    assert 8 <= k_r9 < k_c < kmax, (k_r9, k_c, kmax)
    classes = (('r8', Device8), ('r9', Device9), ('r91', Device91), ('r91_off', Device91Off))
    rows = {}
    for k in (k_r9, k_r9 + 1, k_c, k_c + 1):
        args = chain_args(sc, e, fs[:k])
        r = {lab: run(cls, signer, pk, args) for lab, cls in classes}
        o = {lab: v['outcome'] for lab, v in r.items()}
        dist = k * s + eb
        assert o['r8'] == E, (k, o)
        assert same_result(r['r9'], r['r91_off']), (k, o)
        if k <= k_r9:
            assert o['r9'] == E and same_result(r['r8'], r['r9']) and same_result(r['r8'], r['r91']), (k, o)
            assert r['r9']['hashed_bytes'] > 2 * dist, (k, r['r9']['hashed_bytes'], dist)
        elif k <= k_c:
            assert o['r9'] == LIM and same_result(r['r8'], r['r91']), (k, o)
        else:
            assert o['r9'] == LIM and o['r91'] == LIM, (k, o)
        if o['r91'] == E:
            assert r['r91']['distinct_body_bytes'] == dist, (k, r['r91']['distinct_body_bytes'], dist)
            assert r['r91']['hashed_bytes'] <= 2 * dist, (k, r['r91']['hashed_bytes'], dist)
            assert r['r91']['compared_bytes'] == (k - 1) * s, (k, r['r91']['compared_bytes'])
        rows['chain_%d' % k] = {
            'funding_txs': k, 'distinct_body_bytes': dist, 'outcomes': o,
            'hashed_over_distinct': {lab: round(v['hashed_bytes'] / dist, 3) for lab, v in r.items()},
            'r91_compared_bytes': r['r91'].get('compared_bytes')}
    return {'funding_body_bytes': s, 'outside_parent_bytes': eb, 'k_r9_max': k_r9, 'k_r91_max': k_c,
            'r9_refuses_from_distinct_bytes': (k_r9 + 1) * s + eb,
            'r91_accepts_up_to_distinct_bytes': k_c * s + eb, 'rows': rows}


def fanout(signer, pk, sc):
    e = FZ.outside(b'r91-fanout')
    spk = fill_spk(b'fan', 0)
    f0 = stx([pt(e, 0)], [(1_000, sc(400)), (50_000, spk)] + [(546, spk)] * 250)
    f1s, idx = [], 0
    for j, cnt in enumerate((205, 205, 205, 205, 203)):
        f1s.append(stx([pt(f0, 2 + j)], [(1_000, sc(100 + (idx + q) % 800)) for q in range(cnt)]))
        idx += cnt
    roots = [(txid(f0), 0)] + [(txid(f), q) for f in f1s for q in range(len(f.outputs))]
    assert len(roots) == 1024
    funding = {txid(f): f.stripped() for f in [f0] + f1s}
    parents = {txid(e): e.stripped(), txid(f0): f0.stripped()}
    args = (roots, funding, parents, {sc(990)})
    classes = (('r8', Device8), ('r9', Device9), ('r91', Device91), ('r91_no_cache', Device91NoCache))
    r = {lab: run(cls, signer, pk, args) for lab, cls in classes}
    n0 = len(f0.stripped())
    for lab in r:
        assert r[lab]['outcome'] == E and same_result(r['r8'], r[lab]), (lab, r[lab]['outcome'])
    assert r['r91']['compared_bytes'] == n0, (r['r91']['compared_bytes'], n0)
    assert r['r91_no_cache']['compared_bytes'] >= 1000 * n0, (r['r91_no_cache']['compared_bytes'], n0)
    assert r['r91']['hashed_bytes'] <= 2 * r['r91']['distinct_body_bytes'] <= 2 * MAXB, r['r91']
    assert r['r91_no_cache']['hashed_bytes'] == r['r91']['hashed_bytes']
    assert r['r9']['hashed_bytes'] >= r['r91']['hashed_bytes'] + n0, (r['r9']['hashed_bytes'], r['r91']['hashed_bytes'])
    return {'roots': len(roots), 'chained_parent_bytes': n0,
            'compared_bytes': {'r91': r['r91']['compared_bytes'], 'r91_no_cache': r['r91_no_cache']['compared_bytes']},
            'hashed_bytes': {lab: v['hashed_bytes'] for lab, v in r.items()},
            'ns': {lab: v['ns'] for lab, v in r.items()}}


def identity_mutants(signer, pk, sc):
    e, fs = chain(sc, 2, 4, b'idm')
    roots, funding, parents, change = chain_args(sc, e, fs)
    t0 = txid(fs[0])
    p1 = dict(parents)
    del p1[t0]
    p2 = dict(parents)
    p2[t0] = FZ.outside(b'r91-idm-other').stripped()
    p3 = dict(parents)
    p3[t0] = parents[t0] + bytes(1)
    variants = {'parent_missing': p1, 'parent_other': p2, 'parent_trailing': p3}
    out, flips = {}, 0
    classes = (('r8', Device8), ('r91', Device91), ('txid_only', Device91TxidOnly))
    for name, pmap in variants.items():
        args = (roots, funding, pmap, change)
        r = {lab: run(cls, signer, pk, args) for lab, cls in classes}
        assert r['r8']['outcome'].startswith('refused'), (name, r['r8']['outcome'])
        assert same_result(r['r8'], r['r91']), (name, r['r8']['outcome'], r['r91']['outcome'])
        assert r['txid_only']['outcome'] == E, (name, r['txid_only']['outcome'])
        flips += 1
        out[name] = {lab: v['outcome'] for lab, v in r.items()}
    return out, flips


def chain_differential(signer, pk, sc, n, seed):
    rng = random.Random(seed)
    other = FZ.outside(b'r91-diff-other').stripped()
    mism, r9_mism, viol, shared = [], 0, 0, 0
    outcomes, tags_seen = {}, {}
    classes = (('r8', Device8), ('r9', Device9), ('r91', Device91))
    for c in range(n):
        k = rng.randint(1, 6)
        link = rng.randrange(k) if (k > 1 and rng.random() < 0.08) else -1
        e, fs = chain(sc, k, rng.randint(0, 4), b'd%d-%d' % (seed, c), link)
        roots, funding, parents, change = chain_args(sc, e, fs)
        tags = ['root_link'] if link >= 0 else []
        for j in range(k - 1):
            t = txid(fs[j])
            x = rng.random()
            if x < 0.06:
                del parents[t]
                tags.append('parent_missing')
            elif x < 0.12:
                parents[t] = other
                tags.append('parent_other')
            elif x < 0.18:
                funding[t] = other
                tags.append('funding_other')
            elif x < 0.23:
                parents[t] = funding[t] + bytes(1)
                tags.append('parent_trailing')
            elif x < 0.27:
                funding[t] = funding[t] + bytes(1)
                tags.append('funding_trailing')
        if rng.random() < 0.06:
            roots.append(roots[rng.randrange(len(roots))])
            tags.append('dup_root')
        rng.shuffle(roots)
        if rng.random() < 0.06:
            change = {sc(1030)}
            tags.append('foreign_change')
        devs = [(lab, cls(signer=signer, pk=pk)) for lab, cls in classes]
        if rng.random() < 0.15:
            pa = ([(txid(fs[0]), 0)], {txid(fs[0]): fs[0].stripped()}, {txid(e): e.stripped()}, {sc(990)})
            pres = [R9.attempt(dv, pa) for _, dv in devs]
            assert len(set(pres)) == 1, (c, pres)
            tags.append('prior_root0')
        args = (roots, funding, parents, change)
        res = {}
        for lab, dv in devs:
            with R9.meter() as m:
                res[lab] = R9.attempt(dv, args)
            if lab == 'r91':
                tb = dv.last_table
                if tb is not None:
                    shared += tb.shared_lookups
                    fb = sum(len(funding[t]) for t in tb.fset)
                    if m[0] > 2 * tb.distinct_bytes or tb.distinct_bytes > MAXB or tb.compared > fb:
                        viol += 1
        if res['r91'] != res['r8']:
            mism.append({'case': c, 'tags': tags, 'outcomes': {lab: v[0] for lab, v in res.items()}})
        if res['r9'] != res['r8']:
            r9_mism += 1
        o = res['r91'][0]
        outcomes[o] = outcomes.get(o, 0) + 1
        for tg in tags:
            tags_seen[tg] = tags_seen.get(tg, 0) + 1
    return {'cases': n, 'seed': seed, 'r91_vs_r8_mismatches': len(mism), 'examples': mism[:3],
            'r9_vs_r8_mismatches': r9_mism, 'r91_bound_violations': viol, 'r91_shared_lookups': shared,
            'mutations': dict(sorted(tags_seen.items())), 'outcomes': dict(sorted(outcomes.items()))}


RULE_TEXT = {
    'S23-c': ('Amends S23-T and W3. Let F be the set of funding txids that roots name and the funding map carries. '
              'When the enroll references a parent txid t in F and the parent-map body for t is byte-identical to the '
              'funding-map body for t, the device resolves that parent from the funding entry: no second hash, parse or '
              'W3 charge. The identity test runs at most once per t per enroll, so compared bytes never exceed the W1 '
              'funding bytes (<= 4,000,000). A missing, different or padded parent copy is handled exactly as in R9, '
              'so every R8 refusal reason is kept.'),
    'unchanged': 'L1, L2, W1, W2, the S22 and R5 passes, refusal order, the R8 corpus, and R8 as the adopted v0.4 rule.',
    'accounting': 'hashed bytes <= 2 x distinct body bytes <= 8,000,000, now including chained cohorts',
}


def main():
    t_start = time.time()
    srcs = {name: sha(HERE / name) for name in PINS}
    for name, want in PINS.items():
        assert srcs[name] == want, ('source changed', name, srcs[name])
    g4_out, g4_err = tempfile.TemporaryFile(mode='w+'), tempfile.TemporaryFile(mode='w+')
    g4 = subprocess.Popen([sys.executable, str(G4_PATH)], cwd=str(ROOT), stdout=g4_out, stderr=g4_err, text=True)
    try:
        signer, pk = R6.keypair()
        secret = signer.export_secret_key()
        kh = S.tagged('key', pk)

        def sc(ix):
            return S.script(kh, salt(TREE, ix))

        corpus = R8.vectors(Device91, signer, pk, secret)
        bad = {k: (corpus.get(k), v) for k, v in R8.EXPECTED.items() if corpus.get(k) != v}
        assert set(corpus) == set(R8.EXPECTED) and not bad, bad
        corpus_digest = hashlib.sha256(FZ.canon(corpus).encode()).hexdigest()
        assert corpus_digest == FZ.R8_CORPUS_SHA, corpus_digest
        fvec = FZ.funding_vectors(Device91, signer, pk)
        assert fvec == FZ.F, fvec
        restore = {m: R8.run_chain(Device91, 32, m, signer, pk, secret)['realizable_fee_sat'] for m in ('none', 'replay', 'seed')}
        assert all(v == CAP for v in restore.values()), restore
        perm = R8.exhaustive(Device91, signer, pk)
        assert perm['orders'] == 720 and perm['max_realizable_sat'] == CAP, perm
        frozen = frozen_layouts(signer, pk, sc)
        chained = chained_layouts(signer, pk, sc)
        fan = fanout(signer, pk, sc)
        ident, flips = identity_mutants(signer, pk, sc)
        cdiff = chain_differential(signer, pk, sc, 300, CHAIN_SEED)
        assert cdiff['r91_vs_r8_mismatches'] == 0 and cdiff['r91_bound_violations'] == 0, cdiff
        assert cdiff['r91_shared_lookups'] > 0 and E in cdiff['outcomes'] and len(cdiff['outcomes']) >= 4, cdiff
        saved = R9.CLASSES
        R9.CLASSES = (('r8', Device8), ('r8w', R9.Device8W), ('r9', Device91))
        try:
            rdiff = R9.differential(signer, pk, 300, DIFF_SEED)
        finally:
            R9.CLASSES = saved
        assert rdiff['mismatch_count'] == 0 and rdiff['r9_bound_violations'] == 0, rdiff
        rc = g4.wait(timeout=600)
    except BaseException:
        g4.kill()
        raise
    g4_out.seek(0)
    g4_err.seek(0)
    g4_pass = [ln for ln in g4_out.read().splitlines() if ln.startswith('PASS ')]
    assert rc == 0 and g4_pass, (rc, g4_err.read()[-2000:])
    missing = [req for req in G4_REQUIRED if req not in g4_pass[-1]]
    assert not missing, (missing, g4_pass[-1])

    receipt = {
        'schema': 'sitoshi/sit-bip-0103-r91-s23c-v05-gate/1',
        'revision': 'R9.1 = frozen R9 + S23-c (v0.5 signer rule); R8 remains the adopted v0.4 rule',
        'closes': 'Red-Team Turn 638: R9 charges and hashes chained funding bodies once per map',
        'improves_on_turn638': 'Table9C compared the two copies on every parent lookup; R9.1 caches the identity decision per txid',
        'sources': srcs, 'rule_text': RULE_TEXT,
        'r8_corpus_sha256': corpus_digest, 'r8_corpus_vectors': len(corpus), 'funding_vectors': fvec,
        'restore_realizable_sat': restore, 'exhaustive_orders': perm['orders'],
        'frozen_r9_layouts': frozen, 'chained_layouts': chained, 'fanout_1024_roots': fan,
        'identity_mutants': ident, 'chain_differential': cdiff,
        'r9_differential_with_r91': {k: rdiff[k] for k in ('cases', 'seed', 'mismatch_count', 'r9_bound_violations', 'outcomes')},
        'g4_gate': {'rc': rc, 'pass_line': g4_pass[-1], 'required': list(G4_REQUIRED)},
        'deferred_v0_6': 'S24: per-body weight 3*stripped + total <= 4,000,000 WU and no all-empty witness section (Red-Team Turn 630)',
        'reopen_condition': ('an enroll on which R9.1 and frozen R8 disagree outside L1/L2/W1-W3, hashed bytes above '
                             '2 x distinct body bytes, or compared bytes above the funding bytes'),
        'timebox': ('single-turn amendment; if this gate fails, v0.5 ships frozen R9 with its 2,000,000-byte chained '
                    'guarantee (Turn 638 Z3) and S23-c moves to v0.6'),
        'scope': 'Host liboqs ML-DSA-44 keys; synthetic stripped transactions; Python device model. No bitcoind, no hardware.',
        'verify_cmd': 'python3 specs/drafts/sit_bip_0103_v05_r91_s23c_gate.py',
        'source_sha256': sha(__file__),
        'wall_seconds': round(time.time() - t_start, 1),
    }
    print(json.dumps(receipt, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0103 R9.1 S23-c: corpus %s (%d) and F1-F9; 9 frozen R9 layouts identical; chain body %d B: '
          'R9 refuses %d bodies (%d B), R9.1 enrolls up to %d (%d B) with R8 pin; fan-out %d roots compared %d B vs %d B '
          'without identity cache; txid-only mutant flips %d/3; diffs %d chained + %d R9 enrolls 0 mismatches; '
          'g4 gate green; %.1fs'
          % (corpus_digest[:16], len(corpus), chained['funding_body_bytes'], chained['k_r9_max'] + 1,
             chained['r9_refuses_from_distinct_bytes'], chained['k_r91_max'], chained['r91_accepts_up_to_distinct_bytes'],
             fan['roots'], fan['compared_bytes']['r91'], fan['compared_bytes']['r91_no_cache'], flips,
             cdiff['cases'], rdiff['cases'], receipt['wall_seconds']))


if __name__ == '__main__':
    main()

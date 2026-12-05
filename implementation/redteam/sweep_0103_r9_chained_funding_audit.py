#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0103 R9 retry 3 (Turn 628): chained funding bodies.

Turn 628's body table is keyed by (map, txid). When one funding transaction also funds the
funding transaction of another root (an exchange batch whose change pays the next batch), the
same bytes sit in the funding map and in the parent map. R9 then (a) charges them twice in W3,
so the 4,000,000-byte limit refuses honest chained cohorts once distinct bytes pass ~2,000,000,
and (b) hashes them once per map, contradicting 'each body hashed and parsed at most once'.

Counter-design S23-c: a parent txid that is also a root-referenced funding txid, with a
byte-identical body, resolves to the funding entry and is charged once in W3. Byte identity
preserves every R8 outcome: identical bytes give identical txid and parse results.

Checks: Turn 609 closure on R9 (honest 1,024 roots, duplicate roots); chained layouts at the R9
and S23-c cutoffs on R8, R8W, R9 and S23-c; 400 random chained enrolls with parent and funding
mutations, root-spending links, duplicate roots, foreign change and prior enrollments; Turn
628's 600-enroll differential rerun with S23-c in R9's slot; R8 corpus and F1-F9 on S23-c; Z3.
Scope: Python device model, synthetic stripped transactions, host liboqs ML-DSA-44 keys.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import random
import sys
import warnings
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
R9_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0103_r9_s23_enroll_meter.py'
R9_TURN628_SHA = 'ba1bcd0651a6ec6bbf04aa72e53be9bcd4e35d18adc4c407229aff464afaf567'
CHAIN_SEED = 0x0103C4A1


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R9 = _load('sit_bip_0103_r9_for_redteam_chain', R9_PATH)
FZ, R8, R6, R5, S = R9.FZ, R9.R8, R9.R6, R9.R5, R9.S
Refused, CAP, LIMIT, MAXB = R9.Refused, R9.CAP, R9.LIMIT, R9.MAX_BODY_BYTES
stx, txid, pt, salt, TREE = R9.stx, R9.txid, R9.pt, R9.salt, R9.TREE
Device8, Device8W, Device9 = R9.Device8, R9.Device8W, R9.Device9
LIM = 'refused: ' + LIMIT
E = 'enrolled'


class Table9C(R9.BodyTable):
    '''R9 body table; a byte-identical parent copy of a root-referenced funding body shares its entry.'''

    def __init__(self, funding, parents, fset):
        super().__init__(funding, parents)
        self.fset = fset
        self.shared = 0

    def get(self, m, t):
        if m == 'p' and t in self.fset:
            raw = self.maps['p'].get(t)
            if raw is not None and raw == self.maps['f'].get(t):
                self.shared += 1
                return R9.BodyTable.get(self, 'f', t)
        return R9.BodyTable.get(self, m, t)


class Device9C(Device9):
    '''R9 plus S23-c: byte-identical funding and parent bodies share one entry and one W3 charge.'''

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
        tb = Table9C(funding, funding_parents, frozenset(fids))
        self.last_table = tb
        self._w123c(tb, fids, funding, funding_parents)
        self._s22_once(tb, roots, change)
        return self._r5_once(tb, roots, change, cap, rule)

    def _w123c(self, tb, fids, funding, funding_parents):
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
        pbytes = 0
        for r in refs:
            raw = funding_parents.get(r)
            if raw is None or (r in tb.fset and raw == funding.get(r)):
                continue
            pbytes += len(raw)
        if fbytes + pbytes > self.max_bytes:
            raise Refused(LIMIT)


CLASSES = (('r8', Device8), ('r8w', Device8W), ('r9', Device9), ('r9c', Device9C))


def fill_spk(tag, j):
    return (hashlib.sha256(b'RT 0103 chain fill %s %d' % (tag, j)).digest() * 8)[:252]


def chain(sc, k, fill, tag, root_link=-1):
    '''F_0 spends an outside output; F_{j+1} spends F_j:1 (non-wallet change), or F_j:0 at root_link.'''
    e = FZ.outside(b'rt-0103-chain-' + tag)
    prev = pt(e, 0)
    fs = []
    for j in range(k):
        spk = fill_spk(tag, j)
        outs = [(1_000, sc(100 + j)), (50_000, spk)] + [(546, spk)] * fill
        f = stx([prev], outs)
        fs.append(f)
        prev = pt(f, 0 if j == root_link else 1)
    return e, fs


def chain_args(sc, e, fs):
    roots = [(txid(f), 0) for f in fs]
    funding = {txid(f): f.stripped() for f in fs}
    parents = {txid(e): e.stripped()}
    for f in fs[:-1]:
        parents[txid(f)] = f.stripped()
    return roots, funding, parents, {sc(990)}


def unique_bytes(funding, parents):
    seen = {}
    for t, b in list(funding.items()) + list(parents.items()):
        seen[(t, b)] = len(b)
    return sum(seen.values())


def run_row(signer, pk, args, classes=CLASSES):
    row = {}
    for label, cls in classes:
        dev = cls(signer=signer, pk=pk)
        with R9.meter() as m:
            out, dg, sd = R9.attempt(dev, args)
        r = {'outcome': out, 'pin': dg, 'sealed': sd, 'hashed_bytes': m[0]}
        tb = getattr(dev, 'last_table', None)
        if tb is not None:
            r['table_body_bytes'] = tb.distinct_bytes
        row[label] = r
    return row


def turn609_closure(signer, pk, sc):
    h = run_row(signer, pk, R9.honest(sc, 1024, b'rt609'))
    for lab in ('r8', 'r9', 'r9c'):
        assert h[lab]['outcome'] == E, (lab, h[lab]['outcome'])
    assert h['r8']['pin'] == h['r9']['pin'] == h['r9c']['pin']
    assert h['r9']['hashed_bytes'] <= 2 * h['r9']['table_body_bytes'] <= 2 * MAXB
    assert h['r9']['hashed_bytes'] < h['r8']['hashed_bytes']
    d = run_row(signer, pk, R9.duplicate(sc, 1024))
    for lab in ('r8', 'r9', 'r9c'):
        assert d[lab]['outcome'] == 'refused: root enrolled', (lab, d[lab]['outcome'])
    assert d['r9']['hashed_bytes'] < d['r8']['hashed_bytes']
    return {'honest_1024_roots': {lab: {'outcome': h[lab]['outcome'], 'hashed_bytes': h[lab]['hashed_bytes']} for lab in h},
            'duplicate_root_x1024': {lab: {'outcome': d[lab]['outcome'], 'hashed_bytes': d[lab]['hashed_bytes']} for lab in d},
            'verdict': 'Turn 609 blocker closed on R9: honest 1,024 roots enroll with R8 pin; duplicate roots refused after one body read'}


def chained_layouts(signer, pk, sc):
    _, probe = chain(sc, 1, 250, b'probe')
    s = len(probe[0].stripped())
    kmax = MAXB // s + 2
    e, fs = chain(sc, kmax, 250, b'cut')
    ebytes = len(e.stripped())
    assert all(len(f.stripped()) == s for f in fs)

    def r9_count(k):
        return k * s + ebytes + (k - 1) * s

    def distinct(k):
        return k * s + ebytes

    k_r9 = max(k for k in range(1, kmax + 1) if r9_count(k) <= MAXB and k * s <= MAXB)
    k_c = max(k for k in range(1, kmax + 1) if distinct(k) <= MAXB)
    assert 8 <= k_r9 < k_c < kmax, (k_r9, k_c, kmax)
    rows = {}
    for k in sorted({8, k_r9, k_r9 + 1, k_c, k_c + 1}):
        args = chain_args(sc, e, fs[:k])
        row = run_row(signer, pk, args)
        u = unique_bytes(args[1], args[2])
        assert u == distinct(k), (k, u, distinct(k))
        o = {lab: row[lab]['outcome'] for lab in row}
        assert o['r8'] == E, (k, o)
        if k <= k_r9:
            assert o['r9'] == o['r9c'] == E, (k, o)
            assert row['r8']['pin'] == row['r9']['pin'] == row['r9c']['pin'], k
            assert row['r8']['sealed'] == row['r9']['sealed'] == row['r9c']['sealed'], k
        elif k <= k_c:
            assert o['r9'] == LIM and o['r9c'] == E, (k, o)
            assert row['r8']['pin'] == row['r9c']['pin'], k
            assert row['r8']['sealed'] == row['r9c']['sealed'], k
        else:
            assert o['r9'] == LIM and o['r9c'] == LIM, (k, o)
        if o['r9'] == E and k >= 2:
            assert row['r9']['hashed_bytes'] > 2 * u, (k, row['r9']['hashed_bytes'], u)
        if o['r9c'] == E:
            assert row['r9c']['hashed_bytes'] <= 2 * u, (k, row['r9c']['hashed_bytes'], u)
        rows['chain_%d' % k] = {
            'funding_txs': k, 'distinct_body_bytes': u, 'r9_w3_charge': r9_count(k),
            'outcomes': o, 'hashed_bytes': {lab: row[lab]['hashed_bytes'] for lab in row},
            'hashed_over_distinct': {lab: round(row[lab]['hashed_bytes'] / u, 3) for lab in row},
            'r9_table_body_bytes': row['r9'].get('table_body_bytes'),
            'r9c_table_body_bytes': row['r9c'].get('table_body_bytes')}
    return {'funding_body_bytes': s, 'outside_parent_bytes': ebytes, 'k_r9_max': k_r9, 'k_s23c_max': k_c,
            'r9_refuses_from_distinct_bytes': distinct(k_r9 + 1),
            's23c_accepts_up_to_distinct_bytes': distinct(k_c), 'rows': rows}


def chain_differential(signer, pk, sc, n, seed):
    rng = random.Random(seed)
    other = FZ.outside(b'rt-0103-chain-other').stripped()
    outcomes, tags_seen = {}, {}
    c_mism, r9_mism, w_mism = [], [], []
    viol, shared_total = 0, 0
    for c in range(n):
        k = rng.randint(1, 6)
        link = rng.randrange(k) if (k > 1 and rng.random() < 0.08) else -1
        e, fs = chain(sc, k, rng.randint(0, 4), b'd%d-%d' % (seed, c), link)
        roots, funding, parents, change = chain_args(sc, e, fs)
        tags = ['root_link'] if link >= 0 else []
        for j in range(k - 1):
            t = txid(fs[j])
            r = rng.random()
            if r < 0.06:
                del parents[t]
                tags.append('parent_missing')
            elif r < 0.12:
                parents[t] = other
                tags.append('parent_other')
            elif r < 0.18:
                funding[t] = other
                tags.append('funding_other')
            elif r < 0.23:
                parents[t] = funding[t] + bytes(1)
                tags.append('parent_trailing')
            elif r < 0.27:
                funding[t] = funding[t] + bytes(1)
                tags.append('funding_trailing')
        if rng.random() < 0.06:
            roots.append(roots[rng.randrange(len(roots))])
            tags.append('dup_root')
        rng.shuffle(roots)
        if rng.random() < 0.06:
            change = {sc(1030)}
            tags.append('foreign_change')
        devs = [(lab, cls(signer=signer, pk=pk)) for lab, cls in CLASSES]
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
            if lab == 'r9c':
                tb = dv.last_table
                d = tb.distinct_bytes if tb else 0
                shared_total += tb.shared if tb else 0
                if m[0] > 2 * d or d > MAXB:
                    viol += 1
        brief = {lab: v[0] for lab, v in res.items()}
        if res['r9c'] != res['r8']:
            c_mism.append({'case': c, 'tags': tags, 'outcomes': brief})
        if res['r9'] != res['r8']:
            r9_mism.append({'case': c, 'tags': tags, 'outcomes': brief})
        if res['r8w'] != res['r8']:
            w_mism.append({'case': c, 'tags': tags, 'outcomes': brief})
        o = res['r9c'][0]
        outcomes[o] = outcomes.get(o, 0) + 1
        for tg in tags:
            tags_seen[tg] = tags_seen.get(tg, 0) + 1
    return {'cases': n, 'seed': seed, 's23c_vs_r8_mismatches': len(c_mism), 's23c_examples': c_mism[:3],
            'r9_vs_r8_mismatches': len(r9_mism), 'r9_examples': r9_mism[:3],
            'r8w_vs_r8_mismatches': len(w_mism), 'r8w_examples': w_mism[:3],
            's23c_bound_violations': viol, 's23c_shared_lookups': shared_total,
            'mutations': dict(sorted(tags_seen.items())), 'outcomes': dict(sorted(outcomes.items()))}


def z3_lemmas(s, ebytes, smax):
    out = []

    def run(name, expected, cons):
        so = z3.Solver()
        so.add(*cons)
        r = str(so.check())
        assert r == expected, (name, r)
        out.append({'name': name, 'expected': expected, 'result': r})

    k = z3.Int('k')
    run('R9 W3 refuses a chain of measured bodies whose distinct bytes fit 4,000,000', 'sat',
        [k >= 2, k <= 1024, k * s + ebytes <= MAXB, (2 * k - 1) * s + ebytes > MAXB])
    run('S23-c refuses a chain of measured bodies whose distinct bytes fit 4,000,000', 'unsat',
        [k >= 1, k <= 1024, k * s + ebytes <= MAXB, k * s + ebytes > MAXB])
    K, SS, EE, P = z3.Ints('K SS EE P')
    gen = [K >= 1, K <= 1024, SS >= 1, SS <= smax, EE >= 1, EE <= smax, P == K * SS]
    run('R9 W3 charge exceeds 2x distinct bytes for some chain', 'unsat',
        gen + [2 * P - SS + EE > 2 * (P + EE)])
    run('R9 W3 refuses some chain with distinct bytes <= 2,000,000', 'unsat',
        gen + [P + EE <= 2_000_000, 2 * P - SS + EE > MAXB])
    s2 = z3.Int('s2')
    run('R9 W3 refuses a 1,024-body chain with distinct bytes <= 2,010,000', 'sat',
        [s2 >= 60, s2 <= smax, 1024 * s2 + 60 <= 2_010_000, 2047 * s2 + 60 > MAXB])
    best = None
    for kk in range(2, 1025):
        ss = (MAXB - ebytes) // (2 * kk - 1) + 1
        if ss > smax:
            continue
        cand = (kk * ss + ebytes, kk, ss)
        if best is None or cand < best:
            best = cand
    return out, {'min_distinct_bytes_refused_by_r9': best[0], 'at_funding_txs': best[1], 'at_body_bytes': best[2]}


def main():
    r9_src = hashlib.sha256(R9_PATH.read_bytes()).hexdigest()
    signer, pk = R6.keypair()
    secret = signer.export_secret_key()
    kh = S.tagged('key', pk)

    def sc(ix):
        return S.script(kh, salt(TREE, ix))

    corpus = R8.vectors(Device9C, signer, pk, secret)
    bad = {k2: (corpus.get(k2), v) for k2, v in R8.EXPECTED.items() if corpus.get(k2) != v}
    assert set(corpus) == set(R8.EXPECTED) and not bad, bad
    corpus_digest = hashlib.sha256(FZ.canon(corpus).encode()).hexdigest()
    assert corpus_digest == FZ.R8_CORPUS_SHA, corpus_digest
    fvec = FZ.funding_vectors(Device9C, signer, pk)
    assert fvec == FZ.F, fvec

    closure = turn609_closure(signer, pk, sc)
    lay = chained_layouts(signer, pk, sc)
    cdiff = chain_differential(signer, pk, sc, 400, CHAIN_SEED)
    assert cdiff['s23c_vs_r8_mismatches'] == 0, cdiff
    assert cdiff['s23c_bound_violations'] == 0, cdiff
    assert cdiff['s23c_shared_lookups'] > 0, cdiff
    assert E in cdiff['outcomes'] and len(cdiff['outcomes']) >= 5, cdiff['outcomes']

    saved = R9.CLASSES
    R9.CLASSES = (('r8', Device8), ('r8w', Device8W), ('r9', Device9C))
    try:
        rdiff = R9.differential(signer, pk, 600, R9.DIFF_SEED)
    finally:
        R9.CLASSES = saved
    assert rdiff['mismatch_count'] == 0 and rdiff['r9_bound_violations'] == 0, rdiff

    smax = len(R9.SW.big_parent(b'rt-smax').stripped())
    lemmas, frontier = z3_lemmas(lay['funding_body_bytes'], lay['outside_parent_bytes'], smax)
    rows = lay['rows']
    cut = rows['chain_%d' % (lay['k_r9_max'] + 1)]
    top = rows['chain_%d' % lay['k_r9_max']]
    receipt = {
        'schema': 'sitoshi/redteam-0103-r9-chained-funding/1',
        'target': 'SIT-BIP-0103 R9 retry 3 (Turn 628) S23 enroll meter',
        'r9_source_sha256': r9_src, 'r9_matches_turn628_run': r9_src == R9_TURN628_SHA,
        's23c_r8_corpus_sha256': corpus_digest, 's23c_funding_vectors': fvec,
        'turn609_closure': closure,
        'chained_layouts': lay,
        'chain_differential': cdiff,
        'turn628_differential_with_s23c': {k2: rdiff[k2] for k2 in ('cases', 'mismatch_count', 'r9_bound_violations', 'outcomes')},
        'z3': lemmas, 'r9_refusal_frontier': frontier,
        'required_rule': ('S23-c: when a parent txid equals a root-referenced funding txid and the parent body is byte-identical '
                          'to the funding body, resolve the parent from the funding entry (no second hash or parse) and charge '
                          'it once in W3. Otherwise keep R9 unchanged. Hashed bytes then stay <= 2 x distinct body bytes <= 8,000,000 '
                          'for every layout, including chained cohorts. R9 claims each body is hashed at most once; that claim '
                          'holds only after this rule.'),
        'verdict': ('R9 closes Turn 609 but charges chained funding bodies twice: it refuses a %d-body chain of %d distinct bytes '
                    'that R8 accepts, and hashed %.2fx distinct bytes on a %d-body chain. S23-c accepts up to %d distinct bytes '
                    'and matched R8 on %d chained + %d Turn 628 enrolls.') % (
                        cut['funding_txs'], cut['distinct_body_bytes'], top['hashed_over_distinct']['r9'], top['funding_txs'],
                        lay['s23c_accepts_up_to_distinct_bytes'], cdiff['cases'], rdiff['cases']),
        'scope': 'Python device model of R9 and S23-c over frozen R8 code; synthetic stripped transactions; no bitcoind, no hardware.',
        'v0_4': 'unaffected: R8 frozen',
        'veto_status': {'v0_4_open_blockers': [],
                        'closed': ['SIT-BIP-0103 S23-m distinct-body meter (Turn 609): met by R9 retry 3'],
                        'r9_adoption_blockers': ['SIT-BIP-0103 R9: adopt S23-c cross-map identity so chained cohorts are charged and hashed once'],
                        'v0_5_blockers': ['SIT-BIP-0102 R5.7-g4 logged-vsize fix (Turn 600): awaiting Red-Team replay']},
        'verify_cmd': 'python3 implementation/redteam/sweep_0103_r9_chained_funding_audit.py',
        'self_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(receipt, indent=1, sort_keys=True, default=str))
    print('PASS Red-Team R9 chained funding audit: Turn 609 closed; body %d B; R9 accepts <= %d chained bodies, refuses %d (%d distinct B) '
          'while R8 enrolls; S23-c accepts <= %d (%d B); R9 hashed %.2fx distinct on %d-chain, S23-c %.2fx; chained diff %d/0 S23-c mismatches '
          '(R9 %d, R8W %d); Turn 628 diff %d/0; min R9-refused distinct %d B; Z3 %d/%d'
          % (lay['funding_body_bytes'], lay['k_r9_max'], cut['funding_txs'], cut['distinct_body_bytes'], lay['k_s23c_max'],
             lay['s23c_accepts_up_to_distinct_bytes'], top['hashed_over_distinct']['r9'], top['funding_txs'],
             top['hashed_over_distinct']['r9c'], cdiff['cases'], cdiff['r9_vs_r8_mismatches'], cdiff['r8w_vs_r8_mismatches'],
             rdiff['cases'], frontier['min_distinct_bytes_refused_by_r9'], len(lemmas), len(lemmas)))


if __name__ == '__main__':
    main()

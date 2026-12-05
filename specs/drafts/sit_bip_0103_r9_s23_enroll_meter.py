#!/usr/bin/env python3
'''SIT-BIP-0103 R9 (v0.5 candidate): S23 enroll meter with one body table per enroll.

History: Turn 601 metered R8's re-reads and refused honest layouts. Turn 612 asserted a 1:1 match
between body-table reads and sha256d calls, but R5.parse5 builds a View that hashes every parsed
body a second time (260 vs 520 bytes). Turn 622 failed on a syntax error. R8 stays frozen for v0.4.

S23 (signer-local refusals, all raised before any sealed-state change):
  L1 refuse 'root limit' if an enroll names more than 1,024 roots;
  L2 refuse 'change limit' if it declares more than 255 change scripts (Pin5 stores the count in one
     byte, so frozen R8 raises struct.error at 256 instead of refusing);
  W1-W3 Turn 530 limits unchanged: 4,000,000 funding bytes before hashing, 1,024 distinct parents,
     4,000,000 funding plus referenced parent bytes before hashing any parent;
  T  one body table per enroll keyed by (map, txid): each funding and parent body is hashed and
     parsed at most once across W2, S22 and the R5 enroll pass. Refusal order is R8's.

Accounting: a body whose txid check passes is hashed once by the table and once more inside the
parse5 View, so the gate asserts hashed bytes <= 2 x distinct body bytes <= 2 x 4,000,000.

Checks: R8 and freeze sources unchanged; R8 17-outcome corpus digest and F1-F9 reproduced by
Device9; Turn 477 restore modes and 720 orders stay at 10,280 sat; 600 random enrolls (multi-root,
shared parents, duplicate roots, rule mismatch, prior enrollments) give identical outcome, pin
digest and sealed state on R8, Turn 530 Device8W and R9; hashed bytes on named layouts.

Scope: host liboqs ML-DSA-44 keys, synthetic stripped transactions, Python device model. No bitcoind.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import random
import struct
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
SW_PATH = HERE / 'sit_bip_0103_v04_s22_work_bound.py'
ROOT_LIMIT = 1024
CHANGE_LIMIT = 255
DIFF_SEED = 0x50230000


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


SW = _load('sit_bip_0103_s22_work_bound_for_r9', SW_PATH)
FZ, R8, R6, R5, R3, S = SW.FZ, SW.R8, SW.R6, SW.R5, SW.R3, SW.S
Refused, CAP = SW.Refused, SW.CAP
stx, txid, pt, salt = SW.stx, SW.txid, SW.pt, SW.salt
Device8, Device8W, EXT, TREE = SW.Device8, SW.Device8W, SW.EXT, SW.TREE
LIMIT = SW.LIMIT
MAX_PARENTS, MAX_BODY_BYTES, PARSE_MAX = SW.MAX_PARENTS, SW.MAX_BODY_BYTES, SW.PARSE_MAX


class Fail:
    __slots__ = ('kind', 'msg')

    def __init__(self, kind, msg=''):
        self.kind, self.msg = kind, msg


class BodyTable:
    '''One per enroll. Each (map, txid) body is hashed and parsed at most once.'''

    def __init__(self, funding, parents):
        self.maps = {'f': funding, 'p': parents}
        self.cache = {}
        self.distinct_bytes = 0
        self.bodies = 0

    def get(self, m, t):
        key = (m, t)
        e = self.cache.get(key)
        if e is not None:
            return e
        raw = self.maps[m].get(t)
        if raw is None:
            e = Fail('missing')
        else:
            self.distinct_bytes += len(raw)
            self.bodies += 1
            if R3.sha256d(raw) != t:
                e = Fail('txid')
            else:
                try:
                    e = R5.parse5(raw)
                except Refused as x:
                    e = Fail('parse', str(x))
        self.cache[key] = e
        return e

    def funding(self, t):
        e = self.get('f', t)
        if isinstance(e, Fail):
            if e.kind == 'parse':
                raise Refused(e.msg)
            raise Refused('genesis not in funding transaction')
        return e

    def parent(self, t):
        e = self.get('p', t)
        if isinstance(e, Fail):
            if e.kind == 'missing':
                raise Refused('missing funding parent')
            if e.kind == 'txid':
                raise Refused('parent txid')
            raise Refused(e.msg)
        return e


class Device9(Device8):
    '''Frozen R8 device with S23: L1, L2, W1-W3 and one body table per enroll.'''
    root_limit = ROOT_LIMIT
    change_limit = CHANGE_LIMIT
    max_parents = MAX_PARENTS
    max_bytes = MAX_BODY_BYTES
    last_table = None

    def enroll(self, roots, funding, funding_parents, change, cap=CAP, rule=R5.RULE_ID):
        self.last_table = None
        roots = list(roots)
        if len(roots) > self.root_limit:
            raise Refused('root limit')
        if len(frozenset(change)) > self.change_limit:
            raise Refused('change limit')
        tb = BodyTable(funding, funding_parents)
        self.last_table = tb
        self._w123(tb, roots, funding, funding_parents)
        self._s22_once(tb, roots, change)
        return self._r5_once(tb, roots, change, cap, rule)

    def _w123(self, tb, roots, funding, funding_parents):
        fids, seen_f = [], set()
        for t, _ in roots:
            t = bytes(t)
            if t in funding and t not in seen_f:
                seen_f.add(t)
                fids.append(t)
        fbytes = sum(len(funding[t]) for t in fids)
        if fbytes > self.max_bytes:
            raise Refused(LIMIT)
        refs, seen = [], set()
        for t in fids:
            e = tb.get('f', t)
            if isinstance(e, Fail):
                continue
            for i in e.ins:
                if i[0] not in seen:
                    seen.add(i[0])
                    refs.append(i[0])
                    if len(refs) > self.max_parents:
                        raise Refused(LIMIT)
        pbytes = sum(len(funding_parents[r]) for r in refs if r in funding_parents)
        if fbytes + pbytes > self.max_bytes:
            raise Refused(LIMIT)

    def _s22_once(self, tb, roots, change):
        d = R8.derivable(self.kh, self.trees)
        for t, v in roots:
            ftx = tb.funding(bytes(t))
            v = int(v)
            if v >= len(ftx.outs):
                raise Refused('genesis not in funding transaction')
            if R5.h(ftx.outs[v][1]) not in d:
                raise Refused('root not derivable')
            for i in ftx.ins:
                p = tb.parent(i[0])
                if i[1] >= len(p.outs):
                    raise Refused('missing output')
                if R5.h(p.outs[i[1]][1]) in d:
                    raise Refused('self-funded deposit')
        for s in change:
            if R5.h(bytes(s)) not in d:
                raise Refused('change not derivable')

    def _r5_once(self, tb, roots, change, cap, rule):
        if rule != R5.RULE_ID:
            raise Refused('remainder rule')
        roots = [(bytes(t), int(v)) for t, v in roots]
        if not roots or len(set(roots)) != len(roots):
            raise Refused('root enrolled')
        recs, checked = [], set()
        for o in roots:
            ftx = tb.funding(o[0])
            if o[1] >= len(ftx.outs):
                raise Refused('genesis not in funding transaction')
            if self.s15 and o in self.roots:
                raise Refused('root enrolled')
            spk = ftx.outs[o[1]][1]
            if R5.h(spk) in self.change:
                raise Refused('successor required')
            if o[0] not in checked:
                checked.add(o[0])
                for i in ftx.ins:
                    if i in self.roots:
                        raise Refused('successor required')
                    p = tb.parent(i[0])
                    if i[1] >= len(p.outs):
                        raise Refused('missing output')
                    if R5.h(p.outs[i[1]][1]) in self.change:
                        raise Refused('successor required')
            recs.append((o, ftx.outs[o[1]][0], spk))
        pin = R5.Pin5(recs, cap, change, self.pk, rule)
        self.pins.add(pin.digest())
        self.roots.update(roots)
        self.change.update(R5.h(s) for s in pin.change)
        return pin


class Device9Change256(Device9):
    change_limit = 256


CLASSES = (('r8', Device8), ('r8w', Device8W), ('r9', Device9))


@contextlib.contextmanager
def meter():
    box = [0]
    orig = R3.sha256d

    def counted(data):
        box[0] += len(data)
        return orig(data)

    R3.sha256d = counted
    try:
        yield box
    finally:
        R3.sha256d = orig


def sealed_digest(dev):
    pins, roots, change = dev.sealed()
    doc = [sorted(p.hex() for p in pins), sorted('%s:%d' % (t.hex(), v) for t, v in roots),
           sorted(c.hex() for c in change)]
    return hashlib.sha256(json.dumps(doc).encode()).hexdigest()


def attempt(dev, args, rule=None):
    kw = {} if rule is None else {'rule': rule}
    try:
        pin = dev.enroll(*args, **kw)
        out, dg = 'enrolled', pin.digest().hex()
    except Refused as e:
        out, dg = 'refused: %s' % e, None
    except struct.error:
        out, dg = 'error: struct.error', None
    return out, dg, sealed_digest(dev)


def measure(signer, pk, args, classes=CLASSES):
    row = {}
    for label, cls in classes:
        dev = cls(signer=signer, pk=pk)
        with meter() as m:
            t0 = time.perf_counter_ns()
            res = attempt(dev, args)
            ns = time.perf_counter_ns() - t0
        r = {'outcome': res[0], 'pin': res[1], 'hashed_bytes': m[0], 'ns': ns}
        if label == 'r9':
            tb = dev.last_table
            r['distinct_body_bytes'] = tb.distinct_bytes if tb else 0
            r['bodies_read'] = tb.bodies if tb else 0
        row[label] = r
    return row


def r9_bound(r):
    return r['hashed_bytes'] <= 2 * r['distinct_body_bytes'] and r['distinct_body_bytes'] <= MAX_BODY_BYTES


def honest(sc, n, tag):
    fs, parents = [], {}
    for j, start in enumerate(range(0, n, 205)):
        cnt = min(205, n - start)
        e = FZ.outside(b'r9-honest-' + tag + b'-%d' % j)
        f = stx([pt(e, 0)], [(1_000, sc(100 + (start + k) % 800)) for k in range(cnt)])
        fs.append(f)
        parents[txid(e)] = e.stripped()
    roots = [(txid(f), k) for f in fs for k in range(len(f.outputs))]
    funding = {txid(f): f.stripped() for f in fs}
    return roots, funding, parents, {sc(990)}


def duplicate(sc, n):
    e = FZ.outside(b'r9-duplicate')
    f = stx([pt(e, 0)], [(1_000, sc(101))])
    return [(txid(f), 0)] * n, {txid(f): f.stripped()}, {txid(e): e.stripped()}, {sc(990)}


def parent_count(sc, n):
    ps = [FZ.outside(b'r9-count-%d' % k, 2_000) for k in range(n)]
    roots, funding = SW.multi_root([pt(p, 0) for p in ps], 205, sc(976))
    return roots, funding, {txid(p): p.stripped() for p in ps}, {sc(991)}


def max_size(sc, extra):
    root_spk = sc(976)
    max_body = len(SW.big_parent(b'r9-cap').stripped())

    def fund_len(n):
        return len(stx([bytes(36)] * n, [(1_000, root_spk)]).stripped())

    n_fit = max(n for n in range(1, PARSE_MAX + 1) if fund_len(n) + n * max_body <= MAX_BODY_BYTES)
    bigs = [SW.big_parent(b'r9-set-%d' % j) for j in range(n_fit + extra)]
    f = stx([pt(p, 0) for p in bigs], [(1_000, root_spk)])
    args = ([(txid(f), 0)], {txid(f): f.stripped()}, {txid(p): p.stripped() for p in bigs}, {sc(991)})
    return n_fit + extra, args


def change_count(sc, n):
    e = FZ.outside(b'r9-change')
    f = stx([pt(e, 0)], [(1_000, sc(102))])
    return [(txid(f), 0)], {txid(f): f.stripped()}, {txid(e): e.stripped()}, {sc(600 + k) for k in range(n)}


def layouts(signer, pk):
    kh = S.tagged('key', pk)

    def sc(ix):
        return S.script(kh, salt(TREE, ix))

    out = {}
    out['honest_1024_roots'] = measure(signer, pk, honest(sc, 1024, b'a'))
    out['roots_1025'] = measure(signer, pk, honest(sc, 1025, b'b'))
    out['duplicate_root_x1024'] = measure(signer, pk, duplicate(sc, 1024))
    out['parents_1024'] = measure(signer, pk, parent_count(sc, 1024))
    out['parents_1025'] = measure(signer, pk, parent_count(sc, 1025))
    n_fit, args = max_size(sc, 0)
    out['max_size_parents_fit'] = dict(measure(signer, pk, args), parents=n_fit)
    n_over, args = max_size(sc, 1)
    out['max_size_parents_one_over'] = dict(measure(signer, pk, args), parents=n_over)
    out['change_255'] = measure(signer, pk, change_count(sc, 255))
    out['change_256'] = measure(signer, pk, change_count(sc, 256),
                                CLASSES + (('r9_limit_256_mutant', Device9Change256),))

    E, LIM = 'enrolled', 'refused: ' + LIMIT
    for name in ('honest_1024_roots', 'parents_1024', 'max_size_parents_fit', 'change_255'):
        row = out[name]
        assert row['r8']['outcome'] == row['r8w']['outcome'] == row['r9']['outcome'] == E, (name, row)
        assert row['r8']['pin'] == row['r8w']['pin'] == row['r9']['pin'], name
    h = out['honest_1024_roots']
    assert h['r9']['hashed_bytes'] < h['r8']['hashed_bytes'], h
    r = out['roots_1025']
    assert r['r8']['outcome'] == E and r['r9']['outcome'] == 'refused: root limit', r
    assert r['r9']['hashed_bytes'] == 0, r
    d = out['duplicate_root_x1024']
    for k in ('r8', 'r8w', 'r9'):
        assert d[k]['outcome'] == 'refused: root enrolled', d
    assert d['r9']['hashed_bytes'] < d['r8']['hashed_bytes'], d
    for name in ('parents_1025', 'max_size_parents_one_over'):
        row = out[name]
        assert row['r8']['outcome'] == E, (name, row)
        assert row['r8w']['outcome'] == row['r9']['outcome'] == LIM, (name, row)
    c = out['change_256']
    assert c['r8']['outcome'] == c['r8w']['outcome'] == 'error: struct.error', c
    assert c['r9']['outcome'] == 'refused: change limit', c
    assert c['r9_limit_256_mutant']['outcome'] == 'error: struct.error', c
    for name, row in out.items():
        assert r9_bound(row['r9']), (name, row['r9'])
    return out


def differential(signer, pk, n, seed):
    kh = S.tagged('key', pk)
    foreign = S.script(kh, salt(R8.FOREIGN, 7))

    def sc(ix):
        return S.script(kh, salt(TREE, ix))

    def rand_spk(rng):
        r = rng.random()
        if r < 0.55:
            return EXT
        if r < 0.75:
            return sc(rng.randrange(900, 960))
        if r < 0.9:
            return sc(1024 + rng.randrange(600))
        return foreign

    rng = random.Random(seed)
    counts, modes, mismatches = {}, {}, []
    violations = 0
    hashed = {'r8': 0, 'r8w': 0, 'r9': 0}
    for case in range(n):
        devs = [(label, cls(signer=signer, pk=pk)) for label, cls in CLASSES]
        prior, mode = None, 'none'
        if rng.random() < 0.2:
            pe = FZ.outside(b'R9 prior %d %d' % (seed, case))
            pf = stx([pt(pe, 0)], [(1_000, sc(980)), (400, EXT)])
            pargs = ([(txid(pf), 0)], {txid(pf): pf.stripped()}, {txid(pe): pe.stripped()}, {sc(990)})
            pres = [attempt(dv, pargs) for _, dv in devs]
            assert pres[0][0] == 'enrolled' and len(set(pres)) == 1, (case, pres)
            prior = (pe, pf)
            mode = rng.choice(('reuse_root', 'spend_root', 'change_root'))
        pool = []
        for j in range(rng.randint(1, 5)):
            outs = [(1_000, rand_spk(rng)) for _ in range(rng.randint(1, 3))]
            seed_pt = hashlib.sha256(b'R9 diff %d %d %d' % (seed, case, j)).digest() + bytes(4)
            pool.append(stx([seed_pt], outs))
        if mode == 'spend_root':
            pool.append(prior[1])
        cand = []
        for j, p in enumerate(pool):
            extra = 1 if rng.random() < 0.1 else 0
            cand.extend((j, k) for k in range(len(p.outputs) + extra))
        funding, parents, roots = {}, {}, []
        for j in range(rng.choice((1, 1, 1, 2, 3))):
            picks = rng.sample(cand, rng.randint(1, min(3, len(cand))))
            if mode == 'spend_root' and j == 0:
                own = (len(pool) - 1, 0)
                picks = [own] + [x for x in picks if x != own][:2]
            r = rng.random()
            if mode == 'change_root' and j == 0:
                root_spk = sc(990)
            elif r < 0.8:
                root_spk = sc(rng.randrange(900, 960))
            elif r < 0.9:
                root_spk = sc(1024)
            else:
                root_spk = foreign
            points = []
            for a, k in picks:
                if k < len(pool[a].outputs):
                    points.append(pt(pool[a], k))
                else:
                    points.append(txid(pool[a]) + k.to_bytes(4, 'little'))
            f = stx(points, [(500, root_spk), (400 + j, EXT)])
            funding[txid(f)] = f.stripped()
            r = rng.random()
            roots.append((txid(f), 0 if r < 0.9 else (1 if r < 0.96 else 2)))
            for a, _ in picks:
                parents[txid(pool[a])] = pool[a].stripped()
        if mode == 'reuse_root':
            pe, pf = prior
            roots.append((txid(pf), 0))
            funding[txid(pf)] = pf.stripped()
            parents[txid(pe)] = pe.stripped()
        r = rng.random()
        if r < 0.04:
            del funding[rng.choice(sorted(funding))]
        elif r < 0.08:
            funding[rng.choice(sorted(funding))] = pool[0].stripped()
        elif r < 0.11:
            junk = bytes([2, 0, 0, 0, 0xff])
            jt = R3.sha256d(junk)
            roots.insert(rng.randrange(len(roots) + 1), (jt, 0))
            funding[jt] = junk
        r = rng.random()
        if r < 0.08:
            roots.append(roots[rng.randrange(len(roots))])
        elif r < 0.1:
            roots = []
        victim = rng.choice(sorted(parents))
        r = rng.random()
        if r < 0.1:
            del parents[victim]
        elif r < 0.18:
            parents[victim] = FZ.outside(b'R9 relabel %d %d' % (seed, case)).stripped()
        r = rng.random()
        if r < 0.8:
            change = {sc(990)}
        elif r < 0.85:
            change = {sc(990), sc(991)}
        elif r < 0.92:
            change = {sc(1030)}
        else:
            change = {foreign}
        rule = R5.RULE_ID if rng.random() < 0.95 else b'Sitoshi/other-remainder-rule'
        args = (roots, funding, parents, change)
        res = {}
        for label, dv in devs:
            with meter() as m:
                res[label] = attempt(dv, args, rule)
            hashed[label] += m[0]
            if label == 'r9':
                tb = dv.last_table
                dist = tb.distinct_bytes if tb else 0
                if m[0] > 2 * dist or dist > MAX_BODY_BYTES:
                    violations += 1
        if not (res['r8'] == res['r8w'] == res['r9']):
            mismatches.append({'case': case, 'mode': mode, 'outcomes': {k: v[0] for k, v in res.items()}})
        o = res['r9'][0]
        counts[o] = counts.get(o, 0) + 1
        modes[mode] = modes.get(mode, 0) + 1
    return {'cases': n, 'seed': seed, 'mismatch_count': len(mismatches), 'mismatches': mismatches[:5],
            'r9_bound_violations': violations, 'hashed_bytes_total': hashed,
            'prior_modes': dict(sorted(modes.items())), 'outcomes': dict(sorted(counts.items()))}


def main():
    fz_src = SW.sha(SW.FREEZE_PATH)
    assert fz_src == SW.FREEZE_TURN490_SHA, ('freeze source changed since Turn 490', fz_src)
    r8_src = SW.sha(FZ.R8_PATH)
    assert r8_src == FZ.R8_TURN485_SHA, ('R8 source changed since Turn 485', r8_src)
    signer, pk = R6.keypair()
    secret = signer.export_secret_key()

    corpus = R8.vectors(Device9, signer, pk, secret)
    assert set(corpus) == set(R8.EXPECTED), sorted(set(corpus) ^ set(R8.EXPECTED))
    bad = {k: (corpus.get(k), v) for k, v in R8.EXPECTED.items() if corpus.get(k) != v}
    assert not bad, bad
    corpus_digest = hashlib.sha256(FZ.canon(corpus).encode()).hexdigest()
    assert corpus_digest == FZ.R8_CORPUS_SHA, corpus_digest

    fvec = FZ.funding_vectors(Device9, signer, pk)
    assert fvec == FZ.F, {k: (fvec.get(k), v) for k, v in FZ.F.items() if fvec.get(k) != v}

    restore = {m: R8.run_chain(Device9, 32, m, signer, pk, secret) for m in ('none', 'replay', 'seed')}
    for m, res in restore.items():
        assert res['realizable_fee_sat'] == CAP, (m, res)
    perm = R8.exhaustive(Device9, signer, pk)
    assert perm['orders'] == 720 and perm['max_realizable_sat'] == CAP, perm

    diff = differential(signer, pk, 600, DIFF_SEED)
    assert diff['mismatch_count'] == 0, diff
    assert diff['r9_bound_violations'] == 0, diff
    assert 'enrolled' in diff['outcomes'] and len(diff['outcomes']) >= 5, diff['outcomes']

    lay = layouts(signer, pk)
    h, d = lay['honest_1024_roots'], lay['duplicate_root_x1024']

    result = {
        'schema': 'sitoshi/sit-bip-0103-r9-s23-enroll-meter/3',
        'revision': 'R9 (v0.5 candidate)', 'frozen_for_v0_4': 'R8', 'cap_sat': CAP,
        'freeze_source_sha256': fz_src, 'r8_source_sha256': r8_src,
        'r8_corpus_sha256': corpus_digest, 'r8_corpus_vectors': len(corpus),
        'funding_input_vectors': fvec,
        'restore_attack_realizable_sat': {m: r['realizable_fee_sat'] for m, r in restore.items()},
        'exhaustive_orders': perm,
        'differential_r8_r8w_r9': diff,
        'layouts': lay,
        'hashed_ratio_r8_over_r9': {
            'honest_1024_roots': round(h['r8']['hashed_bytes'] / max(h['r9']['hashed_bytes'], 1), 2),
            'duplicate_root_x1024': round(d['r8']['hashed_bytes'] / max(d['r9']['hashed_bytes'], 1), 2)},
        's23': {'L1_max_roots': ROOT_LIMIT, 'L2_max_change_scripts': CHANGE_LIMIT,
                'W1_W3_max_body_bytes': MAX_BODY_BYTES, 'W2_max_distinct_parents': MAX_PARENTS,
                'T': 'one (map, txid) body table per enroll; each body hashed and parsed at most once',
                'accounting': 'hashed <= 2 x distinct body bytes (table pass + parse5 View pass)'},
        'retry_note': 'Turn 612 asserted table reads == sha256d bytes; parse5 View re-hashes, so the bound is 2x. Turn 622 was a SyntaxError.',
        'scope': 'Host liboqs ML-DSA-44 keys; synthetic stripped transactions; Python device model. No bitcoind, no hardware.',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0103 R9 S23: corpus %s (%d) and F1-F9 match R8; restore %d/%d/%d sat; 720 orders max %d; '
          'differential %d enrolls, 0 mismatches, %d outcomes, R9 hashed <= 2x distinct; honest 1,024 roots hashed '
          'R8/R9 %d/%d B; duplicate roots %d/%d B; 1,025 roots R9 %s; 1,025 parents R9 %s; 256 change R8 %s / R9 %s'
          % (corpus_digest[:16], len(corpus), restore['none']['realizable_fee_sat'],
             restore['replay']['realizable_fee_sat'], restore['seed']['realizable_fee_sat'],
             perm['max_realizable_sat'], diff['cases'], len(diff['outcomes']),
             h['r8']['hashed_bytes'], h['r9']['hashed_bytes'], d['r8']['hashed_bytes'], d['r9']['hashed_bytes'],
             lay['roots_1025']['r9']['outcome'], lay['parents_1025']['r9']['outcome'],
             lay['change_256']['r8']['outcome'], lay['change_256']['r9']['outcome']))


if __name__ == '__main__':
    main()

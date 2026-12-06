'''Red-Team SR1-F28: duplicate Fiat-Shamir queries break Turn 1508's terminal codec.

Turn 1508 (implementation/formal/release_sr1_terminal_fri_interpolation_z3.py)
rebuilds the last FRI layer from incoming values. Its validate_context rejects
any observation list in which two entries share a pair index. Its fixture draws
query pairs with random.sample, so duplicates never occur there. Real FRI draws
query positions independently from the transcript, so two queries can land on
the same pair. This audit imports the Turn 1508 module unmodified and measures:

  1. literal codec: honest proofs are rejected exactly when a pair repeats;
  2. naive patch (keep the first query per pair, drop the rest): accepts a
     tampered value at the dropped query, removing that query's final check;
  3. erratum R-T1 (0 consensus bytes): interpolate from one value per distinct
     pair, check every observed value, refuse conflicting duplicates, size the
     residual by distinct pairs;
  4. rebuild strength: a one-row corruption of the committed layer is refused
     by the rebuild reader on every trial, while the path reader accepts it
     unless a query hits that row.

Run: python3 implementation/redteam/sit_bip_0501_r1508_f28_terminal_codec_duplicate_query_audit.py
'''
import importlib.util
import json
import math
import random
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / 'implementation' / 'formal' / 'release_sr1_terminal_fri_interpolation_z3.py'
T0 = time.time()
M = None

EXPECTED = {
    'literal_k_counts_duplicate_abscissa_nonunique': 'sat',
    'three_distinct_abscissae_nonunique': 'unsat',
    'naive_drop_accepts_tampered_duplicate': 'sat',
    'rt1_accepts_tampered_duplicate': 'unsat',
}


def log(msg):
    print(f'[rt-sr1f28 {time.time() - T0:6.2f}s] {msg}', file=sys.stderr, flush=True)


def load_target():
    spec = importlib.util.spec_from_file_location('release_terminal_turn1508', TARGET)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def outcome(fn, *args):
    try:
        fn(*args)
        return 'accept'
    except ValueError as exc:
        return str(exc)


def honest_layer(rng):
    f = [rng.randrange(M.P) for _ in range(2 * M.D)]
    pairs = [(M.evaluate(f, x), M.evaluate(f, -x)) for x in M.X]
    return f, pairs


def commit(pairs):
    levels = M.tree_of([M.leaf(i, *p) for i, p in enumerate(pairs)])
    return levels, levels[-1][0]


def fold(f, beta):
    return [(e + beta * o) % M.P for e, o in zip(f[::2], f[1::2])]


def fs_rows(root, folded, q, tag):
    # Independent transcript-derived positions over all N rows (with replacement).
    rows = []
    ctr = 0
    while len(rows) < q:
        h = M.digest(b'fs-query' + root + M.field_bytes(folded) + tag + ctr.to_bytes(4, 'little'))
        rows.append(int.from_bytes(h[:8], 'little') % M.N)
        ctr += 1
    return rows


def residual(odd, count):
    return M.field_bytes(odd[min(M.D, count):])


def rebuild_rt1(wire, obs, beta, folded, root):
    P, D, half = M.P, M.D, M.N // 2
    M.require(len(folded) == D and all(0 <= c < P for c in folded), 'terminal polynomial')
    M.require(all(0 <= i < half and s in (0, 1) and 0 <= v < P for i, s, v in obs), 'incoming value')
    seen = {}
    for i, s, v in obs:
        M.require(seen.setdefault((i, s), v) == v, 'conflicting duplicate')
    reps = {}
    for (i, s), v in sorted(seen.items()):
        reps.setdefault(i, (i, s, v))
    chosen = [reps[i] for i in sorted(reps)]
    k = min(len(chosen), D)
    M.require(len(wire) == 8 * (D - k), 'residual length')
    high = [v for (v,) in M.U64.iter_unpack(wire)]
    M.require(all(v < P for v in high), 'noncanonical field element')
    points = []
    for i, s, v in chosen[:k]:
        y, o = M.observed_odd(i, s, v, beta, folded)
        points.append((y, (o - pow(y, k, P) * M.evaluate(high, y)) % P))
    odd = M.interpolate(points) + high
    pairs = [M.complete_pair(i, M.evaluate(odd, x * x % P), beta, folded) for i, x in enumerate(M.X)]
    M.require(all(pairs[i][s] == v for i, s, v in obs), 'incoming value disagrees')
    M.require(commit(pairs)[1] == root, 'rebuilt root')


def naive_drop(wire, obs, beta, folded, root):
    kept, seen = [], set()
    for t in obs:
        if t[0] not in seen:
            seen.add(t[0])
            kept.append(t)
    M.rebuild(wire, kept, beta, folded, root)


def p_collide(q, pairs):
    p = 1.0
    for j in range(q):
        p *= 1 - j / pairs
    return 1 - p


def expected_distinct(q, pairs):
    return pairs * (1 - (1 - 1 / pairs) ** q)


def bump(d, key):
    d[key] = d.get(key, 0) + 1


def honest_panel(q, trials):
    c = {'trials': trials, 'colliding': 0, 'literal_rebuild_accept': 0, 'literal_paths_accept': 0,
         'literal_reject_reasons': {}, 'literal_accept_iff_no_collision': True,
         'rt1_accept': 0, 'naive_accept': 0, 'tamper_trials': 0, 'tamper_naive_accept': 0,
         'tamper_rt1_reject': 0, 'tamper_rt1_reasons': {}, 'dropped_queries_naive': 0, 'rt1_residual_B': {}}
    half = M.N // 2
    for t in range(trials):
        rng = random.Random(f'sr1f28-honest-{q}-{t}')
        f, pairs = honest_layer(rng)
        levels, root = commit(pairs)
        beta = M.challenge(root)
        folded = fold(f, beta)
        odd = f[1::2]
        rows = fs_rows(root, folded, q, t.to_bytes(4, 'little'))
        obs = [(r % half, r // half, pairs[r % half][r // half]) for r in rows]
        distinct = len({i for i, _, _ in obs})
        collide = distinct < len(obs)
        c['colliding'] += collide
        c['dropped_queries_naive'] += len(obs) - distinct
        bump(c['rt1_residual_B'], str(len(residual(odd, distinct))))
        lit_r = outcome(M.rebuild, residual(odd, len(obs)), obs, beta, folded, root)
        lit_p = outcome(M.verify_paths, M.encode_paths(levels, obs), obs, beta, folded, root)
        for res in (lit_r, lit_p):
            if res != 'accept':
                bump(c['literal_reject_reasons'], res)
        c['literal_rebuild_accept'] += lit_r == 'accept'
        c['literal_paths_accept'] += lit_p == 'accept'
        if (lit_r == 'accept') == collide or (lit_p == 'accept') == collide:
            c['literal_accept_iff_no_collision'] = False
        args = (residual(odd, distinct), obs, beta, folded, root)
        c['rt1_accept'] += outcome(rebuild_rt1, *args) == 'accept'
        c['naive_accept'] += outcome(naive_drop, *args) == 'accept'
        if collide:
            first = set()
            n = 0
            for n, (i, s, v) in enumerate(obs):
                if i in first:
                    break
                first.add(i)
            bad = list(obs)
            i, s, v = bad[n]
            bad[n] = (i, s, (v + 1) % M.P)
            targs = (residual(odd, distinct), bad, beta, folded, root)
            c['tamper_trials'] += 1
            c['tamper_naive_accept'] += outcome(naive_drop, *targs) == 'accept'
            r = outcome(rebuild_rt1, *targs)
            c['tamper_rt1_reject'] += r != 'accept'
            bump(c['tamper_rt1_reasons'], r)
    return c


def corruption_panel(trials):
    out = {'trials': trials, 'queried_bad_pair': 0, 'path_accept': 0, 'rebuild_accept': 0,
           'rt1_accept': 0, 'path_accept_iff_unqueried': True}
    half = M.N // 2
    for t in range(trials):
        rng = random.Random(f'sr1f28-corrupt-{t}')
        f, pairs = honest_layer(rng)
        j, side = rng.randrange(half), rng.randrange(2)
        bad = list(pairs)
        pr = list(bad[j])
        pr[side] = (pr[side] + 1) % M.P
        bad[j] = tuple(pr)
        levels, root = commit(bad)
        beta = M.challenge(root)
        folded = fold(f, beta)
        qrng = random.Random(M.digest(b'queries' + root + M.field_bytes(folded)))
        idx = qrng.sample(range(half), M.D)
        sides = [qrng.randrange(2) for _ in idx]
        obs = [(i, s, bad[i][s]) for i, s in zip(idx, sides)]
        hit = j in idx
        out['queried_bad_pair'] += hit
        p = outcome(M.verify_paths, M.encode_paths(levels, obs), obs, beta, folded, root) == 'accept'
        out['path_accept'] += p
        out['rebuild_accept'] += outcome(M.rebuild, b'', obs, beta, folded, root) == 'accept'
        out['rt1_accept'] += outcome(rebuild_rt1, b'', obs, beta, folded, root) == 'accept'
        if p == hit:
            out['path_accept_iff_unqueried'] = False
    return out


def z3_lemmas():
    p = 17
    out = {}

    def nonunique(ys):
        c = z3.Ints('c0 c1 c2')
        s = z3.Solver()
        s.add(*[z3.And(x >= 0, x < p) for x in c], z3.Or(*[x != 0 for x in c]))
        for y in ys:
            s.add(sum(cj * y ** j for j, cj in enumerate(c)) % p == 0)
        return str(s.check())

    # Counting raw observations (k = min(len(obs), D)) treats a repeated pair as
    # a new abscissa; three entries over two distinct squares leave degree<3 open.
    out['literal_k_counts_duplicate_abscissa_nonunique'] = nonunique((1, 4, 4))
    out['three_distinct_abscissae_nonunique'] = nonunique((1, 4, 9))
    # One pair queried twice in F_17 with x=3, beta=5 (x != +-beta).
    x, beta = 3, 5
    e, o, v1, v2, op = z3.Ints('e o v1 v2 op')
    base = [z3.And(t >= 0, t < p) for t in (e, o, v1, v2, op)]
    honest_first = (v1 - (e + x * o)) % p == 0
    g = e + beta * o
    tamper = (v2 - (e - x * o)) % p != 0
    s = z3.Solver()
    s.add(*base, honest_first, tamper)
    out['naive_drop_accepts_tampered_duplicate'] = str(s.check())
    s = z3.Solver()
    s.add(*base, honest_first, tamper,
          ((x - beta) * op - (v1 - g)) % p == 0,
          (v2 - (g + (-x - beta) * op)) % p == 0)
    out['rt1_accepts_tampered_duplicate'] = str(s.check())
    return out


def frontier():
    rows = []
    for pairs, label in ((256, 'Turn 1508 fixture'), (1024, 'illustrative'), (2048, 'illustrative')):
        for q in (16, 81, 121):
            ed = expected_distinct(q, pairs)
            rows.append({'pairs': pairs, 'label': label, 'q': q,
                         'literal_honest_reject': round(p_collide(q, pairs), 6),
                         'expected_distinct_pairs': round(ed, 2),
                         'naive_dropped_final_checks': round(q - ed, 2)})
    return rows


def main():
    global M
    log('import Turn 1508 terminal codec (unmodified)')
    M = load_target()
    assert M.N == 512 and M.D == 16
    panels = {}
    for q, trials in ((16, 400), (81, 200)):
        log(f'honest transcript-query panel q={q}, {trials} trials')
        panels[q] = honest_panel(q, trials)
    log('one-row corruption panel (fixture sampling)')
    corr = corruption_panel(200)
    log('z3 + analytic frontier')
    z = z3_lemmas()
    fr = frontier()
    half = M.N // 2
    for q, c in panels.items():
        p = p_collide(q, half)
        emp = c['colliding'] / c['trials']
        sigma = math.sqrt(max(p * (1 - p), 1e-9) / c['trials'])
        assert abs(emp - p) <= 4 * sigma + 0.01, (q, emp, p)
        assert c['literal_accept_iff_no_collision'], q
        assert c['literal_rebuild_accept'] == c['trials'] - c['colliding'], q
        assert c['literal_paths_accept'] == c['trials'] - c['colliding'], q
        assert set(c['literal_reject_reasons']) <= {'duplicate pair'}, c['literal_reject_reasons']
        assert c['rt1_accept'] == c['trials'], q
        assert c['naive_accept'] == c['trials'], q
        assert c['tamper_trials'] == c['colliding'], q
        assert c['tamper_naive_accept'] == c['tamper_trials'], q
        assert c['tamper_rt1_reject'] == c['tamper_trials'], q
    assert panels[16]['colliding'] > 0
    assert panels[81]['colliding'] >= panels[81]['trials'] - 1
    assert 0.37 < p_collide(16, half) < 0.39 and p_collide(81, half) > 0.9999
    assert corr['rebuild_accept'] == 0 and corr['rt1_accept'] == 0
    assert corr['path_accept_iff_unqueried']
    assert corr['path_accept'] == corr['trials'] - corr['queried_bad_pair'] > 0
    assert z == EXPECTED, z
    out = {'status': 'PASS', 'finding': 'SR1-F28', 'target': str(TARGET.relative_to(ROOT)),
           'z3_version': z3.get_version_string(), 'analytic_reject_q16_256': round(p_collide(16, half), 6),
           'analytic_reject_q81_256': p_collide(81, half), 'panels': {str(k): v for k, v in panels.items()},
           'corruption': corr, 'frontier': fr, 'z3': z, 'z3_expected': EXPECTED}
    print(json.dumps(out, indent=1, sort_keys=True))
    a16, n16 = panels[16]['colliding'], panels[16]['trials']
    a81, n81 = panels[81]['colliding'], panels[81]['trials']
    t16 = panels[16]['tamper_naive_accept']
    t81 = panels[81]['tamper_naive_accept']
    pa, ct = corr['path_accept'], corr['trials']
    print(f'PASS: VETO stays on SIT-BIP-0501 (F27d-c, F27e-a open). SR1-F28: Turn 1508 codec rejects honest '
          f'transcript-query proofs exactly when a pair repeats: q=16 {a16}/{n16}, q=81 {a81}/{n81} '
          f'(analytic {p_collide(16, half):.4f} / {p_collide(81, half):.7f}). Drop-duplicate patch accepts '
          f'tampered dropped values {t16}+{t81}/{a16 + a81}. R-T1: honest accepted {n16}/{n16} and {n81}/{n81}, '
          f'tamper refused {a16 + a81}/{a16 + a81}. One-row corruption: rebuild 0/{ct}, path reader {pa}/{ct}. Z3 {z}')
    log('done')


if __name__ == '__main__':
    main()

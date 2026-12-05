#!/usr/bin/env python3
'''SIT-BIP-0401 R20 conformance vectors and independent table rebuild.

Lane: 02 Architect, specs/drafts/. Advisory-depth rule only; full validation
is always safe.

R20 inputs (Turns 209, 213, 217): window n = 2016 blocks; k = blocks lacking
the canary, with unreadable or unavailable blocks counted as omissions;
one-sided exact Clopper-Pearson upper bound at alpha = 1e-3; attacker share
q = CP_upper(k, n) + 0.05; catch-up probability by Satoshi-Poisson or
Rosenfeld; annual loss over 2,628 attempts (exact or union bound) must be
<= 1e-3; depths 1..144. The canonical row is the maximum over the four
variants and the table ends at the smallest last numeric count.

R20.6 (clarification proposed here): the evaluator reads exactly the last
2,016 block records; a record missing from a short window counts as an
omission; any record outside {canary, no_canary, unreadable} is rejected.
'''
import hashlib
import json
import math
import os
import random
import struct
import subprocess
import sys
import time

N = 2016
ALPHA = 1e-3
FLOOR = 0.05
ATTEMPTS = 2628
TARGET = 1e-3
ZMAX = 144
KSCAN = 700
FULL = 'FULL_VALIDATION'
R20_PATH = 'specs/drafts/sit_bip_0401_r20_canonical_rule.py'
R20_DIGEST_PREFIX = 'a87cd0f76845cbbe'
LG = [math.lgamma(i + 1) for i in range(N + 1)]


def binom_cdf(k, n, p):
    if p <= 0.0:
        return 1.0
    if p >= 1.0:
        return 1.0 if k >= n else 0.0
    lp = math.log(p)
    lq = math.log1p(-p)
    base = LG[n]
    return math.fsum(math.exp(base - LG[i] - LG[n - i] + i * lp + (n - i) * lq)
                     for i in range(k + 1))


def cp_upper(k, n=N, alpha=ALPHA):
    if k >= n:
        return 1.0
    lo, hi = 0.0, 1.0
    for _ in range(200):
        if hi - lo <= 1e-15:
            break
        mid = 0.5 * (lo + hi)
        if binom_cdf(k, n, mid) > alpha:
            lo = mid
        else:
            hi = mid
    return hi


def poisson_catch(q, z):
    p = 1.0 - q
    if q >= p:
        return 1.0
    lam = z * q / p
    r = q / p
    terms = [1.0]
    for m in range(z + 1):
        pm = math.exp(-lam + m * math.log(lam) - LG[m])
        terms.append(-pm * (1.0 - r ** (z - m)))
    return max(0.0, math.fsum(terms))


def rosenfeld_catch(q, z):
    p = 1.0 - q
    if q >= p:
        return 1.0
    terms = [1.0]
    for m in range(z + 1):
        terms.append(-math.comb(m + z - 1, m) * (p ** z * q ** m - q ** z * p ** m))
    return max(0.0, math.fsum(terms))


def annual(pc, mode):
    if pc >= 1.0:
        return 1.0
    if mode == 'union':
        return min(1.0, ATTEMPTS * pc)
    return -math.expm1(ATTEMPTS * math.log1p(-pc))


CATCH = {'poisson': poisson_catch, 'rosenfeld': rosenfeld_catch}
VARIANTS = [('poisson', 'exact'), ('poisson', 'union'),
            ('rosenfeld', 'exact'), ('rosenfeld', 'union')]


def loss(model, mode, q, z):
    return annual(CATCH[model](q, z), mode)


def build(cps, model, mode):
    table = []
    z = 1
    for cp in cps:
        q = cp + FLOOR
        while z <= ZMAX and loss(model, mode, q, z) > TARGET:
            z += 1
        if z > ZMAX:
            break
        table.append(z)
    return table


def points(t):
    return [t[0], t[80], len(t) - 1]


def serializations(t):
    return {
        'json_default': json.dumps(t).encode(),
        'json_compact': json.dumps(t, separators=(',', ':')).encode(),
        'csv': ','.join(str(x) for x in t).encode(),
        'lines': chr(10).join(str(x) for x in t).encode(),
        'lines_trailing': ''.join(str(x) + chr(10) for x in t).encode(),
        'u8': bytes(t),
        'u16be': struct.pack('>%dH' % len(t), *t),
        'u16le': struct.pack('<%dH' % len(t), *t),
    }


def run_r20():
    if not os.path.exists(R20_PATH):
        return {'status': 'absent'}
    try:
        r = subprocess.run([sys.executable, R20_PATH], capture_output=True,
                           text=True, timeout=300)
    except subprocess.TimeoutExpired:
        return {'status': 'timeout'}
    except Exception as e:
        return {'status': 'error', 'detail': repr(e)[:200]}
    if r.returncode != 0:
        return {'status': 'exit_%d' % r.returncode}
    out = r.stdout
    pass_line = None
    for line in out.splitlines():
        if line.startswith('PASS'):
            pass_line = line[:400]
    i = out.find('{')
    if i < 0:
        return {'status': 'no_json', 'pass_line': pass_line}
    try:
        obj, _ = json.JSONDecoder().raw_decode(out[i:])
    except ValueError:
        return {'status': 'bad_json', 'pass_line': pass_line}
    tables = []
    hexes = []

    def walk(x, path):
        if isinstance(x, dict):
            for kk, vv in x.items():
                walk(vv, path + '/' + str(kk))
        elif isinstance(x, list):
            if len(x) >= 100 and all(isinstance(e, int) and not isinstance(e, bool) for e in x):
                tables.append((path, x))
            else:
                for j, e in enumerate(x):
                    walk(e, path + '[%d]' % j)
        elif isinstance(x, str) and len(x) == 64 and all(c in '0123456789abcdef' for c in x):
            hexes.append((path, x))

    walk(obj, '')
    return {'status': 'ok', 'tables': tables, 'hexes': hexes, 'pass_line': pass_line}


SYM = {'C': 'canary', 'O': 'no_canary', 'U': 'unreadable'}


def gen(length, omit, unread):
    '''Omissions spread over the first length-unread slots (floor-step rule);
    unreadable records occupy the final slots. Reproducible in any language.'''
    body = length - unread
    s = []
    for i in range(body):
        s.append('O' if (i + 1) * omit // body > i * omit // body else 'C')
    return ''.join(s) + 'U' * unread


def evaluate(records, table):
    for r in records:
        if r not in ('canary', 'no_canary', 'unreadable'):
            raise ValueError('bad record')
    w = records[-N:]
    k = sum(1 for r in w if r != 'canary') + (N - len(w))
    return k, (table[k] if k < len(table) else FULL)


def main():
    t0 = time.time()
    cps = [cp_upper(k) for k in range(KSCAN)]
    assert abs(cps[0] - (1.0 - ALPHA ** (1.0 / N))) < 1e-12
    variants = {}
    for model, mode in VARIANTS:
        t = build(cps, model, mode)
        assert len(t) < KSCAN, (model, mode)
        variants[model + '/' + mode] = t
    vp = {k: points(t) for k, t in variants.items()}
    assert vp['poisson/exact'] == [8, 12, 604], vp
    assert vp['poisson/union'] == [8, 12, 604], vp
    assert vp['rosenfeld/exact'] == [9, 14, 548], vp
    assert vp['rosenfeld/union'] == [9, 14, 548], vp
    kmax = min(len(t) for t in variants.values()) - 1
    T = [max(t[k] for t in variants.values()) for k in range(kmax + 1)]
    assert points(T) == [9, 14, 548]
    assert all(T[k] <= T[k + 1] for k in range(len(T) - 1))
    worst = 0.0
    for k in range(len(T)):
        q = cps[k] + FLOOR
        for model, mode in VARIANTS:
            l = loss(model, mode, q, T[k])
            assert l <= TARGET, (k, model, mode, l)
            worst = max(worst, l)
    build_s = time.time() - t0

    r20 = run_r20()
    cross = {'status': r20['status']}
    if 'pass_line' in r20:
        cross['pass_line'] = r20['pass_line']
    if r20['status'] == 'ok':
        cands = [(p, t) for p, t in r20['tables'] if len(t) == len(T) and t[0] == 9 and t[80] == 14]
        cross['candidate_paths'] = [p for p, _ in cands]
        matched = [p for p, t in cands if t == T]
        cross['matched_paths'] = matched
        if cands and not matched:
            p, t = cands[0]
            cross['first_diffs'] = [[k, t[k], T[k]] for k in range(len(T)) if t[k] != T[k]][:20]
        digs = [h for _, h in r20['hexes'] if h.startswith(R20_DIGEST_PREFIX)]
        cross['r20_digest'] = digs[0] if digs else None
        ser = serializations(T)
        cross['serializations_matching_r20_digest'] = [
            name for name, b in sorted(ser.items())
            if digs and hashlib.sha256(b).hexdigest() == digs[0]]
        cross['r20_table_located'] = bool(cands)
        assert not cands or matched, ('R20 table differs', cross.get('first_diffs'))

    windows = [
        ('all_canary', gen(2016, 0, 0)),
        ('k80', gen(2016, 80, 0)),
        ('k548', gen(2016, 548, 0)),
        ('k549', gen(2016, 549, 0)),
        ('turn208_fixture_588_plus_1_unreadable', gen(2016, 588, 1)),
        ('unreadable_equiv_547_plus_1', gen(2016, 547, 1)),
        ('short_window_2000_all_canary', gen(2000, 0, 0)),
        ('long_window_84_old_omissions_then_2016_canary', 'O' * 84 + 'C' * 2016),
        ('hiding_miner_h10_202_plus_10_honest', gen(2016, 212, 0)),
    ]
    vectors = []
    adv = {}
    for name, s in windows:
        recs = [SYM[c] for c in s]
        k, a = evaluate(recs, T)
        adv[name] = (k, a)
        vectors.append({'name': name, 'length': len(s), 'no_canary': s.count('O'),
                        'unreadable': s.count('U'),
                        'window_sha256': hashlib.sha256(s.encode()).hexdigest(),
                        'count': k, 'advice': a})
    assert adv['all_canary'] == (0, 9)
    assert adv['k80'] == (80, 14)
    assert adv['k548'] == (548, T[548])
    assert adv['k549'] == (549, FULL)
    assert adv['turn208_fixture_588_plus_1_unreadable'] == (589, FULL)
    assert adv['unreadable_equiv_547_plus_1'] == adv['k548']
    assert adv['short_window_2000_all_canary'] == (16, T[16])
    assert adv['long_window_84_old_omissions_then_2016_canary'] == (0, 9)
    assert adv['hiding_miner_h10_202_plus_10_honest'] == (212, T[212])
    assert adv['hiding_miner_h10_202_plus_10_honest'][0] >= 202

    rng = random.Random(20261205)
    perm_checks = 0
    for name, s in windows:
        if len(s) != N:
            continue
        base = adv[name]
        recs = [SYM[c] for c in s]
        for _ in range(64):
            rng.shuffle(recs)
            assert evaluate(recs, T) == base, name
            perm_checks += 1
    try:
        evaluate(['canary', 'orphan'], T)
        raise AssertionError('malformed record accepted')
    except ValueError:
        pass

    costs = []
    for e in [0.0, 0.005, 0.01, 0.02, 0.05, 0.10, 0.20]:
        k = int(round(e * N))
        costs.append({'honest_rate': e, 'k': k, 'r20_depth': T[k],
                      'poisson_exact_depth': variants['poisson/exact'][k],
                      'extra_vs_poisson': T[k] - variants['poisson/exact'][k]})

    vec_digest = hashlib.sha256(json.dumps(vectors, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    result = {
        'rule': 'SIT-BIP-0401 R20 + R20.6 evaluator clarification',
        'variant_points': vp,
        'canonical_points': points(T),
        'T_548': T[548],
        'worst_row_loss_all_models': worst,
        'independent_table_sha256_json_compact': hashlib.sha256(serializations(T)['json_compact']).hexdigest(),
        'r20_cross_check': cross,
        'vectors': vectors,
        'vectors_sha256': vec_digest,
        'permutation_checks': perm_checks,
        'depth_cost_at_honest_rates': costs,
        'build_seconds': round(build_s, 2),
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
        'scope': 'Independent Bernoulli omissions over 2,016 blocks; one-sided exact CP at 1e-3; q = CP + 5% floor; 2,628 attempts/yr; depths 1..144; counts beyond 548 mean full validation. Advisory only. Normative digest remains R20; the compact-JSON digest here is check-only.',
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0401 R20 vectors: canonical Z0/Z80/kmax=%d/%d/%d T548=%d; r20=%s located=%s matched=%s digest_ser=%s; vectors=%d sha256=%s; perms=%d; turn208=%s' % (
        T[0], T[80], len(T) - 1, T[548], cross['status'], cross.get('r20_table_located'),
        bool(cross.get('matched_paths')), cross.get('serializations_matching_r20_digest'),
        len(vectors), vec_digest[:16], perm_checks,
        adv['turn208_fixture_588_plus_1_unreadable'][1]))


if __name__ == '__main__':
    main()

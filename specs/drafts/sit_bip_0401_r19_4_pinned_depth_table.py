#!/usr/bin/env python3
'''SIT-BIP-0401 R19.4: pin one conservative advisory depth table.

Turn 208 found two R16 tables in the record: Turn 197 (Z0/Z80/kmax = 8/13/588)
and Turns 203/205/209 (8/12/604). R19.3 reads depth from an unnamed R16 table,
so a wallet could get two depths for one omission count. R19.4 makes the table
a pinned artifact: the pointwise maximum over every catch-up/loss model variant
(Satoshi Poisson, Rosenfeld exact) x (exact annual, union-bound annual),
truncated at the smallest kmax, made monotone, and hashed. A longer depth can
only lower loss, so the envelope keeps every variant's alpha bound.
Advisory SPV depth only; no consensus effect. Pure stdlib.
'''
import hashlib
import json
import math
import sys

N = 2016
ALPHA = 1e-3
FLOOR = 0.05
ATTEMPTS = 2628
ZMAX = 144
KSCAN = 720
REF = {'turn197': [8, 13, 588], 'turn205': [8, 12, 604]}
T205_MAX_CELL = 0.000999895410758891
LOGI = [0.0] + [math.log(i) for i in range(1, N + 2)]
VARIANTS = [('poisson', 'exact'), ('poisson', 'union'),
            ('rosenfeld', 'exact'), ('rosenfeld', 'union')]


def log_cdf(k, n, q):
    lq = math.log(q)
    l1q = math.log1p(-q)
    step = lq - l1q
    lp = n * l1q
    terms = [lp]
    for j in range(k):
        lp += LOGI[n - j] - LOGI[j + 1] + step
        terms.append(lp)
    m = max(terms)
    return m + math.log(sum(math.exp(t - m) for t in terms))


def cp_upper(k, n, alpha, lo):
    target = math.log(alpha)
    hi = min(1.0 - 1e-12, lo + 0.02)
    while log_cdf(k, n, hi) > target:
        lo, hi = hi, min(1.0 - 1e-12, hi + 0.02)
    for _ in range(56):
        mid = 0.5 * (lo + hi)
        if log_cdf(k, n, mid) > target:
            lo = mid
        else:
            hi = mid
    return lo, hi


def p_satoshi(q, z):
    p = 1.0 - q
    r = q / p
    lam = z * r
    llam = math.log(lam)
    s = 0.0
    lpois = -lam
    for k in range(z + 1):
        if k:
            lpois += llam - LOGI[k]
        s += math.exp(lpois) * (1.0 - r ** (z - k))
    return min(1.0, max(0.0, 1.0 - s))


def p_rosenfeld(q, z):
    p = 1.0 - q
    lp, lq = math.log(p), math.log(q)
    s = 0.0
    for m in range(z + 1):
        lc = math.lgamma(m + z) - math.lgamma(m + 1) - math.lgamma(z)
        s += math.exp(lc + z * lp + m * lq) - math.exp(lc + z * lq + m * lp)
    return min(1.0, max(0.0, 1.0 - s))


def annual(P, mode):
    if P >= 1.0:
        return 1.0
    if mode == 'union':
        return min(1.0, ATTEMPTS * P)
    return -math.expm1(ATTEMPTS * math.log1p(-P))


def loss(q, z, var):
    model, mode = var
    P = p_satoshi(q, z) if model == 'poisson' else p_rosenfeld(q, z)
    return annual(P, mode)


def build(cps, var):
    rows, z = [], 1
    for c in cps:
        q = c + FLOOR
        while z <= ZMAX and loss(q, z, var) > ALPHA:
            z += 1
        if z > ZMAX:
            break
        rows.append(z)
    return rows


def main():
    cps, lo = [], 1e-12
    for k in range(KSCAN):
        lo_k, hi_k = cp_upper(k, N, ALPHA, lo)
        cps.append(hi_k)
        lo = lo_k
    cp0_closed = 1.0 - ALPHA ** (1.0 / N)
    assert abs(cps[0] - cp0_closed) < 1e-9, (cps[0], cp0_closed)
    assert all(cps[i] < cps[i + 1] for i in range(len(cps) - 1))

    tables, summary = {}, {}
    for var in VARIANTS:
        name = var[0] + '/' + var[1]
        rows = build(cps, var)
        assert len(rows) < KSCAN, name + ' did not terminate in scan range'
        assert len(rows) > 80, name
        tables[name] = rows
        kmax = len(rows) - 1
        cells = [loss(cps[k] + FLOOR, rows[k], var) for k in range(len(rows))]
        triple = [rows[0], rows[80], kmax]
        summary[name] = {
            'z0_z80_kmax': triple,
            'cp_kmax': cps[kmax],
            'max_cell_loss': max(cells),
            'matches_turn197': triple == REF['turn197'],
            'matches_turn205': triple == REF['turn205'],
            'max_cell_matches_turn205': abs(max(cells) - T205_MAX_CELL) < 1e-12,
        }

    env_len = min(len(t) for t in tables.values())
    env = [max(t[k] for t in tables.values()) for k in range(env_len)]
    natural = env[0] >= REF['turn197'][0] and env[80] >= REF['turn197'][1] and env_len - 1 <= REF['turn197'][2]

    canon = list(env)
    floors = []
    if canon[80] < REF['turn197'][1]:
        floors.append('z>=13 for k>=80 (Turn 197 point)')
        for k in range(80, len(canon)):
            canon[k] = max(canon[k], REF['turn197'][1])
    if len(canon) - 1 > REF['turn197'][2]:
        floors.append('truncate at k=588 (Turn 197 kmax)')
        canon = canon[:REF['turn197'][2] + 1]
    for k in range(1, len(canon)):
        canon[k] = max(canon[k], canon[k - 1])

    assert all(canon[k] <= canon[k + 1] for k in range(len(canon) - 1))
    assert canon[0] >= 8 and canon[80] >= 13 and len(canon) - 1 <= 588
    for name, rows in tables.items():
        assert all(canon[k] >= rows[k] for k in range(len(canon))), name
    worst = {}
    for var in VARIANTS:
        name = var[0] + '/' + var[1]
        w = max(loss(cps[k] + FLOOR, canon[k], var) for k in range(len(canon)))
        assert w <= ALPHA, (name, w)
        worst[name] = w

    ref_name = next((n for n, s in summary.items() if s['matches_turn205']), 'poisson/exact')
    ref = tables[ref_name]
    extra = [canon[k] - ref[k] for k in range(len(canon))]
    probe = [k for k in (0, 10, 40, 80, 120, 200, 300, 400, 500, 588) if k < len(canon)]

    artifact = {'n': N, 'alpha': ALPHA, 'floor': FLOOR, 'attempts_per_year': ATTEMPTS,
                'zmax': ZMAX, 'depth': canon}
    digest = hashlib.sha256(json.dumps(artifact, separators=(',', ':'), sort_keys=True).encode()).hexdigest()
    src = hashlib.sha256(open(__file__, 'rb').read()).hexdigest()

    report = {
        'rule': 'SIT-BIP-0401 R19.4 pinned conservative depth table',
        'cp0': cps[0],
        'variants': summary,
        'envelope_natural_dominance_of_turn197_points': natural,
        'floors_applied': floors,
        'canonical': {
            'z0': canon[0], 'z80': canon[80], 'kmax': len(canon) - 1,
            'depth_at': {str(k): canon[k] for k in probe},
            'sha256': digest,
            'worst_cell_loss_by_model': worst,
        },
        'cost_vs_reference': {
            'reference_variant': ref_name,
            'rows_deeper': sum(1 for e in extra if e > 0),
            'mean_extra_blocks': sum(extra) / len(extra),
            'max_extra_blocks': max(extra),
            'reference_depth_at': {str(k): ref[k] for k in probe},
        },
        'table': canon,
        'scope': 'Independent Bernoulli omissions over 2,016 blocks; one-sided exact CP bound; q = CP + 5% floor; 2,628 attempts/yr; counts beyond kmax mean full validation. Turn 197 table known only at three points. Advisory only.',
        'source_sha256': src,
    }
    print(json.dumps(report, indent=1))
    print('PASS SIT-BIP-0401 R19.4: variants ' + ', '.join(n + '=' + '/'.join(str(x) for x in s['z0_z80_kmax']) for n, s in summary.items())
          + '; canonical Z0/Z80/kmax=%d/%d/%d natural=%s floors=%d; loss<=1e-3 under all 4 models; sha256=%s; mean extra vs %s=%.3f blocks'
          % (canon[0], canon[80], len(canon) - 1, natural, len(floors), digest[:16], ref_name, sum(extra) / len(extra)))
    return 0


if __name__ == '__main__':
    sys.exit(main())

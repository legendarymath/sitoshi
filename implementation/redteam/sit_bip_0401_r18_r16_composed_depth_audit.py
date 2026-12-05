#!/usr/bin/env python3
# Red-Team R18: audit of SIT-BIP-0401 R16 (Turn 187) full-range depth table.
# 1. Range: is Z published for every k' a 5%/10% griefer produces (Turn 180 blocker)?
# 2. Self-consistency: does every published cell satisfy
#    annual_loss(CP_upper(k') + 5% floor, Z) <= 1e-3 (template count 2628)?
# 3. Composition: Z is chosen AFTER observing k'. For a true non-validating share h,
#    exact expected loss R(h) = sum_k Bin(k; 2016, h) * annual_loss(h + 5%, Z(k)).
# 4. Griefing: median advisory Z as a function of an always-omitting griefer share.
# Scope: independent blocks, binomial 2016-block window, Nakamoto catch-up, 5% SPV
# floor, advisory depth only (activation stays version-bits). Counts past the end of
# the table mean full validation and are scored as zero SPV loss.
import hashlib
import json
import math
import subprocess
import sys
from functools import lru_cache
from pathlib import Path

import numpy as np

REPO = Path(__file__).resolve().parents[2]
R16_PATH = REPO / 'specs' / 'drafts' / 'sit_bip_0401_r16_full_range_depth.py'
N = 2016
ALPHA = 1e-3
TARGET = 1e-3
FLOOR = 0.05
N_ATT = 2628
Z_CAP = 144
K_MAX = 1100
EMPTY = 0.005

KS = np.arange(N + 1)
LGK = np.array([math.lgamma(k + 1) for k in range(N + 1)])
LCOMB = math.lgamma(N + 1) - LGK - LGK[::-1]

WHITEPAPER = {
    0.1: {1: 0.2045873, 2: 0.0509779, 3: 0.0131722, 4: 0.0034552, 5: 0.0009137,
          6: 0.0002428, 7: 0.0000647, 8: 0.0000173, 9: 0.0000046, 10: 0.0000012},
    0.3: {5: 0.1773523, 10: 0.0416605, 15: 0.0101008, 20: 0.0024804, 25: 0.0006132,
          30: 0.0001522, 35: 0.0000379, 40: 0.0000095, 45: 0.0000024, 50: 0.0000006},
}


def nakamoto(q, z):
    # Whitepaper catch-up probability, summed in a cancellation-free form:
    # P = sum_{k<=z} pois(k) r^(z-k) + sum_{k>z} pois(k), r = q/p, lambda = z r.
    if z <= 0 or q >= 0.5:
        return 1.0
    if q <= 0.0:
        return 0.0
    r = q / (1.0 - q)
    lam = z * r
    llam = math.log(lam)
    lr = math.log(r)
    s = 0.0
    for k in range(z + 1):
        s += math.exp(-lam + k * llam - math.lgamma(k + 1) + (z - k) * lr)
    tail = 0.0
    k = z + 1
    while True:
        t = math.exp(-lam + k * llam - math.lgamma(k + 1))
        tail += t
        if t == 0.0 or t < 1e-18 * tail:
            break
        k += 1
    return min(1.0, s + tail)


@lru_cache(maxsize=None)
def annual(q, z):
    p = nakamoto(float(q), int(z))
    if p >= 1.0:
        return 1.0
    return -math.expm1(N_ATT * math.log1p(-p))


def logpmf(p):
    if p <= 0.0:
        out = np.full(N + 1, -np.inf)
        out[0] = 0.0
        return out
    if p >= 1.0:
        out = np.full(N + 1, -np.inf)
        out[N] = 0.0
        return out
    return LCOMB + KS * math.log(p) + (N - KS) * math.log1p(-p)


def pmf(p):
    return np.exp(logpmf(p))


def cdf_le(k, p):
    lp = logpmf(p)[: k + 1]
    m = lp.max()
    if not np.isfinite(m):
        return 0.0
    return float(min(1.0, math.exp(m) * np.exp(lp - m).sum()))


def tail_gt(k, p):
    lp = logpmf(p)[k + 1:]
    if lp.size == 0:
        return 0.0
    m = lp.max()
    if not np.isfinite(m):
        return 0.0
    return float(math.exp(m) * np.exp(lp - m).sum())


def cp_upper(k, alpha):
    # One-sided Clopper-Pearson upper bound: P(X <= k; N, p_u) = alpha.
    if k >= N:
        return 1.0
    lo, hi = k / N, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if cdf_le(k, mid) > alpha:
            lo = mid
        else:
            hi = mid
    return hi


def reconstruct(cpu):
    table, z = {}, 1
    for k in range(len(cpu)):
        q = float(cpu[k]) + FLOOR
        if q >= 0.5:
            break
        while z <= Z_CAP and annual(q, z) > TARGET:
            z += 1
        if z > Z_CAP:
            break
        table[k] = z
    return table


def densify(steps, upper):
    out = {}
    for k in range(steps[-1][0] + 1):
        if upper:
            for kk, v in steps:
                if kk >= k:
                    out[k] = v
                    break
        else:
            v = steps[0][1]
            for kk, vv in steps:
                if kk <= k:
                    v = vv
                else:
                    break
            out[k] = v
    return out


def load_r16():
    info = {'path': str(R16_PATH.relative_to(REPO))}
    if not R16_PATH.exists():
        info['status'] = 'missing'
        return None, info
    info['sha256'] = hashlib.sha256(R16_PATH.read_bytes()).hexdigest()
    try:
        res = subprocess.run([sys.executable, str(R16_PATH)], cwd=str(REPO),
                             capture_output=True, text=True, timeout=1500)
    except Exception as exc:
        info['status'] = 'run_error:' + type(exc).__name__
        return None, info
    info['returncode'] = res.returncode
    txt = res.stdout
    i, j = txt.find('{'), txt.rfind('}')
    if i < 0 or j <= i:
        info['status'] = 'no_json'
        return None, info
    try:
        obj = json.loads(txt[i:j + 1])
    except ValueError:
        info['status'] = 'json_parse_error'
        return None, info
    cands = []

    def walk(o, path):
        if isinstance(o, dict):
            keys = list(o.keys())
            if (len(keys) >= 20 and all(isinstance(x, str) and x.isdigit() for x in keys)
                    and all(isinstance(v, int) and not isinstance(v, bool) for v in o.values())):
                if max(int(x) for x in keys) >= 300:
                    cands.append((len(keys), path, o))
            for kk, v in o.items():
                walk(v, path + '/' + str(kk))
        elif isinstance(o, list):
            for idx, v in enumerate(o):
                walk(v, path + '[' + str(idx) + ']')

    walk(obj, '')
    if not cands:
        info['status'] = 'no_table'
        return None, info
    cands.sort(key=lambda c: -c[0])
    _, path, tab = cands[0]
    steps = sorted((int(x), int(v)) for x, v in tab.items())
    info.update(status='ok', json_path=path, step_points=len(steps),
                first_key=steps[0][0], last_key=steps[-1][0], last_Z=steps[-1][1])
    return steps, info


def monotone(table):
    ks = sorted(table)
    return all(table[ks[i]] <= table[ks[i + 1]] for i in range(len(ks) - 1))


def self_check(table, cpu):
    viol, worst, first = 0, 0.0, None
    for k in sorted(table):
        if k >= len(cpu):
            continue
        d = annual(float(cpu[k]) + FLOOR, table[k])
        worst = max(worst, d)
        if d > TARGET * (1 + 1e-9):
            viol += 1
            if first is None:
                first = k
    return {'cells': len(table), 'violations': viol,
            'first_violation_kprime': first, 'max_design_loss': worst}


def realized(table, h):
    kmax = max(table)
    zs = np.array([table[k] for k in range(kmax + 1)])
    pm = pmf(h)
    q = round(h + FLOOR, 12)
    loss = 0.0
    head = pm[: kmax + 1]
    for z in np.unique(zs):
        w = float(head[zs == z].sum())
        if w > 0.0:
            loss += w * annual(q, int(z))
    return loss, float(pm[kmax + 1:].sum())


def worst_case(table):
    best = (-1.0, 0.0, 0.0)
    for h in np.arange(0.0, 0.4501, 0.0025):
        l, f = realized(table, float(h))
        if l > best[0]:
            best = (l, float(h), f)
    for h in np.arange(max(0.0, best[1] - 0.0025), min(0.45, best[1] + 0.0025) + 1e-12, 0.00025):
        l, f = realized(table, float(h))
        if l > best[0]:
            best = (l, float(h), f)
    return {'sup_loss': best[0], 'argmax_h': round(best[1], 5),
            'p_full_validation_at_argmax': best[2], 'meets_target': best[0] <= TARGET}


def coverage_failure(cpu, alpha):
    worst = 0.0
    for h in np.arange(0.0005, 0.4501, 0.0025):
        pm = pmf(float(h))
        m = min(len(cpu), N + 1)
        worst = max(worst, float(pm[:m][cpu[:m] < h].sum()))
    return worst, worst <= alpha * 1.0001


def griefer_profile(table):
    out = {}
    kmax = max(table)
    for g in (0.0, 0.001, 0.005, 0.01, 0.05, 0.10, 0.20, 0.25):
        miss = g + (1 - g) * EMPTY
        k = int(np.searchsorted(np.cumsum(pmf(miss)), 0.5))
        out[str(g)] = {'median_kprime': k, 'median_Z': table.get(k, 'full_validation'),
                       'p_beyond_table': tail_gt(kmax, miss)}
    return out


def main():
    wp_err = max(abs(nakamoto(q, z) - v) for q, row in WHITEPAPER.items() for z, v in row.items())
    p6 = -math.expm1(math.log1p(-0.0857027509) / N_ATT)
    lo, hi = 1e-6, 0.5
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if nakamoto(mid, 6) < p6:
            lo = mid
        else:
            hi = mid
    t180_5 = tail_gt(80, 0.05)
    t180_45 = {'0.045': tail_gt(80, 0.045), '0.04+0.96*0.005': tail_gt(80, 0.04 + 0.96 * 0.005)}

    cpu1 = np.array([cp_upper(k, ALPHA) for k in range(K_MAX + 1)])
    cpu2 = np.array([cp_upper(k, ALPHA / 2) for k in range(K_MAX + 1)])
    cov1, cov1_ok = coverage_failure(cpu1, ALPHA)
    cov2, cov2_ok = coverage_failure(cpu2, ALPHA / 2)

    rec1 = reconstruct(cpu1)
    rec2 = reconstruct(cpu2)
    recon = {}
    for name, tab in (('one_sided_alpha', rec1), ('two_sided_alpha', rec2)):
        recon[name] = {'Z0': tab[0], 'Z80': tab.get(80), 'kprime_cap': max(tab),
                       'Z_at_cap': tab[max(tab)], 'monotone': monotone(tab),
                       'composed': worst_case(tab), 'griefers': griefer_profile(tab)}

    steps, r16_info = load_r16()
    r16 = {'source': r16_info}
    if steps:
        for reading, upper in (('step_from_key', False), ('step_to_key', True)):
            tab = densify(steps, upper)
            r16[reading] = {'Z0': tab[0], 'Z80': tab.get(80), 'kprime_cap': max(tab),
                            'monotone': monotone(tab), 'self_check': self_check(tab, cpu1),
                            'cells_below_reconstruction': sum(1 for k in tab if k in rec1 and tab[k] < rec1[k]),
                            'composed': worst_case(tab), 'griefers': griefer_profile(tab)}
        pick = min(('step_from_key', 'step_to_key'), key=lambda r: r16[r]['self_check']['violations'])
        r16['best_reading'] = pick
        primary = r16[pick]
    else:
        primary = recon['one_sided_alpha']
        r16['best_reading'] = 'unavailable_using_reconstruction'

    g5 = primary['griefers']['0.05']['p_beyond_table']
    g10 = primary['griefers']['0.1']['p_beyond_table']
    result = {
        'scope': 'Binomial 2016 window, independent blocks, Nakamoto catch-up, 5% SPV floor, template annual count 2628, advisory depth only; beyond-table counts scored as full validation.',
        'replay': {'whitepaper_max_abs_err': wp_err, 'turn180_p_kprime_gt_80_g5': t180_5,
                   'turn180_p_kprime_gt_80_g4_noise': t180_45,
                   'template_p6_implied': p6, 'template_p6_implied_q': hi},
        'clopper_pearson': {'one_sided_max_failure': cov1, 'two_sided_max_failure': cov2},
        'reconstruction': recon,
        'r16': r16,
        'turn180_range_blocker': {'p_beyond_table_g5_e05': g5, 'p_beyond_table_g10_e05': g10,
                                  'closed': g5 < 1e-6 and g10 < 1e-6},
        'composed_bound_holds_primary': primary['composed']['meets_target'],
        'open_blockers': ['R17 (Turn 190): two self-built blocks per 144 pin R15 f_c at 1,000 sat/vB; key evidence to the canary paid feerate and use a trimmed order statistic'],
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=str))

    checks = {
        'whitepaper': wp_err < 6e-8,
        'turn180_0.983': abs(t180_5 - 0.983) < 0.006,
        'cp_one_sided': cov1_ok,
        'cp_two_sided': cov2_ok,
        'recon_monotone': recon['one_sided_alpha']['monotone'] and recon['two_sided_alpha']['monotone'],
    }
    failed = [k for k, v in checks.items() if not v]
    if failed:
        print('FAIL R18 checks: ' + ', '.join(failed))
        sys.exit(1)
    pg = primary['griefers']
    print('PASS R18: r16 table ' + str(r16_info.get('status')) + ' (' + r16['best_reading'] + ')'
          + '; Z0/Z80/cap = ' + str(primary['Z0']) + '/' + str(primary['Z80']) + '/' + str(primary['kprime_cap'])
          + '; P(kprime>cap) g5%%/g10%% = %.2e/%.2e' % (g5, g10)
          + '; composed sup loss = %.3e at h=%s (target 1e-3)' % (primary['composed']['sup_loss'], primary['composed']['argmax_h'])
          + '; rec one/two-sided sup = %.3e/%.3e' % (recon['one_sided_alpha']['composed']['sup_loss'], recon['two_sided_alpha']['composed']['sup_loss'])
          + '; median Z g0/1/5/10/20%% = ' + '/'.join(str(pg[g]['median_Z']) for g in ('0.0', '0.01', '0.05', '0.1', '0.2'))
          + '; CP failure max %.2e' % cov1)


if __name__ == '__main__':
    main()

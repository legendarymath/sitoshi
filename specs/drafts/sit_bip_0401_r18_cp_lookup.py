#!/usr/bin/env python3
"""SIT-BIP-0401 R18: Clopper-Pearson-equivalent depth lookup for thin canary evidence.

Rule text (replaces R17.3):
  R18.1  Let n be the number of decisive blocks in the 2,016-block window (blocks that
         either include the canary or carry R17.1 paid-feerate evidence against it),
         and k the number of evidenced omissions among them.
  R18.2  q_hat = CP_upper(k, n; alpha = 1e-3) (one-sided exact binomial bound).
         Advisory depth Z = Z_R16(j*) with j* = min { j : CP_upper(j, 2016) >= q_hat }.
         If no R16 row satisfies this, advise full validation.
  R18.3  At n = 2016, j* = k, so R16 is unchanged.

The R16 table is rebuilt here from its stated rule: Z(k') is the least Z <= 144 with
annual_loss(CP_upper(k',2016) + 5%, Z) <= 1e-3 over 2,628 attempts, where per-attempt
loss is the Bitcoin whitepaper catch-up probability.

Pure standard library: no numpy types can reach json.dumps (the Turn 202 failure).
"""
import hashlib
import json
import math
import sys
from bisect import bisect_left

ALPHA = 1e-3
N_FULL = 2016
SPV_FLOOR = 0.05
ANNUAL_ATTEMPTS = 2628
LOSS_TARGET = 1e-3
Z_CAP = 144
N_SET = [2016, 1008, 504, 252, 144, 100, 72, 50, 20]
DIVISOR_N = [n for n in N_SET if N_FULL % n == 0]
H_GRID = [i * 0.0025 for i in range(0, 161)]  # 0 .. 0.40


def _logsumexp(xs):
    m = max(xs)
    return m + math.log(math.fsum(math.exp(x - m) for x in xs))


def log_pmf_list(n, p, kmax):
    lp = math.log(p)
    lq = math.log1p(-p)
    cur = n * lq
    out = [cur]
    for i in range(kmax):
        cur += math.log((n - i) / (i + 1)) + lp - lq
        out.append(cur)
    return out


def binom_cdf(k, n, p):
    if k >= n or p <= 0.0:
        return 1.0
    if p >= 1.0:
        return 0.0
    return min(1.0, math.exp(_logsumexp(log_pmf_list(n, p, k))))


def pmf_vector(n, p):
    if p <= 0.0:
        return [1.0] + [0.0] * n
    if p >= 1.0:
        return [0.0] * n + [1.0]
    return [math.exp(x) for x in log_pmf_list(n, p, n)]


_cp_cache = {}


def cp_upper(k, n, alpha=ALPHA):
    key = (k, n)
    if key in _cp_cache:
        return _cp_cache[key]
    if k >= n:
        val = 1.0
    else:
        lo, hi = k / n, 1.0
        for _ in range(64):
            mid = 0.5 * (lo + hi)
            if binom_cdf(k, n, mid) > alpha:
                lo = mid
            else:
                hi = mid
        val = hi  # cdf(k,n,hi) <= alpha: conservative side
    _cp_cache[key] = val
    return val


def nakamoto(q, z):
    if q >= 0.5:
        return 1.0
    p = 1.0 - q
    lam = z * q / p
    s = 1.0
    pois = math.exp(-lam)
    r = q / p
    for k in range(z + 1):
        if k > 0:
            pois *= lam / k
        s -= pois * (1.0 - r ** (z - k))
    return min(1.0, max(0.0, s))


_annual_cache = {}


def annual_loss(q, z):
    key = (round(q, 12), z)
    if key in _annual_cache:
        return _annual_cache[key]
    p = nakamoto(q, z)
    val = 1.0 if p >= 1.0 else -math.expm1(ANNUAL_ATTEMPTS * math.log1p(-p))
    _annual_cache[key] = val
    return val


def build_r16():
    rows, cps = [], []
    z, k = 1, 0
    while True:
        c = cp_upper(k, N_FULL)
        q = c + SPV_FLOOR
        while z <= Z_CAP and annual_loss(q, z) > LOSS_TARGET:
            z += 1
        if z > Z_CAP:
            break
        rows.append(z)
        cps.append(c)
        k += 1
    return rows, cps


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def main():
    rows, cps = build_r16()
    kmax = len(rows) - 1
    require(kmax >= 0, 'empty R16 table')
    require(all(cps[i] < cps[i + 1] for i in range(kmax)), 'R16 bounds not strictly increasing')
    require(all(rows[i] <= rows[i + 1] for i in range(kmax)), 'R16 depth not monotone')
    cell_losses = [annual_loss(cps[j] + SPV_FLOOR, rows[j]) for j in range(kmax + 1)]
    max_cell = max(cell_losses)
    require(max_cell <= LOSS_TARGET, 'R16 cell exceeds loss target')

    def r18(k, n):
        qh = cp_upper(k, n)
        j = bisect_left(cps, qh)
        if j > kmax:
            return None, None
        return rows[j], cps[j]

    def resc(k, n):
        kp = (2 * k * N_FULL + n) // (2 * n)
        if kp > kmax:
            return None, None
        return rows[kp], cps[kp]

    per_n = {}
    identity_ok = True
    for n in N_SET:
        z18, b18, zrs, brs = [], [], [], []
        beyond = False
        for k in range(n + 1):
            if beyond:
                z18.append(None); b18.append(None)
            else:
                z, b = r18(k, n)
                if z is None:
                    beyond = True
                z18.append(z); b18.append(b)
            z, b = resc(k, n)
            zrs.append(z); brs.append(b)
        if n == N_FULL:
            for k in range(kmax + 1):
                if z18[k] != rows[k]:
                    identity_ok = False
            if any(z18[k] is not None for k in range(kmax + 1, n + 1)):
                identity_ok = False
        shorter = 0
        for k in range(n + 1):
            a, r = z18[k], zrs[k]
            if r is None and a is not None:
                shorter += 1
            elif a is not None and r is not None and a < r:
                shorter += 1
        cov18, covrs, loss18, lossrs = [], [], [], []
        for h in H_GRID:
            pm = pmf_vector(n, h)
            f18 = math.fsum(pm[k] for k in range(n + 1) if b18[k] is not None and b18[k] < h)
            frs = math.fsum(pm[k] for k in range(n + 1) if brs[k] is not None and brs[k] < h)
            l18 = math.fsum(pm[k] * annual_loss(h + SPV_FLOOR, z18[k]) for k in range(n + 1) if z18[k] is not None and pm[k] > 0)
            lrs = math.fsum(pm[k] * annual_loss(h + SPV_FLOOR, zrs[k]) for k in range(n + 1) if zrs[k] is not None and pm[k] > 0)
            cov18.append(f18); covrs.append(frs); loss18.append(l18); lossrs.append(lrs)
        i18 = max(range(len(H_GRID)), key=lambda i: cov18[i])
        irs = max(range(len(H_GRID)), key=lambda i: covrs[i])
        j18 = max(range(len(H_GRID)), key=lambda i: loss18[i])
        jrs = max(range(len(H_GRID)), key=lambda i: lossrs[i])
        first_full = next((k for k in range(n + 1) if z18[k] is None), None)
        per_n[str(n)] = {
            'r18_z_at_k0': z18[0],
            'rescale_z_at_k0': zrs[0],
            'q_hat_k0': cp_upper(0, n),
            'r18_first_full_validation_k': first_full,
            'r18_shorter_than_rescale_count': shorter,
            'r18_cov_fail_sup': cov18[i18], 'r18_cov_fail_argmax_h': H_GRID[i18],
            'rescale_cov_fail_sup': covrs[irs], 'rescale_cov_fail_argmax_h': H_GRID[irs],
            'r18_loss_sup': loss18[j18], 'r18_loss_argmax_h': H_GRID[j18],
            'rescale_loss_sup': lossrs[jrs], 'rescale_loss_argmax_h': H_GRID[jrs],
        }

    require(identity_ok, 'R18 differs from R16 at n=2016')
    for n in N_SET:
        d = per_n[str(n)]
        require(d['r18_cov_fail_sup'] <= ALPHA + 1e-6, 'R18 coverage failure > alpha at n=%d' % n)
        require(d['r18_loss_sup'] <= ALPHA + max_cell + 1e-9, 'R18 loss bound violated at n=%d' % n)
    for n in DIVISOR_N:
        require(per_n[str(n)]['r18_shorter_than_rescale_count'] == 0, 'R18 shorter than rescale at divisor n=%d' % n)
    require(per_n['50']['rescale_cov_fail_sup'] > ALPHA, 'rescaling defect not reproduced at n=50')

    report = {
        'rule': 'SIT-BIP-0401 R18.2 CP-equivalent lookup',
        'params': {'alpha': ALPHA, 'n_full': N_FULL, 'spv_floor': SPV_FLOOR,
                   'annual_attempts': ANNUAL_ATTEMPTS, 'loss_target': LOSS_TARGET, 'z_cap': Z_CAP,
                   'h_grid': '0..0.40 step 0.0025'},
        'r16_replica': {'kmax': kmax, 'z0': rows[0], 'z80': rows[80] if kmax >= 80 else None,
                        'z_at_kmax': rows[kmax], 'cp0': cps[0], 'cp_kmax': cps[kmax],
                        'max_cell_loss': max_cell,
                        'turn197_reference': {'z0': 8, 'z80': 13, 'kmax': 588}},
        'identity_at_2016': identity_ok,
        'per_n': per_n,
        'scope': 'Independent Bernoulli omissions among n decisive blocks; one-sided exact CP bounds by bisection; whitepaper catch-up loss; full-validation advice scored as zero loss; h sup taken over a 161-point grid. Advisory SPV depth only, no consensus effect.',
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    d50 = per_n['50']
    print('PASS SIT-BIP-0401 R18: R16 replica kmax=%d Z0/Z_kmax=%d/%d identity@2016 ok; n=50 k=0 R18 Z=%s vs rescale Z=%s; '
          'cov fail n=50 R18=%.3e rescale=%.3e; loss sup n=50 R18=%.3e rescale=%.3e; max R18 cov fail over n=%.3e'
          % (kmax, rows[0], rows[kmax], d50['r18_z_at_k0'], d50['rescale_z_at_k0'],
             d50['r18_cov_fail_sup'], d50['rescale_cov_fail_sup'], d50['r18_loss_sup'], d50['rescale_loss_sup'],
             max(per_n[str(n)]['r18_cov_fail_sup'] for n in N_SET)))
    return 0


if __name__ == '__main__':
    sys.exit(main())

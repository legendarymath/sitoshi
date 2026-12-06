#!/usr/bin/env python3
'''Red-Team 0304-R652-F1: independent check of SIT-BIP-0304 R6.5.2 and the operand range alpha must cover.

R6.5.2 (Turn 1861) counts above-band FE-1 operand bytes in the L1 ceiling at slope alpha <= ALPHA_PUB per byte.
It derives C_STAR_BAND_PUB = floor6(c_band(1591, ALPHA_PUB)) = 550467/500000. This audit:
  A  rebuilds the stock knapsack with a different exact algorithm (a running max over each residue class, not
     the binary doubling of R6.4/R6.5) and models above-band bytes as an unbounded item of weight 1. It must
     reproduce c_band, C_STAR_BAND_PUB and the 1.2000021x witness exactly;
  B  solves again with the R5 encoding cap (operand <= ENC_MAX_OP, so <= ENC_MAX_OP - L_TOP(C) above-band
     bytes per disclosure) and reports whether the cap changes L1;
  C  for every C in [1591, 1779], reports the operand length needed by the block that sets the limit,
     L_req(C) = C - 906 + X(C), and the relative alpha headroom left at C_STAR_BAND_PUB;
  D  runs Z3 on that block: unsat at C_STAR_BAND_PUB, sat at C_STAR_PUB, sat just above the critical slope.

Finding 0304-R652-F1 (measurement range). R6.5.2's ceiling needs r_FE(L) - r_FE(L_TOP) <= alpha (L - L_TOP)
for every above-band operand. R6.5.1-d only requires alpha trials to reach C' - 906 bytes (685 B at 1,591 WU).
The operand in the block that sets the limit is longer than that, and the model counts every byte up to
ENC_MAX_OP at alpha. Demand R6.5.2-f: alpha is the worst slope measured from L_TOP over operands up to
ENC_MAX_OP, across >= 8 paired trials. A row without that coverage is RESUBMIT. FE-1 is not in v0.9, so this
blocks FE-1 adoption only. The v0.9 release blocker is still W2-F1.
'''
import hashlib
import importlib.util
import json
import math
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
R64P = DR / 'sit_bip_0304_r6_4_gate_d_closure.py'
R5P = DR / 'sit_bip_0304_r5_per_check_charge_gate.py'
R652P = DR / 'sit_bip_0304_r6_5_2_above_band_filler_ceiling.py'
C_FE, W_FIXED, C_CAP = 1591, 906, 1779
PUB_STAR_BAND = F(550467, 500000)


def log(m):
    print('[rt-r652 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(name, path):
    require(Path(path).exists(), 'missing %s' % path)
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def floor6(x):
    return F((x.numerator * 10 ** 6) // x.denominator, 10 ** 6)


def unbounded(items, room, base=None):
    '''Exact unbounded knapsack (capacity form), computed by a running max over each residue class (no binary doubling).'''
    best = np.zeros(room + 1, dtype=np.int64) if base is None else base.copy()
    for w, v in items:
        require(w > 0 and v > 0, 'bad item')
        for r in range(min(w, room + 1)):
            seg = best[r::w]
            k = np.arange(seg.size, dtype=np.int64) * np.int64(v)
            best[r::w] = np.maximum.accumulate(seg - k) + k
    return best


def zq(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def main():
    M = load('r64_rt652', R64P)
    Q = load('r652_rt652', R652P)
    line = next((s for s in R5P.read_text().splitlines() if s.startswith('MIN_OP, ENC_MAX_OP =')), None)
    require(line is not None, 'R5 operand bounds moved')
    MIN_OP, ENC_MAX_OP = (int(x) for x in line.split('=')[1].split('#')[0].split(','))
    require(C_FE - W_FIXED == 685 and M.FE_WU == C_FE, 'band top moved')
    room, alpha = M.ROOM, M.ALPHA_PUB
    lim = F(6, 5) * M.FAL_H
    stock_vals = [M.RHO_FD1_PUB, F(1), M.W_ML, M.W_SLH]
    D = 1
    for x in stock_vals + [alpha, lim]:
        D = math.lcm(D, x.denominator)
    LD, aD = int(lim * D), int(alpha * D)
    require(F(LD) == lim * D and F(aD) == alpha * D, 'scaling not integral')
    stock = []
    for w, x in zip((M.FD_WU, M.FAL_WU, M.ML_WU, M.SLH_WU), stock_vals):
        require((x * D).denominator == 1, 'item scaling')
        stock.append((w, int(x * D)))
    report = {'audit': 'Red-Team 0304-R652-F1: independent R6.5.2 band ceiling, ENC_MAX_OP cap, alpha range',
              'source_sha256': sha(__file__), 'r6_5_2_sha256': sha(R652P), 'r6_4_sha256': sha(R64P),
              'r5_sha256': sha(R5P), 'ENC_MAX_OP': ENC_MAX_OP, 'MIN_OP': MIN_OP}

    # Part A: independent rebuild
    best0 = unbounded(stock, room)
    bestA = unbounded([(1, aD)], room, base=best0)
    S = Q.setup()
    bt, Dt = S['best'], S['D']
    require(D % Dt == 0, 'scale mismatch')
    require(bool(np.array_equal(best0, bt.astype(np.int64) * (D // Dt))), 'stock knapsack differs from R6.5 envelope')
    idx = np.arange(room + 1, dtype=np.int64)
    v = best0 - idx * np.int64(aD)
    pm = np.maximum.accumulate(v)
    require(bool(np.array_equal(pm + idx * np.int64(aD), bestA)), 'filler item != prefix form')

    def cband(bx, C):
        nmax = room // C
        arr = bx[room - C * np.arange(1, nmax + 1, dtype=np.int64)].tolist()
        bn = bd = None
        for n in range(1, nmax + 1):
            num = LD - int(arr[n - 1])
            if bn is None or num * bd < bn * n:
                bn, bd = num, n
        require(bn > 0, 'nonpositive ceiling C=%d' % C)
        return F(bn, bd * D), bd

    def worst(bx, C, m):
        w = F(int(bx[room]), D)
        for n in range(1, room // C + 1):
            w = max(w, n * m + F(int(bx[room - C * n]), D))
        return w / lim * F(6, 5)

    cb, nb = cband(bestA, C_FE)
    star = floor6(cb)
    require(cb == S['cband_pub'] and nb == S['cband_argn'], 'c_band differs from R6.5.2: %s vs %s' % (cb, S['cband_pub']))
    require(star == S['star'] == PUB_STAR_BAND, 'C_STAR_BAND_PUB differs: %s' % star)
    n_w = room // C_FE
    X_w = room - n_w * C_FE
    require((n_w, X_w) == (2513, 799), 'witness geometry')
    ratio_w = (n_w * M.C_STAR_PUB + X_w * alpha) / lim * F(6, 5)
    require(ratio_w > F(6, 5), 'witness does not overrun')
    w_star = worst(bestA, C_FE, star)
    w_over = worst(bestA, C_FE, cb + F(1, 10 ** 9))
    require(w_star <= F(6, 5) < w_over, 'band ceiling not exact')
    log('A: independent knapsack == R6.5 envelope; c_band %.9f n=%d star %s; witness %.9fx; +1e-9 -> %.9fx'
        % (float(cb), nb, star, float(ratio_w), float(w_over)))
    report['partA'] = {'c_band_exact': str(cb), 'binding_n': nb, 'C_STAR_BAND_PUB': str(star),
                       'witness_ratio': float(ratio_w), 'witness_exact': str(ratio_w),
                       'witness_operand_bytes': (C_FE - W_FIXED) + X_w,
                       'worst_at_star': float(w_star), 'worst_at_cb_plus_1e-9': float(w_over),
                       'stock_knapsack_algorithm': 'residue-class running max (independent of R6.4 doubling)'}

    # Part B: encoding cap per disclosure
    def cband_cap(C):
        cap = ENC_MAX_OP - (C - W_FIXED)
        require(cap > 0, 'cap')
        bn = bd = None
        nwin = 0
        for n in range(1, room // C + 1):
            R = room - C * n
            lo = R - cap * n
            if lo <= 0:
                mx = int(pm[R])
            else:
                mx = int(v[lo:R + 1].max())
                nwin += 1
            num = LD - (mx + R * aD)
            if bn is None or num * bd < bn * n:
                bn, bd = num, n
        return F(bn, bd * D), bd, cap, nwin

    capped = {}
    for C in (C_FE, 1642, C_CAP):
        cc, ncap, cap, nwin = cband_cap(C)
        cu, nu = cband(bestA, C)
        require(cc >= cu, 'capped below uncapped at C=%d' % C)
        capped[C] = {'cap_bytes_per_disclosure': cap, 'c_band_uncapped': str(cu), 'c_band_capped': str(cc),
                     'binding_n_uncapped': nu, 'binding_n_capped': ncap,
                     'cap_changes_floor6': bool(floor6(cc) != floor6(cu)), 'n_where_cap_binds': nwin}
    require(not capped[C_FE]['cap_changes_floor6'], 'cap moves L1 at 1591')
    log('B: ENC_MAX_OP=%d, cap %d B/disclosure at 1591; floor6 unchanged by cap at C=%s'
        % (ENC_MAX_OP, capped[C_FE]['cap_bytes_per_disclosure'], [C for C in capped if not capped[C]['cap_changes_floor6']]))
    report['partB_cap'] = {str(k): x for k, x in capped.items()}

    # Part C: operand length the binding block needs
    rows = []
    for C in range(C_FE, C_CAP + 1):
        cu, nu = cband(bestA, C)
        R = room - C * nu
        seg = v[:R + 1]
        Rp = int(np.flatnonzero(seg == seg.max()).max())
        X = R - Rp
        rows.append({'C': C, 'binding_n': nu, 'slack_R': R, 'stock_wu_used': Rp, 'filler_X': X,
                     'L_band_top': C - W_FIXED, 'L_req': C - W_FIXED + X,
                     'fits_one_operand': bool(C - W_FIXED + X <= ENC_MAX_OP)})
    L_req_max = max(r['L_req'] for r in rows)
    r0 = rows[0]
    require(r0['L_req'] > r0['L_band_top'], 'binding block at 1591 needs no above-band bytes')
    nb0, Rp0, X0 = r0['binding_n'], r0['stock_wu_used'], r0['filler_X']
    a_crit = (lim - nb0 * star - F(int(best0[Rp0]), D)) / X0
    LDt = S['LD']

    def cb_at(a):
        return Q.c_band(Q.band_fill(bt, Dt, a), LDt, C_FE, room)[0]

    steps = 0
    if cb_at(a_crit) < star:
        lo_a, hi_a = alpha, a_crit
        while steps < 24:
            mid = F(round(((lo_a + hi_a) / 2) * 10 ** 15), 10 ** 15)
            if cb_at(mid) >= star:
                lo_a = mid
            else:
                hi_a = mid
            steps += 1
        a_crit = lo_a
    a_hi = a_crit * (1 + F(1, 10 ** 6))
    require(cb_at(a_hi) < star, 'no overrun above critical slope')
    head = a_crit / alpha - 1
    log('C: L_req(1591)=%d B (alpha range per R6.5.1-d: %d B); max L_req %d B; alpha_crit %.10f vs ALPHA_PUB %.10f (headroom %.3e, bisect %d)'
        % (r0['L_req'], r0['L_band_top'], L_req_max, float(a_crit), float(alpha), float(head), steps))
    report['partC_operand_range'] = {'rows_1591_1642_1779': [rows[0], rows[1642 - C_FE], rows[-1]],
                                    'L_req_at_1591': r0['L_req'], 'r6_5_1_d_alpha_range_at_1591': r0['L_band_top'],
                                    'L_req_max_over_C': L_req_max,
                                    'all_fit_one_operand': all(r['fits_one_operand'] for r in rows),
                                    'alpha_crit_at_star': str(a_crit), 'alpha_crit_float': float(a_crit),
                                    'ALPHA_PUB': str(alpha), 'relative_alpha_headroom': float(head),
                                    'bisection_steps': steps}

    # Part D: Z3
    def z3_block(m, a, n=None, cap=None, timeout=30000):
        nn, X, f, ml, s, fd = z3.Ints('n X f ml s fd')
        sol = z3.Solver()
        sol.set('timeout', timeout)
        sol.add(nn >= 1, X >= 0, f >= 0, ml >= 0, s >= 0, fd >= 0,
                nn * C_FE + X + f * M.FAL_WU + ml * M.ML_WU + s * M.SLH_WU + fd * M.FD_WU <= room)
        if n is not None:
            sol.add(nn == n)
        if cap is not None:
            sol.add(X <= cap * nn)
        work = (z3.ToReal(nn) * zq(m) + z3.ToReal(X) * zq(a) + z3.ToReal(f) + z3.ToReal(ml) * zq(M.W_ML)
                + z3.ToReal(s) * zq(M.W_SLH) + z3.ToReal(fd) * zq(M.RHO_FD1_PUB))
        sol.add(work > zq(lim))
        return str(sol.check())

    cap0 = ENC_MAX_OP - (C_FE - W_FIXED)
    zr = {'fixed_n_star': z3_block(star, alpha, n=nb0, cap=cap0),
          'fixed_n_C_STAR_PUB': z3_block(M.C_STAR_PUB, alpha, n=nb0, cap=cap0),
          'star_alpha_hi': z3_block(star, a_hi, n=(nb0 if steps == 0 else None), cap=cap0),
          'free_n_star_capped': z3_block(star, alpha, cap=cap0, timeout=20000)}
    require(zr['fixed_n_star'] == 'unsat', 'z3 overrun at C_STAR_BAND_PUB: %s' % zr['fixed_n_star'])
    require(zr['fixed_n_C_STAR_PUB'] == 'sat', 'z3 misses the witness: %s' % zr['fixed_n_C_STAR_PUB'])
    require(zr['star_alpha_hi'] == 'sat' if steps == 0 else zr['star_alpha_hi'] != 'unsat', 'z3 alpha_hi: %s' % zr['star_alpha_hi'])
    require(zr['free_n_star_capped'] != 'sat', 'z3 free search overruns C_STAR_BAND_PUB')
    log('D: z3 %s' % zr)
    report['partD_z3'] = dict(zr, note='unknown = timeout on the free search; Part A/B exact DP is the proof')

    report['finding'] = ('0304-R652-F1 CONFIRMED: R6.5.2 arithmetic is reproduced independently and the ENC_MAX_OP cap '
                         'does not change L1, but the block that sets L1 needs one %d-byte operand while R6.5.1-d only '
                         'requires alpha to be measured up to %d B; the unbounded model counts alpha on every byte up to %d B; '
                         'relative alpha headroom at C_STAR_BAND_PUB is %.3e' % (r0['L_req'], r0['L_band_top'], ENC_MAX_OP, float(head)))
    report['demand'] = ['R6.5.2-f: alpha = max over trials and L in (L_TOP, ENC_MAX_OP] of (r_FE(L) - r_FE(L_TOP))/(L - L_TOP), '
                        'with >= 8 paired trials; rows without coverage up to ENC_MAX_OP are RESUBMIT',
                        'The REPRICE path at C_prime must measure that slope from L_TOP(C_prime) = C_prime - 906 up to ENC_MAX_OP, not stop at the band top']
    report['remaining_release_blockers'] = ['W2-F1: SIT-BIP-0001 W2 lemma and T-005B admission must adopt W2-e (bound the PQ-charged share only; subtract stock BIP-340/ECDSA checks)']
    report['nonblocking_open_items'] = ['0304-R652-F1: FE-1 adoption needs alpha measured over [L_TOP, ENC_MAX_OP] (R6.5.2-f)',
                                        'T-0501-RH consumer-host shards (ks_h, np_h, r_h)']
    report['scope'] = ('Exact rational knapsack in the R6.4 model (x86 stock weights, rho = RHO_FD1_PUB), with above-band bytes modelled '
                       'linearly at slope alpha. No FE-1 decoder timing here. The finding concerns where alpha is measured, not a measured '
                       'overrun. Charges are block space paid to miners. v0.9 unaffected.')
    runtime = time.monotonic() - T0
    require(runtime < 400, 'runtime %.1f s' % runtime)
    report.update({'status': 'PASS', 'runtime_s': round(runtime, 2), 'z3_version': z3.get_version_string()})
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R652-F1 | c_band %.9f n=%d == R6.5.2 | star %s | witness %.7fx | cap %d B/disclosure, L1 unchanged | '
          'L_req(1591)=%d B vs alpha range %d B; max L_req %d B | alpha headroom %.3e | z3 %s/%s/%s/%s | %.1f s'
          % (float(cb), nb, star, float(ratio_w), cap0, r0['L_req'], r0['L_band_top'], L_req_max, float(head),
             zr['fixed_n_star'], zr['fixed_n_C_STAR_PUB'], zr['star_alpha_hi'], zr['free_n_star_capped'], runtime))


if __name__ == '__main__':
    main()

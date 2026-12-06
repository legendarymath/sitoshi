#!/usr/bin/env python3
'''SIT-BIP-0001 W3.2: exact charge check plus confidence-bound timing verdicts for W3-d.

0 consensus bytes. W3.1 (Turn 1875) passed with an SLH-DSA paired metric of 0.9994. By
construction that metric equals (T_a/H*) * kappa_a * rho_a, where kappa_a = 4M/(1.2*C_a*N_a)
is a consensus constant and rho_a is the in-mix / in-panel per-check cost ratio. For the
algorithm that sets H*, T_a/H* = 1 and kappa_SLH = 0.999915, so W3.1-b's point-median rule
has 0.0085% structural headroom and timer noise decides its verdict. W3.2 splits W3-d:
  (a) charge sufficiency and minimality are checked exactly, with no timing;
  (b) timing judges only rho_a, using a distribution-free one-sided order-statistic bound.
This script reruns the unmodified W3.1 panel in a subprocess and reanalyses its raw rounds.
W3.1's JSON report is located inside its stdout (native libraries loaded by W3.1 may write
extra text to the same stream); any such extra text is recorded in the output, not dropped.
'''
import hashlib
import json
import math
import random
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
W31 = ROOT / 'specs' / 'drafts' / 'sit_bip_0001_w3_1_same_run_native_panel.py'
WU = 4_000_000
R = Fr(6, 5)
G = 50
N_S = 1024
CHARGE = {'ML-DSA-44': 3256, 'Falcon-padded-512': 1446, 'SLH-DSA-128s': 6721}
REF = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-128s': 496}
SINGLE = {'mix_ml256': ('ML-DSA-44', 256), 'mix_fa512': ('Falcon-padded-512', 512),
          'mix_slh64': ('SLH-DSA-128s', 64)}
MIX_ALL = {'ML-DSA-44': 64, 'Falcon-padded-512': 128, 'SLH-DSA-128s': 32}
ALPHA = Fr(1, 20)
BOOT = 20000
NOISE_OK = ('W3-d paired PQ-share metric', 'mutant SLH charge not flagged')
W31_KEYS = ('rounds', 'fails', 'Hstar_ms')
fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def fmed(xs):
    s = sorted(Fr(x) for x in xs)
    n = len(s)
    return s[n // 2] if n % 2 else (s[n // 2 - 1] + s[n // 2]) / 2


def binom_cdf(k, n):
    if k < 0:
        return Fr(0)
    return sum(Fr(math.comb(n, i), 2 ** n) for i in range(k + 1))


def os_rank(n, alpha):
    # largest k with P(Bin(n,1/2) <= k-1) <= alpha; the k-th smallest is a lower bound on the median
    k = 0
    while k + 1 <= n and binom_cdf(k, n) <= alpha:
        k += 1
    return k


# ---------------------------------------------------------------- Part A: exact charge algebra
def part_a():
    out = {}
    for a in CHARGE:
        C, N = CHARGE[a], REF[a]
        kap = Fr(WU) / (R * C * N)
        cmin = -(-5 * WU // (6 * N))
        kmut = Fr(WU) / (R * (C - 1) * N)
        need(kap <= 1, 'kappa > 1 for ' + a)
        need(C == cmin, 'charge is not the exact minimum for ' + a)
        need(kmut > 1, 'C-1 not flagged for ' + a)
        out[a] = {'C': C, 'N_ref': N, 'kappa': kap, 'headroom': 1 - kap, 'C_min': cmin,
                  'kappa_at_C_minus_1': kmut}
    k6717 = Fr(WU) / (R * 6717 * REF['SLH-DSA-128s'])
    need(k6717 > 1, 'W3.1 timing mutant 6717 WU not flagged algebraically')
    return out, k6717


# ---------------------------------------------------------------- Part B: Z3 lemmas
def part_z3():
    res = {}
    T, H, k, rho, m = z3.Reals('T H k rho m')
    base = [H > 0, T > 0, T <= H, k > 0, k <= 1, rho > 0, m * H == T * k * rho]
    s = z3.Solver()
    s.add(base + [rho <= 1, m > 1])
    res['decomposition_bound'] = str(s.check())
    s = z3.Solver()
    s.add(base + [T == H, m > 1])
    res['control_rho_unbounded'] = str(s.check())
    w = z3.Reals('w1 w2 w3')
    mm = z3.Reals('m1 m2 m3')
    s = z3.Solver()
    s.add([x >= 0 for x in w] + [z3.Sum(w) == 1] + [x <= 1 for x in mm])
    s.add(z3.Sum([w[i] * mm[i] for i in range(3)]) > 1)
    res['convex_mix_bound'] = str(s.check())
    for a in CHARGE:
        c = z3.Int('c')
        s = z3.Solver()
        s.add(c >= 1, c < CHARGE[a], 6 * c * REF[a] >= 5 * WU)
        res['smaller_safe_charge_' + a] = str(s.check())
    need(res['decomposition_bound'] == 'unsat', 'Z3 decomposition bound')
    need(res['control_rho_unbounded'] == 'sat', 'Z3 control')
    need(res['convex_mix_bound'] == 'unsat', 'Z3 convex mix bound')
    for a in CHARGE:
        need(res['smaller_safe_charge_' + a] == 'unsat', 'Z3 minimal charge ' + a)
    return res


# ---------------------------------------------------------------- Part C: rerun W3.1 unchanged
def extract_w31(out):
    '''Locate W3.1's indent=1 JSON report (a top-level object starting at column 0) inside stdout.
    Returns (report, prefix_text, trailing_lines). Raises if no complete report is present.'''
    dec = json.JSONDecoder()
    lines = out.split(chr(10))
    off = 0
    for ln in lines:
        if ln.rstrip(chr(13)) == '{':
            try:
                d, end = dec.raw_decode(out, off)
            except ValueError:
                d = None
            if isinstance(d, dict) and all(key in d for key in W31_KEYS):
                tail = [t for t in out[end:].splitlines() if t.strip()]
                return d, out[:off], tail
        off += len(ln) + 1
    raise ValueError('no complete W3.1 JSON report (object with %s) found in stdout' % (W31_KEYS,))


def run_w31():
    res = subprocess.run([sys.executable, str(W31)], capture_output=True, text=True,
                         timeout=160, cwd=str(ROOT))
    try:
        d, prefix, tail = extract_w31(res.stdout)
    except Exception as e:
        raise RuntimeError('W3.1 output not parseable (rc=%d, %d stdout bytes): %s | stdout head %r | stdout tail %r | stderr %s' % (
            res.returncode, len(res.stdout), e, res.stdout[:600], res.stdout[-600:], res.stderr[-1500:]))
    summaries = [t for t in tail if t.startswith(('PASS: W3.1 |', 'FAIL: W3.1 |'))]
    need(len(summaries) == 1, 'W3.1 summary line missing or duplicated (%d found)' % len(summaries))
    summary = summaries[0] if summaries else None
    extra = [t for t in tail if t != summary]
    pre = prefix.strip()
    if pre:
        notes.append('W3.1 stdout carried %d non-report bytes before its JSON report (recorded, not parsed): %r' % (len(pre), pre[:300]))
    if extra:
        notes.append('W3.1 stdout carried %d non-report lines after its JSON report (recorded, not parsed): %r' % (len(extra), extra[:5]))
    if summary is not None:
        need(summary.startswith('PASS') == (d.get('status') == 'PASS'), 'W3.1 summary status disagrees with its JSON status')
    expected_rc = 0 if not d.get('fails') else 1
    need(res.returncode == expected_rc, 'W3.1 return code %d does not match its reported fails (expected %d)' % (res.returncode, expected_rc))
    info = {'stdout_prefix_bytes': len(pre), 'stdout_prefix_head': pre[:300],
            'stdout_extra_lines': extra[:20]}
    return d, summary, res.returncode, info


def analyse(d, kappa):
    rounds = d['rounds']
    n = len(rounds)
    need(n >= 16, 'fewer than 16 rounds')

    def tn(nm):
        return [rd['thread_cpu_ns'][nm] for rd in rounds]

    ref_med = {a: fmed(tn('ref_' + a)) for a in REF}
    H = max(ref_med.values())
    Halg = max(ref_med, key=ref_med.get)
    dP = R * H / WU
    t_s = fmed(tn('schnorr_1024')) / N_S
    m_h = (t_s / G) / dP
    need(m_h >= 1, 'm_h < 1')
    need(abs(float(H) / 1e6 - d['Hstar_ms']) < 1e-6, 'H* differs from W3.1 output')
    k = os_rank(n, ALPHA)
    need(k >= 1, 'too few rounds for an order-statistic bound')
    conf = 1 - binom_cdf(k - 1, n)
    rng = random.Random(0x5173)
    idx_sets = [[rng.randrange(n) for _ in range(n)] for _ in range(BOOT)]

    def verdict(per):
        s = sorted(per)
        lo, hi, md = s[k - 1], s[n - k], fmed(per)
        fl = [float(x) for x in per]
        over = 0
        for ix in idx_sets:
            b = sorted(fl[i] for i in ix)
            bm = b[n // 2] if n % 2 else (b[n // 2 - 1] + b[n // 2]) / 2
            if bm > 1:
                over += 1
        v = 'FAIL' if lo > 1 else ('MARGINAL' if hi > 1 else 'PASS')
        return {'median': md, 'lower_bound': lo, 'upper_bound': hi,
                'rel_half_width': (hi - lo) / (2 * md), 'rounds_over_1': sum(1 for x in per if x > 1),
                'w32_verdict': v, 'w31b_point_rule': 'pass' if md <= 1 else 'fail',
                'w31b_bootstrap_false_fail_rate': over / BOOT}

    out, med_single = {}, {}
    for mn, (a, c) in SINGLE.items():
        WP = CHARGE[a] * c
        diffs = [Fr(rd['thread_cpu_ns'][mn] - rd['thread_cpu_ns']['schnorr_1024']) for rd in rounds]
        per = [x / (dP * WP) for x in diffs]
        rho = [(x / c) / (ref_med[a] / REF[a]) for x in diffs]
        ToH = ref_med[a] / H
        ident = all(per[i] == rho[i] * ToH * kappa[a] for i in range(n))
        need(ident, 'exact decomposition identity fails for ' + mn)
        e = verdict(per)
        rs = sorted(rho)
        e.update({'algorithm': a, 'W_P': WP, 'T_over_Hstar': ToH, 'kappa': kappa[a],
                  'structural_headroom': 1 - kappa[a] * ToH, 'rho_median': fmed(rho),
                  'rho_lower_bound': rs[k - 1], 'rho_upper_bound': rs[n - k],
                  'identity_exact_all_rounds': ident})
        med_single[a] = e['median']
        out[mn] = e

    WP = sum(CHARGE[a] * c for a, c in MIX_ALL.items())
    per = [Fr(rd['thread_cpu_ns']['mix_all'] - rd['thread_cpu_ns']['schnorr_1024']) / (dP * WP) for rd in rounds]
    e = verdict(per)
    pred = sum(Fr(CHARGE[a] * c, WP) * med_single[a] for a, c in MIX_ALL.items())
    e.update({'W_P': WP, 'convex_prediction_from_singles': pred,
              'cross_algorithm_interference': e['median'] - pred})
    out['mix_all'] = e
    for mn, e in out.items():
        need(e['w32_verdict'] != 'FAIL', 'W3.2 FAIL (lower bound > 1) for ' + mn)
    return {'n_rounds': n, 'order_stat_rank': k, 'confidence': conf, 'Hstar_ns': H, 'Hstar_panel': Halg,
            'm_h': m_h, 'mixes': out}


def main():
    A, k6717 = part_a()
    Z = part_z3()
    d, w31_line, w31_rc, w31_io = run_w31()
    other = [f for f in d.get('fails', []) if not f.startswith(NOISE_OK)]
    need(not other, 'W3.1 non-timing failures: %s' % other)
    kappa = {a: A[a]['kappa'] for a in A}
    S = analyse(d, kappa)
    mx = S['mixes']
    out = {
        'spec': 'SIT-BIP-0001 W3.2: exact charge algebra + order-statistic timing verdicts for W3-d; 0 consensus bytes',
        'part_a_charges': A, 'w31_timing_mutant_6717_kappa': k6717,
        'z3': Z,
        'w31_rerun': {'returncode': w31_rc, 'status': d.get('status'), 'fails': d.get('fails'),
                      'summary': w31_line, 'w31_sha256': hashlib.sha256(W31.read_bytes()).hexdigest(),
                      'stdout_prefix_bytes': w31_io['stdout_prefix_bytes'],
                      'stdout_prefix_head': w31_io['stdout_prefix_head'],
                      'stdout_extra_lines': w31_io['stdout_extra_lines'],
                      'meta': {k: v for k, v in d.get('meta', {}).items() if k != 'cargo_lock'}},
        'analysis': S,
        'rule_text': {
            'W3.2-a': 'Charge sufficiency is algebraic: kappa_a = 4,000,000/(1.2*C_a*N_a) <= 1 with C_a = ceil(5*4,000,000/(6*N_a)) the exact minimum (C_a - 1 gives kappa > 1). Checked with exact rationals and Z3; no timing. Underpricing claims are settled here.',
            'W3.2-b': 'Decomposition: the W3-d metric of a single-algorithm mix equals (T_a/H*_h)*kappa_a*rho_a exactly, with T_a <= H*_h by definition; a multi-algorithm mix is the W_P-weighted convex combination. Only rho_a (per-check cost inside a mixed block over per-check cost in its homogeneous reference panel) is empirical.',
            'W3.2-c': 'Timing verdicts use the distribution-free one-sided order-statistic bound on the median at >= 95% over >= 16 paired order-balanced rounds (16 rounds: 5th and 12th smallest, 96.2%). FAIL iff the lower bound > 1; MARGINAL iff the interval straddles 1 (reported with its half-width as the host resolution delta_h; does not disqualify); PASS otherwise. Replaces W3.1-b point-median rule.',
            'W3.2-d': 'T-005 timing reports are actionable iff they state the composition and the same lower bound exceeds 1, or W3.2-a fails for a stated charge.',
            'W3.2-e': 'Constitution wording: every PQ-charged WU verifies at <= 1.2x the honest-block rate, by exact charge algebra plus a measured interference factor whose lower confidence bound is <= 1 on qualified hosts; resolution delta_h is published per host.',
            'W3.2-f': 'Freeze: the W-series (W1, W2, W3, W3.1, W3.2; 5 turns) is frozen for v0.10 per directive 9. Further changes go to v0.11.'
        },
        'scope': 'One pinned server core via the unmodified W3.1 panel. Exact algebra and Z3 are host-free. Cross-algorithm interference is measured only on the one fixed mix_all composition. Sighash, legacy ECDSA and quadratic-sighash worst cases enter only through T_stock(4M). No consumer or ARM64 hosts. v0.9 unaffected.',
        'notes': notes, 'fails': fails,
        'status': 'PASS' if not fails else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=lambda x: round(float(x), 9) if isinstance(x, Fr) else str(x)))
    s = mx['mix_slh64']
    print('%s: W3.2 | kappa ML %.6f FA %.6f SLH %.6f | 6717WU kappa %.5f | H* %s | m_h %.3f | slh med %.5f CI[%.5f,%.5f] %s rho %.5f | W3.1-b false-fail %.3f | ml %s fa %s all %s | z3 %s | %.1f s' % (
        out['status'], float(kappa['ML-DSA-44']), float(kappa['Falcon-padded-512']), float(kappa['SLH-DSA-128s']),
        float(k6717), S['Hstar_panel'], float(S['m_h']), float(s['median']), float(s['lower_bound']),
        float(s['upper_bound']), s['w32_verdict'], float(s['rho_median']), s['w31b_bootstrap_false_fail_rate'],
        mx['mix_ml256']['w32_verdict'], mx['mix_fa512']['w32_verdict'], mx['mix_all']['w32_verdict'],
        '/'.join(Z.values()), out['runtime_s']))
    sys.exit(0 if not fails else 1)


if __name__ == '__main__':
    main()

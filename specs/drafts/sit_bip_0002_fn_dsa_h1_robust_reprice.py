#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5.F1: robust Falcon-512 reprice for Red-Team FN-DSA-H1 (HashToPoint nonce grinding).

RECEIPT_KIND = ARCHITECT_RULE. 0 new consensus bytes. One consensus constant changes:
the charged weight of one Falcon-512 check, C_FALCON, from 1,446 WU to 1,468 WU.

Why. H1 (T2027) shows a spender can re-sign until HashToPoint needs 10 SHAKE256 squeeze
blocks instead of the honest mean of ~8.59. On a verifier whose HashToPoint is variable-time
this inflates per-check work by delta ~1.04%, 24x the 0.0434% slack at 1,446 WU. Red-Team's
printed fix, 1,461 WU, covers the measured delta with only ~0.07 percentage points to spare, so
the next noisy rerun could move it again (the ratchet FE-1 closed with 1.5x headroom in F8/F9).
R6.5.F1 applies that precedent once:

  R6.5.F1-1  C_FALCON = smallest C with floor(4e6/C) * (1 + 1.5*delta_arch) <= 1.2*H = 2767.2,
             delta_arch = max archived H1 delta (1.042%). Result: 1,468 WU, 2,724 checks/block.
  R6.5.F1-2  b_max = 10 is a hard ceiling, not a grinding-budget choice: P(B >= 11) < 2^-128 exactly.
  R6.5.F1-3  Reopen only if H1, run unchanged, measures delta above slack(1468) = 1.5859%, or a
             verified non-x86 verifier class does. Noise below that never moves the price.

The script runs H1 unchanged, recomputes the block-count tails with exact integers, cross-checks
H1's own reprice function, and proves the price with Z3. Exit 0 iff every check passes.
'''
import hashlib, json, math, subprocess, sys, time
from fractions import Fraction
from math import comb
from pathlib import Path

import z3

RECEIPT_KIND = 'ARCHITECT_RULE'
ROOT = Path(__file__).resolve().parents[2]
H1 = ROOT / 'implementation/redteam/fn_dsa_512_h1_hash_to_point_nonce_grinding_audit.py'
NL = chr(10)
N, Q = 512, 12289
ACC, WORD = 5 * Q, 1 << 16
WPB = 68
BLOCK_WU, H_STOCK = 4_000_000, 2306
LIMIT = Fraction(6 * H_STOCK, 5)
C_OLD, C_REDTEAM, C_FROZEN = 1446, 1461, 1468
HEADROOM = Fraction(3, 2)
DELTA_ARCHIVE = {'T2027_prior_run': Fraction(1042, 100000), 'T2027_rerun': Fraction(103659, 10000000)}
T0 = time.time()


def log(m):
    print(f'[fn-dsa-r65f1 {time.time() - T0:6.2f}s] {m}', file=sys.stderr, flush=True)


def checks_at(c):
    return BLOCK_WU // c


def fits(c, d):
    return checks_at(c) * (1 + d) <= LIMIT


def price(d):
    c = C_OLD
    while not fits(c, d):
        c += 1
    return c


def slack(c):
    return LIMIT / checks_at(c) - 1


def tail(b):
    '''Exact P(B >= b): fewer than 512 kept words among the first 68*(b-1) words.'''
    n = WPB * (b - 1)
    if n < N:
        return Fraction(1)
    r = WORD - ACC
    num = sum(comb(n, i) * ACC ** i * r ** (n - i) for i in range(0, N))
    return Fraction(num, WORD ** n)


def flog2(fr):
    if fr == 0:
        return float('-inf')
    return math.log2(fr.numerator) - math.log2(fr.denominator)


def frac(x):
    return Fraction(x).limit_denominator(10 ** 12)


def z3_breach(c, d):
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n * c <= BLOCK_WU, (n + 1) * c > BLOCK_WU,
          z3.ToReal(n) * (1 + z3.RealVal(f'{d.numerator}/{d.denominator}'))
          > z3.RealVal(f'{LIMIT.numerator}/{LIMIT.denominator}'))
    return str(s.check())


def run_h1():
    t = time.time()
    p = subprocess.run([sys.executable, str(H1)], cwd=str(ROOT), capture_output=True, text=True, timeout=900)
    lines = p.stdout.splitlines()
    rep, tag = None, ''
    try:
        s = lines.index('{')
        e = len(lines) - 1 - lines[::-1].index('}')
        rep = json.loads(NL.join(lines[s:e + 1]))
    except (ValueError, json.JSONDecodeError) as exc:
        log(f'H1 parse error {exc!r}')
    for ln in lines:
        if ln.startswith('PASS: FN-DSA-H1') or ln.startswith('FAIL: FN-DSA-H1'):
            tag = ln
    return p.returncode, rep, tag, round(time.time() - t, 2), p.stderr[-600:]


def main():
    checks = {}
    h1_sha = hashlib.sha256(H1.read_bytes()).hexdigest()
    rc, rep, tag, secs, err = run_h1()
    log(f'H1 rc {rc} {secs}s | {tag[:220]}')
    ok_rep = isinstance(rep, dict)
    checks['G1_h1_rc0_pass_no_fails'] = bool(rc == 0 and ok_rep and rep.get('fails') == [] and tag.startswith('PASS'))
    if not ok_rep:
        rep = {}
    d_live = frac(rep.get('delta_binding', 1.0))

    checks['G2_h1_constants_and_reprice_agree'] = bool(
        rep.get('checks_at_1446') == checks_at(C_OLD) == 2766
        and abs(float(rep.get('limit', 0)) - float(LIMIT)) < 1e-9
        and rep.get('reprice_wu') == price(d_live))

    t9, t10, t11 = tail(9), tail(10), tail(11)
    l9, l10, l11 = flog2(t9), flog2(t10), flog2(t11)
    exact = rep.get('exact', {}) if isinstance(rep.get('exact'), dict) else {}
    h1_l10 = exact.get('log2_p_ge10')
    checks['G3_exact_tails_bmax10_hard'] = bool(
        tail(8) == 1 and t9 < 1 and h1_l10 is not None and abs(l10 - float(h1_l10)) <= 0.01
        and l11 < -128 and exact.get('b_max_grindable') == 10)
    log(f'tails log2 P(B>=9) {l9:.4f} P(B>=10) {l10:.2f} P(B>=11) {l11:.1f}')

    d_arch = max(DELTA_ARCHIVE.values())
    d_design = HEADROOM * d_arch
    c_design = price(d_design)
    checks['G4_design_price_is_frozen'] = bool(c_design == C_FROZEN and not fits(C_FROZEN - 1, d_design))
    checks['G5_live_delta_within_frozen_slack'] = bool(fits(C_FROZEN, d_live))
    checks['G6_old_price_breached_live'] = bool(not fits(C_OLD, d_live))

    z = {'Z1_design_breach_at_1468': z3_breach(C_FROZEN, d_design),
         'Z2_design_breach_at_1467': z3_breach(C_FROZEN - 1, d_design),
         'Z3_live_breach_at_1468': z3_breach(C_FROZEN, d_live),
         'Z4_live_breach_at_1446': z3_breach(C_OLD, d_live)}
    z_exp = {'Z1_design_breach_at_1468': 'unsat', 'Z2_design_breach_at_1467': 'sat',
             'Z3_live_breach_at_1468': 'unsat', 'Z4_live_breach_at_1446': 'sat'}
    checks['G7_z3_as_expected'] = z == z_exp
    log(f'z3 {z}')

    s_old, s_rt, s_fr = slack(C_OLD), slack(C_REDTEAM), slack(C_FROZEN)
    fails = [k for k, v in checks.items() if not v]
    verdict = 'R65F1_FALCON_1468_READY_FOR_REDTEAM_SIGNOFF' if not fails else 'R65F1_HELD'
    report = dict(
        spec='SIT-BIP-0002 R6.5.F1 robust Falcon-512 reprice (closes FN-DSA-H1)',
        receipt_kind=RECEIPT_KIND, new_consensus_bytes=0, constant_changed='C_FALCON 1446 -> 1468 WU',
        h1=dict(rc=rc, secs=secs, sha256=h1_sha, pass_line=tag[:300], verdict=rep.get('verdict'),
                keccak_block_ns=rep.get('keccak_block_ns'), t_verify_ns=(rep.get('liboqs') or {}).get('t_verify_ns'),
                delta_vartime=rep.get('delta_vartime'), err_tail=err if rc != 0 else ''),
        delta_live=float(d_live), delta_archive_max=float(d_arch), delta_design=float(d_design),
        prices={'stock': C_OLD, 'redteam_h1': C_REDTEAM, 'r65f1_frozen': C_FROZEN, 'h1_live_reprice': rep.get('reprice_wu'),
                'design_recomputed': c_design},
        checks_per_block={'1446': checks_at(C_OLD), '1461': checks_at(C_REDTEAM), '1468': checks_at(C_FROZEN)},
        slack={'1446': float(s_old), '1461': float(s_rt), '1468': float(s_fr)},
        headroom_ratio_live={'1461': float(s_rt / d_live) if d_live > 0 else None,
                             '1468': float(s_fr / d_live) if d_live > 0 else None},
        reopen_delta_threshold=float(s_fr),
        capacity_cost_pct=round((C_FROZEN / C_OLD - 1) * 100, 3),
        tails_log2={'p_ge9': l9, 'p_ge10': l10, 'p_ge11': l11},
        rule_text={
            'R6.5.F1-1': 'C_FALCON = 1468 WU = smallest C with floor(4e6/C)*(1+1.5*1.042%) <= 2767.2',
            'R6.5.F1-2': 'b_max = 10 is exact: P(B>=11) < 2^-128; no grinding-budget assumption',
            'R6.5.F1-3': 'reopen only if unchanged H1 measures delta > slack(1468) = 1.5859%, or a verified non-x86 verifier class does'},
        scope=['consensus verify CPU only; x86 server core (H1 host)',
               'FE-1 (C_FE 1602 WU) embeds a Falcon check: its frozen budget must be rechecked against delta next turn',
               'analogous signer-grindable rejection sampling in ML-DSA-44 (ExpandA via first-use rho, SampleInBall via c-tilde) is unaudited; flagged to Red-Team',
               'ARM64 / hardware-wallet verifier delta not measured'],
        z3=z, z3_expected=z_exp, z3_version=z3.get_version_string(),
        checks=checks, fails=fails, verdict=verdict, runtime_s=round(time.time() - T0, 2))
    print(json.dumps(report, indent=1, default=str))
    tagline = 'PASS' if not fails else 'FAIL'
    print(f'{tagline}: FN-DSA-R6.5.F1 | {verdict} | C 1446 -> {C_FROZEN} WU ({checks_at(C_FROZEN)} checks/block, +{report["capacity_cost_pct"]}%) | '
          f'delta live {float(d_live):.4%} vs slack(1468) {float(s_fr):.4%} (x{report["headroom_ratio_live"]["1468"] or 0:.2f}) | '
          f'H1 reprice {rep.get("reprice_wu")} | log2 P(B>=11) {l11:.1f} | failed {fails} | {report["runtime_s"]} s')
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

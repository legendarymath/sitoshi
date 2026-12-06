#!/usr/bin/env python3
"""Red-Team FE1-G1: does FE-1 (SIT-BIP-0304, tapleaf 0xc4) survive FIPS 206 nonce grinding after R6.5.F3?

R6.5.F3 (T2040) withdraws R6.5.F2-1..F2-4 and G2's R6.5.F2-5, so the Falcon-512 check embedded in an FE-1
disclosure accepts the full FIPS 206 set again. A spender can re-sign until HashToPoint needs b_max = 10 SHAKE256
blocks (per-signature probability 2^-60.16, H1 threat model). On a variable-time HashToPoint verifier, that adds
(b_max - E[B]) * k ns per check, where k is the Keccak permutation cost. In Falcon-verify units (FU) this is H3's
delta(k) = xe*k / (base + E*k).

The FE-1 mixed-block bound (R6.5.6-a/b) holds iff per-disclosure work STAR + u <= C_FE * ALPHA, where
ALPHA = LIM/4,000,000 = 3459/5,000,000, STAR = 550467/500000 FU, and u is the uplift. U_mix(1602) = 0.0073296 FU,
which is 251,210 ps at ANCHOR 34,273.4 ns. The frozen envelope B_ALLOW + E + 2*S_FROZEN = 251,210 ps uses all of it.
Grinding adds delta to u. Stock Falcon at 1,468 WU has 1.5859% slack for this; FE-1 has at most 0.733%.

Gates (fail closed; exit 1 only if a gate fails, not when the finding is confirmed):
  G1 H3 (Red-Team, T2031) x2 unchanged: rc 0, no fails, verdict H3_1468_COVERS*; per-impl delta re-derived from
     H3's unrounded native.keccak_ns matches H3's row delta to 1e-9 relative.
  G2 FE-1 constants pinned from source: ledger BUDGET_PS/E_PS/B_STAR_PS/B_ALLOW_PS/S_FROZEN_PS, R6.5.6 STAR/ANCHOR/
     ALPHA_PUB/C_FE; floor(U_mix(1602) * ANCHOR_ps) == BUDGET_PS; envelope == budget - slack >= 0.
  G3 F3 (Architect, T2040) rc 0, PASS, F3_F2_WITHDRAWN; F3 source withdraws R6.5.F2-5 (FE-1 inherits FIPS set).
  G4 Z3 (exact reals) agrees with the integer/fraction verdict:
     Z1 grind breach at 1602 with u = B* + E and live binding delta  (sat iff finding)
     Z2 no-grind control at 1602, u in [0, envelope]                   (unsat)
     Z3 at C_new, u in [0, envelope], d in [0, 1.5*d_max]               (unsat)
     Z4 at C_new - 1, u = envelope, d = 1.5*d_max                       (sat)
Scope: x86-64 server core; consensus verification CPU only; ct/fixed-squeeze HashToPoint builds (liboqs) gain ~0
and are reported via H3's delta_liboqs_ub_3se. 0 consensus bytes, no new rule; the reprice is a remedy for Architect.
"""
import hashlib
import json
import math
import re
import subprocess
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
H3 = 'implementation/redteam/fn_dsa_512_h3_consistent_keccak_vartime_model_audit.py'
F3 = 'specs/drafts/sit_bip_0002_fn_dsa_f3_low_block_withdrawal.py'
LEDGER = 'specs/drafts/sit_bip_0304_adoption_closure_ledger.py'
R656 = 'specs/drafts/sit_bip_0304_r6_5_6_mixed_block_freeze.py'
H3_RUNS = 2
HEAD = F(3, 2)
MAX_WU = 4_000_000
# Archived H3-model binding deltas (unrolled -O2 row): T2031 H3, T2034 S1 x3, T2035 G2, T2040 F3
ARCHIVED_BINDING = {'T2031_H3': '0.013299405411924895', 'T2034_S1_run0': '0.013261812563026571',
                    'T2034_S1_run1': '0.013218729765276747', 'T2034_S1_run2': '0.013269989806574399',
                    'T2035_G2_pct_rounded': '0.013219', 'T2040_F3_pct_rounded': '0.013285'}
IMPL_TO_NATIVE = {'liboqs_keccak_vartime_h2p': 'liboqs_in_verify', 'openssl_shake': 'openssl',
                  'portable_unrolled_O2_core_style': 'unrolled_O2', 'rolled_reference_O2_h2': 'rolled_O2_h2'}
FAILS = []


def log(*a):
    print('[rt-fe1-g1 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


def need(c, m):
    if not c:
        FAILS.append(m)
        log('FAIL', m)
    return bool(c)


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def fr(x):
    return F(repr(float(x))) if not isinstance(x, str) else F(x)


def run(p, timeout=400):
    t = time.time()
    try:
        cp = subprocess.run([sys.executable, str(ROOT / p)], cwd=str(ROOT), capture_output=True, text=True,
                            timeout=timeout)
        rc, so, se = cp.returncode, cp.stdout or '', cp.stderr or ''
    except subprocess.TimeoutExpired as e:
        rc, so, se = -9, '', ''
    return rc, so, se, round(time.time() - t, 2)


def tag_line(so):
    tl = [l for l in so.splitlines() if l.startswith('PASS:') or l.startswith('FAIL:')]
    return tl[-1] if tl else ''


def first_json(so):
    i = so.find('{')
    if i < 0:
        return None
    try:
        obj, _ = json.JSONDecoder().raw_decode(so[i:])
        return obj if isinstance(obj, dict) else None
    except Exception:
        return None


def lit_int(src, name):
    m = re.search(r'^%s\s*=\s*([0-9_]+)' % name, src, re.M)
    return int(m.group(1).replace('_', '')) if m else None


def pin_constants():
    led = (ROOT / LEDGER).read_text(errors='replace') if (ROOT / LEDGER).exists() else ''
    src = (ROOT / R656).read_text(errors='replace') if (ROOT / R656).exists() else ''
    c = {k: lit_int(led, k) for k in ('BUDGET_PS', 'E_PS', 'B_STAR_PS', 'B_ALLOW_PS', 'S_FROZEN_PS')}
    m_star = re.search(r'^STAR\s*=\s*F\((\d+),\s*(\d+)\)', src, re.M)
    m_alpha = re.search(r'^ALPHA_PUB\s*=\s*F\((\d+),\s*(\d+)\)', src, re.M)
    m_anchor = re.search(r"^ANCHOR\s*=\s*F\('([0-9.]+)'\)", src, re.M)
    m_cfe = re.search(r'^C_FE,\s*C_PREV.*?=\s*(\d+)', src, re.M)
    c['STAR'] = F(int(m_star.group(1)), int(m_star.group(2))) if m_star else None
    c['ALPHA'] = F(int(m_alpha.group(1)), int(m_alpha.group(2))) if m_alpha else None
    c['ANCHOR_NS'] = F(m_anchor.group(1)) if m_anchor else None
    c['C_FE'] = int(m_cfe.group(1)) if m_cfe else None
    return c


def zr(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def zchk(*cons):
    s = z3.Solver()
    s.add(*cons)
    return str(s.check())


def main():
    out = {'audit': 'Red-Team FE1-G1: FE-1 0xc4 Falcon check under FIPS b_max=10 nonce grinding after R6.5.F3',
           'file_sha256': {k: sha(p) for k, p in (('H3', H3), ('F3', F3), ('LEDGER', LEDGER), ('R656', R656))}}

    # G2 constants
    c = pin_constants()
    log('pinned', {k: str(v) for k, v in c.items()})
    need(all(v is not None for v in c.values()), 'G2 constant missing: %s' % [k for k, v in c.items() if v is None])
    if FAILS:
        print(json.dumps({'fails': FAILS}, indent=1))
        print('FAIL: FE1-G1 | constants not pinned | %s' % FAILS)
        return 1
    need(c['C_FE'] == 1602, 'G2 C_FE literal %s != 1602' % c['C_FE'])
    STAR, ALPHA, BUD = c['STAR'], c['ALPHA'], c['BUDGET_PS']
    anchor_ps = c['ANCHOR_NS'] * 1000
    umix_fu = c['C_FE'] * ALPHA - STAR
    umix_ps = umix_fu * anchor_ps
    need(math.floor(umix_ps) == BUD, 'G2 floor(U_mix(1602)*ANCHOR) %d != BUDGET_PS %d' % (math.floor(umix_ps), BUD))
    env_ps = c['B_ALLOW_PS'] + c['E_PS'] + 2 * c['S_FROZEN_PS']
    need(0 <= BUD - env_ps, 'G2 frozen envelope %d exceeds budget %d' % (env_ps, BUD))
    env_fu = F(env_ps) / anchor_ps
    h_frozen = F(BUD - env_ps) / anchor_ps
    h_bstar = F(BUD - c['B_STAR_PS'] - c['E_PS']) / anchor_ps
    h_generous = umix_fu
    log('U_mix(1602) %.6f%% FU = %.1f ps | envelope %d ps | headroom FU frozen %.5f%% B* %.5f%% generous %.5f%%' % (
        100 * float(umix_fu), float(umix_ps), env_ps, 100 * float(h_frozen), 100 * float(h_bstar), 100 * float(h_generous)))

    # G3 F3 withdrawal
    f3src = (ROOT / F3).read_text(errors='replace') if (ROOT / F3).exists() else ''
    need(re.search(r'R6\.5\.F2-5[^\n]*withdrawn', f3src) is not None, 'G3 F3 source does not withdraw R6.5.F2-5')
    rc, so, se, dt = run(F3)
    tl3 = tag_line(so)
    log('F3 rc %d %.1fs | %s' % (rc, dt, tl3[:200]))
    need(rc == 0 and tl3.startswith('PASS:') and 'F3_F2_WITHDRAWN' in tl3, 'G3 F3 rc %d tag %s' % (rc, tl3[:120]))
    out['f3'] = {'rc': rc, 'tag': tl3, 'runtime_s': dt}

    # G1 H3 live runs
    runs = []
    for i in range(H3_RUNS):
        rc, so, se, dt = run(H3)
        js = first_json(so) or {}
        tl = tag_line(so)
        M, N = js.get('model') or {}, (js.get('native') or {}).get('keccak_ns') or {}
        ok = (rc == 0 and not js.get('fails') and str(js.get('verdict', '')).startswith('H3_1468_COVERS')
              and M.get('frozen_1468_covers') is True)
        need(ok, 'G1 H3 run %d rc %d verdict %s fails %s' % (i, rc, js.get('verdict'), js.get('fails')))
        row = {'rc': rc, 'verdict': js.get('verdict'), 'runtime_s': dt, 'tag': tl[:240]}
        if ok:
            xe, base, E = fr(M['extra_blocks']), fr(M['base_ns']), fr(M['E_B'])
            need(xe > 0 and base > 0 and E > 0, 'G1 H3 run %d model not well posed' % i)
            rows = {}
            for name, nk in IMPL_TO_NATIVE.items():
                k = fr(N[nk])
                d = xe * k / (base + E * k)
                d_h3 = fr((M.get('impl_rows') or {}).get(name, {}).get('delta', -1))
                need(d_h3 > 0 and abs(d - d_h3) <= F(1, 10 ** 9) * d, 'G1 run %d %s delta %s vs H3 %s' % (
                    i, name, float(d), float(d_h3)))
                rows[name] = {'k_ns': float(k), 'delta': d}
            lib_ub = fr(M.get('delta_liboqs_ub_3se', 0))
            # fastest Keccak FE-1 tolerates: delta(k) <= h  <=>  k <= h*base / (xe - E*h)
            kmax = {lbl: (h * base / (xe - E * h)) if h > 0 else F(0)
                    for lbl, h in (('frozen_envelope', h_frozen), ('at_B_star', h_bstar), ('zero_uplift', h_generous))}
            row.update({'rows': rows, 'delta_liboqs_ub_3se': lib_ub, 'k_max_fe1_ns': kmax,
                        'binding': max(rows['portable_unrolled_O2_core_style']['delta'], lib_ub)})
            log('H3 run %d rc 0 %.1fs | unrolled k %.1f ns delta %.4f%% | liboqs-vt %.4f%% | lib_ub %.4f%% | k_max FE-1 '
                'B* %.1f zero-uplift %.1f ns' % (i, dt, rows['portable_unrolled_O2_core_style']['k_ns'],
                                                  100 * float(row['binding']),
                                                  100 * float(rows['liboqs_keccak_vartime_h2p']['delta']),
                                                  100 * float(lib_ub), float(kmax['at_B_star']), float(kmax['zero_uplift'])))
        runs.append(row)
    live = [r['binding'] for r in runs if 'binding' in r]
    need(len(live) == H3_RUNS, 'G1 only %d/%d usable H3 runs' % (len(live), H3_RUNS))
    if not live:
        print(json.dumps({'fails': FAILS, 'runs': runs}, indent=1, default=str))
        print('FAIL: FE1-G1 | no usable H3 run | %s' % FAILS)
        return 1
    d_live_max, d_live_min = max(live), min(live)
    d_max = max([d_live_max] + [F(v) for v in ARCHIVED_BINDING.values()])

    # Finding: live binding delta exceeds FE-1 headroom even at measured B* (no port slowdown)
    finding = d_live_min > h_bstar
    finding_even_zero_uplift = d_live_min > h_generous

    # Worst all-FE-1 block at 1602 under grinding, frozen envelope
    n_fe = MAX_WU // c['C_FE']
    honest_fu = F(6, 5) * 2306 / F(6, 5)  # LIM / 1.2 = 2306 FU honest block
    work_1602 = n_fe * (STAR + env_fu + d_live_max)
    ratio_1602 = work_1602 / honest_fu
    ratio_1602_bstar = n_fe * (STAR + F(c['B_STAR_PS'] + c['E_PS']) / anchor_ps + d_live_max) / honest_fu

    # Remedy: smallest C with C*ALPHA >= STAR + envelope + 1.5*d_max (FE-1 / Falcon 1.5x precedent)
    need_fu = STAR + env_fu + HEAD * d_max
    c_new = -((-need_fu.numerator * ALPHA.denominator) // (need_fu.denominator * ALPHA.numerator))
    need_c = c_new * ALPHA >= need_fu and (c_new - 1) * ALPHA < need_fu
    need(need_c, 'remedy C_new %d not minimal' % c_new)
    nh_fu = STAR + env_fu + d_max
    c_nohead = -((-nh_fu.numerator * ALPHA.denominator) // (nh_fu.denominator * ALPHA.numerator))
    uplift_pct = 100 * (c_new - c['C_FE']) / c['C_FE']
    log('d_live %.5f%%..%.5f%% d_max(archive+live) %.5f%% | finding %s (zero-uplift %s) | block ratio @1602 %.4fx '
        '(B* %.4fx) | C_new %d (no head %d) +%.2f%%' % (100 * float(d_live_min), 100 * float(d_live_max),
                                                      100 * float(d_max), finding, finding_even_zero_uplift,
                                                      float(ratio_1602), float(ratio_1602_bstar), c_new, c_nohead, uplift_pct))

    # G4 Z3
    u, d = z3.Real('u'), z3.Real('d')
    def over(C):
        return zr(STAR) + u + d > zr(C * ALPHA)
    zz = {
        'Z1_grind_breach_1602_at_Bstar': zchk(u == zr(F(c['B_STAR_PS'] + c['E_PS']) / anchor_ps), d == zr(d_live_min),
                                              over(c['C_FE'])),
        'Z2_no_grind_breach_1602': zchk(u >= 0, u <= zr(env_fu), d == 0, over(c['C_FE'])),
        'Z3_breach_at_C_new': zchk(u >= 0, u <= zr(env_fu), d >= 0, d <= zr(HEAD * d_max), over(c_new)),
        'Z4_breach_at_C_new_minus_1': zchk(u == zr(env_fu), d == zr(HEAD * d_max), over(c_new - 1)),
    }
    zexp = {'Z1_grind_breach_1602_at_Bstar': 'sat' if finding else 'unsat', 'Z2_no_grind_breach_1602': 'unsat',
            'Z3_breach_at_C_new': 'unsat', 'Z4_breach_at_C_new_minus_1': 'sat'}
    for k, v in zexp.items():
        need(zz[k] == v, 'G4 Z3 %s = %s (expected %s)' % (k, zz[k], v))
    log('z3', zz)

    if finding:
        verdict = 'FE1_G1_OPEN_FIPS_GRIND_EXCEEDS_U_MIX_REPRICE_C_FE_TO_%d' % c_new
    else:
        verdict = 'FE1_G1_CLOSED_1602_ABSORBS_FIPS_GRIND'

    def f(x):
        return float(x) if isinstance(x, F) else x
    out.update({
        'constants': {k: str(v) for k, v in c.items()},
        'u_mix_1602': {'fu': f(umix_fu), 'ps': f(umix_ps), 'envelope_ps': env_ps},
        'fe1_headroom_fu': {'frozen_envelope': f(h_frozen), 'at_B_star_plus_E': f(h_bstar), 'zero_uplift': f(h_generous)},
        'stock_falcon_slack_1468_fu': f(F(27672, 10) / (MAX_WU // 1468) - 1),
        'h3_runs': [{k: ({kk: {'k_ns': vv['k_ns'], 'delta': f(vv['delta'])} for kk, vv in v.items()} if k == 'rows' else
                         ({kk: f(vv) for kk, vv in v.items()} if isinstance(v, dict) else f(v)))
                     for k, v in r.items()} for r in runs],
        'binding_delta': {'live_min': f(d_live_min), 'live_max': f(d_live_max), 'archive': ARCHIVED_BINDING,
                          'd_max': f(d_max)},
        'finding': {'id': 'FE1-G1', 'open': finding, 'exceeds_even_zero_uplift': finding_even_zero_uplift,
                    'all_fe1_block_ratio_1602_frozen_envelope': f(ratio_1602),
                    'all_fe1_block_ratio_1602_at_B_star': f(ratio_1602_bstar), 'n_fe1_per_block': n_fe},
        'remedy': {'rule': 'R6.5.10 (proposed to Architect): C_FE = smallest C with C*3459/5e6 >= STAR + '
                           '(B_ALLOW+E+2*S_FROZEN)/ANCHOR + 1.5*d_max; B_STAR/B_ALLOW/S_FROZEN unchanged',
                   'c_fe_new': c_new, 'c_fe_no_headroom': c_nohead, 'charge_uplift_pct': round(uplift_pct, 3),
                   'alternative_rejected': 'Re-applying the 8-block rule to 0xc4 only would reopen the F2A split for FE-1 '
                                           'presigned spends; lowering B_ALLOW cannot help since delta alone exceeds U_mix.'},
        'z3': zz, 'z3_version': z3.get_version_string(), 'verdict': verdict,
        'scope': ['x86-64 server core; ARM64 not timed', 'variable-time HashToPoint verifier class = H3/S1 binding class',
                  'ct fixed-squeeze builds (liboqs) gain <= delta_liboqs_ub_3se', '0 consensus bytes, no new rule'],
        'fails': FAILS, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    print('%s: FE1-G1 | %s | U_mix(1602) %.4f%% FU, headroom B* %.4f%% | grind delta live %.4f%%..%.4f%% d_max %.4f%% | '
          'k_max FE-1 (B*) %.1f ns vs unrolled %.1f | all-FE-1 block @1602 %.4fx | C_FE -> %d (+%.2f%%, no-head %d) | '
          'z3 %s | failed %s | %.1f s' % (
              'PASS' if not FAILS else 'FAIL', verdict, 100 * float(umix_fu), 100 * float(h_bstar),
              100 * float(d_live_min), 100 * float(d_live_max), 100 * float(d_max),
              float(runs[0]['k_max_fe1_ns']['at_B_star']) if 'k_max_fe1_ns' in runs[0] else -1,
              runs[0]['rows']['portable_unrolled_O2_core_style']['k_ns'] if 'rows' in runs[0] else -1,
              float(ratio_1602), c_new, uplift_pct, c_nohead, all(zz[k] == v for k, v in zexp.items()), FAILS,
              time.time() - T0))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())

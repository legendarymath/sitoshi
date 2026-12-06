#!/usr/bin/env python3
"""Red-Team FE1-G2: pre-registered sign-off gate for Architect's R6.5.10 (FE-1 C_FE reprice after R6.5.F3).

Background. FE1-G1 (T2041) found that R6.5.F3 restores the full FIPS 206 accept set for FE-1's embedded 0xc4
Falcon check. A spender can then grind HashToPoint to b_max = 10 SHAKE256 blocks, which costs ~1.32% of a Falcon
verify (FU) on a portable unrolled -O2 Keccak (H3). FE-1's whole uplift budget at 1,602 WU is U_mix = 0.733% FU, and
the frozen envelope B_ALLOW + E + 2*S_FROZEN already uses all of it. Remedy: C_FE = smallest C with
C*ALPHA >= STAR + envelope + 1.5*d_max.

Finding FE1-G2-D1 (Red-Team's own tool, fixed here). G1 hard-codes need(C_FE == 1602) and checks
floor(U_mix(C_FE)*ANCHOR) == BUDGET_PS. Once Architect edits the R6.5.6 price, G1 fails its own constant check, the
same deadlock as R666. G2 never asserts 1,602. It pins the constants, recomputes the minimum itself, and runs G1 only
as a cross-check while R6.5.6 still reads 1,602. After that it reports G1 as SUPERSEDED, not failed.

Gates (FAILS = gate-integrity problems only; exit 1 only then):
  A constants pinned from ledger + R6.5.6 (no 1,602 assertion); envelope <= U_mix(1602) budget recorded.
  B F3 unchanged: rc 0, PASS, F3_F2_WITHDRAWN; F3 source withdraws R6.5.F2-5 (FE-1 inherits the FIPS set).
  C H3 unchanged x3: rc 0, no fails, H3_1468_COVERS*, frozen_1468_covers; every per-impl delta re-derived from the
    unrounded native.keccak_ns matches H3's row to 1e-9 relative.
  D c_req = ceil((STAR + env + 1.5*d_max)/ALPHA), d_max over archive (T2031..T2041) + live.
  E Z3: Z1 holds at c_req (unsat), Z2 c_req-1 breaches (sat), Z4 no FE-1/Falcon mix exceeds LIM (unsat), Z5 the 1602
    finding persists (sat iff live delta > B* headroom), Z3 the draft price holds (if a draft exists).
  F G1 cross-check while R6.5.6 reads 1602: its c_fe_new <= c_req (G2 is never weaker than G1).
Verdict (not a failure): RELEASED only if an R6.5.10 draft exists, exits 0, and its C_FE >= c_req.
Scope: x86-64 server core; consensus CPU only; 0 consensus bytes, no new rule.
"""
import hashlib
import json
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
G1 = 'implementation/redteam/fe1_g1_fips_grind_vs_u_mix_audit.py'
F3 = 'specs/drafts/sit_bip_0002_fn_dsa_f3_low_block_withdrawal.py'
LEDGER = 'specs/drafts/sit_bip_0304_adoption_closure_ledger.py'
R656 = 'specs/drafts/sit_bip_0304_r6_5_6_mixed_block_freeze.py'
R6510_GLOB = 'sit_bip_0304_r6_5_10*.py'
H3_RUNS = 3
HEAD = F(3, 2)
MAX_WU = 4_000_000
C_FALCON = 1468
C_FE_FROZEN = 1602
C_NEW_T2041 = 1631
ARCHIVED_BINDING = {'T2031_H3': '0.013299405411924895', 'T2034_S1_run0': '0.013261812563026571',
                    'T2034_S1_run1': '0.013218729765276747', 'T2034_S1_run2': '0.013269989806574399',
                    'T2035_G2_pct_rounded': '0.013219', 'T2040_F3_pct_rounded': '0.013285',
                    'T2041_G1_live_max_rounded': '0.0131842'}
IMPL_TO_NATIVE = {'liboqs_keccak_vartime_h2p': 'liboqs_in_verify', 'openssl_shake': 'openssl',
                  'portable_unrolled_O2_core_style': 'unrolled_O2', 'rolled_reference_O2_h2': 'rolled_O2_h2'}
FAILS = []


def log(*a):
    print('[rt-fe1-g2 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


def need(c, m):
    if not c:
        FAILS.append(m)
        log('FAIL', m)
    return bool(c)


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def fr(x):
    return F(x) if isinstance(x, str) else F(repr(float(x)))


def run(p, timeout=600):
    t = time.time()
    try:
        cp = subprocess.run([sys.executable, str(ROOT / p)], cwd=str(ROOT), capture_output=True, text=True,
                            timeout=timeout)
        rc, so = cp.returncode, cp.stdout or ''
    except subprocess.TimeoutExpired:
        rc, so = -9, ''
    return rc, so, round(time.time() - t, 2)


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
    c['C_FE_R656'] = int(m_cfe.group(1)) if m_cfe else None
    return c


def ceil_c(need_fu, alpha):
    return -((-need_fu.numerator * alpha.denominator) // (need_fu.denominator * alpha.numerator))


def zr(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def zchk(*cons):
    s = z3.Solver()
    s.add(*cons)
    return str(s.check())


def parse_draft_c(tag, src):
    m = re.findall(r'C_FE[^|\n]{0,24}?(?:->|\u2192)\s*(\d{4})', tag)
    if m:
        return int(m[-1]), 'tag_arrow'
    m = re.search(r'^C_FE(?:_NEW|_R6510|_REPRICED|_R6_5_10)?\s*=\s*(\d{4})\b', src, re.M)
    if m and int(m.group(1)) != C_FE_FROZEN:
        return int(m.group(1)), 'src_literal'
    cands = sorted({int(x) for x in re.findall(r'(?<!\d)(1[6-9]\d\d)(?!\d)', tag) if 1603 <= int(x) <= 1999})
    if len(cands) == 1:
        return cands[0], 'tag_unique'
    return None, 'unparsed %s' % cands


def main():
    out = {'audit': 'Red-Team FE1-G2: sign-off gate for R6.5.10 (FE-1 C_FE reprice under FIPS b_max=10 grinding)',
           'file_sha256': {k: sha(p) for k, p in (('H3', H3), ('G1', G1), ('F3', F3), ('LEDGER', LEDGER),
                                                   ('R656', R656))}}
    # A constants (no 1602 assertion)
    c = pin_constants()
    log('pinned', {k: str(v) for k, v in c.items()})
    if not need(all(v is not None for v in c.values()), 'A constant missing: %s' % [k for k, v in c.items() if v is None]):
        print(json.dumps({'fails': FAILS}, indent=1))
        print('FAIL: FE1-G2 | constants not pinned | %s' % FAILS)
        return 1
    STAR, ALPHA = c['STAR'], c['ALPHA']
    anchor_ps = c['ANCHOR_NS'] * 1000
    LIM = MAX_WU * ALPHA
    env_ps = c['B_ALLOW_PS'] + c['E_PS'] + 2 * c['S_FROZEN_PS']
    env_fu = F(env_ps) / anchor_ps
    umix1602 = C_FE_FROZEN * ALPHA - STAR
    need(env_fu <= umix1602 + F(1, 10 ** 9), 'A envelope %d ps exceeds U_mix(1602)' % env_ps)
    h_bstar = F(c['BUDGET_PS'] - c['B_STAR_PS'] - c['E_PS']) / anchor_ps
    log('env %d ps = %.5f%% FU | U_mix(1602) %.5f%% | B* headroom %.5f%% | R656 C_FE literal %d' % (
        env_ps, 100 * float(env_fu), 100 * float(umix1602), 100 * float(h_bstar), c['C_FE_R656']))

    # D1 static: G1 deadlock after reprice
    g1src = (ROOT / G1).read_text(errors='replace') if (ROOT / G1).exists() else ''
    d1 = re.search(r"need\(c\['C_FE'\]\s*==\s*1602", g1src) is not None
    out['finding_D1'] = {'id': 'FE1-G2-D1', 'g1_asserts_c_fe_1602': d1, 'blocking': False,
                         'note': 'G1 fails its own constant gate once R6.5.6 is repriced; G2 is the release gate.'}

    # B F3
    f3src = (ROOT / F3).read_text(errors='replace') if (ROOT / F3).exists() else ''
    need(re.search(r'R6\.5\.F2-5[^\n]*withdrawn', f3src) is not None, 'B F3 source does not withdraw R6.5.F2-5')
    rc, so, dt = run(F3)
    tl3 = tag_line(so)
    log('F3 rc %d %.1fs | %s' % (rc, dt, tl3[:160]))
    need(rc == 0 and tl3.startswith('PASS:') and 'F3_F2_WITHDRAWN' in tl3, 'B F3 rc %d tag %s' % (rc, tl3[:120]))
    out['f3'] = {'rc': rc, 'tag': tl3[:300], 'runtime_s': dt}

    # C H3 x3
    runs, live, model0 = [], [], None
    for i in range(H3_RUNS):
        rc, so, dt = run(H3)
        js = first_json(so) or {}
        M, N = js.get('model') or {}, (js.get('native') or {}).get('keccak_ns') or {}
        ok = (rc == 0 and not js.get('fails') and str(js.get('verdict', '')).startswith('H3_1468_COVERS')
              and M.get('frozen_1468_covers') is True)
        need(ok, 'C H3 run %d rc %d verdict %s fails %s' % (i, rc, js.get('verdict'), js.get('fails')))
        row = {'rc': rc, 'verdict': js.get('verdict'), 'runtime_s': dt}
        if ok:
            xe, base, E = fr(M['extra_blocks']), fr(M['base_ns']), fr(M['E_B'])
            need(xe > 0 and base > 0 and E > 0, 'C H3 run %d model not well posed' % i)
            rows = {}
            for name, nk in IMPL_TO_NATIVE.items():
                k = fr(N[nk])
                d = xe * k / (base + E * k)
                d_h3 = fr((M.get('impl_rows') or {}).get(name, {}).get('delta', -1))
                need(d_h3 > 0 and abs(d - d_h3) <= F(1, 10 ** 9) * d, 'C run %d %s delta mismatch' % (i, name))
                rows[name] = (k, d)
            lib_ub = fr(M.get('delta_liboqs_ub_3se', 0))
            b = max(rows['portable_unrolled_O2_core_style'][1], lib_ub)
            live.append(b)
            if model0 is None:
                model0 = (xe, base, E, rows['portable_unrolled_O2_core_style'][0])
            row.update({'binding': float(b), 'unrolled_k_ns': float(rows['portable_unrolled_O2_core_style'][0]),
                        'k_over_base_unrolled': float(rows['portable_unrolled_O2_core_style'][0] / base)})
            log('H3 run %d %.1fs | unrolled k %.1f ns | binding %.5f%%' % (i, dt, row['unrolled_k_ns'], 100 * float(b)))
        runs.append(row)
    if not need(len(live) == H3_RUNS, 'C only %d/%d usable H3 runs' % (len(live), H3_RUNS)) and not live:
        print(json.dumps({'fails': FAILS, 'runs': runs}, indent=1, default=str))
        print('FAIL: FE1-G2 | no usable H3 run | %s' % FAILS)
        return 1
    d_live_min, d_live_max = min(live), max(live)
    d_max = max([d_live_max] + [F(v) for v in ARCHIVED_BINDING.values()])

    # D minimal price
    need_fu = STAR + env_fu + HEAD * d_max
    c_req = ceil_c(need_fu, ALPHA)
    need(c_req * ALPHA >= need_fu > (c_req - 1) * ALPHA, 'D c_req %d not minimal' % c_req)
    c_req_live = ceil_c(STAR + env_fu + HEAD * d_live_max, ALPHA)
    tol = c_req * ALPHA - STAR - env_fu
    xe, base, E, k_unr = model0
    kmax_raw = tol * base / (xe - E * tol)
    kmax_head = (tol / HEAD) * base / (xe - E * tol / HEAD)
    log('d_live %.5f%%..%.5f%% d_max %.5f%% | c_req %d (live-only %d, T2041 %d) | tol %.4f%% FU | k_max %.1f ns '
        '(with 1.5x %.1f) vs unrolled %.1f' % (100 * float(d_live_min), 100 * float(d_live_max), 100 * float(d_max),
                                               c_req, c_req_live, C_NEW_T2041, 100 * float(tol), float(kmax_raw),
                                               float(kmax_head), float(k_unr)))

    # Architect draft(s)
    drafts = sorted((ROOT / 'specs' / 'drafts').glob(R6510_GLOB))
    draft_rows, c_arch, draft_ok = [], None, False
    for p in drafts:
        rel = str(p.relative_to(ROOT)).replace('\\', '/')
        rc, so, dt = run(rel, timeout=900)
        tl = tag_line(so)
        cv, how = parse_draft_c(tl, p.read_text(errors='replace'))
        ok = rc == 0 and tl.startswith('PASS:')
        draft_rows.append({'file': rel, 'sha256': sha(rel), 'rc': rc, 'tag': tl[:300], 'c_fe': cv, 'parsed_by': how,
                           'runtime_s': dt})
        log('draft %s rc %d | C_FE %s (%s) | %s' % (rel, rc, cv, how, tl[:140]))
        if ok and cv is not None:
            c_arch, draft_ok = cv, True

    # E Z3
    u, d = z3.Real('u'), z3.Real('d')

    def over(C):
        return zr(STAR) + u + d > zr(C * ALPHA)
    nf, nl = z3.Ints('nf nl')
    w_fe, w_fal = STAR + env_fu + HEAD * d_max, 1 + d_max
    zz = {
        'Z1_breach_at_c_req': zchk(u >= 0, u <= zr(env_fu), d >= 0, d <= zr(HEAD * d_max), over(c_req)),
        'Z2_breach_at_c_req_minus_1': zchk(u == zr(env_fu), d == zr(HEAD * d_max), over(c_req - 1)),
        'Z4_mixed_fe1_falcon_over_lim': zchk(nf >= 0, nl >= 0, nf * c_req + nl * C_FALCON <= MAX_WU,
                                             z3.ToReal(nf) * zr(w_fe) + z3.ToReal(nl) * zr(w_fal) > zr(LIM)),
        'Z5_finding_persists_at_1602': zchk(u == zr(F(c['B_STAR_PS'] + c['E_PS']) / anchor_ps), d == zr(d_live_min),
                                            over(C_FE_FROZEN)),
    }
    zexp = {'Z1_breach_at_c_req': 'unsat', 'Z2_breach_at_c_req_minus_1': 'sat', 'Z4_mixed_fe1_falcon_over_lim': 'unsat',
            'Z5_finding_persists_at_1602': 'sat' if d_live_min > h_bstar else 'unsat'}
    if c_arch is not None:
        zz['Z3_breach_at_draft_c'] = zchk(u >= 0, u <= zr(env_fu), d >= 0, d <= zr(HEAD * d_max), over(c_arch))
        zexp['Z3_breach_at_draft_c'] = 'unsat' if c_arch >= c_req else 'sat'
    for k, v in zexp.items():
        need(zz[k] == v, 'E Z3 %s = %s (expected %s)' % (k, zz[k], v))
    log('z3', zz)

    # F G1 cross-check (only while R6.5.6 still reads 1602)
    if c['C_FE_R656'] == C_FE_FROZEN:
        rc, so, dt = run(G1)
        js = first_json(so) or {}
        g1c = (js.get('remedy') or {}).get('c_fe_new')
        g1 = {'status': 'RUN', 'rc': rc, 'verdict': js.get('verdict'), 'c_fe_new': g1c, 'runtime_s': dt}
        need(rc == 0 and isinstance(g1c, int) and g1c <= c_req, 'F G1 rc %d c_fe_new %s vs c_req %d' % (rc, g1c, c_req))
    else:
        g1 = {'status': 'SUPERSEDED_R656_REPRICED', 'r656_c_fe': c['C_FE_R656'],
              'note': 'G1 asserts C_FE == 1602 (FE1-G2-D1); G2 recomputes the minimum itself.'}
        if c['C_FE_R656'] >= c_req and c_arch is None:
            c_arch, draft_ok = c['C_FE_R656'], True
    log('G1 cross-check', g1)

    if not drafts and c_arch is None:
        verdict = 'FE1_G2_AWAITING_R6_5_10_C_FE_MIN_%d' % c_req
    elif not draft_ok:
        verdict = 'FE1_G2_HELD_R6_5_10_DRAFT_FAILS_OR_PRICE_UNPARSED'
    elif c_arch < c_req:
        verdict = 'FE1_G2_HELD_C_FE_%d_BELOW_MIN_%d' % (c_arch, c_req)
    elif FAILS:
        verdict = 'FE1_G2_HELD_GATE_INTEGRITY'
    else:
        verdict = 'FE1_G2_RELEASED_REDTEAM_SIGNS_OFF_AT_%d' % c_arch

    def f(x):
        return float(x) if isinstance(x, F) else x
    out.update({
        'constants': {k: str(v) for k, v in c.items()},
        'envelope': {'ps': env_ps, 'fu': f(env_fu), 'u_mix_1602_fu': f(umix1602), 'b_star_headroom_fu': f(h_bstar)},
        'h3_runs': runs,
        'binding_delta': {'live_min': f(d_live_min), 'live_max': f(d_live_max), 'archive': ARCHIVED_BINDING,
                          'd_max': f(d_max)},
        'price': {'c_req': c_req, 'c_req_live_only': c_req_live, 'c_t2041': C_NEW_T2041,
                  'matches_t2041': c_req == C_NEW_T2041, 'uplift_pct_vs_1602': round(100 * (c_req - 1602) / 1602, 3),
                  'grind_tolerance_fu_at_c_req': f(tol), 'k_max_ns_raw': f(kmax_raw),
                  'k_max_ns_with_1p5_head': f(kmax_head), 'unrolled_k_ns_run0': f(k_unr),
                  'all_fe1_block_ratio_at_c_req': f((MAX_WU // c_req) * w_fe / (LIM / F(6, 5)))},
        'drafts': draft_rows, 'c_fe_under_review': c_arch, 'g1_crosscheck': g1,
        'z3': zz, 'z3_expected': zexp, 'z3_version': z3.get_version_string(), 'verdict': verdict,
        'scope': ['x86-64 server core; ARM64/RISC-V Keccak-to-verify ratio is a federation bounty',
                  'variable-time HashToPoint verifier class = H3/S1 binding class',
                  'B_ALLOW/E/S_FROZEN read live from ledger; a ledger change moves c_req automatically',
                  '0 consensus bytes, no new rule'],
        'fails': FAILS, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    print('%s: FE1-G2 | %s | c_req %d (T2041 %d, live-only %d) | d_max %.4f%% live %.4f..%.4f%% | tol@c_req %.4f%% FU '
          'k_max %.1f/%.1f ns vs unrolled %.1f | drafts %d C %s | G1 %s | z3 %s | failed %s | %.1f s' % (
              'PASS' if not FAILS else 'FAIL', verdict, c_req, C_NEW_T2041, c_req_live, 100 * float(d_max),
              100 * float(d_live_min), 100 * float(d_live_max), 100 * float(tol), float(kmax_raw), float(kmax_head),
              float(k_unr), len(drafts), c_arch, g1.get('status'), all(zz[k] == v for k, v in zexp.items()), FAILS,
              time.time() - T0))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())

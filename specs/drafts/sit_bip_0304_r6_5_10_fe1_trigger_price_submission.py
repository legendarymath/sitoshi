#!/usr/bin/env python3
'''SIT-BIP-0304 R6.5.10: FE-1 C_FE reprice submitted to Red-Team's pre-registered release gate FE1-G2.

FE1-G2 (T2043) releases FE-1 only if a specs/drafts/sit_bip_0304_r6_5_10*.py draft exits 0 and its C_FE is at
least G2's live minimum. R6.7.1 (T2044) set C_FE = 1636 WU under a file name G2 does not scan, so G2 would print
AWAITING. This file is that draft. It adds no new rule: R6.5.10 is the adoption form of R6.7.1-a..c.
  R6.5.10-a  C_FE = 1602 + ceil(1.5*G_MIX/ALPHA_PUB) = 1636 WU, G_MIX = 1468*ALPHA_PUB - 1 (consensus constants only).
  R6.5.10-b  Under G2's own rule (STAR + envelope + 1.5*d <= C*ALPHA), 1636 holds for every d up to ~1.568% FU,
             above the R6.7-c reopen trigger G_MIX = 1.5562%. G2 can hold 1636 only after the trigger has fired.
  R6.5.10-c  B_STAR, B_ALLOW, E, S_FROZEN unchanged. The FE-1 ledger v7 row (R6.7.1-d) follows after G2 releases.
This draft never runs G2: G2 runs this draft, so running G2 here would recurse.
Checks: constants pinned from ledger + R6.5.6; G2's ARCHIVED_BINDING and R6510_GLOB read by ast; R6.7.1 rerun
unchanged; G2's own parse_draft_c applied to this file's tag; Z3 over d in [0, G_MIX] and integer FE-1/Falcon mixes.
'''
import ast
import fnmatch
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
R671 = 'specs/drafts/sit_bip_0304_r6_7_1_trigger_priced_fe1_charge.py'
G2 = 'implementation/redteam/fe1_g2_r6510_reprice_signoff_gate.py'
LEDGER = 'specs/drafts/sit_bip_0304_adoption_closure_ledger.py'
R656 = 'specs/drafts/sit_bip_0304_r6_5_6_mixed_block_freeze.py'
C_FE_R6510 = 1636
C_FE_OLD = 1602
C_FALCON = 1468
MAX_WU = 4000000
HEAD = F(3, 2)
R671_VERDICT = 'R671_FE1_1636_PRICED_ON_TRIGGER_READY_FOR_REDTEAM_SIGNOFF'


def log(m):
    print('[r6.5.10-fe1 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def ceil_frac(x):
    x = F(x)
    return -((-x.numerator) // x.denominator)


def rv(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def zchk(*cons):
    s = z3.Solver()
    s.add(*cons)
    return str(s.check())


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
    c['STAR'] = F(int(m_star.group(1)), int(m_star.group(2))) if m_star else None
    c['ALPHA'] = F(int(m_alpha.group(1)), int(m_alpha.group(2))) if m_alpha else None
    c['ANCHOR_NS'] = F(m_anchor.group(1)) if m_anchor else None
    return c


def g2_artifacts():
    src = (ROOT / G2).read_text(errors='replace')
    tree = ast.parse(src)
    arch, glob, parser = None, None, None
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            name = node.targets[0].id
            if name == 'ARCHIVED_BINDING':
                arch = ast.literal_eval(node.value)
            elif name == 'R6510_GLOB':
                glob = ast.literal_eval(node.value)
        elif isinstance(node, ast.FunctionDef) and node.name == 'parse_draft_c':
            ns = {'re': re, 'C_FE_FROZEN': C_FE_OLD}
            exec(compile(ast.Module(body=[node], type_ignores=[]), G2, 'exec'), ns)
            parser = ns['parse_draft_c']
    return arch, glob, parser


def run(p, timeout=900):
    t = time.time()
    try:
        cp = subprocess.run([sys.executable, str(ROOT / p)], cwd=str(ROOT), capture_output=True, text=True,
                            timeout=timeout)
        rc, so, se = cp.returncode, cp.stdout or '', cp.stderr or ''
    except subprocess.TimeoutExpired:
        rc, so, se = None, '', 'timeout'
    obj = None
    i = so.find('{')
    if i >= 0:
        try:
            obj, _ = json.JSONDecoder().raw_decode(so[i:])
        except Exception:
            obj = None
    tl = [l for l in so.splitlines() if l.startswith('PASS:') or l.startswith('FAIL:')]
    return {'rc': rc, 'secs': round(time.time() - t, 2), 'obj': obj if isinstance(obj, dict) else None,
            'tag': tl[-1][:300] if tl else '', 'err_tail': se[-500:] if rc else ''}


def main():
    checks = {}
    out = {'spec': 'SIT-BIP-0304 R6.5.10 FE-1 C_FE reprice (R6.7.1 adoption form for Red-Team FE1-G2)'}
    for p in (R671, G2, LEDGER, R656):
        if not (ROOT / p).exists():
            print('FAIL: R6.5.10 | missing %s' % p)
            return 1
    c = pin_constants()
    checks['S1_constants_pinned'] = all(v is not None for v in c.values())
    if not checks['S1_constants_pinned']:
        print(json.dumps({'constants': {k: str(v) for k, v in c.items()}}, indent=1))
        print('FAIL: R6.5.10 | constants not pinned')
        return 1
    alpha, star = c['ALPHA'], c['STAR']
    anchor_ps = c['ANCHOR_NS'] * 1000
    env_ps = c['B_ALLOW_PS'] + c['E_PS'] + 2 * c['S_FROZEN_PS']
    env_fu = F(env_ps) / anchor_ps
    g_mix = C_FALCON * alpha - 1
    lim = MAX_WU * alpha
    checks['S2_alpha_gmix_exact'] = alpha == F(3459, 5000000) and g_mix == F(77812, 5000000)
    checks['S3_envelope_within_u_mix_1602'] = env_fu <= C_FE_OLD * alpha - star

    arch, glob, parser = g2_artifacts()
    checks['S4_file_matches_g2_glob'] = bool(glob) and fnmatch.fnmatch(Path(__file__).name, glob)
    checks['S5_g2_archive_read'] = isinstance(arch, dict) and len(arch) >= 1
    checks['S6_g2_parser_loaded'] = parser is not None

    # prices
    c_new = C_FE_OLD + ceil_frac(HEAD * g_mix / alpha)
    checks['P1_price_literal_and_minimal'] = (c_new == C_FE_R6510 and (c_new - C_FE_OLD) * alpha >= HEAD * g_mix
                                              and (c_new - 1 - C_FE_OLD) * alpha < HEAD * g_mix)

    def c_g2(d):
        return ceil_frac((star + env_fu + HEAD * d) / alpha)

    d_arch = max(F(v) for v in arch.values()) if checks['S5_g2_archive_read'] else None
    c_arch = c_g2(d_arch) if d_arch is not None else None
    c_trig = c_g2(g_mix)
    tol = (C_FE_R6510 * alpha - star - env_fu) / HEAD
    checks['P2_g2_rule_archive_le_price'] = c_arch is not None and c_arch <= C_FE_R6510
    checks['P3_g2_tolerance_covers_trigger'] = tol >= g_mix
    checks['P4_g2_rule_at_trigger_le_price'] = c_trig <= C_FE_R6510
    log('C_FE %d | G2 rule archive d %.5f%% -> %s, at trigger %d | tol@%d %.5f%% vs G_MIX %.5f%%' % (
        c_new, 100 * float(d_arch) if d_arch is not None else -1, c_arch, c_trig, C_FE_R6510, 100 * float(tol),
        100 * float(g_mix)))

    # R6.7.1 unchanged (runs Red-Team FE1-G1 unchanged inside)
    r = run(R671)
    R = r['obj'] or {}
    pr = R.get('prices') or {}
    log('R6.7.1 rc %s %.1fs | %s' % (r['rc'], r['secs'], r['tag'][:200]))
    checks['R1_r671_rc0_verdict'] = r['rc'] == 0 and R.get('verdict') == R671_VERDICT and R.get('fails') == []
    checks['R2_r671_price_1636'] = pr.get('r671') == C_FE_R6510
    g1_live = pr.get('fe1_g1_live')
    checks['R3_g1_live_remedy_le_price'] = isinstance(g1_live, int) and g1_live <= C_FE_R6510
    live_d = (R.get('delta_tolerance_pct') or {}).get('live_d_max')
    checks['R4_live_delta_within_tol'] = isinstance(live_d, (int, float)) and F(repr(float(live_d))) / 100 <= tol

    # Z3
    u, d = z3.Real('u'), z3.Real('d')
    nf, nl = z3.Ints('nf nl')
    w_fe = star + env_fu + HEAD * g_mix
    z = {
        'Z1_any_d_le_gmix_breach_1636': zchk(u >= 0, u <= rv(env_fu), d >= 0, d <= rv(g_mix),
                                             rv(star) + u + rv(HEAD) * d > rv(C_FE_R6510 * alpha)),
        'Z2_trigger_breach_1635': zchk(u == rv(env_fu), d == rv(g_mix),
                                       rv(star) + u + rv(HEAD) * d > rv((C_FE_R6510 - 1) * alpha)),
        'Z3_mixed_fe1_falcon_over_lim': zchk(nf >= 0, nl >= 0, nf * C_FE_R6510 + nl * C_FALCON <= MAX_WU,
                                             z3.ToReal(nf) * rv(w_fe) + z3.ToReal(nl) * rv(1 + g_mix) > rv(lim)),
        'Z4_delta_above_tol_breach_1636': zchk(u == rv(env_fu), d == rv(tol + F(1, 10 ** 9)),
                                               rv(star) + u + rv(HEAD) * d > rv(C_FE_R6510 * alpha)),
    }
    z_exp = {'Z1_any_d_le_gmix_breach_1636': 'unsat',
             'Z2_trigger_breach_1635': 'sat' if c_trig > C_FE_R6510 - 1 else 'unsat',
             'Z3_mixed_fe1_falcon_over_lim': 'unsat',
             'Z4_delta_above_tol_breach_1636': 'sat'}
    checks['Z_as_expected'] = z == z_exp
    log('z3 %s' % json.dumps(z))

    # tag body, checked with G2's own parser before printing
    pre_fails = [k for k, v in checks.items() if not v]
    verdict = 'R6510_HELD' if pre_fails else 'R6510_FE1_C_FE_1636_SUBMITTED_TO_FE1_G2'
    body = ('R6.5.10 | %s | C_FE %d -> %d (+%.2f%%) | G2 rule archive %s / at trigger %d | tol %.4f%% vs G_MIX %.4f%% '
            '| R6.7.1 rc %s G1 live %s | z3 ok %s' % (
                verdict, C_FE_OLD, C_FE_R6510, 100.0 * (C_FE_R6510 - C_FE_OLD) / C_FE_OLD, c_arch, c_trig,
                100 * float(tol), 100 * float(g_mix), r['rc'], g1_live, checks['Z_as_expected']))
    own_src = Path(__file__).read_text(errors='replace')
    parsed = parser('PASS: ' + body, own_src) if parser else (None, 'no parser')
    checks['G1_g2_parser_reads_1636'] = parsed[0] == C_FE_R6510
    fails = [k for k, v in checks.items() if not v]
    if fails:
        verdict = 'R6510_HELD'
        body = body.replace('R6510_FE1_C_FE_1636_SUBMITTED_TO_FE1_G2', verdict)

    out.update({
        'consensus_change': 'C_FE %d -> %d WU (R6.7.1-b; supersedes R6.7 1625 and FE1-G1 1631)' % (C_FE_OLD, C_FE_R6510),
        'constants': {k: str(v) for k, v in c.items()},
        'sha256': {'r671': sha(R671), 'fe1_g2': sha(G2), 'ledger': sha(LEDGER), 'r656': sha(R656)},
        'exact': {'alpha': str(alpha), 'g_mix': str(g_mix), 'g_fe_prime': str(HEAD * g_mix),
                  'envelope_ps': env_ps, 'envelope_fu': float(env_fu), 'tol_fu_at_1636': float(tol)},
        'g2_rule': {'archive_d_max': float(d_arch) if d_arch is not None else None, 'c_archive': c_arch,
                    'c_at_trigger': c_trig, 'glob': glob, 'parser_result': list(parsed)},
        'r671': {'rc': r['rc'], 'secs': r['secs'], 'verdict': R.get('verdict'), 'tag': r['tag'],
                 'fe1_g1_live': g1_live, 'live_d_max_pct': live_d, 'err_tail': r['err_tail']},
        'z3': z, 'z3_expected': z_exp, 'z3_version': z3.get_version_string(),
        'rule_text': {
            'R6.5.10-a': 'C_FE = 1602 + ceil(1.5*G_MIX/ALPHA_PUB) = 1636 WU; G_MIX = 1468*ALPHA_PUB - 1.',
            'R6.5.10-b': 'Under FE1-G2 rule, 1636 holds for d <= %.4f%% FU > G_MIX %.4f%%; G2 can hold 1636 only after the R6.7-c trigger fires.' % (
                100 * float(tol), 100 * float(g_mix)),
            'R6.5.10-c': 'B_STAR, B_ALLOW, E, S_FROZEN unchanged; FE-1 ledger v7 row (R6.7.1-d) follows FE1-G2 release.'},
        'scope': ['x86-64 H3 host via R6.7.1 -> FE1-G1; ARM64/RISC-V Keccak ratio is federation bounty T-047',
                  'consensus verify CPU only', 'this draft does not run FE1-G2 (G2 runs it)',
                  'SR-1 and legacy sighash outside the meter'],
        'checks': checks, 'fails': fails, 'verdict': verdict, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(out, indent=1, default=str))
    print('%s: %s | failed %s | %.1f s' % ('PASS' if not fails else 'FAIL', body, fails, time.time() - T0))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

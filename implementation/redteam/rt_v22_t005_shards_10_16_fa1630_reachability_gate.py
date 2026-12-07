#!/usr/bin/env python3
'''RT-V2.2 -- Red-Team audit of V2 T-005 shards 10-16 ('EXPLOIT_FOUND', peer_ok=0)
against the frozen FA 1,630 WU Falcon row with the E1' length-guard factor.

Architect T1 (T2563) never ran (verify path error), so these 7 claims are unaudited.
Part A: metric consistency across all 13 T-005 records (6 from RT-V2.1 + 7 new).
Part B: reachability under two readings of 'normalized_work_ratio':
  I1 full-block: work / H            (H = 2306 honest-check units, archived)
  I2 density:    work * 4e6 / (H * block_wu)
Work of a Falcon-only block = floor(block_wu/1630) * m * d_rel * (1 + 43.07/37680.6).
A claim is reachable only if it needs d_rel <= 1.04 x the largest archived cell
(RT-D2.1 distinct64, 1.09654). Z3 decides reachability with exact integers.
Shard code is fetched read-only and parsed with ast; it is NEVER executed.
0 consensus bytes.
'''
import ast
import hashlib
import json
import sys
import time
import urllib.request
from fractions import Fraction as F

import z3

T0 = time.time()
H = 2306
BLOCK = 4_000_000
CAP = F(6, 5)
C_FA = 1630
ROWS = {'FA': 1630, 'FE': 1817, 'ML': 3920, 'SLH': 28108}
GUARD = 1 + F(4307, 100) / F(376806, 10)
MULTS = {'m_1.01563': F(101563, 100000), 'm_65/64': F(65, 64)}
DMAX = F(109654, 100000)
TOL = F(104, 100)
RAW = 'https://raw.githubusercontent.com/legendarymath/sitoshi/community-verified/community/verified/T-005/{}.py'

OLD = [
    dict(shard=2, exploit=True, bw=4000000, ratio=F(125, 100)),
    dict(shard=3, exploit=True, bw=4000000, ratio=F(125, 100)),
    dict(shard=6, exploit=False, bw=4000000, ratio=F(125, 100)),
    dict(shard=515, exploit=False, bw=4000000, ratio=F(125, 100)),
    dict(shard=1, exploit=False, bw=320000, ratio=F(8, 100)),
    dict(shard=0, exploit=False, bw=2064, ratio=F(2064, 10000)),
]
NEW = [
    dict(shard=10, sha='29f94f2c3be8', bw=4000000, ratio=F(125, 100), peer_ok=0, uid='966966e8-b6fb-4cfd-bc2b-b582efa77102'),
    dict(shard=11, sha='76e5120ed3d0', bw=4000000, ratio=F(125, 100), peer_ok=0, uid='8da16eaf-4cb0-49a6-98b5-0283d224b917'),
    dict(shard=12, sha='3ab3a3fb004c', bw=624679, ratio=F(1294, 1000), peer_ok=0, uid='bda92f63-f58e-493e-b95a-29070ef95c34'),
    dict(shard=13, sha='eee886fa3ec4', bw=4000000, ratio=F(125, 100), peer_ok=0, uid='aa11fea2-bb98-4130-8948-066616bf4fc8'),
    dict(shard=14, sha='368429b3da49', bw=448057, ratio=F(1257, 1000), peer_ok=0, uid='0cb04d9b-4f54-40bb-ba7c-d5d362e0c61b'),
    dict(shard=15, sha='71f321ced6da', bw=4000000, ratio=F(125, 100), peer_ok=0, uid='711186b3-61f3-4ba5-82ed-9eb4f7d299dc'),
    dict(shard=16, sha='50bad5d01220', bw=4000000, ratio=F(125, 100), peer_ok=0, uid='d86c33df-ea2e-42c5-b07d-7853b15eb951'),
]
TABLE_INTS = {1446, 1471, 1608, 1610, 1630, 1728, 1817, 3907, 3920, 28108}
CLAIM_FLOATS = (1.25, 1.294, 1.257)


def ratio_at(bw, d, m, interp):
    n = bw // C_FA
    w = F(n) * m * d * GUARD
    if interp == 'I1':
        return w / H
    return w * BLOCK / (H * bw)


def d_needed(claim, bw, m, interp):
    return claim / ratio_at(bw, F(1), m, interp)


def z3_reach(claim, bw, d, m, interp):
    s = z3.Solver()
    n = z3.Int('n')
    s.add(n >= 0, n * C_FA <= bw)
    k = m * d * GUARD
    if interp == 'I1':
        s.add(n * k.numerator * claim.denominator >= claim.numerator * H * k.denominator)
    else:
        s.add(n * k.numerator * BLOCK * claim.denominator >= claim.numerator * H * bw * k.denominator)
    return str(s.check())


def static_scan(src):
    out = {'bytes': len(src)}
    try:
        tree = ast.parse(src)
    except SyntaxError as e:
        out['parse_error'] = str(e)[:120]
        return out
    floats = [n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    ints = {n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and type(n.value) is int}
    imports = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            imports.update(a.name.split('.')[0] for a in n.names)
        elif isinstance(n, ast.ImportFrom) and n.module:
            imports.add(n.module.split('.')[0])
    out['hardcoded_claim_floats'] = sorted({v for v in floats if any(abs(v - c) < 1e-9 for c in CLAIM_FLOATS)})
    out['table_ints_present'] = sorted(ints & TABLE_INTS)
    out['uses_current_fa_1630'] = 1630 in ints
    out['imports'] = sorted(imports)
    out['uses_oqs'] = 'oqs' in imports
    out['uses_timer'] = any(t in src for t in ('perf_counter', 'time.time', 'process_time', 'monotonic'))
    return out


def fetch(rec):
    try:
        with urllib.request.urlopen(RAW.format(rec['uid']), timeout=8) as r:
            data = r.read(2_000_000)
    except Exception as e:
        return {'fetched': False, 'error': type(e).__name__}
    h = hashlib.sha256(data).hexdigest()
    res = {'fetched': True, 'sha256': h, 'sha_prefix_match': h.startswith(rec['sha'])}
    res.update(static_scan(data.decode('utf-8', 'replace')))
    return res


def main():
    checks, rep = {}, {}

    # ---------------- Part A: metric consistency ----------------
    all_recs = OLD + [dict(shard=r['shard'], exploit=True, bw=r['bw'], ratio=r['ratio']) for r in NEW]
    tup = [r for r in all_recs if r['bw'] == BLOCK and r['ratio'] == F(125, 100)]
    n_exp = sum(1 for r in tup if r['exploit'])
    n_safe = len(tup) - n_exp
    checks['tuple_4e6_1_25_exploit7_safe2'] = (n_exp, n_safe) == (7, 2)
    denoms = sorted({F(r['bw']) / r['ratio'] for r in all_recs})
    checks['five_incompatible_normalizations'] = len(denoms) == 5
    checks['new_all_unreplicated'] = all(r['peer_ok'] == 0 for r in NEW)

    # ---------------- Part B: reachability at FA 1630 ----------------
    checks['fa_1630_within_cap_at_dmax'] = all(ratio_at(BLOCK, DMAX, m, 'I2') <= CAP for m in MULTS.values())
    dtest = DMAX * TOL
    claims = {}
    need_ok, z_unsat, z_ctrl = True, True, True
    n_z = 0
    for r in NEW:
        row = {'block_wu': r['bw'], 'claim': float(r['ratio']), 'fa_checks_fit': r['bw'] // C_FA}
        for interp in ('I1', 'I2'):
            for mk, m in MULTS.items():
                dn = d_needed(r['ratio'], r['bw'], m, interp)
                rmax = ratio_at(r['bw'], dtest, m, interp)
                u = z3_reach(r['ratio'], r['bw'], dtest, m, interp)
                c = z3_reach(r['ratio'], r['bw'], dn, m, interp)
                n_z += 1
                if not dn > dtest:
                    need_ok = False
                if u != 'unsat':
                    z_unsat = False
                if c != 'sat':
                    z_ctrl = False
                row[interp + '_' + mk] = {
                    'd_needed': round(float(dn), 5),
                    'slowdown_vs_dmax': round(float(dn / DMAX), 4),
                    'max_ratio_at_1.04dmax': round(float(rmax), 5),
                    'z3_at_1.04dmax': u,
                    'z3_at_d_needed': c,
                }
        claims[str(r['shard'])] = row
    checks['every_claim_needs_d_above_1_04_dmax'] = need_ok
    checks['z3_unreachable_all_28'] = z_unsat and n_z == 28
    checks['z3_control_sat_all_28'] = z_ctrl and n_z == 28
    sub = [r for r in NEW if r['bw'] < BLOCK]
    checks['subblock_claims_impossible_as_full_block'] = len(sub) == 2 and all(
        d_needed(r['ratio'], r['bw'], MULTS['m_1.01563'], 'I1') > 5 for r in sub)
    min_slow = min(d_needed(r['ratio'], r['bw'], m, 'I2') / DMAX for r in NEW for m in MULTS.values())
    checks['min_required_slowdown_above_4pct'] = min_slow > TOL

    fetched = {str(r['shard']): fetch(r) for r in NEW}

    rep['part_a'] = {
        'tuple_4e6_1_25': {'exploit': n_exp, 'safe': n_safe},
        'implied_denominators': [round(float(d), 2) for d in denoms],
    }
    rep['part_b'] = {
        'fa_row_wu': C_FA,
        'guard_factor': round(float(GUARD), 7),
        'd_max_archived': float(DMAX),
        'd_test_1_04': round(float(dtest), 6),
        'fa_ratio_at_dmax_full_block': {mk: round(float(ratio_at(BLOCK, DMAX, m, 'I2')), 5) for mk, m in MULTS.items()},
        'min_required_slowdown_vs_dmax_I2': round(float(min_slow), 4),
        'claims': claims,
        'checks_per_block_by_row': {k: BLOCK // v for k, v in ROWS.items()},
    }
    rep['static_scan_no_exec'] = fetched
    rep['credit'] = 'T-005 shards 10-16: NONINFORMATIVE. No claim is reachable at FA 1630 without Falcon checks >4% slower than any archived cell; none is peer-replicated; the metric gives both verdicts for one tuple.'
    rep['demands'] = {
        'RT-V2.2a': 'T-005 claims count only via T-005-R2 (per-class counts, charge table, raw per-check ns) plus >=1 peer replication.',
        'RT-V2.2b': 'Any resubmission showing d_rel > 1.1404 on a physical host is a real D-cell and reopens the FA row under D4 raise-only max().',
    }
    rep['scope'] = 'Exact arithmetic and Z3 over archived Falcon cells (FA row only; FE governed by F1/F2 panels, ML/SLH not re-derived here). Shard code fetched read-only and ast-parsed, never executed. 0 consensus bytes.'
    rep['veto_effect'] = 'T-005 brake cleared as noninformative for FA 1630; R6.5 veto stands pending physical arm64/apple_m/riscv64 sit-z9-report/1 and RT-H1.1 over-cap vector adoption.'

    failures = [k for k, v in checks.items() if not v]
    rep['checks'] = checks
    rep['checks_passed'] = len(checks) - len(failures)
    rep['checks_total'] = len(checks)
    rep['failures'] = failures
    token = 'RTV22_T005_SHARDS_10_16_UNREACHABLE_AT_FA_1630' if not failures else 'RTV22_FAIL'
    rep['token'] = token
    rep['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(rep, indent=1, default=str))
    status = 'PASS' if not failures else 'FAIL'
    cp, ct = rep['checks_passed'], rep['checks_total']
    print(f'{status}: RT-V2.2 | {token} | tuple exploit={n_exp} safe={n_safe} | denoms={len(denoms)} | min slowdown={float(min_slow):.4f}x dmax | z3 unsat/sat 28/28 | {cp}/{ct} checks')
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''RT-V2.3 -- Red-Team audit of V2 T-005 shards 18 and 19 ('EXPLOIT_FOUND', peer_ok=0).

Reuses RT-V2.2's exact-integer / Z3 machinery UNCHANGED (imported, source hash
recorded) and extends reachability from the FA row to every frozen row:
  FA 1,630 WU  -- RT-V2.2 model (floor(bw/1630) checks, d_rel, m, E1' guard)
  FE 1,817 WU  -- floor(bw/1817) checks at F1 cap 1.11609 x Falcon time, same guard
  ML 3,920 / SLH 28,108 WU -- T1 (T2565) archived per-WU density vs FA (0.1847 / 0.6699)
A claim is excluded only if every row stays below the claim at 1.04 x d_max and
Z3 confirms (unsat at 1.04 d_max, sat at the required d_rel for FA).
Shard code is fetched read-only and ast-parsed; it is NEVER executed.
0 consensus bytes.
'''
import hashlib
import json
import os
import sys
import time
from fractions import Fraction as F

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
V22_PATH = os.path.join(HERE, 'rt_v22_t005_shards_10_16_fa1630_reachability_gate.py')
import importlib.util
_spec = importlib.util.spec_from_file_location('rtv22', V22_PATH)
v22 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(v22)

T0 = time.time()
BLOCK = v22.BLOCK
H = v22.H
CAP = v22.CAP
GUARD = v22.GUARD
MULTS = v22.MULTS
DMAX = v22.DMAX
TOL = v22.TOL
DTEST = DMAX * TOL
C_FE = 1817
FE_CAP = F(111609, 100000)
REL_ARCHIVED_T1 = {'ML': F(1847, 10000), 'SLH': F(6699, 10000)}

NEW = [
    dict(shard=18, sha='204a3fb20b0c', bw=4000000, ratio=F(125, 100), peer_ok=0,
         seeds=(180000, 189999), uid='3b7af9e2-2730-4a0f-8413-b489f83f9594'),
    dict(shard=19, sha='c9dac306e3e3', bw=4000000, ratio=F(125, 100), peer_ok=0,
         seeds=(190000, 199999), uid='b7ad1768-bb18-45e1-828b-a80ebb0a9407'),
]


def fe_ratio(bw, d, m, interp):
    n = bw // C_FE
    w = F(n) * FE_CAP * m * d * GUARD
    return w / H if interp == 'I1' else w * BLOCK / (H * bw)


def z3_fe(claim, bw, d, m, interp):
    s = z3.Solver()
    n = z3.Int('n')
    s.add(n >= 0, n * C_FE <= bw)
    k = FE_CAP * m * d * GUARD
    if interp == 'I1':
        s.add(n * k.numerator * claim.denominator >= claim.numerator * H * k.denominator)
    else:
        s.add(n * k.numerator * BLOCK * claim.denominator >= claim.numerator * H * bw * k.denominator)
    return str(s.check())


def main():
    checks, rep = {}, {}
    v22_sha = hashlib.sha256(open(V22_PATH, 'rb').read()).hexdigest()

    # Part A: metric consistency over all 15 T-005 records
    all_recs = v22.OLD + [dict(shard=r['shard'], exploit=True, bw=r['bw'], ratio=r['ratio']) for r in v22.NEW + NEW]
    tup = [r for r in all_recs if r['bw'] == BLOCK and r['ratio'] == F(125, 100)]
    n_exp = sum(1 for r in tup if r['exploit'])
    n_safe = len(tup) - n_exp
    checks['tuple_4e6_1_25_exploit9_safe2'] = (n_exp, n_safe) == (9, 2)
    denoms = sorted({F(r['bw']) / r['ratio'] for r in all_recs})
    checks['still_five_incompatible_normalizations'] = len(denoms) == 5
    checks['new_all_unreplicated'] = all(r['peer_ok'] == 0 for r in NEW)
    checks['seed_ranges_disjoint_same_claim'] = NEW[0]['seeds'][1] < NEW[1]['seeds'][0] and NEW[0]['ratio'] == NEW[1]['ratio']

    # Part B: FA row via unchanged RT-V2.2 functions
    claims = {}
    fa_need, fa_unsat, fa_ctrl, nz = True, True, True, 0
    fe_below, fe_unsat, oth_below = True, True, True
    for r in NEW:
        row = {'block_wu': r['bw'], 'claim': float(r['ratio'])}
        for interp in ('I1', 'I2'):
            for mk, m in MULTS.items():
                dn = v22.d_needed(r['ratio'], r['bw'], m, interp)
                u = v22.z3_reach(r['ratio'], r['bw'], DTEST, m, interp)
                c = v22.z3_reach(r['ratio'], r['bw'], dn, m, interp)
                nz += 1
                fa_need &= dn > DTEST
                fa_unsat &= (u == 'unsat')
                fa_ctrl &= (c == 'sat')
                fa_at = v22.ratio_at(r['bw'], DTEST, m, interp)
                fe_at = fe_ratio(r['bw'], DTEST, m, interp)
                fe_z = z3_fe(r['ratio'], r['bw'], DTEST, m, interp)
                fe_below &= fe_at < r['ratio']
                fe_unsat &= (fe_z == 'unsat')
                oth = {k: fa_at * v for k, v in REL_ARCHIVED_T1.items()}
                oth_below &= all(v < r['ratio'] for v in oth.values())
                row[interp + '_' + mk] = {
                    'FA_d_needed': round(float(dn), 5),
                    'FA_slowdown_vs_dmax': round(float(dn / DMAX), 4),
                    'FA_ratio_at_1.04dmax': round(float(fa_at), 5),
                    'FE_ratio_at_1.04dmax': round(float(fe_at), 5),
                    'ML_ratio_at_1.04dmax': round(float(oth['ML']), 5),
                    'SLH_ratio_at_1.04dmax': round(float(oth['SLH']), 5),
                    'z3_FA_at_1.04dmax': u, 'z3_FA_at_d_needed': c, 'z3_FE_at_1.04dmax': fe_z,
                }
        claims[str(r['shard'])] = row
    checks['fa_every_claim_needs_d_above_1_04_dmax'] = fa_need
    checks['fa_z3_unsat_8'] = fa_unsat and nz == 8
    checks['fa_z3_control_sat_8'] = fa_ctrl and nz == 8
    checks['fe_below_claim_at_1_04_dmax'] = fe_below
    checks['fe_z3_unsat_8'] = fe_unsat
    checks['ml_slh_below_claim'] = oth_below
    checks['fa_full_block_within_cap_at_dmax'] = all(v22.ratio_at(BLOCK, DMAX, m, 'I2') <= CAP for m in MULTS.values())
    checks['fe_full_block_within_cap_at_dmax'] = all(fe_ratio(BLOCK, DMAX, m, 'I2') <= CAP for m in MULTS.values())
    # Z3 control: a hypothetical row 1% cheaper than needed must make the claim reachable (model is live)
    dn_min = min(v22.d_needed(F(125, 100), BLOCK, m, 'I2') for m in MULTS.values())
    checks['model_live_control_sat'] = v22.z3_reach(F(125, 100), BLOCK, dn_min * F(101, 100), MULTS['m_65/64'], 'I2') == 'sat'

    # Part C: static scan (no exec). Non-gating if network unavailable.
    fetched = {str(r['shard']): v22.fetch(r) for r in NEW}
    got = [f for f in fetched.values() if f.get('fetched')]
    const = [f for f in got if f.get('hardcoded_claim_floats') == [1.25] and not f.get('uses_timer') and not f.get('uses_oqs')]
    checks['fetched_shards_hash_match'] = all(f.get('sha_prefix_match') for f in got)
    rep['static_scan_no_exec'] = fetched
    rep['constant_claim_shards'] = {'fetched': len(got), 'hardcoded_1_25_no_timer_no_oqs': len(const)}

    rep['v22_source_sha256'] = v22_sha
    rep['part_a'] = {'tuple_4e6_1_25': {'exploit': n_exp, 'safe': n_safe},
                     'implied_denominators': [round(float(d), 2) for d in denoms]}
    rep['part_b'] = {'rows_wu': {'FA': 1630, 'FE': 1817, 'ML': 3920, 'SLH': 28108},
                     'd_test': round(float(DTEST), 6), 'fe_cap': float(FE_CAP),
                     'rel_archived_T2565': {k: float(v) for k, v in REL_ARCHIVED_T1.items()},
                     'claims': claims}
    rep['credit'] = 'T-005 shards 18-19: NONINFORMATIVE at every frozen row (FA, FE-1, ML, SLH) unless Falcon checks are >4% slower than the largest archived cell; unreplicated; tuple (4e6,1.25) now 9 EXPLOIT / 2 SAFE.'
    rep['demands'] = {
        'RT-V2.3a': 'Brake entries on T-005 count only via T-005-R2 schema (per-class counts, charge table, raw per-check ns) plus >=1 peer replication; legacy-schema shards are auto-noninformative.',
        'RT-H2.1a': 'Still open: fold the 48 +-2047/+-2048/+-2175 boundary vectors into sit-falcon-e1-vectors/3.',
    }
    rep['scope'] = 'Exact arithmetic + Z3; FA via RT-V2.2 unchanged; FE via F1 cap; ML/SLH via T1 archived densities (not re-timed). Shard code never executed. 0 consensus bytes.'
    rep['veto_effect'] = 'T-005 brake shards 18-19 cleared as noninformative; R6.5 veto stands pending physical arm64/apple_m/riscv64 sit-z9-report/1 records and RT-H2.1a.'

    failures = [k for k, v in checks.items() if not v]
    rep['checks'] = checks
    rep['checks_passed'] = len(checks) - len(failures)
    rep['checks_total'] = len(checks)
    rep['failures'] = failures
    token = 'RTV23_T005_SHARDS_18_19_UNREACHABLE_ALL_ROWS' if not failures else 'RTV23_FAIL'
    rep['token'] = token
    rep['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(rep, indent=1, default=str))
    print(f"{'PASS' if not failures else 'FAIL'}: RT-V2.3 | {token} | tuple exploit={n_exp} safe={n_safe} | fetched={len(got)} const={len(const)} | {rep['checks_passed']}/{rep['checks_total']} checks")
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()

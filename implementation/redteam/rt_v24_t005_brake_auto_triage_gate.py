#!/usr/bin/env python3
'''RT-V2.4 -- Red-Team audit of V2 T-005 brake shards 20, 24, 28, 29, 30
('EXPLOIT_FOUND', peer_ok=0), and a reusable table-driven triage for future shards.

Reuses RT-V2.2 (FA row) and RT-V2.3 (FE-1 row, ML/SLH archived densities) UNCHANGED
via import; their source SHA-256 values are recorded.
  FA 1,630 WU  floor(bw/1630) checks * m * d_rel * (1 + 43.07/37,680.6)
  FE 1,817 WU  floor(bw/1817) checks * 1.11609 (F1 cap) * same factors
  ML / SLH     T1 (T2565) archived per-WU density relative to FA: 0.1847 / 0.6699
A claim is excluded only if, in every (interpretation, multiplier) cell:
  FA needs d_rel > 1.04 * d_max (1.09654) AND Z3 unsat at 1.04 d_max AND Z3 sat at d_needed,
  FE ratio < claim AND Z3 unsat at 1.04 d_max, ML/SLH ratio < claim.
RT-V2.3a in code: a record whose metric keys lack the T-005-R2 fields
(per_class_counts, charge_table, per_check_ns) is LEGACY_SCHEMA.
Usage: python3 rt_v24_...py [records.json]  (optional extra records, same field names)
Shard code is fetched read-only and ast-parsed; it is NEVER executed. 0 consensus bytes.
'''
import glob
import hashlib
import importlib.util
import json
import os
import sys
import time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))


def _load(name, fn):
    p = os.path.join(HERE, fn)
    spec = importlib.util.spec_from_file_location(name, p)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(open(p, 'rb').read()).hexdigest()


v22, V22_SHA = _load('rtv22', 'rt_v22_t005_shards_10_16_fa1630_reachability_gate.py')
v23, V23_SHA = _load('rtv23', 'rt_v23_t005_shards_18_19_all_rows_gate.py')

T0 = time.time()
BLOCK, H, CAP, MULTS = v22.BLOCK, v22.H, v22.CAP, v22.MULTS
DMAX, TOL = v22.DMAX, v22.TOL
DTEST = DMAX * TOL
C_FA = v22.C_FA
REL = v23.REL_ARCHIVED_T1
R2_KEYS = {'per_class_counts', 'charge_table', 'per_check_ns'}
LEGACY_KEYS = ['shard_index', 'seed_start', 'seed_end', 'block_wu', 'normalized_work_ratio', 'exploit_found']

NEW = [
    dict(shard=20, sha='79281047ad62', bw=4000000, ratio='1.25', peer_ok=0, seeds=(200000, 209999),
         uid='dfe5e9d0-79fd-48ab-9b49-34792c0c59fd', metric_keys=LEGACY_KEYS),
    dict(shard=24, sha='56fbbf585c1a', bw=4000000, ratio='1.25', peer_ok=0, seeds=(240000, 249999),
         uid='572d1551-d05f-46d3-977b-fc25ba5104c7', metric_keys=LEGACY_KEYS),
    dict(shard=28, sha='2fc5488283ae', bw=4000000, ratio='1.25', peer_ok=0, seeds=(280000, 289999),
         uid='262044a5-69ee-4ce5-a304-5c1acb3d9977', metric_keys=LEGACY_KEYS),
    dict(shard=29, sha='89444cb03653', bw=4000000, ratio='1.25', peer_ok=0, seeds=(290000, 299999),
         uid='56fc6058-c7c1-42ef-a8df-f1661160d76d', metric_keys=LEGACY_KEYS),
    dict(shard=30, sha='ab6852c9510c', bw=688169, ratio='1.306', peer_ok=0, seeds=(300000, 309999),
         uid='c31b434a-2357-40a3-b787-c8b960400d79', metric_keys=LEGACY_KEYS),
]


def norm(r):
    r = dict(r)
    r['ratio'] = F(str(r['ratio']))
    r['bw'] = int(r['bw'])
    return r


def triage_schema(r):
    keys = set(r.get('metric_keys', []))
    return 'T005_R2' if R2_KEYS <= keys else 'LEGACY_SCHEMA'


def audit(r):
    '''Return (excluded_all_rows, row_report, n_cells).'''
    claim, bw = r['ratio'], r['bw']
    row = {'block_wu': bw, 'claim': float(claim), 'fa_checks_fit': bw // C_FA,
           'fe_checks_fit': bw // v23.C_FE, 'schema': triage_schema(r)}
    ok, n = True, 0
    for interp in ('I1', 'I2'):
        for mk, m in MULTS.items():
            n += 1
            if bw // C_FA == 0:
                dn, u, c = None, 'unsat', 'n/a'
                fa = F(0)
            else:
                dn = v22.d_needed(claim, bw, m, interp)
                u = v22.z3_reach(claim, bw, DTEST, m, interp)
                c = v22.z3_reach(claim, bw, dn, m, interp)
                fa = v22.ratio_at(bw, DTEST, m, interp)
            fe = v23.fe_ratio(bw, DTEST, m, interp)
            fez = v23.z3_fe(claim, bw, DTEST, m, interp)
            oth = {k: fa * v for k, v in REL.items()}
            cell_ok = ((dn is None or dn > DTEST) and u == 'unsat' and c in ('sat', 'n/a')
                       and fe < claim and fez == 'unsat' and all(v < claim for v in oth.values()))
            ok &= cell_ok
            row[interp + '_' + mk] = {
                'FA_d_needed': None if dn is None else round(float(dn), 5),
                'FA_slowdown_vs_dmax': None if dn is None else round(float(dn / DMAX), 4),
                'FA_ratio_at_1.04dmax': round(float(fa), 5),
                'FE_ratio_at_1.04dmax': round(float(fe), 5),
                'ML_ratio_at_1.04dmax': round(float(oth['ML']), 5),
                'SLH_ratio_at_1.04dmax': round(float(oth['SLH']), 5),
                'z3_FA_at_1.04dmax': u, 'z3_FA_at_d_needed': c, 'z3_FE_at_1.04dmax': fez,
                'excluded': cell_ok,
            }
    row['verdict'] = ('NONINFORMATIVE' if ok and r.get('peer_ok', 0) == 0 else
                      'EXCLUDED_REPLICATED' if ok else 'REACHABLE_NEEDS_REPLICATION')
    return ok, row, n


def main():
    checks, rep = {}, {}
    new = [norm(r) for r in NEW]
    extra = []
    if len(sys.argv) > 1:
        extra = [norm(r) for r in json.load(open(sys.argv[1]))]

    # Part A: metric consistency over every T-005 record audited so far
    prior = v22.OLD + [dict(shard=r['shard'], exploit=True, bw=r['bw'], ratio=r['ratio'])
                       for r in v22.NEW + v23.NEW]
    allr = prior + [dict(shard=r['shard'], exploit=True, bw=r['bw'], ratio=r['ratio']) for r in new]
    tup = [r for r in allr if r['bw'] == BLOCK and r['ratio'] == F(125, 100)]
    n_exp = sum(1 for r in tup if r['exploit'])
    n_safe = len(tup) - n_exp
    denoms = sorted({F(r['bw']) / r['ratio'] for r in allr})
    checks['new_records_5'] = len(new) == 5
    checks['new_all_unreplicated'] = all(r['peer_ok'] == 0 for r in new)
    checks['tuple_4e6_1_25_exploit13_safe2'] = (n_exp, n_safe) == (13, 2)
    checks['six_incompatible_normalizations'] = len(denoms) == 6
    checks['seed_ranges_disjoint'] = all(new[i]['seeds'][1] < new[i + 1]['seeds'][0] for i in range(len(new) - 1))
    checks['all_new_legacy_schema'] = all(triage_schema(r) == 'LEGACY_SCHEMA' for r in new)
    checks['triage_recognizes_r2'] = triage_schema({'metric_keys': LEGACY_KEYS + sorted(R2_KEYS)}) == 'T005_R2'

    # Part B: reachability at every frozen row
    claims, all_ok, ncells = {}, True, 0
    for r in new:
        ok, row, n = audit(r)
        all_ok &= ok
        ncells += n
        claims[str(r['shard'])] = row
    checks['every_cell_excluded_all_rows'] = all_ok and ncells == 20
    s30 = claims['30']
    checks['shard30_fa_needs_above_1_04_dmax_I2'] = all(
        s30['I2_' + mk]['FA_slowdown_vs_dmax'] > float(TOL) for mk in MULTS)
    checks['shard30_fe_below_claim_I2'] = all(s30['I2_' + mk]['FE_ratio_at_1.04dmax'] < 1.306 for mk in MULTS)
    checks['fa_full_block_within_cap_at_dmax'] = all(v22.ratio_at(BLOCK, DMAX, m, 'I2') <= CAP for m in MULTS.values())
    checks['fe_full_block_within_cap_at_dmax'] = all(v23.fe_ratio(BLOCK, DMAX, m, 'I2') <= CAP for m in MULTS.values())
    # liveness: a Falcon row 1% slower than needed must make shard 30 reachable
    dn30 = min(v22.d_needed(F('1.306'), 688169, m, 'I2') for m in MULTS.values())
    checks['model_live_control_sat'] = v22.z3_reach(F('1.306'), 688169, dn30 * F(101, 100), MULTS['m_65/64'], 'I2') == 'sat'

    extra_rep = {}
    for r in extra:
        ok, row, _ = audit(r)
        extra_rep[str(r.get('shard'))] = row

    # Part C: static scan, never executed; network failure is non-gating
    v22.CLAIM_FLOATS = (1.25, 1.294, 1.257, 1.306)
    fetched = {str(r['shard']): v22.fetch(r) for r in new}
    got = [f for f in fetched.values() if f.get('fetched')]
    const = [f for f in got if f.get('hardcoded_claim_floats') and not f.get('uses_timer') and not f.get('uses_oqs')]
    checks['fetched_shards_hash_match'] = all(f.get('sha_prefix_match') for f in got)

    v3 = sorted(os.path.relpath(p, ROOT) for p in glob.glob(os.path.join(ROOT, 'specs', 'drafts', '*falcon_e1_vectors_v3*.json')))

    rep['v22_source_sha256'] = V22_SHA
    rep['v23_source_sha256'] = V23_SHA
    rep['part_a'] = {'tuple_4e6_1_25': {'exploit': n_exp, 'safe': n_safe},
                     'implied_denominators': [round(float(d), 2) for d in denoms]}
    rep['part_b'] = {'rows_wu': {'FA': 1630, 'FE': 1817, 'ML': 3920, 'SLH': 28108},
                     'd_test': round(float(DTEST), 6), 'cells': ncells, 'claims': claims}
    rep['extra_records'] = extra_rep
    rep['static_scan_no_exec'] = fetched
    rep['constant_claim_shards'] = {'fetched': len(got), 'hardcoded_claim_no_timer_no_oqs': len(const)}
    rep['rt_h21a_vectors_v3_present'] = v3
    rep['credit'] = 'T-005 shards 20/24/28/29/30: NONINFORMATIVE at FA, FE-1, ML and SLH unless Falcon checks run >4% slower than the largest archived cell; all legacy schema; all unreplicated.'
    rep['demands'] = {
        'RT-V2.4a': 'Future legacy-schema brake shards are triaged by passing a records JSON to this gate; no new per-shard gate is needed.',
        'RT-H2.1a': 'Open unless rt_h21a_vectors_v3_present is non-empty: fold the 48 +-2047/+-2048/+-2175 vectors into sit-falcon-e1-vectors/3.',
    }
    rep['scope'] = 'Exact arithmetic + Z3; functions imported unchanged from RT-V2.2/RT-V2.3; ML/SLH from archived T1 densities (not re-timed). Shard code never executed. 0 consensus bytes.'
    rep['veto_effect'] = 'Brake shards 20/24/28/29/30 cleared as noninformative; R6.5 veto stands pending physical arm64/apple_m/riscv64 sit-z9-report/1 records and RT-H2.1a.'

    failures = [k for k, v in checks.items() if not v]
    rep['checks'] = checks
    rep['checks_passed'] = len(checks) - len(failures)
    rep['checks_total'] = len(checks)
    rep['failures'] = failures
    token = 'RTV24_T005_SHARDS_20_24_28_29_30_UNREACHABLE_ALL_ROWS' if not failures else 'RTV24_FAIL'
    rep['token'] = token
    rep['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(rep, indent=1, default=str))
    s30s = s30['I2_m_65/64']['FA_slowdown_vs_dmax']
    print(f"{'PASS' if not failures else 'FAIL'}: RT-V2.4 | {token} | tuple exploit={n_exp} safe={n_safe} | denoms={len(denoms)} | s30 FA need={s30s}x dmax | fetched={len(got)} const={len(const)} | v3={bool(v3)} | {rep['checks_passed']}/{rep['checks_total']} checks")
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()

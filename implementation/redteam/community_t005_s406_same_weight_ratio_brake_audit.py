#!/usr/bin/env python3
'''Red-Team: T-005 shard 406 emergency brake and the same-weight calibration test.

The V2 digest lists T-005 shard 406 (seeds 4,060,000-4,069,999) as EXPLOIT_FOUND with
block_wu = 1,280,000 and normalized_work_ratio = 128. Earlier Red-Team gates cleared shards
508, 421 and 378. No file in implementation/redteam/ audits shard 406. This gate:
  A. bounds the PQ verification work any 1,280,000 WU block can carry, in Turn 24 honest-block
     equivalents (1,024 / 2,306 / 496 checks). It uses two models, no charge rule
     (1 WU per signature byte) and the SIT-BIP-0002 R6.5 charges (3,256 / 1,446 / 6,721 WU),
     and solves each exactly over the integers and with Z3 over the reals;
  B. compares shard 406 with shard 383, which reports the same 1,280,000 WU as PROVEN_SAFE at
     1.2. Every work bound is a function of block weight, so two ratios at one weight show that
     the harness ratio does not measure work;
  C. checks that every flagged ratio exceeds the uncharged ceiling of a 4,000,000 WU block;
  D. fetches the community source as text and parses it with ast (never executed, non-gating);
  E. reruns the shard 421/378 gate unchanged as a regression.
'''
import ast
import hashlib
import json
import math
import subprocess
import sys
import time
import urllib.request
from fractions import Fraction
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
PRIOR = ROOT / 'implementation' / 'redteam' / 'community_t005_s421_s378_oracle_and_release_scope_gate.py'

MAX_W = 4_000_000
TARGET = Fraction(6, 5)
ML, FAL, SLH = 'ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s'
ORDER = (SLH, ML, FAL)
HONEST = {ML: 1024, FAL: 2306, SLH: 496}
FLOORS = {ML: 3256, FAL: 1446, SLH: 6721}
SIG_B = {ML: 2420, FAL: 666, SLH: 7856}
RAW = 'https://raw.githubusercontent.com/legendarymath/sitoshi/community-verified/community/verified/T-005/'

# shard, exploit_found, block_wu, ratio, sha prefix, file uuid.
# 406/421/378/508/383 verbatim from the current V2 digest; 366/464 as recorded by the 421/378 gate.
DIGEST = [
    (406, True, 1280000, '128', 'c4a750ad698d', '1c435e1e-0254-4203-b38d-839f94b7e0dc'),
    (421, True, 810000, '81', '0e540ff777cf', '42708784-d358-4ce7-b604-679e44804700'),
    (378, True, 640, '49.23076923076923', '343563714f08', '5cf423a1-2915-4a0b-9e0c-b5b5f8d9830e'),
    (508, True, 640000, '64', 'c6d140435805', 'fa4e8255-069b-462f-9701-3aa13cd9928d'),
    (383, False, 1280000, '1.2', 'c6f7a6228b4e', 'f094481b-228a-454a-ba80-25bde08ec06f'),
    (366, False, 2240000, '0.56', 'f904ee06a42b', '690347c7-c6e5-4985-8922-435e9327d758'),
    (464, False, 10000, '1', '6f6913efc2fa', '91053e22-e18d-4fb7-8cf5-d1ce6442607e'),
]
CLEARED_EARLIER = {
    508: 'community_t005_s508_ratio_oracle_and_r6291_closure_audit.py (Turn 1592)',
    421: 'community_t005_s421_s378_oracle_and_release_scope_gate.py',
    378: 'community_t005_s421_s378_oracle_and_release_scope_gate.py',
}
TARGET_SHARD, TWIN_SHARD = 406, 383
FIXED_REF = 10000


def log(msg):
    print('[rt-t005-406 %5.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def row_of(shard):
    return next(r for r in DIGEST if r[0] == shard)


def integer_max(budget, cost):
    '''Exact maximum honest-block work of any integer check mix whose total cost fits the budget.'''
    lcm = math.lcm(*HONEST.values())
    w = {k: lcm // HONEST[k] for k in ORDER}
    cs, cm, cf = cost[SLH], cost[ML], cost[FAL]
    best, mix = -1, None
    for s in range(budget // cs + 1):
        rem = budget - s * cs
        for m in range(rem // cm + 1):
            f = (rem - m * cm) // cf
            num = s * w[SLH] + m * w[ML] + f * w[FAL]
            if num > best:
                best, mix = num, (s, m, f)
    s, m, f = mix
    return Fraction(best, lcm), {'slh': s, 'ml': m, 'falcon': f,
                                 'cost_wu': s * cs + m * cm + f * cf,
                                 'work': round(best / lcm, 6)}


def continuous_max(budget, cost):
    return Fraction(budget, min(cost[k] * HONEST[k] for k in ORDER))


def reach(budget, cost, work_min):
    '''Real relaxation: unsat implies that no integer mix reaches work_min.'''
    n = {k: z3.Real('n_' + k[:3]) for k in ORDER}
    s = z3.Solver()
    s.add(*[n[k] >= 0 for k in ORDER])
    s.add(z3.Sum([n[k] * cost[k] for k in ORDER]) <= budget)
    s.add(z3.Sum([n[k] * z3.Q(1, HONEST[k]) for k in ORDER]) >= z3.Q(work_min.numerator, work_min.denominator))
    return str(s.check())


def part_a():
    shard, flagged, wu, ratio_s, sha, uuid = row_of(TARGET_SHARD)
    claim = Fraction(ratio_s)
    bw, bmix = integer_max(wu, SIG_B)
    rw, rmix = integer_max(wu, FLOORS)
    cb, cr = continuous_max(wu, SIG_B), continuous_max(wu, FLOORS)
    require(bw <= cb and rw <= cr, 'integer optimum within continuous bound')
    require(rw <= bw, 'R6.5 never exceeds bytes-only')
    z = {
        'bytes_only_reach_claim': reach(wu, SIG_B, claim),
        'r65_reach_claim': reach(wu, FLOORS, claim),
        'bytes_only_reach_bound_exact': reach(wu, SIG_B, cb),
        'bytes_only_reach_bound_plus_1e-6': reach(wu, SIG_B, cb + Fraction(1, 10 ** 6)),
        'r65_reach_1.2': reach(wu, FLOORS, TARGET),
    }
    require(z['bytes_only_reach_claim'] == 'unsat', 'claimed 128x unreachable with zero charges')
    require(z['r65_reach_claim'] == 'unsat', 'claimed 128x unreachable under R6.5')
    require(z['bytes_only_reach_bound_exact'] == 'sat', 'control: continuous bound attained (model has teeth)')
    require(z['bytes_only_reach_bound_plus_1e-6'] == 'unsat', 'continuous bound is tight')
    require(z['r65_reach_1.2'] == 'unsat', 'R6.5 keeps a 1,280,000 WU block below 1.2x')
    gap = claim / cb
    log('406: uncharged int max %.6fx, R6.5 int max %.6fx, claim %s, overclaim %.1fx' % (float(bw), float(rw), ratio_s, float(gap)))
    return {'shard': shard, 'sha': sha, 'block_wu': wu, 'claimed_ratio': ratio_s,
            'bytes_only_integer_max': bmix, 'r65_integer_max': rmix,
            'bytes_only_continuous_bound': round(float(cb), 6),
            'r65_continuous_bound': round(float(cr), 6),
            'overclaim_factor_vs_uncharged_bound': round(float(gap), 3),
            'z3': z,
            'verdict': ('CLEARED: no PQ check mix in 1,280,000 WU reaches 128x; max %sx with zero charges, %sx under R6.5'
                        % (bmix['work'], rmix['work']))}


def part_b():
    t, w = row_of(TARGET_SHARD), row_of(TWIN_SHARD)
    require(t[2] == w[2], 'twin shards share block weight')
    require(Fraction(t[3]) != Fraction(w[3]), 'twin shards report different ratios')
    cb = continuous_max(t[2], SIG_B)
    require(Fraction(t[3]) > cb and Fraction(w[3]) > cb,
            'both ratios exceed the physical uncharged ceiling at 1,280,000 WU')
    implied = {}
    for shard, flagged, wu, ratio_s, _, _ in DIGEST:
        require(flagged == (Fraction(ratio_s) > TARGET), 'shard %d label follows ratio > 1.2' % shard)
        implied.setdefault(str(round(wu / float(ratio_s), 3)), []).append(shard)
    fixed = [r[0] for r in DIGEST if Fraction(r[2]) / Fraction(r[3]) == FIXED_REF]
    require(sorted(fixed) == [406, 421, 464, 508], 'ratio = block_wu/10000 exactly for 406, 421, 464, 508: %s' % fixed)
    for shard in fixed:
        r = row_of(shard)
        require(r[1] == (r[2] > FIXED_REF * TARGET), 'shard %d flags iff block_wu > 12,000' % shard)
    require(len(implied) >= 4, 'at least four distinct implied reference weights')
    log('implied reference WU groups: %s' % implied)
    return {'twin': {'shard_406_ratio': t[3], 'shard_383_ratio': w[3], 'block_wu': t[2],
                     'uncharged_ceiling_at_this_weight': round(float(cb), 6),
                     'both_above_ceiling': True},
            'implied_reference_wu_groups': implied,
            'ratio_equals_block_wu_over_10000': sorted(fixed),
            'flag_threshold_block_wu_for_fixed_ref_shards': int(FIXED_REF * TARGET),
            'finding': ('T-005 harness calibration defect: for 4 of 7 shards normalized_work_ratio = block_wu/10,000, '
                        'so any block above 12,000 WU is flagged; shard 383 at the same weight as 406 reports 1.2, '
                        'also above the 0.833x physical ceiling. The ratio measures neither verification work nor a '
                        'single function of weight.')}


def part_c():
    g_bytes, g_bmix = integer_max(MAX_W, SIG_B)
    g_r65, g_rmix = integer_max(MAX_W, FLOORS)
    require(g_r65 <= TARGET, 'R6.5 full block <= 1.2x')
    require(Fraction(26, 10) < g_bytes < Fraction(2605, 1000), 'uncharged full block in (2.6, 2.605)')
    z = {'bytes_only_4M_reach_2.605': reach(MAX_W, SIG_B, Fraction(2605, 1000)),
         'bytes_only_4M_reach_2.6_control': reach(MAX_W, SIG_B, Fraction(26, 10)),
         'r65_4M_reach_1.2': reach(MAX_W, FLOORS, TARGET)}
    require(z['bytes_only_4M_reach_2.605'] == 'unsat', 'no valid block reaches 2.605x uncharged')
    require(z['bytes_only_4M_reach_2.6_control'] == 'sat', 'control: 2.6x reachable uncharged')
    require(z['r65_4M_reach_1.2'] == 'unsat', 'R6.5 bound holds at 4,000,000 WU')
    flagged = [r for r in DIGEST if r[1]]
    require(all(Fraction(r[3]) > g_bytes for r in flagged), 'every flagged claim exceeds the global uncharged ceiling')
    return {'global_bytes_only_max': g_bmix, 'global_r65_max': g_rmix, 'z3': z,
            'flagged_claims': {str(r[0]): r[3] for r in flagged}}


def fetch(uuid, prefix):
    url = RAW + uuid + '.py'
    try:
        req = urllib.request.Request(url, headers={'User-Agent': 'sitoshi-redteam-triage'})
        with urllib.request.urlopen(req, timeout=8) as r:
            body = r.read(2_000_000)
    except Exception as e:
        return {'fetched': False, 'error': type(e).__name__}
    text = body.decode('utf-8', 'replace')
    sha = hashlib.sha256(body).hexdigest()
    info = {'fetched': True, 'bytes': len(body), 'sha256': sha,
            'sha_prefix_matches_digest': sha.startswith(prefix), 'executed': False}
    try:
        tree = ast.parse(text)
        consts = sorted({n.value for n in ast.walk(tree)
                         if isinstance(n, ast.Constant) and isinstance(n.value, (int, float))
                         and not isinstance(n.value, bool)})
        info.update({'numeric_constants': consts[:40], 'has_10000': 10000 in consts,
                     'has_4000000': 4000000 in consts})
    except SyntaxError:
        info['ast'] = 'syntax_error'
    info['mentions_r65_charges'] = any(t in text for t in ('3256', '1446', '6721'))
    info['mentions_honest_counts'] = any(t in text for t in ('1024', '2306', '496'))
    return info


def part_d():
    return {str(s): fetch(row_of(s)[5], row_of(s)[4]) for s in (TARGET_SHARD, TWIN_SHARD)}


def part_e():
    out = subprocess.run([sys.executable, str(PRIOR)], capture_output=True, text=True, timeout=900)
    lines = out.stdout.strip().splitlines()
    tail = lines[-1] if lines else ''
    require(out.returncode == 0, 'shard 421/378 gate exited %d: %s' % (out.returncode, out.stderr[-300:]))
    require(tail.startswith('PASS'), 'shard 421/378 gate printed PASS')
    return {'ran': True, 'rc': out.returncode, 'tail': tail[:400]}


def main():
    a = part_a()
    b = part_b()
    c = part_c()
    d = part_d()
    e = part_e()
    cleared = dict(CLEARED_EARLIER)
    cleared[TARGET_SHARD] = Path(__file__).name
    flagged = sorted(r[0] for r in DIGEST if r[1])
    require(all(s in cleared for s in flagged), 'every digest-flagged T-005 shard has a clearing gate')
    report = {'schema': 'sitoshi/redteam/t005-406-same-weight/1',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'shard_406': a, 'calibration': b, 'global': c, 'source_text_scan': d,
              'regression_421_378': e,
              'brake_ledger': {str(s): cleared[s] for s in flagged},
              'remaining_v09_blockers': [],
              'demand': ('T-005 harness must report sum_k n_k/H_k over the PQ checks actually in the generated block '
                         '(H = 1024/2306/496) under R6.5 charges, not block_wu/10,000; until then T-005 EXPLOIT flags '
                         'are triaged by this bound, not treated as findings.'),
              'scope': ('PQ-check work in Turn 24 honest-block equivalents; witness bytes priced at 1 WU (attacker '
                        'maximum). Legacy quadratic sighash is a pre-existing issue outside the SIT-BIP-0002 meter. '
                        'Community code fetched as text only, never executed; the fetch does not gate the verdict.'),
              'z3_version': z3.get_version_string(), 'status': 'PASS',
              'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print('PASS: T-005 406 max %sx uncharged, %sx R6.5 (claim 128); twin 383 same %d WU claims 1.2; '
          'ratio = WU/10000 for %s; brake %d/%d cleared'
          % (a['bytes_only_integer_max']['work'], a['r65_integer_max']['work'], a['block_wu'],
             b['ratio_equals_block_wu_over_10000'], len(flagged), len(flagged)))


if __name__ == '__main__':
    main()

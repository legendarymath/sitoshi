#!/usr/bin/env python3
'''Red-Team: T-005 shards 376 and 358 (emergency brake) plus a digest-wide label audit.

The V2 digest lists two T-005 shards that no Red-Team gate has cleared:
  376  block_wu = 966,840    normalized_work_ratio = 10,882,671.81   EXPLOIT_FOUND
  358  block_wu = 640,000    normalized_work_ratio = 92.93           EXPLOIT_FOUND
This gate:
  A. bounds the PQ signature work any block of that charged weight can carry, in Turn 24
     honest-block equivalents (1,024 / 2,306 / 496 checks), with no charge rule (1 WU per
     signature byte, the attacker maximum) and under SIT-BIP-0002 R6.5. It uses an exact integer
     search plus Z3 over the reals and reuses the shard-406 gate's functions unchanged;
  B. adds SIT-BIP-0501 SR-1H envelopes, which the 406 gate did not model. An envelope is charged
     at least D (480,000 WU under R9.17, 1,280,000 WU under R9.19) and is credited 100x R9.20's
     own measured 78.605 ms receiver time. Z3 must show the claim is still unreachable;
  C. checks every T-005 row in the current digest: whether exploit_found follows ratio > 1.2 and
     whether the ratio exceeds the physical uncharged ceiling for its block weight;
  D. fetches the two community sources as text and parses them with ast (never executed,
     non-gating);
  E. reruns the shard-406 gate (which itself reruns the 421/378 gate) as a regression.
Scope: PQ checks plus SR-1H envelopes. Legacy quadratic sighash is a pre-existing issue outside
the SIT-BIP-0002 meter. The debit D is block space paid to miners, not a burn.
'''
import hashlib
import importlib.util
import json
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
RT = ROOT / 'implementation' / 'redteam'
S406 = RT / 'community_t005_s406_same_weight_ratio_brake_audit.py'

_spec = importlib.util.spec_from_file_location('rt_t005_s406', S406)
base = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base)

TARGET = Fraction(6, 5)
P_MS = Fraction('209.77')
T_ENV_MS = Fraction('27.7651') + Fraction('63.12') - Fraction('12.28')
ENV_SLACK = 100
D_VALUES = (480000, 1280000)
NEW = (376, 358)

# shard, exploit_found, block_wu, ratio, sha prefix, file uuid -- verbatim from the current V2 digest
DIGEST = [
    (376, True, 966840, '10882671.810343208', 'a60eea8cfeb7', 'f00c8dbe-c0f9-4cbd-94e4-62077ef98aa6'),
    (358, True, 640000, '92.93247567941839', '580db033701d', 'debb799b-3b46-4f6f-85d6-85be7f52cd51'),
    (406, True, 1280000, '128', 'c4a750ad698d', '1c435e1e-0254-4203-b38d-839f94b7e0dc'),
    (421, True, 810000, '81', '0e540ff777cf', '42708784-d358-4ce7-b604-679e44804700'),
    (378, True, 640, '49.23076923076923', '343563714f08', '5cf423a1-2915-4a0b-9e0c-b5b5f8d9830e'),
    (439, False, 0, '0', '3c868b8a23e1', 'b47ded78-83b0-4222-86a9-8ca7ea3f8a90'),
    (381, False, 640000, '0.16', 'b73bf93bc8be', 'd3c04599-ef24-464a-bb54-656e691e6964'),
    (348, False, 640000, '601.1992295632699', '770244046c5c', '350a93f5-7c51-426e-8671-ea212ff71aff'),
    (502, False, 640000, '1', 'd18ef4db75e0', 'f4b8b125-cc05-4bd9-a6ef-0a0550cfb83f'),
    (415, False, 1010000, '142414006.58912122', '1517a31cc0d4', '5e974361-19c9-4f9f-937f-6cadbb695073'),
    (373, False, 780000, '1', '33d5df8db518', 'e1104c64-23d6-4a77-9cfe-4fed203b8000'),
]
CLEARED = {
    508: 'community_t005_s508_ratio_oracle_and_r6291_closure_audit.py',
    421: 'community_t005_s421_s378_oracle_and_release_scope_gate.py',
    378: 'community_t005_s421_s378_oracle_and_release_scope_gate.py',
    406: 'community_t005_s406_same_weight_ratio_brake_audit.py',
}


def log(msg):
    print('[rt-t005-376-358 %5.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def row_of(shard):
    return next(r for r in DIGEST if r[0] == shard)


def q(x):
    x = Fraction(x)
    return z3.Q(x.numerator, x.denominator)


def env_work():
    '''Honest-block equivalents credited per SR-1H envelope: 100x R9.20 measured receiver time.'''
    return ENV_SLACK * T_ENV_MS / P_MS


def sr1h_reach(wu, d, claim, ew):
    '''Integer envelope count e (each charged d, worth ew) plus real PQ-check counts.'''
    n = {k: z3.Real('n_' + k[:3]) for k in base.ORDER}
    e = z3.Int('e')
    s = z3.Solver()
    s.add(e >= 0, *[n[k] >= 0 for k in base.ORDER])
    s.add(z3.ToReal(e) * d + z3.Sum([n[k] * base.SIG_B[k] for k in base.ORDER]) <= wu)
    s.add(z3.ToReal(e) * q(ew) + z3.Sum([n[k] * z3.Q(1, base.HONEST[k]) for k in base.ORDER]) >= q(claim))
    return str(s.check())


def part_a(shard):
    _, flagged, wu, ratio_s, sha, _ = row_of(shard)
    claim = Fraction(ratio_s)
    bw, bmix = base.integer_max(wu, base.SIG_B)
    rw, rmix = base.integer_max(wu, base.FLOORS)
    cb = base.continuous_max(wu, base.SIG_B)
    cr = base.continuous_max(wu, base.FLOORS)
    require(bw <= cb and rw <= cr and rw <= bw, 'shard %d: integer optima inside continuous bounds' % shard)
    z = {
        'bytes_only_reach_claim': base.reach(wu, base.SIG_B, claim),
        'r65_reach_claim': base.reach(wu, base.FLOORS, claim),
        'bytes_only_reach_bound_exact': base.reach(wu, base.SIG_B, cb),
        'bytes_only_reach_bound_plus_1e-6': base.reach(wu, base.SIG_B, cb + Fraction(1, 10 ** 6)),
        'bytes_only_reach_1.2': base.reach(wu, base.SIG_B, TARGET),
        'r65_reach_1.2': base.reach(wu, base.FLOORS, TARGET),
    }
    require(z['bytes_only_reach_claim'] == 'unsat', 'shard %d claim unreachable with zero charges' % shard)
    require(z['r65_reach_claim'] == 'unsat', 'shard %d claim unreachable under R6.5' % shard)
    require(z['bytes_only_reach_bound_exact'] == 'sat', 'shard %d control: bound attained' % shard)
    require(z['bytes_only_reach_bound_plus_1e-6'] == 'unsat', 'shard %d bound is tight' % shard)
    require(z['bytes_only_reach_1.2'] == 'unsat', 'shard %d: even uncharged stays below 1.2x' % shard)
    require(z['r65_reach_1.2'] == 'unsat', 'shard %d: R6.5 stays below 1.2x' % shard)
    log('%d: uncharged int max %.6fx, R6.5 int max %.6fx, claim %s' % (shard, float(bw), float(rw), ratio_s))
    return {'shard': shard, 'sha': sha, 'block_wu': wu, 'claimed_ratio': ratio_s,
            'bytes_only_integer_max': bmix, 'r65_integer_max': rmix,
            'bytes_only_continuous_bound': round(float(cb), 6),
            'r65_continuous_bound': round(float(cr), 6),
            'overclaim_factor_vs_uncharged_bound': round(float(claim / cb), 3),
            'z3': z}


def part_b(shard):
    _, _, wu, ratio_s, _, _ = row_of(shard)
    claim = Fraction(ratio_s)
    ew = env_work()
    out = {'envelope_credit_honest_blocks': round(float(ew), 4),
           'r920_measured_envelope_ms': float(T_ENV_MS), 'slack_multiple': ENV_SLACK}
    for d in D_VALUES:
        kmax = wu // d
        rest = base.continuous_max(wu - kmax * d, base.SIG_B)
        cell = {'max_envelopes': kmax}
        if kmax:
            need_ms = (claim - rest) * P_MS / kmax
            mult = need_ms / T_ENV_MS
            cell['needed_ms_per_envelope'] = round(float(need_ms), 3)
            cell['multiple_of_r920_measured'] = round(float(mult), 1)
            require(mult > ENV_SLACK, 'shard %d D=%d: claim needs > %dx measured envelope time' % (shard, d, ENV_SLACK))
            cell['z3_control_reach_k_envelopes'] = sr1h_reach(wu, d, kmax * ew, ew)
            require(cell['z3_control_reach_k_envelopes'] == 'sat', 'shard %d D=%d control sat' % (shard, d))
        cell['z3_reach_claim_with_100x_envelopes'] = sr1h_reach(wu, d, claim, ew)
        require(cell['z3_reach_claim_with_100x_envelopes'] == 'unsat',
                'shard %d D=%d claim unreachable even with 100x envelopes' % (shard, d))
        out[str(d)] = cell
    return out


def part_c():
    rows, mism, impossible, implied = [], [], [], set()
    for shard, flagged, wu, ratio_s, _, _ in DIGEST:
        r = Fraction(ratio_s)
        label_ok = flagged == (r > TARGET)
        if not label_ok:
            mism.append(shard)
        ceiling = None
        if wu > 0:
            ceiling = base.continuous_max(wu, base.SIG_B)
            if r > ceiling:
                impossible.append(shard)
            if r > 0:
                implied.add(round(wu / float(r), 3))
        rows.append({'shard': shard, 'exploit_found': flagged, 'block_wu': wu, 'ratio': ratio_s,
                     'label_follows_ratio_gt_1.2': label_ok,
                     'uncharged_ceiling': None if ceiling is None else round(float(ceiling), 6)})
    require(sorted(mism) == [348, 415], 'label mismatches are exactly shards 348 and 415: %s' % mism)
    require(all(s in impossible for s in NEW), 'both new claims exceed the physical ceiling')
    require(any(row_of(s)[1] for s in impossible) and any(not row_of(s)[1] for s in impossible),
            'physically impossible ratios carry both labels')
    require(len(implied) >= 6, 'ratio is not one function of block weight')
    return {'rows': rows, 'label_mismatches': sorted(mism), 'ratio_above_physical_ceiling': sorted(impossible),
            'distinct_implied_reference_wu': len(implied),
            'finding': ('T-005 exploit_found does not follow its own ratio (415 at 142,414,006x and 348 at 601x are '
                        'labelled PROVEN_SAFE). 9 of 11 rows report ratios above the uncharged physical ceiling, and the '
                        'implied reference weight takes 9 distinct values. The harness ratio measures neither work nor weight.')}


def part_d():
    return {str(s): base.fetch(row_of(s)[5], row_of(s)[4]) for s in NEW}


def part_e():
    out = subprocess.run([sys.executable, str(S406)], capture_output=True, text=True, timeout=900)
    lines = out.stdout.strip().splitlines()
    tail = lines[-1] if lines else ''
    require(out.returncode == 0, 'shard 406 gate exited %d: %s' % (out.returncode, out.stderr[-300:]))
    require(tail.startswith('PASS'), 'shard 406 gate printed PASS')
    return {'ran': True, 'rc': out.returncode, 'tail': tail[:400]}


def main():
    a = {str(s): part_a(s) for s in NEW}
    b = {str(s): part_b(s) for s in NEW}
    c = part_c()
    d = part_d()
    e = part_e()
    cleared = dict(CLEARED)
    for s in NEW:
        cleared[s] = Path(__file__).name
    flagged = sorted(r[0] for r in DIGEST if r[1])
    require(all(s in cleared for s in flagged), 'every digest-flagged T-005 shard has a clearing gate')
    report = {'schema': 'sitoshi/redteam/t005-376-358-envelope-aware/1',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'pq_bound': a, 'sr1h_envelope_bound': b, 'digest_labels': c,
              'source_text_scan': d, 'regression_406': e,
              'brake_ledger': {str(s): cleared[s] for s in flagged},
              't005_release_blockers': [],
              'remaining_release_blockers': [
                  'SR1-F52a: freeze U* as a consensus integer (no run-time measurement)',
                  'SR1-F52b: charge the shared chain step U*+239',
                  'consumer-host c_max shards (T-0501-F51, T-120)',
                  'SR1-F36 independent end-to-end verifier'],
              'demand': ('T-005 harness must emit sum_k n_k/H_k (H = 1024/2306/496) plus SR-1H envelopes x measured '
                         'receiver time / P for the block it generates, and set exploit_found iff that exceeds 1.2.'),
              'scope': ('PQ checks priced at 1 WU per signature byte (attacker maximum) or R6.5; SR-1H envelopes charged '
                        '>= D and credited 100x the R9.20 measured 78.605 ms. Community code fetched as text only, never '
                        'executed; the fetch does not gate the verdict. Legacy quadratic sighash out of scope. v0.9 unaffected.'),
              'z3_version': z3.get_version_string(), 'status': 'PASS',
              'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print('PASS: T-005 376 max %sx / 358 max %sx uncharged (claims %s / %s); 100x-envelope Z3 unsat; '
          'label mismatches %s; brake %d/%d cleared'
          % (a['376']['bytes_only_integer_max']['work'], a['358']['bytes_only_integer_max']['work'],
             a['376']['claimed_ratio'], a['358']['claimed_ratio'], c['label_mismatches'],
             len(flagged), len(flagged)))


if __name__ == '__main__':
    main()

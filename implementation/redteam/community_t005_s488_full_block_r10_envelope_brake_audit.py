#!/usr/bin/env python3
'''Red-Team: T-005 shard 488 emergency brake (near-full block) under R6.5 and R10 SR-1H pricing.

The V2 digest lists T-005 shard 488 (seeds 4,880,000-4,889,999) as EXPLOIT_FOUND with
block_wu = 3,964,000 and normalized_work_ratio = 611,033,482.396. No Red-Team gate clears it.
Shards 376/358/406/421 are already cleared. This gate:
  A. bounds the PQ-check work of any 3,964,000 WU block in Turn 24 honest-block equivalents
     (1,024 / 2,306 / 496 checks), uncharged (1 WU per signature byte, attacker maximum) and
     under SIT-BIP-0002 R6.5 (3,256 / 1,446 / 6,721 WU). It uses an exact integer search and Z3,
     with tightness controls. At this weight the uncharged bound EXCEEDS 1.2x, so this row also
     shows that the R6.5 meter is load-bearing;
  B. adds SIT-BIP-0501 SR-1H envelopes under the R10 frozen table. Each envelope is charged only D
     (skeleton and chain steps left out, which favours the attacker) and credited the full R9.24/R9.25
     qualification cap e_h = 0.384 H*. Exact integer optimum plus Z3; at 4,000,000 WU, cap+1e-4
     must become reachable (the cap is tight). Also, with 100x the measured R9.25 t_env credited,
     the 611M claim stays unreachable;
  C. audits labels and physical ceilings for every T-005 row in the current digest;
  D. fetches the community source as text only (never executed, non-gating);
  E. reruns the 376/358 gate, which chains to 406 and 421/378, as a regression.
Scope: PQ checks plus SR-1H envelopes. Legacy quadratic sighash is a pre-existing issue outside the
SIT-BIP-0002 meter. D is block space paid to miners, not a burn. v0.9 unaffected.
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
S376 = RT / 'community_t005_s376_s358_envelope_aware_brake_audit.py'

_spec = importlib.util.spec_from_file_location('rt_t005_s376', S376)
m376 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(m376)
base = m376.base

TARGET = Fraction(6, 5)
MAX_W = 4_000_000
D = 1_280_000
SKEL = 533
U_CHAIN = 1_664
ENV_CAP = Fraction(384, 1000)
TARGET_SHARD = 488

# shard, exploit_found, block_wu, ratio, sha prefix, file uuid -- verbatim from the current V2 digest
DIGEST = [
    (488, True, 3964000, '611033482.3961779', '3b61871b28e4', 'c80f00b8-43c2-43a1-be01-b12f24a1b83d'),
    (376, True, 966840, '10882671.810343208', 'a60eea8cfeb7', 'f00c8dbe-c0f9-4cbd-94e4-62077ef98aa6'),
    (358, True, 640000, '92.93247567941839', '580db033701d', 'debb799b-3b46-4f6f-85d6-85be7f52cd51'),
    (406, True, 1280000, '128', 'c4a750ad698d', '1c435e1e-0254-4203-b38d-839f94b7e0dc'),
    (421, True, 810000, '81', '0e540ff777cf', '42708784-d358-4ce7-b604-679e44804700'),
    (484, False, 320000, '1', 'a83585a114d1', 'fb999e56-2111-4c7f-81c2-a197943aaf83'),
    (439, False, 0, '0', '3c868b8a23e1', 'b47ded78-83b0-4222-86a9-8ca7ea3f8a90'),
    (381, False, 640000, '0.16', 'b73bf93bc8be', 'd3c04599-ef24-464a-bb54-656e691e6964'),
]


def log(msg):
    print('[rt-t005-488 %5.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def row_of(shard):
    return next(r for r in DIGEST if r[0] == shard)


def q(x):
    x = Fraction(x)
    return z3.Q(x.numerator, x.denominator)


def min_rate_den(cost):
    return min(cost[k] * base.HONEST[k] for k in base.ORDER)


def env_reach(wu, charge, credit, target):
    '''Integer envelopes (charged `charge`, worth `credit` H*) plus real R6.5-charged PQ checks.'''
    n = {k: z3.Real('n_' + k[:3]) for k in base.ORDER}
    e = z3.Int('e')
    s = z3.Solver()
    s.add(e >= 0, *[n[k] >= 0 for k in base.ORDER])
    s.add(z3.ToReal(e) * charge + z3.Sum([n[k] * base.FLOORS[k] for k in base.ORDER]) <= wu)
    s.add(z3.ToReal(e) * q(credit) + z3.Sum([n[k] * z3.Q(1, base.HONEST[k]) for k in base.ORDER]) >= q(target))
    return str(s.check())


def env_continuous_max(wu, charge, credit):
    den = min_rate_den(base.FLOORS)
    return max(e * credit + Fraction(wu - e * charge, den) for e in range(wu // charge + 1))


def env_integer_max(wu, charge, credit):
    best, cell = Fraction(-1), None
    for e in range(wu // charge + 1):
        rw, mix = base.integer_max(wu - e * charge, base.FLOORS)
        tot = e * credit + rw
        if tot > best:
            best, cell = tot, dict(mix, envelopes=e, total=round(float(tot), 6))
    return best, cell


def part_a():
    shard, flagged, wu, ratio_s, sha, _ = row_of(TARGET_SHARD)
    claim = Fraction(ratio_s)
    bw, bmix = base.integer_max(wu, base.SIG_B)
    rw, rmix = base.integer_max(wu, base.FLOORS)
    cb = base.continuous_max(wu, base.SIG_B)
    cr = base.continuous_max(wu, base.FLOORS)
    require(bw <= cb and rw <= cr and rw <= bw, 'integer optima inside continuous bounds')
    require(cr == Fraction(wu, min_rate_den(base.FLOORS)), 'R6.5 bound set by the cheapest work-per-WU algorithm')
    require(cr < TARGET, 'R6.5 continuous bound below 1.2x at 3,964,000 WU')
    require(bw > TARGET, 'uncharged integer optimum above 1.2x (meter is load-bearing at this weight)')
    z = {
        'bytes_only_reach_claim': base.reach(wu, base.SIG_B, claim),
        'r65_reach_claim': base.reach(wu, base.FLOORS, claim),
        'bytes_only_reach_bound_exact': base.reach(wu, base.SIG_B, cb),
        'bytes_only_reach_bound_plus_1e-6': base.reach(wu, base.SIG_B, cb + Fraction(1, 10 ** 6)),
        'bytes_only_reach_1.2_control': base.reach(wu, base.SIG_B, TARGET),
        'r65_reach_bound_exact': base.reach(wu, base.FLOORS, cr),
        'r65_reach_bound_plus_1e-6': base.reach(wu, base.FLOORS, cr + Fraction(1, 10 ** 6)),
        'r65_reach_1.2': base.reach(wu, base.FLOORS, TARGET),
    }
    want = {'bytes_only_reach_claim': 'unsat', 'r65_reach_claim': 'unsat',
            'bytes_only_reach_bound_exact': 'sat', 'bytes_only_reach_bound_plus_1e-6': 'unsat',
            'bytes_only_reach_1.2_control': 'sat', 'r65_reach_bound_exact': 'sat',
            'r65_reach_bound_plus_1e-6': 'unsat', 'r65_reach_1.2': 'unsat'}
    for k, v in want.items():
        require(z[k] == v, 'shard 488 %s expected %s got %s' % (k, v, z[k]))
    log('488: uncharged int max %.6fx, R6.5 int max %.6fx (cont %.6f), claim %s' % (float(bw), float(rw), float(cr), ratio_s))
    return {'shard': shard, 'sha': sha, 'block_wu': wu, 'claimed_ratio': ratio_s,
            'bytes_only_integer_max': bmix, 'r65_integer_max': rmix,
            'bytes_only_continuous_bound': round(float(cb), 6),
            'r65_continuous_bound': round(float(cr), 6),
            'r65_continuous_bound_exact': '%d/%d' % (cr.numerator, cr.denominator),
            'overclaim_factor_vs_uncharged_bound': '%.4e' % float(claim / cb),
            'z3': z}


def part_b():
    _, _, wu, ratio_s, _, _ = row_of(TARGET_SHARD)
    claim = Fraction(ratio_s)
    require(ENV_CAP == TARGET * D / MAX_W, 'R9.24 envelope cap 0.384 = 1.2*D/4M')
    out = {}
    charges = {'D_only_attacker_favourable': D,
               'R10_charge_n1': D + SKEL + U_CHAIN * 2}
    require(charges['R10_charge_n1'] == 1283861, 'R10 charge(1) reproduces R9.23 1,283,861 WU')
    for label, ch in charges.items():
        im, icell = env_integer_max(wu, ch, ENV_CAP)
        cm = env_continuous_max(wu, ch, ENV_CAP)
        require(im <= cm, '%s integer within continuous' % label)
        require(cm < TARGET, '%s continuous optimum below 1.2x' % label)
        z = {'reach_1.2': env_reach(wu, ch, ENV_CAP, TARGET),
             'reach_bound_exact': env_reach(wu, ch, ENV_CAP, cm),
             'reach_bound_plus_1e-6': env_reach(wu, ch, ENV_CAP, cm + Fraction(1, 10 ** 6)),
             'reach_claim': env_reach(wu, ch, ENV_CAP, claim)}
        require(z['reach_1.2'] == 'unsat', '%s: 1.2x unreachable' % label)
        require(z['reach_bound_exact'] == 'sat', '%s: bound attained (model has teeth)' % label)
        require(z['reach_bound_plus_1e-6'] == 'unsat', '%s: bound tight' % label)
        require(z['reach_claim'] == 'unsat', '%s: claim unreachable' % label)
        out[label] = {'charge_wu': ch, 'integer_max': icell,
                      'continuous_max': round(float(cm), 6), 'z3': z}
        log('%s: int max %.6f cont %.6f' % (label, float(im), float(cm)))
    full = {'4M_cap_reach_1.2': env_reach(MAX_W, D, ENV_CAP, TARGET),
            '4M_cap_plus_1e-4_reach_1.2': env_reach(MAX_W, D, ENV_CAP + Fraction(1, 10 ** 4), TARGET)}
    require(full['4M_cap_reach_1.2'] == 'unsat', 'full 4M block with D-only envelopes at the cap stays below 1.2x')
    require(full['4M_cap_plus_1e-4_reach_1.2'] == 'sat', 'cap +1e-4 makes 1.2x reachable at 4M (cap load-bearing)')
    out['full_block_cap_tightness'] = full
    ew = m376.env_work()
    k = wu // D
    rest = base.continuous_max(wu - k * D, base.SIG_B)
    need_ms = (claim - rest) * m376.P_MS / k
    mult = need_ms / m376.T_ENV_MS
    zc = {'control_reach_k_envelopes': m376.sr1h_reach(wu, D, k * ew, ew),
          'reach_claim_100x_measured_uncharged_pq': m376.sr1h_reach(wu, D, claim, ew)}
    require(zc['control_reach_k_envelopes'] == 'sat', '100x control sat')
    require(zc['reach_claim_100x_measured_uncharged_pq'] == 'unsat', 'claim unreachable even with 100x t_env and uncharged PQ')
    require(mult > 10 ** 6, 'claim needs > 1e6 x the measured envelope time')
    out['slack_100x_measured'] = {'t_env_ms': float(m376.T_ENV_MS), 'credit_honest_blocks': round(float(ew), 4),
                                  'max_envelopes': k, 'needed_ms_per_envelope': '%.4e' % float(need_ms),
                                  'multiple_of_measured_t_env': '%.4e' % float(mult), 'z3': zc}
    return out


def part_c():
    rows, mism, impossible = [], [], []
    g_ceiling = base.continuous_max(MAX_W, base.SIG_B)
    for shard, flagged, wu, ratio_s, _, _ in DIGEST:
        r = Fraction(ratio_s)
        if flagged != (r > TARGET):
            mism.append(shard)
        ceiling = None
        if wu > 0:
            ceiling = base.continuous_max(wu, base.SIG_B)
            if r > ceiling:
                impossible.append(shard)
        rows.append({'shard': shard, 'exploit_found': flagged, 'block_wu': wu, 'ratio': ratio_s,
                     'uncharged_ceiling': None if ceiling is None else round(float(ceiling), 6),
                     'implied_reference_wu': (round(wu / float(r), 6) if r > 0 else None)})
    flagged = sorted(r[0] for r in DIGEST if r[1])
    require(mism == [], 'current digest labels follow ratio > 1.2: %s' % mism)
    require(set(flagged) <= set(impossible), 'every flagged ratio exceeds its physical uncharged ceiling')
    require(484 in impossible, 'shard 484 (PROVEN_SAFE, ratio 1) also exceeds its 0.208x ceiling')
    require(all(Fraction(row_of(s)[3]) > g_ceiling for s in flagged), 'every flagged claim exceeds the 4M uncharged ceiling')
    return {'rows': rows, 'label_mismatches': mism, 'ratio_above_physical_ceiling': sorted(impossible),
            'global_uncharged_ceiling_4M': round(float(g_ceiling), 6),
            'finding': ('Labels in the current digest follow ratio > 1.2, but 6 of 7 nonzero-weight rows (all 5 flagged and '
                        'PROVEN_SAFE shard 484) report ratios above the uncharged physical ceiling of their own block. '
                        'Shard 488 implies a reference block of ~0.0065 WU. The T-005 ratio is not a work measurement.')}


def part_d():
    r = row_of(TARGET_SHARD)
    return {str(TARGET_SHARD): base.fetch(r[5], r[4])}


def part_e():
    out = subprocess.run([sys.executable, str(S376)], capture_output=True, text=True, timeout=1500)
    lines = out.stdout.strip().splitlines()
    tail = lines[-1] if lines else ''
    require(out.returncode == 0, '376/358 gate exited %d: %s' % (out.returncode, out.stderr[-300:]))
    require(tail.startswith('PASS'), '376/358 gate printed PASS')
    return {'ran': True, 'rc': out.returncode, 'tail': tail[:400]}


def main():
    a = part_a()
    b = part_b()
    c = part_c()
    d = part_d()
    e = part_e()
    cleared = dict(m376.CLEARED)
    for s in m376.NEW:
        cleared[s] = S376.name
    cleared[TARGET_SHARD] = Path(__file__).name
    flagged = sorted(r[0] for r in DIGEST if r[1])
    require(all(s in cleared for s in flagged), 'every digest-flagged T-005 shard has a clearing gate')
    report = {'schema': 'sitoshi/redteam/t005-488-full-block-r10/1',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'pq_bound': a, 'sr1h_r10_envelope_bound': b, 'digest_labels': c,
              'source_text_scan': d, 'regression_376_358': e,
              'brake_ledger': {str(s): cleared[s] for s in flagged},
              't005_release_blockers': [],
              'remaining_release_blockers': [
                  'SR1-F36: end-to-end receiver; seed opening, GGM expansion, leaf commitments and field conversion untimed (R9.25-b np_h)',
                  'T-0501-RH consumer-host shards reporting r_h, ks_h, np_h as same-run ratios'],
              'demand': ('T-005 harness must emit sum_k n_k/H_k (H = 1024/2306/496) under R6.5 charges plus SR-1H envelopes '
                         'x same-run t_env/H* for the block it generates, and set exploit_found iff that exceeds 1.2.'),
              'scope': ('PQ checks priced at 1 WU per signature byte (attacker maximum) or R6.5; SR-1H envelopes charged D only '
                        '(skeleton/chain omitted, attacker-favourable) and credited the 0.384 H* qualification cap, or 100x measured '
                        't_env. Community code fetched as text only, never executed; the fetch does not gate. Legacy quadratic '
                        'sighash out of scope. v0.9 unaffected.'),
              'z3_version': z3.get_version_string(), 'status': 'PASS',
              'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print('PASS: T-005 488 claim %s | uncharged max %sx | R6.5 max %sx (cont %s) | R10 envelopes+R6.5 max %s | '
          '4M cap+1e-4 %s | brake %d/%d cleared'
          % (a['claimed_ratio'], a['bytes_only_integer_max']['work'], a['r65_integer_max']['work'],
             a['r65_continuous_bound'], b['D_only_attacker_favourable']['continuous_max'],
             b['full_block_cap_tightness']['4M_cap_plus_1e-4_reach_1.2'], len(flagged), len(flagged)))


if __name__ == '__main__':
    main()

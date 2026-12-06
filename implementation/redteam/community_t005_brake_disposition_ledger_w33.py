#!/usr/bin/env python3
'''Red-Team: T-005 emergency-brake disposition ledger for v0.9 (shards 488, 376, 358, 406, 421).

Turn 1915 (Release Editor) located Core audits for T-005 shards 358, 376 and 488 but no
disposition for 406 or 421. Both were cleared earlier by Red-Team gates already committed in
implementation/redteam/:
  406  community_t005_s406_same_weight_ratio_brake_audit.py
  421  community_t005_s421_s378_oracle_and_release_scope_gate.py
This ledger:
  A. maps every digest-flagged T-005 shard to its clearing gate, hashes the gate file and checks
     that the gate's own copy of the digest row equals the current V2 digest row verbatim;
  B. reruns each gate's work-bound sections in this process (network fetch stubbed, subprocess
     regressions skipped) and records PASS/FAIL per section;
  C. re-derives every bound under the v0.9 W3.3 charge table (ML-DSA-44 3,256 / Falcon-512
     1,446 / SLH-DSA 7,859 WU). The earlier gates priced SLH-DSA at the superseded 6,721 WU.
     Z3 proves that raising a charge can only shrink the feasible set, and checks each claim, the
     1.2x target and bound tightness under W3.3. The integer optimum is recomputed here and
     cross-checked against the gate implementation;
  D. audits labels of the PROVEN_SAFE T-005 rows in the current digest (informational).
Scope: PQ signature checks. SR-1H and FE-1 are not in v0.9; the 376/358/488 envelope sections are
rerun as recorded. Legacy quadratic sighash is outside the SIT-BIP-0002 meter.
'''
import hashlib
import importlib.util
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
RT = ROOT / 'implementation' / 'redteam'
G488 = RT / 'community_t005_s488_full_block_r10_envelope_brake_audit.py'
G376 = RT / 'community_t005_s376_s358_envelope_aware_brake_audit.py'
G406 = RT / 'community_t005_s406_same_weight_ratio_brake_audit.py'
G421 = RT / 'community_t005_s421_s378_oracle_and_release_scope_gate.py'
GATES = {488: G488, 376: G376, 358: G376, 406: G406, 421: G421}

MAX_W = 4_000_000
TARGET = Fraction(6, 5)
ML, FAL, SLH = 'ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s'
KEYS = (SLH, ML, FAL)
HONEST = {ML: 1024, FAL: 2306, SLH: 496}
SIG_B = {ML: 2420, FAL: 666, SLH: 7856}
R65 = {ML: 3256, FAL: 1446, SLH: 6721}
W33 = {ML: 3256, FAL: 1446, SLH: 7859}

# Verbatim from the current V2 digest: shard, exploit_found, block_wu, ratio, sha prefix, file uuid
BRAKE = [
    (488, True, 3964000, '611033482.3961779', '3b61871b28e4', 'c80f00b8-43c2-43a1-be01-b12f24a1b83d'),
    (376, True, 966840, '10882671.810343208', 'a60eea8cfeb7', 'f00c8dbe-c0f9-4cbd-94e4-62077ef98aa6'),
    (358, True, 640000, '92.93247567941839', '580db033701d', 'debb799b-3b46-4f6f-85d6-85be7f52cd51'),
    (406, True, 1280000, '128', 'c4a750ad698d', '1c435e1e-0254-4203-b38d-839f94b7e0dc'),
    (421, True, 810000, '81', '0e540ff777cf', '42708784-d358-4ce7-b604-679e44804700'),
]
SAFE = [(518, False, 720000, '1'), (467, False, 1560000, '1'), (456, False, 0, '0'), (340, False, 820000, '1')]

FAILS = []


def log(msg):
    print('[rt-t005-ledger %5.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
    return bool(cond)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def int_max(budget, cost):
    '''Exact maximum of sum n_k/H_k over integer check mixes with sum n_k*cost_k <= budget.'''
    lcm = math.lcm(*HONEST.values())
    ws, wm, wf = lcm // HONEST[SLH], lcm // HONEST[ML], lcm // HONEST[FAL]
    cs, cm, cf = cost[SLH], cost[ML], cost[FAL]
    best, arg = -1, (0, 0, 0)
    for s in range(budget // cs + 1):
        rem = budget - s * cs
        sw = s * ws
        for m in range(rem // cm + 1):
            f = (rem - m * cm) // cf
            v = sw + m * wm + f * wf
            if v > best:
                best, arg = v, (s, m, f)
    return Fraction(best, lcm), {'slh': arg[0], 'ml': arg[1], 'falcon': arg[2],
                                 'cost_wu': arg[0] * cs + arg[1] * cm + arg[2] * cf,
                                 'work': round(best / lcm, 6)}


def cont_max(budget, cost):
    return Fraction(budget, min(cost[k] * HONEST[k] for k in KEYS))


def binding(cost):
    return min(KEYS, key=lambda k: cost[k] * HONEST[k])


def reach(budget, cost, target):
    '''Real relaxation: unsat implies no integer mix within budget reaches target.'''
    n = {k: z3.Real('x_' + k[:3]) for k in KEYS}
    s = z3.Solver()
    s.add(*[n[k] >= 0 for k in KEYS])
    s.add(z3.Sum([n[k] * cost[k] for k in KEYS]) <= budget)
    t = Fraction(target)
    s.add(z3.Sum([n[k] * z3.Q(1, HONEST[k]) for k in KEYS]) >= z3.Q(t.numerator, t.denominator))
    return str(s.check())


def monotone_lemma():
    '''For every budget W >= 0: any mix that fits under W3.3 also fits under R6.5.'''
    n = {k: z3.Real('m_' + k[:3]) for k in KEYS}
    w = z3.Real('W')
    base = [w >= 0] + [n[k] >= 0 for k in KEYS]
    hi = z3.Sum([n[k] * W33[k] for k in KEYS])
    lo = z3.Sum([n[k] * R65[k] for k in KEYS])
    s1 = z3.Solver()
    s1.add(*base)
    s1.add(hi <= w, lo > w)
    s2 = z3.Solver()
    s2.add(*base)
    s2.add(lo <= w, hi > w)
    return {'w33_fits_but_r65_does_not': str(s1.check()),
            'control_r65_fits_but_w33_does_not': str(s2.check())}


def part_a(m488, m376, m406, m421):
    tables = {G488: m488.DIGEST, G376: m376.DIGEST, G406: m406.DIGEST, G421: m421.T005}
    out = {}
    for row in BRAKE:
        shard = row[0]
        g = GATES[shard]
        rows = [tuple(r) for r in tables[g] if r[0] == shard]
        latest = [tuple(r) for r in m488.DIGEST if r[0] == shard]
        match = rows == [row]
        check(g.exists(), 'gate file for shard %d present' % shard)
        check(match, 'gate %s copy of shard %d row equals current digest' % (g.name, shard))
        check(latest == [row], '488 ledger copy of shard %d row equals current digest' % shard)
        out[str(shard)] = {'gate': g.name, 'gate_sha256': sha_file(g),
                           'gate_row_matches_current_digest': match,
                           'block_wu': row[2], 'claimed_ratio': row[3], 'sha_prefix': row[4]}
    flagged = sorted(r[0] for r in m488.DIGEST if r[1])
    check(flagged == sorted(r[0] for r in BRAKE), 'flagged set equals the five brake shards: %s' % flagged)
    return out


def step(label, fn, record):
    try:
        res = fn()
        record.append({'section': label, 'status': 'PASS'})
        return res
    except (SystemExit, Exception) as e:
        FAILS.append('%s: %s' % (label, e))
        record.append({'section': label, 'status': 'FAIL', 'error': str(e)[:300]})
        return None


def part_b(m488, m376, m406, m421):
    def stub(uuid, prefix):
        return {'fetched': False, 'skipped': 'offline ledger rerun; fetch is non-gating'}
    m421.fetch = stub
    m406.fetch = stub
    rec = []
    r421 = step('421/378 gate part_a: work bound for 421, 378, 508', m421.part_a, rec)
    r406 = step('406 gate part_a: 1,280,000 WU bound', m406.part_a, rec)
    step('406 gate part_b: twin shard 383 and fixed 10,000 WU reference', m406.part_b, rec)
    step('406 gate part_c: global 4,000,000 WU ceilings', m406.part_c, rec)
    r376 = step('376/358 gate part_a(376)', lambda: m376.part_a(376), rec)
    r358 = step('376/358 gate part_a(358)', lambda: m376.part_a(358), rec)
    step('376/358 gate part_b(376): SR-1H envelopes', lambda: m376.part_b(376), rec)
    step('376/358 gate part_b(358): SR-1H envelopes', lambda: m376.part_b(358), rec)
    r488 = step('488 gate part_a: 3,964,000 WU bound', m488.part_a, rec)
    step('488 gate part_b: R10 envelopes', m488.part_b, rec)
    verdicts = {}
    if r421:
        row = next(x for x in r421['rows'] if x['shard'] == 421)
        if row.get('verdict'):
            verdicts['421'] = row['verdict']
    if r406:
        verdicts['406'] = r406['verdict']
    for k, r in (('376', r376), ('358', r358), ('488', r488)):
        if r:
            verdicts[k] = ('CLEARED: max %sx with zero charges, %sx under R6.5 (SLH 6,721 WU)'
                           % (r['bytes_only_integer_max']['work'], r['r65_integer_max']['work']))
    return rec, verdicts


def part_c(m406):
    check(m406.FLOORS == R65 and m406.SIG_B == SIG_B and m406.HONEST == HONEST,
          'gate tables equal the R6.5 tables used here')
    g_unch, g_unch_mix = int_max(MAX_W, SIG_B)
    g_unch_c = cont_max(MAX_W, SIG_B)
    g_w33, g_w33_mix = int_max(MAX_W, W33)
    g_w33_c = cont_max(MAX_W, W33)
    g_r65_c = cont_max(MAX_W, R65)
    check(g_unch <= g_unch_c, 'uncharged integer optimum within continuous bound')
    check(g_w33 <= g_w33_c < TARGET, 'W3.3 full block below 1.2x')
    check(g_w33_c < g_r65_c, 'W3.3 full-block bound below R6.5 bound')
    check(binding(W33) == ML and binding(R65) == SLH,
          'W3.3 moves the binding algorithm from SLH-DSA to ML-DSA-44')
    zg = {'w33_4M_reach_1.2': reach(MAX_W, W33, TARGET),
          'w33_4M_reach_bound_exact': reach(MAX_W, W33, g_w33_c),
          'w33_4M_reach_bound_plus_1e-6': reach(MAX_W, W33, g_w33_c + Fraction(1, 10 ** 6)),
          'uncharged_4M_reach_2.605': reach(MAX_W, SIG_B, Fraction(2605, 1000)),
          'uncharged_4M_reach_2.6_control': reach(MAX_W, SIG_B, Fraction(26, 10))}
    wantg = {'w33_4M_reach_1.2': 'unsat', 'w33_4M_reach_bound_exact': 'sat',
             'w33_4M_reach_bound_plus_1e-6': 'unsat', 'uncharged_4M_reach_2.605': 'unsat',
             'uncharged_4M_reach_2.6_control': 'sat'}
    for k, v in wantg.items():
        check(zg[k] == v, 'global %s expected %s got %s' % (k, v, zg[k]))
    shards = {}
    for row in BRAKE:
        shard, _, wu, ratio_s = row[:4]
        claim = Fraction(ratio_s)
        nf = len(FAILS)
        ub, ubm = int_max(wu, SIG_B)
        ur, urm = int_max(wu, R65)
        uw, uwm = int_max(wu, W33)
        gb, _ = m406.integer_max(wu, m406.SIG_B)
        gr, _ = m406.integer_max(wu, m406.FLOORS)
        cb, cw = cont_max(wu, SIG_B), cont_max(wu, W33)
        check(gb == ub and gr == ur, 'shard %d: integer optimum matches gate implementation' % shard)
        check(uw <= ur <= ub, 'shard %d: W3.3 <= R6.5 <= uncharged' % shard)
        check(uw <= cw < TARGET, 'shard %d: W3.3 bound below 1.2x' % shard)
        check(claim > g_unch_c, 'shard %d: claim above the 4M zero-charge ceiling' % shard)
        z = {'w33_reach_claim': reach(wu, W33, claim),
             'w33_reach_1.2': reach(wu, W33, TARGET),
             'w33_reach_bound_exact': reach(wu, W33, cw),
             'w33_reach_bound_plus_1e-6': reach(wu, W33, cw + Fraction(1, 10 ** 6)),
             'uncharged_reach_claim': reach(wu, SIG_B, claim)}
        want = {'w33_reach_claim': 'unsat', 'w33_reach_1.2': 'unsat', 'w33_reach_bound_exact': 'sat',
                'w33_reach_bound_plus_1e-6': 'unsat', 'uncharged_reach_claim': 'unsat'}
        for k, v in want.items():
            check(z[k] == v, 'shard %d %s expected %s got %s' % (shard, k, v, z[k]))
        ok = len(FAILS) == nf
        shards[str(shard)] = {
            'block_wu': wu, 'claimed_ratio': ratio_s,
            'uncharged_integer_max': ubm, 'r65_integer_max': urm, 'w33_integer_max': uwm,
            'uncharged_continuous_bound': round(float(cb), 6),
            'w33_continuous_bound': round(float(cw), 6),
            'uncharged_bound_above_1.2': ub > TARGET,
            'overclaim_vs_4M_zero_charge_ceiling': round(float(claim / g_unch_c), 2),
            'z3': z, 'cleared': ok,
            'verdict': ('CLEARED at W3.3: max %sx (int) / %.6fx (cont) vs claim %s' % (uwm['work'], float(cw), ratio_s))
                       if ok else 'OPEN'}
        log('%d: uncharged %.6f R6.5 %.6f W3.3 %.6f claim %s' % (shard, float(ub), float(ur), float(uw), ratio_s))
    return {'global': {'uncharged_4M_integer_max': g_unch_mix,
                       'uncharged_4M_continuous': round(float(g_unch_c), 6),
                       'w33_4M_integer_max': g_w33_mix,
                       'w33_4M_continuous': round(float(g_w33_c), 6),
                       'r65_4M_continuous': round(float(g_r65_c), 6),
                       'binding_algorithm': {'r65': binding(R65), 'w33': binding(W33)},
                       'z3': zg},
            'shards': shards}


def part_d():
    out = []
    for shard, flagged, wu, ratio_s in SAFE:
        r = Fraction(ratio_s)
        ceil = cont_max(wu, SIG_B) if wu else None
        out.append({'shard': shard, 'exploit_found': flagged, 'block_wu': wu, 'ratio': ratio_s,
                    'label_follows_ratio_gt_1.2': flagged == (r > TARGET),
                    'uncharged_ceiling': None if ceil is None else round(float(ceil), 6),
                    'ratio_above_uncharged_ceiling': bool(ceil is not None and r > ceil)})
    check(all(x['label_follows_ratio_gt_1.2'] for x in out), 'PROVEN_SAFE labels follow ratio <= 1.2')
    above = sorted(x['shard'] for x in out if x['ratio_above_uncharged_ceiling'])
    return {'rows': out, 'ratio_above_uncharged_ceiling': above,
            'finding': ('PROVEN_SAFE rows with ratio 1 still exceed the zero-charge ceiling of their own block '
                        'for shards %s, so the T-005 ratio is not a work measurement in either label.' % above)}


def main():
    m488 = load('rt_t005_s488', G488)
    m376 = m488.m376
    m406 = m488.base
    m421 = load('rt_t005_s421', G421)
    a = part_a(m488, m376, m406, m421)
    rec, verdicts = part_b(m488, m376, m406, m421)
    c = part_c(m406)
    d = part_d()
    lemma = monotone_lemma()
    check(lemma['w33_fits_but_r65_does_not'] == 'unsat', 'monotonicity lemma unsat')
    check(lemma['control_r65_fits_but_w33_does_not'] == 'sat', 'monotonicity control sat (charges differ)')
    dispositions = {}
    for row in BRAKE:
        k = str(row[0])
        cleared = (k in verdicts) and c['shards'][k]['cleared'] and a[k]['gate_row_matches_current_digest']
        dispositions[k] = dict(a[k], inprocess_gate_verdict=verdicts.get(k),
                               w33_verdict=c['shards'][k]['verdict'],
                               disposition='CLEARED' if cleared else 'OPEN')
    open_ = sorted(k for k, v in dispositions.items() if v['disposition'] != 'CLEARED')
    check(not open_, 'open T-005 dispositions: %s' % open_)
    status = 'PASS' if not FAILS else 'FAIL'
    report = {'schema': 'sitoshi/redteam/t005-brake-disposition-ledger-w33/1',
              'source_sha256': sha_file(Path(__file__)),
              'dispositions': dispositions,
              'gate_sections_rerun': rec,
              'w33_rederivation': c,
              'monotonicity_lemma': lemma,
              'proven_safe_label_audit': d,
              't005_release_blockers': open_,
              'demand': ('T-005 harness must emit sum_k n_k/H_k (H = 1024/2306/496) under the W3.3 charges '
                         '(3,256 / 1,446 / 7,859 WU) for the block it builds, and set exploit_found iff that exceeds 1.2.'),
              'scope': ('PQ checks priced at 1 WU per signature byte (attacker maximum), R6.5 (SLH 6,721) or W3.3 (SLH 7,859). '
                        'Gate sections rerun in-process; community code not fetched or executed; subprocess regressions '
                        'skipped. SR-1H and FE-1 are not in v0.9. Legacy quadratic sighash out of scope.'),
              'fails': FAILS, 'z3_version': z3.get_version_string(), 'status': status,
              'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if FAILS:
        print('FAIL: T-005 ledger | %d failures | first: %s' % (len(FAILS), FAILS[0]))
        sys.exit(1)
    g = c['global']
    print('PASS: T-005 ledger | 5/5 brake shards CLEARED (488,376,358 + 406,421) | %d gate sections PASS | '
          'W3.3 4M cont %s (binds %s; R6.5 %s) | 488 W3.3 %s | 4M zero-charge ceiling %s | lemma %s/%s | %.1f s'
          % (len(rec), g['w33_4M_continuous'], g['binding_algorithm']['w33'], g['r65_4M_continuous'],
             c['shards']['488']['w33_continuous_bound'], g['uncharged_4M_continuous'],
             lemma['w33_fits_but_r65_does_not'], lemma['control_r65_fits_but_w33_does_not'], time.time() - T0))


if __name__ == '__main__':
    main()

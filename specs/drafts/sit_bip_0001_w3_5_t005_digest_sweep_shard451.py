#!/usr/bin/env python3
'''SIT-BIP-0001 W3.5: T-005 digest sweep with the shard 451 disposition. 0 consensus bytes.

The current V2 digest lists five T-005 emergency-brake rows: 451, 460, 488, 376 and 358.
Red-Team's W3.3 ledger covers 488/376/358 (and older 406/421). W3.4 covers 460. Shard 451
(block_wu 810,000, normalized_work_ratio 2.53125, peer_ok 0) has no disposition yet.

W3.5 applies the unchanged W3.4 classifier to every digest T-005 row and adds the following rules:
  W3.5-a  A digest T-005 row blocks a release only if W3.4 classifies it EXPLOIT or NEEDS_COUNTS.
  W3.5-b  Per-claim reach threshold. With D = min_k C_k*H_k = 3,334,144 (ML-DSA-44 binds under
          W3.3), a claimed ratio r is reachable by a metered PQ block only if
          W*(r) = ceil(r*D) <= 4,000,000 WU. This does not depend on the block_wu that was reported.
          Every r > 4,000,000/D = 1.19971 is unreachable by any valid block.
  W3.5-c  The PROVEN_SAFE label also follows W3.4: a row is safe iff its claim <= block_wu/D.
Shard 451: W*(81/32) = 81*104,192 = 8,439,552 WU, 2.11x the consensus maximum. Even with zero
PQ charge (1 WU per signature byte, Falcon binding at 666*2,306 = 1,535,796), an 810,000 WU block
can reach at most 0.52742x.
Provenance (observation only): 2.53125 = 810,000 / 320,000 exactly. The ratio is a weight
quotient, not measured work.

Sections: A tables; B per-row classification + Z3; C shard 451 exact integer bound;
D provenance quotients; E Red-Team ledger cross-check; F live W3.4 rerun.
Scope: community code is not fetched or executed. Legacy quadratic sighash, SR-1H and FE-1
are outside the SIT-BIP-0002 meter.
'''
import hashlib
import importlib.util
import json
import math
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

T0 = time.time()
HERE = Path(__file__).resolve()
ROOT = HERE.parents[2]
W34_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0001_w3_4_t005_report_admission.py'
LEDGER = ROOT / 'implementation' / 'redteam' / 'community_t005_brake_disposition_ledger_w33.py'
MAX_W = 4_000_000
TARGET = Fraction(6, 5)

# Verbatim from the current V2 digest: shard, exploit_found, block_wu, ratio, sha prefix, file uuid
DIGEST_BRAKE = [
    (451, True, 810000, '2.53125', 'eca856cdb940', 'ec831748-ea17-4c01-9e3b-a6d786be83ae'),
    (460, True, 810000, '103440087.68724881', 'd0dd34ba1851', '283e6760-47ca-4950-ba52-195b79733791'),
    (488, True, 3964000, '611033482.3961779', '3b61871b28e4', 'c80f00b8-43c2-43a1-be01-b12f24a1b83d'),
    (376, True, 966840, '10882671.810343208', 'a60eea8cfeb7', 'f00c8dbe-c0f9-4cbd-94e4-62077ef98aa6'),
    (358, True, 640000, '92.93247567941839', '580db033701d', 'debb799b-3b46-4f6f-85d6-85be7f52cd51'),
]
DIGEST_SAFE = [
    (509, False, 0, '0', '80a83773db08', '45516b11-1719-4100-a748-6c168aa3df4f'),
    (327, False, 2560000, '0.64', '2a804d5c5952', 'beea01ea-7471-4a51-b03f-ae50fc1b221c'),
]

FAILS = []


def log(msg):
    print('[w3.5 %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
    return bool(cond)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def zq(fr):
    fr = Fraction(fr)
    return z3.Q(fr.numerator, fr.denominator)


def reach_real(w34, budget, cost, target):
    '''Real relaxation: unsat implies no integer mix within budget reaches target.'''
    n = {k: z3.Real('x_' + k[:3]) for k in w34.KEYS}
    s = z3.Solver()
    s.add(*[n[k] >= 0 for k in w34.KEYS])
    s.add(z3.Sum([n[k] * cost[k] for k in w34.KEYS]) <= budget)
    s.add(z3.Sum([n[k] * z3.Q(1, w34.HONEST[k]) for k in w34.KEYS]) >= zq(target))
    return str(s.check())


def reach_any_valid_block(w34, cost, target):
    '''Is there any block weight W in [0, 4,000,000] whose metered mix reaches target?'''
    w = z3.Real('W')
    n = {k: z3.Real('y_' + k[:3]) for k in w34.KEYS}
    s = z3.Solver()
    s.add(w >= 0, w <= MAX_W, *[n[k] >= 0 for k in w34.KEYS])
    s.add(z3.Sum([n[k] * cost[k] for k in w34.KEYS]) <= w)
    s.add(z3.Sum([n[k] * z3.Q(1, w34.HONEST[k]) for k in w34.KEYS]) >= zq(target))
    return str(s.check())


def part_a(w34):
    ML, FAL, SLH = w34.ML, w34.FAL, w34.SLH
    check(w34.W33 == {ML: 3256, FAL: 1446, SLH: 7859}, 'A: W3.3 charge table unchanged')
    check(w34.HONEST == {ML: 1024, FAL: 2306, SLH: 496}, 'A: honest reference counts unchanged')
    check(w34.SIG_B == {ML: 2420, FAL: 666, SLH: 7856}, 'A: signature byte table unchanged')
    d = min(w34.W33[k] * w34.HONEST[k] for k in w34.KEYS)
    d0 = min(w34.SIG_B[k] * w34.HONEST[k] for k in w34.KEYS)
    check(d == 3_334_144, 'A: D = 3,334,144')
    check(d0 == 1_535_796, 'A: zero-charge D0 = 1,535,796 (Falcon)')
    gb = Fraction(MAX_W, d)
    check(gb < TARGET, 'A: 4M / D below 1.2')
    zg = {'w33_any_valid_block_reaches_1.2': reach_any_valid_block(w34, w34.W33, TARGET),
          'w33_any_valid_block_reaches_bound': reach_any_valid_block(w34, w34.W33, gb)}
    check(zg['w33_any_valid_block_reaches_1.2'] == 'unsat', 'A: global 1.2 unsat')
    check(zg['w33_any_valid_block_reaches_bound'] == 'sat', 'A: global bound attained (tight)')
    log('A: D %d D0 %d global %.6f %s' % (d, d0, float(gb), zg))
    return d, d0, {'D_w33': d, 'D_zero_charge': d0, 'global_bound': str(gb),
                   'global_bound_float': round(float(gb), 8), 'z3': zg,
                   'binding_w33': min(w34.KEYS, key=lambda k: w34.W33[k] * w34.HONEST[k]),
                   'binding_zero_charge': min(w34.KEYS, key=lambda k: w34.SIG_B[k] * w34.HONEST[k])}


def part_b(w34, d, d0):
    rows = []
    for row, kind in [(r, 'brake') for r in DIGEST_BRAKE] + [(r, 'safe') for r in DIGEST_SAFE]:
        shard, flagged, wu, rs = row[:4]
        claim = Fraction(rs)
        verdict = w34.classify({'block_wu': wu, 'claimed_ratio': rs})
        want = 'UNREACHABLE' if kind == 'brake' else 'SAFE_CLAIM'
        check(verdict == want, 'B: shard %d classified %s, expected %s' % (shard, verdict, want))
        w_star = math.ceil(claim * d)
        w0_star = math.ceil(claim * d0)
        z = {'w33_reach_at_reported_wu': reach_real(w34, wu, w34.W33, claim),
             'zero_charge_reach_at_reported_wu': reach_real(w34, wu, w34.SIG_B, claim),
             'w33_reach_any_valid_block': reach_any_valid_block(w34, w34.W33, claim)}
        if kind == 'brake':
            check(z['w33_reach_at_reported_wu'] == 'unsat', 'B: %d W3.3 reach at reported wu unsat' % shard)
            check(z['zero_charge_reach_at_reported_wu'] == 'unsat', 'B: %d zero-charge reach unsat' % shard)
            check(z['w33_reach_any_valid_block'] == 'unsat', 'B: %d any-valid-block reach unsat' % shard)
            check(w_star > MAX_W, 'B: %d threshold W* above 4M' % shard)
        else:
            check(z['w33_reach_at_reported_wu'] == 'sat', 'B: safe %d claim reachable as labelled' % shard)
            check(w_star <= MAX_W, 'B: safe %d threshold within 4M' % shard)
        rows.append({'shard': shard, 'kind': kind, 'exploit_found_flag': flagged, 'block_wu': wu,
                     'claimed_ratio': rs, 'sha_prefix': row[4], 'uuid': row[5],
                     'w34_classification': verdict,
                     'w33_bound_at_reported_wu': round(float(Fraction(wu, d)), 8),
                     'zero_charge_bound_at_reported_wu': round(float(Fraction(wu, d0)), 8),
                     'reach_threshold_wu_w33': w_star,
                     'reach_threshold_over_max_block': round(w_star / MAX_W, 6),
                     'reach_threshold_wu_zero_charge': w0_star, 'z3': z})
        log('B: %d %s W* %d (%.3fx max) %s' % (shard, verdict, w_star, w_star / MAX_W, z))
    blockers = [r['shard'] for r in rows if r['w34_classification'] in ('EXPLOIT', 'NEEDS_COUNTS')]
    check(not blockers, 'B: release blockers %s' % blockers)
    return rows, blockers


def part_c(w34, d, d0):
    wu = 810000
    claim = Fraction(81, 32)
    check(Fraction(DIGEST_BRAKE[0][3]) == claim, 'C: 2.53125 == 81/32')
    best, mix = w34.int_max(wu, w34.W33)
    work = Fraction(best, w34.LCM)
    check(work <= Fraction(wu, d) < claim, 'C: integer optimum below continuous bound below claim')
    w_star = math.ceil(claim * d)
    check(w_star == 81 * 104192 == 8_439_552, 'C: W* = 8,439,552 WU')
    w0_star = math.ceil(claim * d0)
    check(w0_star == 3_887_484, 'C: zero-charge threshold 3,887,484 WU')
    check(w0_star < MAX_W, 'C: without the meter a full block could reach the claim (meter matters globally)')
    n = {k: z3.Int('n_' + k[:3]) for k in w34.KEYS}
    base = [n[k] >= 0 for k in w34.KEYS] + [z3.Sum([n[k] * w34.W33[k] for k in w34.KEYS]) <= wu]
    val = z3.Sum([n[k] * (w34.LCM // w34.HONEST[k]) for k in w34.KEYS])

    def solve(extra):
        s = z3.Solver()
        s.add(*base)
        s.add(extra)
        return str(s.check())
    zi = {'reach_81_32': solve(val * 32 > 81 * w34.LCM - 1),
          'reach_1.2': solve(val * 5 > 6 * w34.LCM),
          'exceed_integer_optimum': solve(val > best),
          'attain_integer_optimum': solve(val == best)}
    want = {'reach_81_32': 'unsat', 'reach_1.2': 'unsat', 'exceed_integer_optimum': 'unsat',
            'attain_integer_optimum': 'sat'}
    for k, v in want.items():
        check(zi[k] == v, 'C: integer %s expected %s got %s' % (k, v, zi[k]))
    log('C: 451 int work %.8f (mix %s) W* %d W0* %d z3 %s' % (float(work), mix, w_star, w0_star, zi))
    return {'claim': '81/32', 'block_wu': wu,
            'w33_integer_max': {'ml': mix[w34.ML], 'falcon': mix[w34.FAL], 'slh': mix[w34.SLH],
                                'charged_wu': sum(mix[k] * w34.W33[k] for k in w34.KEYS),
                                'work': str(work), 'work_float': round(float(work), 8)},
            'claim_over_integer_max': round(float(claim / work), 4),
            'reach_threshold_wu_w33': w_star, 'reach_threshold_wu_zero_charge': w0_star,
            'z3_integer': zi, 'disposition': 'CLEARED_UNREACHABLE'}


def part_d(ledger_rows):
    seen = {}
    for row in DIGEST_BRAKE + DIGEST_SAFE + ledger_rows:
        seen.setdefault(row[0], row)
    out = []
    for shard, row in sorted(seen.items()):
        wu, claim = row[2], Fraction(row[3])
        if claim == 0:
            out.append({'shard': shard, 'quotient': None})
            continue
        q = Fraction(wu) / claim
        out.append({'shard': shard, 'block_wu': wu, 'claimed_ratio': row[3],
                    'block_wu_over_ratio': str(q) if q.denominator == 1 else round(float(q), 6),
                    'integer_quotient': q.denominator == 1})
    q451 = Fraction(810000) / Fraction('2.53125')
    check(q451 == 320000, 'D: shard 451 ratio = 810,000 / 320,000')
    ints = sorted(x['shard'] for x in out if x.get('integer_quotient'))
    log('D: integer weight quotients for shards %s' % ints)
    return {'rows': out, 'integer_quotient_shards': ints,
            'note': 'Observation only: an integer block_wu/ratio quotient means the reported ratio is a '
                    'weight quotient, not a work measurement.'}


def part_e(ledger):
    lrows = [tuple(r) for r in ledger.BRAKE]
    out = {'ledger': str(LEDGER.relative_to(ROOT)), 'sha256': sha(LEDGER)}
    for row in DIGEST_BRAKE:
        mine = [r for r in lrows if r[0] == row[0]]
        if row[0] in (488, 376, 358):
            check(mine == [row], 'E: ledger row %d equals digest row' % row[0])
            out[str(row[0])] = 'ledger row matches digest'
        else:
            check(not mine, 'E: shard %d absent from W3.3 ledger' % row[0])
            out[str(row[0])] = 'absent from ledger; dispositioned by %s' % ('W3.4' if row[0] == 460 else 'W3.5')
    check(ledger.W33 == {'ML-DSA-44': 3256, 'Falcon-padded-512': 1446, 'SLH-DSA-SHA2-128s': 7859},
          'E: ledger W3.3 table equal')
    log('E: %s' % out)
    return out, lrows


def part_f():
    try:
        p = subprocess.run([sys.executable, str(W34_PATH)], cwd=str(ROOT), capture_output=True,
                           text=True, timeout=900)
    except Exception as ex:
        check(False, 'F: W3.4 rerun failed to start: %s' % ex)
        return {'ran': False, 'error': str(ex)[:200]}
    lines = [l for l in p.stdout.strip().splitlines() if l.startswith('PASS: W3.4')]
    ok = p.returncode == 0 and bool(lines)
    check(ok, 'F: W3.4 live rerun PASS (rc %d)' % p.returncode)
    log('F: W3.4 rerun rc %d %s' % (p.returncode, lines[-1][:160] if lines else p.stdout[-300:]))
    return {'ran': True, 'rc': p.returncode, 'pass_line': lines[-1] if lines else None,
            'stderr_tail': None if ok else p.stderr[-400:]}


def main():
    w34 = load('w34_admission', W34_PATH)
    ledger = load('rt_ledger_w33', LEDGER)
    d, d0, a = part_a(w34)
    rows, blockers = part_b(w34, d, d0)
    c = part_c(w34, d, d0)
    e, lrows = part_e(ledger)
    dd = part_d(lrows)
    f = part_f()
    report = {
        'schema': 'sitoshi/specs/sit-bip-0001-w3.5-t005-digest-sweep/1',
        'spec': 'SIT-BIP-0001 W3.5: T-005 digest sweep and shard 451 disposition; 0 consensus bytes',
        'source_sha256': sha(HERE), 'w34_sha256': sha(W34_PATH),
        'rule_text': {
            'W3.5-a': 'A digest T-005 row blocks release only if the W3.4 classifier returns EXPLOIT or NEEDS_COUNTS.',
            'W3.5-b': 'Reach threshold: claim r is reachable by metered PQ checks only if ceil(r*3,334,144) <= 4,000,000 WU; '
                      'every r > 1.19971 is unreachable in any valid block, whatever block_wu is reported.',
            'W3.5-c': 'PROVEN_SAFE labels follow W3.4: safe iff claim <= block_wu/3,334,144.',
            'W3.5-d': '0 consensus bytes; W3.3 charges and the W3.4 classifier are unchanged.'},
        'tables': a, 'rows': rows, 'release_blockers': blockers, 'shard_451': c,
        'provenance': dd, 'ledger_crosscheck': e, 'w34_rerun': f,
        'harness_demand': 'T-005 must emit per-algorithm valid-check counts n_k so W3.4-b/c can price them; '
                          'counts-free claims above 1.19971 are UNREACHABLE by W3.5-b.',
        'scope': 'Metered PQ checks under W3.3. Community code not fetched or executed. Legacy quadratic sighash, '
                 'SR-1H and FE-1 are outside the SIT-BIP-0002 meter.',
        'fails': FAILS, 'z3_version': z3.get_version_string(),
        'status': 'PASS' if not FAILS else 'FAIL', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if FAILS:
        print('FAIL: W3.5 | %d failures | first: %s' % (len(FAILS), FAILS[0]))
        sys.exit(1)
    print('PASS: W3.5 | brake %d/%d UNREACHABLE | safe %d/%d SAFE_CLAIM | 451 int %s cont %.5f W* %d (%.3fx) zero-charge %.5f '
          '| global %s | W3.4 rerun rc %s | blockers %s | %.1f s'
          % (sum(1 for r in rows if r['kind'] == 'brake' and r['w34_classification'] == 'UNREACHABLE'), len(DIGEST_BRAKE),
             sum(1 for r in rows if r['kind'] == 'safe' and r['w34_classification'] == 'SAFE_CLAIM'), len(DIGEST_SAFE),
             c['w33_integer_max']['work_float'], 810000 / d, c['reach_threshold_wu_w33'],
             c['reach_threshold_wu_w33'] / MAX_W, 810000 / d0, a['global_bound_float'], f.get('rc'), blockers,
             time.time() - T0))


if __name__ == '__main__':
    main()

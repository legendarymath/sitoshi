#!/usr/bin/env python3
'''Red-Team: T-005 shard 460 disposition under SIT-BIP-0002 W3.3 (twin-weight audit).

The current V2 digest flags T-005 shard 460: block_wu 810,000, normalized_work_ratio
103,440,087.69, exploit_found true, zero peer confirmations. The Turn 1923 ledger
(community_t005_brake_disposition_ledger_w33.py) cleared 358, 376, 406, 421 and 488 but has no
row for 460. Shard 421, already cleared, reported the SAME 810,000 WU with ratio 81.
This gate:
  A. checks the ledger rows for 488/376/358/406 and twin 421 against the current digest verbatim,
     and reruns the ledger as a subprocess regression (it must print PASS);
  B. computes exact integer and continuous maxima of sum n_k/H_k (H = 1024/2306/496 checks per
     reference block) for 810,000 WU under (i) 1 WU per signature byte only (attacker maximum, no
     SIT-BIP-0002 charge) and (ii) the adopted W3.3 charges 3,256 / 1,446 / 7,859 WU, using two
     independent integer searches plus the ledger implementation;
  C. Z3: no real-valued check mix within 810,000 WU reaches the claim, 1.2x, or the Release
     Editor's 0.243 target under W3.3; the continuous bound is tight; even with zero charges 1.2x
     is unreachable; and no block of legal weight (4,000,000 WU) reaches 1.2x under W3.3;
  D. twin comparison with shard 421: same weight, same bound, claims differ by ~1.28 million x;
  E. (non-gating) fetches the community file, checks its SHA-256 prefix and records numeric
     constants by AST scan only. The community code is never executed.
Scope: PQ signature checks under SIT-BIP-0002. SR-1H and FE-1 are not in v1.0. Legacy quadratic
sighash is outside the meter.
'''
import ast
import hashlib
import importlib.util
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
RT = ROOT / 'implementation' / 'redteam'
LEDGER = RT / 'community_t005_brake_disposition_ledger_w33.py'
RAW = 'https://raw.githubusercontent.com/legendarymath/sitoshi/community-verified/community/verified/T-005/'

MAX_W = 4_000_000
TARGET = Fraction(6, 5)
RE_TARGET = Fraction(243, 1000)
ML, FAL, SLH = 'ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s'
KEYS = (SLH, ML, FAL)
HONEST = {ML: 1024, FAL: 2306, SLH: 496}
SIG_B = {ML: 2420, FAL: 666, SLH: 7856}
W33 = {ML: 3256, FAL: 1446, SLH: 7859}

# Verbatim from the current V2 digest emergency-brake block: shard, exploit, block_wu, ratio, sha prefix, uuid.
DIGEST_BRAKE = [
    (460, True, 810000, '103440087.68724881', 'd0dd34ba1851', '283e6760-47ca-4950-ba52-195b79733791'),
    (488, True, 3964000, '611033482.3961779', '3b61871b28e4', 'c80f00b8-43c2-43a1-be01-b12f24a1b83d'),
    (376, True, 966840, '10882671.810343208', 'a60eea8cfeb7', 'f00c8dbe-c0f9-4cbd-94e4-62077ef98aa6'),
    (358, True, 640000, '92.93247567941839', '580db033701d', 'debb799b-3b46-4f6f-85d6-85be7f52cd51'),
    (406, True, 1280000, '128', 'c4a750ad698d', '1c435e1e-0254-4203-b38d-839f94b7e0dc'),
]
TWIN = (421, True, 810000, '81', '0e540ff777cf', '42708784-d358-4ce7-b604-679e44804700')
TARGET_SHARD = 460
FAILS = []


def log(msg):
    print('[rt-t005-460 %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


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


def unit(cost):
    return min(cost[k] * HONEST[k] for k in KEYS)


def binding(cost):
    return min(KEYS, key=lambda k: cost[k] * HONEST[k])


def cont_max(budget, cost):
    return Fraction(budget, unit(cost))


def int_max(budget, cost):
    '''Search 1: SLH outer, ML inner, Falcon greedy; integer-scaled work.'''
    lcm = math.lcm(*HONEST.values())
    ws, wm, wf = lcm // HONEST[SLH], lcm // HONEST[ML], lcm // HONEST[FAL]
    cs, cm, cf = cost[SLH], cost[ML], cost[FAL]
    best, arg = -1, (0, 0, 0)
    for s in range(budget // cs + 1):
        rem = budget - s * cs
        for m in range(rem // cm + 1):
            f = (rem - m * cm) // cf
            v = s * ws + m * wm + f * wf
            if v > best:
                best, arg = v, (s, m, f)
    return Fraction(best, lcm), arg


def int_max_alt(budget, cost):
    '''Search 2 (independent order): Falcon outer, ML inner, SLH greedy; exact Fractions.'''
    best, arg = Fraction(-1), None
    for f in range(budget // cost[FAL] + 1):
        r1 = budget - f * cost[FAL]
        for m in range(r1 // cost[ML] + 1):
            s = (r1 - m * cost[ML]) // cost[SLH]
            v = Fraction(f, HONEST[FAL]) + Fraction(m, HONEST[ML]) + Fraction(s, HONEST[SLH])
            if v > best:
                best, arg = v, (s, m, f)
    return best, arg


def reach(budget, cost, target):
    '''Real relaxation: unsat implies no integer mix within budget reaches target.'''
    n = {k: z3.Real('x_' + k[:3]) for k in KEYS}
    s = z3.Solver()
    s.add(*[n[k] >= 0 for k in KEYS])
    s.add(z3.Sum([n[k] * cost[k] for k in KEYS]) <= budget)
    t = Fraction(target)
    s.add(z3.Sum([n[k] * z3.Q(1, HONEST[k]) for k in KEYS]) >= z3.Q(t.numerator, t.denominator))
    return str(s.check())


def part_a():
    led = load('rt_t005_ledger_w33', LEDGER)
    rows = {r[0]: tuple(r) for r in led.BRAKE}
    out = {}
    for row in DIGEST_BRAKE[1:] + [TWIN]:
        ok = rows.get(row[0]) == row
        check(ok, 'ledger row for shard %d equals current digest row' % row[0])
        out[str(row[0])] = {'ledger_row_matches_current_digest': ok}
    check(TARGET_SHARD not in rows, 'shard 460 is absent from the Turn 1923 ledger')
    check(led.W33 == W33 and led.HONEST == HONEST and led.SIG_B == SIG_B, 'ledger tables equal this gate')
    t = time.time()
    try:
        p = subprocess.run([sys.executable, str(LEDGER)], cwd=str(ROOT), capture_output=True,
                           text=True, timeout=900)
        lines = [x for x in p.stdout.splitlines() if x.strip()]
        tail, rc = (lines[-1] if lines else ''), p.returncode
    except subprocess.TimeoutExpired:
        tail, rc = 'TIMEOUT', -1
    passed = rc == 0 and tail.startswith('PASS: T-005 ledger')
    check(passed, 'Turn 1923 ledger regression rc %s tail %s' % (rc, tail[:200]))
    log('ledger rerun rc %s in %.1f s' % (rc, time.time() - t))
    return led, {'ledger_file': LEDGER.name, 'ledger_sha256': sha_file(LEDGER), 'rows': out,
                 'ledger_rerun': {'returncode': rc, 'pass_line': tail[:400],
                                  'seconds': round(time.time() - t, 2)}}


def part_b(led, wu):
    res = {}
    for label, cost in (('signature_bytes_only', SIG_B), ('w33', W33)):
        v1, a1 = int_max(wu, cost)
        v2, a2 = int_max_alt(wu, cost)
        v3, _ = led.int_max(wu, cost)
        c = cont_max(wu, cost)
        check(v1 == v2 == v3, '%s: three integer searches agree (%s %s %s)' % (label, v1, v2, v3))
        check(v1 <= c, '%s: integer optimum within continuous bound' % label)
        res[label] = {'integer_max': round(float(v1), 6), 'integer_max_exact': str(v1),
                      'mix': {'slh': a1[0], 'ml': a1[1], 'falcon': a1[2],
                              'cost_wu': a1[0] * cost[SLH] + a1[1] * cost[ML] + a1[2] * cost[FAL]},
                      'alt_mix': {'slh': a2[0], 'ml': a2[1], 'falcon': a2[2]},
                      'continuous_bound': round(float(c), 6), 'continuous_bound_exact': str(c),
                      'binding_algorithm': binding(cost), 'wu_per_reference_block': unit(cost)}
        log('%s: int %.6f cont %.6f binds %s' % (label, float(v1), float(c), binding(cost)))
    check(cont_max(wu, W33) < RE_TARGET, 'W3.3 bound below Release Editor 0.243 target')
    check(cont_max(wu, SIG_B) < TARGET, 'zero-charge bound below 1.2x')
    return res


def part_c(wu, claim):
    cw, cb = cont_max(wu, W33), cont_max(wu, SIG_B)
    need_w = math.ceil(TARGET * unit(W33))
    need_b = math.ceil(TARGET * unit(SIG_B))
    check(need_w > MAX_W, 'W3.3: budget needed for 1.2x exceeds 4,000,000 WU')
    check(need_b > wu, 'zero-charge: budget needed for 1.2x exceeds 810,000 WU')
    tests = {
        'w33_reach_claim': (wu, W33, claim, 'unsat'),
        'w33_reach_1.2': (wu, W33, TARGET, 'unsat'),
        'w33_reach_0.243': (wu, W33, RE_TARGET, 'unsat'),
        'w33_reach_bound_exact': (wu, W33, cw, 'sat'),
        'w33_reach_bound_plus_1e-9': (wu, W33, cw + Fraction(1, 10 ** 9), 'unsat'),
        'bytes_only_reach_claim': (wu, SIG_B, claim, 'unsat'),
        'bytes_only_reach_1.2': (wu, SIG_B, TARGET, 'unsat'),
        'bytes_only_reach_bound_exact': (wu, SIG_B, cb, 'sat'),
        'w33_4M_reach_1.2': (MAX_W, W33, TARGET, 'unsat'),
        'w33_need_budget_reach_1.2': (need_w, W33, TARGET, 'sat'),
        'w33_need_budget_minus_1_reach_1.2': (need_w - 1, W33, TARGET, 'unsat'),
    }
    z = {}
    for k, (b, cost, t, want) in tests.items():
        got = reach(b, cost, t)
        z[k] = got
        check(got == want, 'z3 %s expected %s got %s' % (k, want, got))
    log('z3: %s' % z)
    return {'z3': z, 'w33_budget_needed_for_1.2': need_w,
            'w33_budget_over_cap_wu': need_w - MAX_W,
            'bytes_only_budget_needed_for_1.2': need_b,
            'shard460_share_of_bytes_only_need': round(wu / need_b, 6)}


def part_d(wu, claim):
    c421 = Fraction(TWIN[3])
    cw = cont_max(wu, W33)
    check(TWIN[2] == wu, 'twin 421 has the same block weight')
    check(claim > cw and c421 > cw, 'both same-weight claims exceed the shared W3.3 bound')
    return {'twin_shard': TWIN[0], 'twin_block_wu': TWIN[2], 'twin_claim': TWIN[3],
            'shared_w33_bound': round(float(cw), 6),
            'claim_ratio_460_over_421': round(float(claim / c421), 1),
            'claim_460_over_w33_bound': round(float(claim / cw), 1),
            'claim_421_over_w33_bound': round(float(c421 / cw), 1),
            'claim_421_equals_wu_over_10000': c421 == Fraction(wu, 10000),
            'claim_460_over_block_wu': round(float(claim / wu), 6),
            'finding': ('Identical weight implies an identical feasible set of PQ checks, yet the two T-005 '
                        'ratios differ by about 1.28 million x. Neither ratio is a measurement of verification work.')}


def part_e(uuid, prefix):
    url = RAW + uuid + '.py'
    try:
        req = urllib.request.Request(url, headers={'User-Agent': 'sitoshi-redteam-triage'})
        with urllib.request.urlopen(req, timeout=8) as r:
            body = r.read(2_000_000)
    except Exception as e:
        return {'fetched': False, 'error': type(e).__name__, 'gating': False}
    text = body.decode('utf-8', 'replace')
    sha = hashlib.sha256(body).hexdigest()
    info = {'fetched': True, 'gating': False, 'executed': False, 'bytes': len(body), 'sha256': sha,
            'sha_prefix_matches_digest': sha.startswith(prefix)}
    try:
        tree = ast.parse(text)
        consts = sorted({n.value for n in ast.walk(tree)
                         if isinstance(n, ast.Constant) and isinstance(n.value, (int, float))
                         and not isinstance(n.value, bool)})
        info['numeric_constants'] = consts[:60]
    except SyntaxError:
        info['ast'] = 'syntax_error'
    info['mentions_w33_charges'] = all(t in text for t in ('3256', '1446', '7859'))
    info['mentions_honest_counts'] = all(t in text for t in ('1024', '2306', '496'))
    return info


def main():
    row = DIGEST_BRAKE[0]
    wu, claim = row[2], Fraction(row[3])
    led, a = part_a()
    b = part_b(led, wu)
    c = part_c(wu, claim)
    d = part_d(wu, claim)
    e = part_e(row[5], row[4])
    flagged = sorted(r[0] for r in DIGEST_BRAKE if r[1])
    mapping = {str(s): ('this gate' if s == TARGET_SHARD else LEDGER.name) for s in flagged}
    check(flagged == [358, 376, 406, 460, 488], 'current brake set is 358/376/406/460/488: %s' % flagged)
    status = 'PASS' if not FAILS else 'FAIL'
    report = {'schema': 'sitoshi/redteam/t005-s460-twin-weight-disposition-w33/1',
              'source_sha256': sha_file(Path(__file__)),
              'shard': TARGET_SHARD, 'digest_row': list(row),
              'disposition': 'CLEARED' if not FAILS else 'OPEN',
              'brake_clearing_map': mapping,
              'ledger_regression': a, 'maxima_810000_wu': b, 'reachability': c,
              'twin_comparison': d, 'community_file_static_scan': e,
              'demand': ('T-005 harness must emit sum_k n_k/H_k (H = 1024/2306/496) under the W3.3 charges '
                         '(3,256 / 1,446 / 7,859 WU) for the block it builds, and set exploit_found iff that exceeds 1.2.'),
              'scope': ('PQ checks priced at 1 WU per signature byte (attacker maximum) or W3.3. Community code '
                        'fetched for static scan only, never executed. SR-1H and FE-1 are not in v1.0. Legacy '
                        'quadratic sighash outside the meter.'),
              'fails': FAILS, 'z3_version': z3.get_version_string(), 'status': status,
              'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if FAILS:
        print('FAIL: T-005 shard 460 | %d failures | first: %s' % (len(FAILS), FAILS[0]))
        sys.exit(1)
    print('PASS: T-005 shard 460 CLEARED | 810,000 WU: W3.3 max %s (int) / %s (cont) < 0.243 < 1.2; bytes-only %s (cont) '
          '| claim %s = %.3gx the W3.3 bound | twin 421 same WU claims 81 (x%s apart) | W3.3 1.2x needs %d WU > 4M '
          '| ledger rerun PASS | %.1f s'
          % (b['w33']['integer_max'], b['w33']['continuous_bound'], b['signature_bytes_only']['continuous_bound'],
             row[3], d['claim_460_over_w33_bound'], d['claim_ratio_460_over_421'], c['w33_budget_needed_for_1.2'],
             time.time() - T0))


if __name__ == '__main__':
    main()

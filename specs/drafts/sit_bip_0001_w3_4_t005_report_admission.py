#!/usr/bin/env python3
'''SIT-BIP-0001 W3.4: T-005 brake-report admission rule, with the shard 460 disposition.

T-005 shard 460 reports block_wu = 810,000 and normalized_work_ratio = 103,440,087.687 with zero
peer confirmations. Shard 421 reported the same 810,000 WU (ratio 81) and was cleared by the
Turn 1923 ledger. W3.4 adds no consensus bytes. It states when a T-005 report counts as an exploit:

  W3.4-a  block_wu must be <= 4,000,000, else the block is consensus-invalid (OVERWEIGHT_BLOCK).
  W3.4-b  If the report carries per-algorithm valid-check counts n_k, they must satisfy
          sum n_k * C_k <= block_wu with C = 3,256 / 1,446 / 7,859 WU (W3.3), else INVALID_COUNTS.
  W3.4-c  The ratio is sum n_k / H_k with H = 1024 / 2306 / 496. A claim that differs by more than
          1e-9 relative is RATIO_MISMATCH. EXPLOIT iff that ratio > 1.2.
  W3.4-d  A report without counts whose claim exceeds block_wu / min_k(C_k * H_k) is UNREACHABLE:
          no valid metered PQ block of that weight contains the claimed work.
Because 4,000,000 / 3,334,144 = 1.19971 < 1.2, no valid block yields EXPLOIT for metered PQ checks.
A future T-005 exploit must name work outside the SIT-BIP-0002 meter.

Sections: A exact bounds at 810,000 WU; B integer Z3; C classifier vectors; D global lemma;
E cross-check with Red-Team's W3.3 ledger; F one-core timing of the optimal 810,000 WU mix.
Scope: community code is not fetched or executed. Legacy quadratic sighash, SR-1H and FE-1 are
outside the meter and outside v1.0's PQ claim.
'''
import hashlib
import importlib.util
import json
import math
import os
import statistics
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
LEDGER = ROOT / 'implementation' / 'redteam' / 'community_t005_brake_disposition_ledger_w33.py'

MAX_W = 4_000_000
TARGET = Fraction(6, 5)
ML, FAL, SLH = 'ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s'
KEYS = (SLH, ML, FAL)
HONEST = {ML: 1024, FAL: 2306, SLH: 496}
SIG_B = {ML: 2420, FAL: 666, SLH: 7856}
W33 = {ML: 3256, FAL: 1446, SLH: 7859}
LCM = math.lcm(*HONEST.values())
REL_TOL = Fraction(1, 10 ** 9)

# Verbatim from the current V2 digest (shard, exploit_found, block_wu, ratio, sha prefix, uuid)
S460 = (460, True, 810000, '103440087.68724881', 'd0dd34ba1851', '283e6760-47ca-4950-ba52-195b79733791')
S421 = (421, True, 810000, '81', '0e540ff777cf', '42708784-d358-4ce7-b604-679e44804700')

FAILS = []


def log(msg):
    print('[w3.4 %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
    return bool(cond)


def int_max(budget, cost):
    '''Exact max of LCM * sum n_k/H_k over integer mixes with sum n_k*cost_k <= budget.'''
    ws, wm, wf = LCM // HONEST[SLH], LCM // HONEST[ML], LCM // HONEST[FAL]
    cs, cm, cf = cost[SLH], cost[ML], cost[FAL]
    best, arg = -1, (0, 0, 0)
    for s in range(budget // cs + 1):
        rem = budget - s * cs
        for m in range(rem // cm + 1):
            f = (rem - m * cm) // cf
            v = s * ws + m * wm + f * wf
            if v > best:
                best, arg = v, (s, m, f)
    return best, {SLH: arg[0], ML: arg[1], FAL: arg[2]}


def cont_max(budget, cost):
    return Fraction(budget, min(cost[k] * HONEST[k] for k in KEYS))


def ratio_of(counts):
    return sum((Fraction(counts.get(k, 0), HONEST[k]) for k in KEYS), Fraction(0))


def classify(rep):
    '''Normative W3.4 report classifier.'''
    w = rep['block_wu']
    claim = Fraction(rep['claimed_ratio'])
    if w < 0 or w > MAX_W:
        return 'OVERWEIGHT_BLOCK'
    counts = rep.get('counts')
    if counts is None:
        if claim > cont_max(w, W33):
            return 'UNREACHABLE'
        return 'NEEDS_COUNTS' if claim > TARGET else 'SAFE_CLAIM'
    if set(counts) - set(KEYS):
        return 'INVALID_COUNTS'
    if any((not isinstance(counts[k], int)) or counts[k] < 0 for k in counts):
        return 'INVALID_COUNTS'
    if sum(counts[k] * W33[k] for k in counts) > w:
        return 'INVALID_COUNTS'
    r = ratio_of(counts)
    if abs(claim - r) > r * REL_TOL + Fraction(1, 10 ** 12):
        return 'RATIO_MISMATCH'
    return 'EXPLOIT' if r > TARGET else 'CONFORMING_SAFE'


def part_a():
    w = S460[2]
    claim = Fraction(S460[3])
    best, mix = int_max(w, W33)
    zbest, zmix = int_max(w, SIG_B)
    cw, cz = cont_max(w, W33), cont_max(w, SIG_B)
    check(Fraction(best, LCM) <= cw < TARGET, 'A: W3.3 bound at 810,000 WU below 1.2x')
    check(Fraction(zbest, LCM) <= cz < TARGET, 'A: zero-charge bound at 810,000 WU below 1.2x')
    check(claim > cz, 'A: claim above the zero-charge ceiling')
    check(mix[SLH] == 0, 'A: W3.3 integer optimum uses no SLH-DSA')
    check(sum(mix[k] * W33[k] for k in KEYS) <= w, 'A: optimum fits the budget')
    binding = min(KEYS, key=lambda k: W33[k] * HONEST[k])
    check(binding == ML, 'A: ML-DSA-44 binds under W3.3')
    log('A: W3.3 int %.6f cont %.6f | zero-charge int %.6f cont %.6f | claim %s'
        % (best / LCM, float(cw), zbest / LCM, float(cz), S460[3]))
    return best, mix, {
        'block_wu': w, 'claimed_ratio': S460[3],
        'w33_integer_max': {'ml': mix[ML], 'falcon': mix[FAL], 'slh': mix[SLH],
                            'charged_wu': sum(mix[k] * W33[k] for k in KEYS),
                            'work': str(Fraction(best, LCM)), 'work_float': round(best / LCM, 8)},
        'w33_continuous_bound': str(cw), 'w33_continuous_float': round(float(cw), 8),
        'zero_charge_integer_max': {'ml': zmix[ML], 'falcon': zmix[FAL], 'slh': zmix[SLH],
                                    'work_float': round(zbest / LCM, 8)},
        'zero_charge_continuous_float': round(float(cz), 8),
        'claim_over_zero_charge_ceiling': '%.6e' % float(claim / cz),
        'binding_algorithm_w33': binding}


def part_b(best):
    w = S460[2]
    claim = Fraction(S460[3])
    cw = cont_max(w, W33)
    n = {k: z3.Int('n_' + k[:3]) for k in KEYS}
    base = [n[k] >= 0 for k in KEYS] + [z3.Sum([n[k] * W33[k] for k in KEYS]) <= w]
    val = z3.Sum([n[k] * (LCM // HONEST[k]) for k in KEYS])

    def solve(extra):
        s = z3.Solver()
        s.add(*base)
        s.add(extra)
        return str(s.check())
    res = {
        'reach_claim': solve(val * claim.denominator > claim.numerator * LCM),
        'reach_1.2': solve(val * 5 > 6 * LCM),
        'exceed_continuous_bound': solve(val * cw.denominator > cw.numerator * LCM),
        'exceed_integer_optimum': solve(val > best),
        'attain_integer_optimum': solve(val == best),
    }
    want = {'reach_claim': 'unsat', 'reach_1.2': 'unsat', 'exceed_continuous_bound': 'unsat',
            'exceed_integer_optimum': 'unsat', 'attain_integer_optimum': 'sat'}
    for k, v in want.items():
        check(res[k] == v, 'B: %s expected %s got %s' % (k, v, res[k]))
    log('B: %s' % res)
    return res


def part_c(mix):
    best4, mix4 = int_max(MAX_W, W33)
    vec = [
        ('shard_460_digest_row', {'block_wu': 810000, 'claimed_ratio': S460[3]}, 'UNREACHABLE'),
        ('shard_421_digest_row', {'block_wu': 810000, 'claimed_ratio': S421[3]}, 'UNREACHABLE'),
        ('optimal_810k_mix_exact', {'block_wu': 810000, 'claimed_ratio': str(ratio_of(mix)),
                                    'counts': dict(mix)}, 'CONFORMING_SAFE'),
        ('optimal_4M_mix_exact', {'block_wu': MAX_W, 'claimed_ratio': str(ratio_of(mix4)),
                                  'counts': dict(mix4)}, 'CONFORMING_SAFE'),
        ('one_ml_over_budget', {'block_wu': 810000, 'claimed_ratio': str(Fraction(249, 1024)),
                                'counts': {ML: 249}}, 'INVALID_COUNTS'),
        ('ratio_mismatch', {'block_wu': 810000, 'claimed_ratio': '0.5', 'counts': {ML: 248}}, 'RATIO_MISMATCH'),
        ('overweight_block', {'block_wu': 4000001, 'claimed_ratio': '1'}, 'OVERWEIGHT_BLOCK'),
        ('full_block_safe_claim', {'block_wu': MAX_W, 'claimed_ratio': '1.19'}, 'SAFE_CLAIM'),
        ('full_block_above_bound', {'block_wu': MAX_W, 'claimed_ratio': '1.1998'}, 'UNREACHABLE'),
        ('zero_charge_falcon_flood', {'block_wu': MAX_W, 'claimed_ratio': str(Fraction(6006, 2306)),
                                      'counts': {FAL: 6006}}, 'INVALID_COUNTS'),
        ('negative_count', {'block_wu': 810000, 'claimed_ratio': '0', 'counts': {ML: -1}}, 'INVALID_COUNTS'),
    ]
    out = []
    for name, rep, want in vec:
        got = classify(rep)
        check(got == want, 'C: %s expected %s got %s' % (name, want, got))
        out.append({'vector': name, 'expected': want, 'got': got})
    check(cont_max(MAX_W, W33) < TARGET, 'C: NEEDS_COUNTS unreachable for any block <= 4,000,000 WU')
    log('C: %d/%d vectors match' % (sum(1 for x in out if x['got'] == x['expected']), len(out)))
    return out, {'ml': mix4[ML], 'falcon': mix4[FAL], 'slh': mix4[SLH], 'work_float': round(best4 / LCM, 8)}


def part_d():
    w = z3.Real('W')
    n = {k: z3.Real('x_' + k[:3]) for k in KEYS}

    def solve(cost):
        s = z3.Solver()
        s.add(w >= 0, w <= MAX_W, *[n[k] >= 0 for k in KEYS])
        s.add(z3.Sum([n[k] * cost[k] for k in KEYS]) <= w)
        s.add(z3.Sum([n[k] * z3.Q(1, HONEST[k]) for k in KEYS]) > z3.Q(6, 5))
        return str(s.check())
    res = {'w33_any_valid_block_exceeds_1.2': solve(W33), 'zero_charge_control': solve(SIG_B)}
    check(res['w33_any_valid_block_exceeds_1.2'] == 'unsat', 'D: W3.3 global lemma unsat')
    check(res['zero_charge_control'] == 'sat', 'D: zero-charge control sat')
    log('D: %s' % res)
    return res


def part_e(best, mix):
    out = {'ledger': str(LEDGER.relative_to(ROOT)), 'present': LEDGER.exists()}
    if not check(LEDGER.exists(), 'E: Red-Team W3.3 ledger present'):
        return out
    spec = importlib.util.spec_from_file_location('rt_ledger_w33', LEDGER)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    out['sha256'] = hashlib.sha256(LEDGER.read_bytes()).hexdigest()
    check(mod.W33 == W33 and mod.HONEST == HONEST and mod.SIG_B == SIG_B, 'E: ledger tables equal W3.4 tables')
    lf, lmix = mod.int_max(810000, mod.W33)
    check(lf == Fraction(best, LCM), 'E: ledger integer optimum equals W3.4 at 810,000 WU')
    check((lmix['slh'], lmix['ml'], lmix['falcon']) == (mix[SLH], mix[ML], mix[FAL]), 'E: same optimal mix')
    row421 = [tuple(r) for r in mod.BRAKE if r[0] == 421]
    check(row421 == [S421], 'E: ledger shard 421 row equals digest row')
    absent = not any(r[0] == 460 for r in mod.BRAKE)
    check(absent, 'E: shard 460 absent from the v1.0 ledger')
    out.update({'ledger_810k_optimum': str(lf), 'shard_421_row_matches': row421 == [S421],
                'shard_460_absent_from_ledger': absent,
                'note': 'Shards 421 and 460 share block_wu = 810,000, so every bound is identical; only the claimed ratio differs.'})
    log('E: ledger optimum %s, 421 row match %s' % (lf, row421 == [S421]))
    return out


def part_f(mix):
    import oqs
    cpu = None
    try:
        cpu = sorted(os.sched_getaffinity(0))[-1]
        os.sched_setaffinity(0, {cpu})
    except Exception:
        cpu = None
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for a in (ML, FAL):
        if a not in enabled:
            raise RuntimeError('mechanism not enabled: ' + a)

    def make(alg, count, tag):
        out = []
        for i in range(count):
            s = oqs.Signature(alg)
            pk = s.generate_keypair()
            m = hashlib.sha256(('w34|%s|%s|%d' % (tag, alg, i)).encode()).digest()
            sig = s.sign(m)
            check(len(sig) == SIG_B[alg], 'F: %s signature is %d bytes' % (alg, len(sig)))
            out.append((alg, m, sig, pk))
        return out
    attack = make(ML, mix[ML], 'mix') + make(FAL, mix[FAL], 'mix')
    ref = make(ML, HONEST[ML], 'ref')
    ver = {a: oqs.Signature(a) for a in (ML, FAL)}

    def run(lst):
        ok = True
        t = time.perf_counter_ns()
        for a, m, sig, pk in lst:
            ok = ver[a].verify(m, sig, pk) and ok
        return time.perf_counter_ns() - t, ok
    for a0, m0, s0, p0 in (attack[0], attack[-1]):
        bad = bytes([m0[0] ^ 1]) + m0[1:]
        check(not ver[a0].verify(bad, s0, p0), 'F: changed digest rejected for ' + a0)
    run(attack)
    run(ref)
    ta, tr = [], []
    for i in range(9):
        order = (attack, ref) if i % 2 == 0 else (ref, attack)
        for lst in order:
            dt, ok = run(lst)
            check(ok, 'F: every signature verifies')
            if lst is attack:
                ta.append(dt)
            else:
                tr.append(dt)
    ratios = [x / y for x, y in zip(ta, tr)]
    med = statistics.median(ta) / statistics.median(tr)
    check(max(ratios) < 1.2, 'F: every paired round below 1.2x')
    log('F: measured median ratio %.5f (rounds %.5f..%.5f) modeled %.5f'
        % (med, min(ratios), max(ratios), float(ratio_of(mix))))
    return {'pinned_cpu': cpu, 'attack_checks': {'ml': mix[ML], 'falcon': mix[FAL]},
            'reference_checks_ml': HONEST[ML], 'rounds': 9,
            'attack_ns': ta, 'reference_ns': tr,
            'paired_ratios': [round(x, 6) for x in ratios],
            'median_ratio': round(med, 6), 'max_paired_ratio': round(max(ratios), 6),
            'modeled_ratio': round(float(ratio_of(mix)), 6),
            'scope': 'liboqs verify through the Python binding on one host core; distinct key and digest per check; '
                     'reference = 1,024 distinct ML-DSA-44 checks; transaction framing and other node work excluded.'}


def main():
    best, mix, a = part_a()
    b = part_b(best)
    c, opt4m = part_c(mix)
    d = part_d()
    e = part_e(best, mix)
    try:
        f = part_f(mix)
    except Exception as ex:
        FAILS.append('F: timing failed: %s' % ex)
        f = {'error': str(ex)[:300]}
    disposition = 'CLEARED_UNREACHABLE' if not FAILS else 'OPEN'
    report = {
        'schema': 'sitoshi/specs/sit-bip-0001-w3.4-t005-report-admission/1',
        'spec': 'SIT-BIP-0001 W3.4: T-005 brake-report admission; 0 consensus bytes',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'shard_460': dict(a, digest_row=list(S460), z3_integer=b, disposition=disposition),
        'w33_4M_integer_optimum': opt4m,
        'w33_4M_continuous_float': round(float(cont_max(MAX_W, W33)), 8),
        'classifier_vectors': c,
        'global_lemma': d,
        'ledger_crosscheck': e,
        'timing': f,
        'scope': ('Metered PQ checks under W3.3. Community code not fetched or executed. Legacy quadratic sighash, '
                  'SR-1H and FE-1 are outside the SIT-BIP-0002 meter and outside the v1.0 PQ claim.'),
        'fails': FAILS, 'z3_version': z3.get_version_string(),
        'status': 'PASS' if not FAILS else 'FAIL',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if FAILS:
        print('FAIL: W3.4 | %d failures | first: %s' % (len(FAILS), FAILS[0]))
        sys.exit(1)
    print('PASS: W3.4 | shard 460 %s | W3.3 810k int %s / cont %s vs claim %s | zero-charge cont %s | '
          'z3 claim %s | global %s | timing median %s (max %s) | %d vectors | %.1f s'
          % (disposition, a['w33_integer_max']['work_float'], a['w33_continuous_float'], S460[3],
             a['zero_charge_continuous_float'], b['reach_claim'], d['w33_any_valid_block_exceeds_1.2'],
             f.get('median_ratio'), f.get('max_paired_ratio'), len(c), time.time() - T0))


if __name__ == '__main__':
    main()

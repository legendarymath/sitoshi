#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Q2: price SQIsign by paired same-core density against Falcon-padded-512.

Why. S1 (T2251) priced SQIsign against a block budget anchored on min(measured ML, 15,691 ns),
where 15,691 ns is a T2245 native time from another run, while t_SQI was measured fresh. Q1 (T2257)
reran S1 unchanged and the charge moved 800,001 -> 1,333,334 WU. S1 also used an ML-DSA-filled
block as the budget, but the frozen v1.2 table's worst case is the all-Falcon block (R6.5.F:
Falcon is the densest check, binding 4 MWU at 1.179201x honest work).

Rule text:
  Q2.1 C_alg = max(witness WU, ceil(1471 * t_alg / t_FA)), with t_alg/t_FA the highest ratio
       over >= 7 paired, order-rotated rounds on one pinned core. No anchor from another run.
  Q2.2 Premise, re-checked every run: Falcon-padded-512 has the highest ns/WU among the frozen
       charges (FA 1471, ML 3907, SLH 28105). Then no block, and no multi-block weight horizon,
       does more verify work per WU than an all-Falcon block admitted today.
  Q2.3 SQIsign re-entry: t_SQI/t_FA <= floor(4,000,000/256)/1471 = 15625/1471 AND
       sig <= floor(50,000/256) = 195 B.
  Q2.4 0 consensus bytes; frozen v1.2 charges unchanged; S1 exclusion stands until Q2.3 holds.
Exit 0 iff every check holds.
'''
import hashlib, json, os, statistics, sys, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
import oqs
from z3 import Int, Ints, Real, Solver, Not, get_version_string

BLOCK_WU = 4_000_000
FROZEN = {'ML': 3907, 'FA': 1471, 'FE': 1641, 'SLH': 28105}
ADMIT = 256
RELAY_B = 50_000
N = 32
N_SLH = 6
ROUNDS = 7
REPS_FAST = 8
ML_ALG, FA_ALG = 'ML-DSA-44', 'Falcon-padded-512'
S1_ANCHOR_NS = 15691
PRIOR_S1_CHARGES = {'T2251_S1': 800001, 'T2257_Q1_rerun': 1333334}
PY_OVERHEAD_SENS_NS = 2000
T0 = time.time()
checks, fails = [], []


def check(name, cond):
    checks.append(name)
    if not cond:
        fails.append(name)
    return bool(cond)


def pin():
    try:
        cpus = sorted(os.sched_getaffinity(0))
        c = cpus[len(cpus) // 2]
        os.sched_setaffinity(0, {c})
        return c
    except Exception:
        return None


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def sqisign_sorted():
    out = []
    for m in oqs.get_enabled_sig_mechanisms():
        if 'sqisign' in m.lower():
            with oqs.Signature(m) as s:
                d = s.details
            out.append((int(d['length_signature']), int(d['length_public_key']), m))
    out.sort()
    return out


def slh_alg():
    en = set(oqs.get_enabled_sig_mechanisms())
    for c in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'):
        if c in en:
            return c
    return None


def fixture(alg, n, tag):
    items = []
    for i in range(n):
        msg = hashlib.sha256(('SIT-Q2|%s|%s|%d' % (alg, tag, i)).encode()).digest()
        with oqs.Signature(alg) as s:
            pk = s.generate_keypair()
            sig = s.sign(msg)
        items.append((msg, bytes(sig), bytes(pk)))
    return items


def timed(v, items, reps):
    ok = True
    t0 = time.perf_counter_ns()
    for _ in range(reps):
        for m, s, p in items:
            ok = bool(v.verify(m, s, p)) and ok
    dt = time.perf_counter_ns() - t0
    return Fr(dt, reps * len(items)), ok


def s1_price(t_alg, t_anchor):
    budget = (BLOCK_WU // FROZEN['ML']) * int(t_anchor)
    n = budget // int(t_alg)
    return (BLOCK_WU // (n + 1) + 1) if n > 0 else None


def z3_lemmas(p, q, C, binds):
    res = {}
    nF, nS, W = Ints('nF nS W')
    s = Solver()
    s.add(nF >= 0, nS >= 0, 1471 * nF + C * nS <= BLOCK_WU,
          1471 * (nF * q + nS * p) > BLOCK_WU * q)
    res['mixed_block_cpu_le_falcon_density'] = str(s.check())
    s = Solver()
    s.add(nS >= 1, W >= 0, C * nS <= W, 1471 * nS * p > W * q)
    res['horizon_density_C'] = str(s.check())
    if binds:
        s = Solver()
        s.add(nS >= 1, W >= 0, (C - 1) * nS <= W, 1471 * nS * p > W * q)
        res['horizon_density_C_minus_1'] = str(s.check())
    lim = BLOCK_WU // ADMIT
    c = Int('c')
    r = Real('r')
    s = Solver()
    s.add(r > 0, c >= 1471 * r, c - 1 < 1471 * r, Not((c <= lim) == (1471 * r <= lim)))
    res['reentry_ratio_exact'] = str(s.check())
    sig = Int('sig')
    s = Solver()
    s.add(sig > 0, Not((ADMIT * sig <= RELAY_B) == (sig <= RELAY_B // ADMIT)))
    res['reentry_bytes_exact'] = str(s.check())
    return res


def main():
    core = pin()
    cands = sqisign_sorted()
    if not check('sqisign_enabled', len(cands) > 0):
        print(json.dumps({'failures': fails}))
        print('FAIL: SIT-BIP-0002 R6.5-Q2 | no SQIsign mechanism enabled')
        sys.exit(1)
    sig_len, pk_len, SQI = cands[0]
    SLH = slh_alg()
    algs = [ML_ALG, FA_ALG, SQI]
    fx = {a: fixture(a, N, 'k%d' % k) for k, a in enumerate(algs)}
    if SLH:
        fx[SLH] = fixture(SLH, N_SLH, 'slh')
    ver = {a: oqs.Signature(a) for a in fx}

    for a, items in fx.items():
        _, ok = timed(ver[a], items, 1)
        check('valid_verify:' + a, ok)
        wrong = sum(bool(ver[a].verify(hashlib.sha256(m).digest(), s, p)) for m, s, p in items)
        check('wrong_digest_rejected:' + a, wrong == 0)
        n = len(items)
        swapped = sum(bool(ver[a].verify(m, s, items[(i + 1) % n][2])) for i, (m, s, p) in enumerate(items))
        check('wrong_key_rejected:' + a, swapped == 0)
    check('sqisign_sig_len_le_declared', all(len(s) <= sig_len for _, s, _ in fx[SQI]))
    check('sqisign_pk_len_eq_declared', all(len(p) == pk_len for _, _, p in fx[SQI]))
    flipped = 0
    for i, (m, s, p) in enumerate(fx[SQI]):
        b = bytearray(s)
        b[(i * 37) % len(b)] ^= 1 << (i % 8)
        flipped += bool(ver[SQI].verify(m, bytes(b), p))

    for a in fx:
        timed(ver[a], fx[a], 1)
    per = {a: [] for a in fx}
    rot = [algs[i:] + algs[:i] for i in range(3)]
    timed_ok = True
    for rd in range(ROUNDS):
        for a in rot[rd % 3]:
            t, ok = timed(ver[a], fx[a], 1 if a == SQI else REPS_FAST)
            timed_ok = timed_ok and ok
            per[a].append(t)
        if SLH:
            t, ok = timed(ver[SLH], fx[SLH], 1)
            timed_ok = timed_ok and ok
            per[SLH].append(t)
    check('timed_all_valid', timed_ok)

    r_fa = [per[SQI][i] / per[FA_ALG][i] for i in range(ROUNDS)]
    r_ml = [per[SQI][i] / per[ML_ALG][i] for i in range(ROUNDS)]
    r_hi = max(r_fa)
    med = {a: statistics.median([float(x) for x in per[a]]) for a in per}

    keymap = {ML_ALG: 'ML', FA_ALG: 'FA'}
    if SLH:
        keymap[SLH] = 'SLH'
    dens = {k: med[a] / FROZEN[k] for a, k in keymap.items()}
    others = [k for k in dens if k != 'FA']
    check('premise_falcon_densest_median', all(dens['FA'] >= dens[k] for k in others))
    rounds_fa_densest = 0
    for i in range(ROUNDS):
        d = {k: float(per[a][i]) / FROZEN[k] for a, k in keymap.items()}
        rounds_fa_densest += all(d['FA'] >= d[k] for k in others)

    wit = cs(sig_len) + sig_len + cs(pk_len) + pk_len
    C_cpu = ceil_fr(1471 * r_hi)
    C = max(wit, C_cpu)
    binds = C_cpu > wit
    n_blk = BLOCK_WU // C
    check('py_density_holds', 1471 * r_hi <= C)
    check('py_minimal', (not binds) or (1471 * r_hi > C - 1))
    check('sqi_block_cpu_le_falcon_block', n_blk * r_hi * 1471 <= BLOCK_WU)

    round_charges = [max(wit, ceil_fr(1471 * x)) for x in r_fa]
    spread = (max(round_charges) - min(round_charges)) / min(round_charges)
    prior_swing = (PRIOR_S1_CHARGES['T2257_Q1_rerun'] - PRIOR_S1_CHARGES['T2251_S1']) / PRIOR_S1_CHARGES['T2251_S1']
    check('paired_spread_below_anchor_mixed_swing', spread < prior_swing)

    z = z3_lemmas(r_hi.numerator, r_hi.denominator, C, binds)
    check('z3_mixed_block_unsat', z['mixed_block_cpu_le_falcon_density'] == 'unsat')
    check('z3_horizon_C_unsat', z['horizon_density_C'] == 'unsat')
    if binds:
        check('z3_horizon_C_minus_1_sat', z['horizon_density_C_minus_1'] == 'sat')
    check('z3_reentry_ratio_exact', z['reentry_ratio_exact'] == 'unsat')
    check('z3_reentry_bytes_exact', z['reentry_bytes_exact'] == 'unsat')

    lim = BLOCK_WU // ADMIT
    r_max = Fr(lim, 1471)
    sig_max = RELAY_B // ADMIT
    cpu_ok = r_hi <= r_max
    bytes_ok = sig_len <= sig_max
    t_fa_med = med[FA_ALG]
    r_sens = max(per[SQI][i] / max(per[FA_ALG][i] - PY_OVERHEAD_SENS_NS, Fr(1)) for i in range(ROUNDS))
    s1_target = Fr(BLOCK_WU // FROZEN['ML'], ADMIT)
    anchor_demo = {
        's1_rule_anchor_15691': s1_price(med[SQI], S1_ANCHOR_NS),
        's1_rule_anchor_measured_ml': s1_price(med[SQI], med[ML_ALG]),
        's1_rule_anchor_min': s1_price(med[SQI], min(med[ML_ALG], S1_ANCHOR_NS)),
    }

    rules = [
        'Q2.1 C_alg = max(witness WU, ceil(1471 * t_alg/t_FA)), max ratio over >= 7 paired same-core rounds; no anchor from another run.',
        'Q2.2 Premise re-checked each run: Falcon-padded-512 has the highest ns/WU of the frozen charges; then no block or weight horizon exceeds all-Falcon verify work.',
        'Q2.3 SQIsign re-entry: t_SQI/t_FA <= 15625/1471 (10.622) on the same core AND sig <= 195 B.',
        'Q2.4 0 consensus bytes; frozen v1.2 charges (FA 1471 / FE 1641 / ML 3907 / SLH 28105) unchanged; S1 exclusion stands until Q2.3 holds.']
    verdict = ('SIT0002_Q2_SQISIGN_REENTRY_MET' if (cpu_ok and bytes_ok) else 'SIT0002_Q2_SQISIGN_EXCLUDED_DENSITY_PRICED')
    if fails:
        verdict = 'SIT0002_Q2_FAIL'
    report = {
        'spec': 'SIT-BIP-0002 R6.5-Q2', 'rules': rules, 'pinned_cpu': core,
        'sqisign_alg': SQI, 'sig_B': sig_len, 'pk_B': pk_len, 'witness_wu': wit,
        'slh_alg': SLH, 'n_keys': N, 'rounds': ROUNDS,
        'median_ns': {a: round(v, 1) for a, v in med.items()},
        'density_ns_per_wu': {k: round(v, 3) for k, v in dens.items()},
        'rounds_falcon_densest': rounds_fa_densest,
        'paired_sqi_over_fa': [round(float(x), 3) for x in r_fa],
        'paired_sqi_over_ml': [round(float(x), 3) for x in r_ml],
        'r_hi': round(float(r_hi), 4),
        'charge_cpu_wu': C_cpu, 'charge_wu': C, 'cpu_binds': binds, 'sqi_inputs_per_block': n_blk,
        'blocks_for_256': -(-ADMIT // n_blk) if n_blk else None,
        'round_charges': round_charges, 'paired_spread': round(spread, 4),
        'prior_anchor_mixed_swing': round(prior_swing, 4), 'prior_s1_charges': PRIOR_S1_CHARGES,
        'anchor_mixing_demo_this_host': anchor_demo,
        'reentry': {
            'ratio_max_vs_falcon': round(float(r_max), 4),
            'verify_max_ns_this_host': round(t_fa_med * float(r_max), 1),
            'speedup_needed_q2': round(float(r_hi / r_max), 3),
            'speedup_needed_q2_if_2us_py_overhead_removed': round(float(r_sens / r_max), 3),
            'speedup_needed_s1_rule_paired': round(float(max(r_ml) / s1_target), 3),
            'sig_max_B': sig_max, 'sig_B': sig_len, 'cpu_ok': cpu_ok, 'bytes_ok': bytes_ok},
        'relay_256': {'cached_B': ADMIT * sig_len, 'cold_inline_B': ADMIT * (sig_len + pk_len), 'budget_B': RELAY_B},
        'sqisign_bitflip_accepted_informational': flipped,
        'z3': z, 'z3_version': get_version_string(),
        'checks_passed': len(checks) - len(fails), 'checks_total': len(checks), 'failures': fails,
        'verdict': verdict,
        'scope': 'liboqs via Python on one pinned host core; both sides of each ratio carry the same call overhead (sensitivity row removes 2 us from Falcon). Relay bytes exclude framing. 0 consensus bytes; frozen v1.2 table unchanged. No Core acceptance test.',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if fails:
        print('FAIL: SIT-BIP-0002 R6.5-Q2 | ' + ' ; '.join(fails))
        sys.exit(1)
    rr = report['reentry']
    print('PASS: SIT-BIP-0002 R6.5-Q2 | %s | %s sig %d B | SQI/FA paired max %.3f (spread %.3f vs S1/Q1 swing %.3f) | charge %d WU, %d/block | re-entry ratio <= %.3f (speedup %.2fx; S1 rule %.2fx) and sig <= %d B | z3 %s/%s/%s' % (
        verdict, SQI, sig_len, float(r_hi), spread, prior_swing, C, n_blk, float(r_max),
        rr['speedup_needed_q2'], rr['speedup_needed_s1_rule_paired'], sig_max,
        z['mixed_block_cpu_le_falcon_density'], z['horizon_density_C'], z['reentry_ratio_exact']))


if __name__ == '__main__':
    main()

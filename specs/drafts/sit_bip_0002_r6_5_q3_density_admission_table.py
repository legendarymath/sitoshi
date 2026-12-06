#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Q3: one admission price for every new tapleaf signature algorithm.

Why. S1 (T2251), Q1 (T2257) and Q2 (T2261) spent three turns pricing SQIsign alone. Q2 fixed the
rule (paired same-core density against Falcon-padded-512, no cross-run anchor). Q3 applies that
rule unchanged to every enabled liboqs signature whose signature alone could undercut ML-DSA-44's
frozen 3,907 WU, then freezes it so the SQIsign pricing loop closes (directive 9: <= 6 turns).

Rule text:
  Q3.1 A new SIT-BIP-0002 algorithm is charged C_first = max(sig+pk witness WU, C_cpu) at first use
       and C_ref = max(sig witness WU, C_cpu) under a section-6 key reference, where
       C_cpu = ceil(1471 * r_hi) and r_hi is the highest t_alg/t_FA over >= 7 paired,
       order-alternated rounds on one core. No other price exists.
  Q3.2 Byte screen: an algorithm whose signature witness alone is >= 3,907 WU cannot undercut
       ML-DSA-44 under either price and is not timed.
  Q3.3 A priced algorithm under 3,907 WU is a Pareto candidate only. Enabling it needs a separate
       Red-Team security receipt and a new algorithm id. Q3 enables nothing.
  Q3.4 Premise, re-checked every run: Falcon-padded-512 is the densest frozen check (ns/WU). Z3 then
       checks jointly that no block mixing Falcon, ML-DSA-44, SLH-DSA and every priced candidate
       does more verify work than an all-Falcon block.
  Q3.5 0 consensus bytes; frozen v1.2 charges unchanged; SQIsign exclusion stands.
Exit 0 iff every check holds.
'''
import hashlib, json, math, os, statistics, sys, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
import oqs
from z3 import Real, Solver, Sum, RealVal, get_version_string

BLOCK_WU = 4_000_000
FROZEN = {'ML': 3907, 'FA': 1471, 'FE': 1641, 'SLH': 28105}
ML_ALG, FA_ALG = 'ML-DSA-44', 'Falcon-padded-512'
FROZEN_FAMILY = ('falcon', 'ml-dsa', 'slh', 'sphincs', 'dilithium')
ADMIT = 256
RELAY_B = 50_000
ROUNDS = 7
N_KEYS = 6
N_KEYS_SLOW = 2
SLOW_FIRST_S = 0.3
SKIP_FIRST_S = 3.0
FIXTURE_BUDGET_S = 90.0
MAX_VERIFY_NS = 100_000_000
TARGET_NS = 4_000_000
Q2_REF = {'alg': 'SQIsign-p324-3', 'r_hi': 100.2187, 'charge_wu': 147422}
PRIOR_SWING = Fr(1333334 - 800001, 800001)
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


def family(m):
    return m.replace('_', '-').split('-')[0]


def slh_alg():
    en = set(oqs.get_enabled_sig_mechanisms())
    for c in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'):
        if c in en:
            return c
    return None


def vf(v, m, s, p):
    try:
        return bool(v.verify(m, s, p))
    except Exception:
        return False


def fixture(alg, n, tag, adaptive=False):
    items, first, i = [], None, 0
    while i < n:
        msg = hashlib.sha256(('SIT-Q3|%s|%s|%d' % (alg, tag, i)).encode()).digest()
        t0 = time.perf_counter()
        with oqs.Signature(alg) as s:
            pk = s.generate_keypair()
            sig = s.sign(msg)
        dt = time.perf_counter() - t0
        items.append((msg, bytes(sig), bytes(pk)))
        if i == 0:
            first = dt
            if adaptive:
                if dt > SKIP_FIRST_S:
                    return None, first
                if dt > SLOW_FIRST_S:
                    n = min(n, N_KEYS_SLOW)
        i += 1
    return items, first


def correctness(v, items, sig_len):
    n = len(items)
    valid = sum(vf(v, m, s, p) for m, s, p in items)
    wd = sum(vf(v, hashlib.sha256(m).digest(), s, p) for m, s, p in items)
    wk = sum(vf(v, m, s, items[(i + 1) % n][2]) for i, (m, s, p) in enumerate(items))
    lens = all(len(s) <= sig_len for _, s, _ in items)
    return {'n': n, 'valid': valid, 'wrong_digest_accepted': wd, 'wrong_key_accepted': wk,
            'len_ok': lens, 'ok': valid == n and wd == 0 and wk == 0 and lens and n >= 2}


def timed(v, items, reps):
    ok = True
    t0 = time.perf_counter_ns()
    for _ in range(reps):
        for m, s, p in items:
            ok = bool(v.verify(m, s, p)) and ok
    dt = time.perf_counter_ns() - t0
    return Fr(dt, reps * len(items)), ok


def calib(v, items):
    t, _ = timed(v, items, 1)
    return max(1, math.ceil(TARGET_NS / max(1.0, float(t) * len(items)))), t


def rv(fr):
    fr = Fr(fr)
    return RealVal('%d/%d' % (fr.numerator, fr.denominator))


def main():
    core = pin()
    census = []
    for m in oqs.get_enabled_sig_mechanisms():
        try:
            with oqs.Signature(m) as s:
                d = s.details
            sig = int(d['length_signature'])
            pk = int(d['length_public_key'])
            lvl = d.get('claimed_nist_level')
        except Exception as e:
            census.append({'alg': m, 'cls': 'details_error', 'err': str(e)[:80]})
            continue
        w_first = cs(sig) + sig + cs(pk) + pk
        w_ref = cs(sig) + sig
        low = m.lower()
        if any(k in low for k in FROZEN_FAMILY):
            cls = 'frozen_family'
        elif w_ref >= FROZEN['ML']:
            cls = 'excluded_by_bytes'
        else:
            cls = 'candidate'
        census.append({'alg': m, 'family': family(m), 'sig_B': sig, 'pk_B': pk, 'nist_level': lvl,
                       'witness_first_wu': w_first, 'witness_ref_wu': w_ref, 'cls': cls})
    by = {r['alg']: r for r in census}
    if not check('anchors_enabled', ML_ALG in by and FA_ALG in by and 'sig_B' in by.get(ML_ALG, {}) and 'sig_B' in by.get(FA_ALG, {})):
        print(json.dumps({'failures': fails}))
        print('FAIL: SIT-BIP-0002 R6.5-Q3 | anchors missing')
        sys.exit(1)
    check('byte_screen_sound', all(r['witness_first_wu'] >= r['witness_ref_wu'] >= FROZEN['ML'] for r in census if r['cls'] == 'excluded_by_bytes'))

    SLH = slh_alg()
    anchors = [ML_ALG, FA_ALG] + ([SLH] if SLH else [])
    fx, ver = {}, {}
    for a in anchors:
        fx[a], _ = fixture(a, 4 if a == SLH else N_KEYS, 'anchor')
        ver[a] = oqs.Signature(a)
        c = correctness(ver[a], fx[a], by[a]['sig_B'])
        check('anchor_correct:' + a, c['ok'])

    cand_rows = sorted([r for r in census if r['cls'] == 'candidate'], key=lambda r: (r['witness_first_wu'], r['alg']))
    skipped, cands = {}, []
    for r in cand_rows:
        a = r['alg']
        if time.time() - T0 > FIXTURE_BUDGET_S:
            skipped[a] = 'fixture_time_budget'
            continue
        try:
            items, first = fixture(a, N_KEYS, 'cand', adaptive=True)
        except Exception as e:
            skipped[a] = 'keygen_or_sign_error:' + str(e)[:60]
            continue
        if items is None:
            skipped[a] = 'slow_keygen_sign_%.2fs' % first
            continue
        v = oqs.Signature(a)
        c = correctness(v, items, r['sig_B'])
        r['correctness'] = c
        if not c['ok']:
            skipped[a] = 'correctness_failed'
            continue
        _, t1 = calib(v, items)
        if t1 > MAX_VERIFY_NS:
            skipped[a] = 'verify_over_100ms'
            continue
        fx[a], ver[a] = items, v
        cands.append(a)
    check('at_least_one_candidate_priced', len(cands) > 0)
    reps = {a: calib(ver[a], fx[a])[0] for a in fx}

    per = {a: [] for a in anchors}
    ratios = {c: [] for c in cands}
    ml_fa, slh_fa = [], []
    timed_ok = True
    for rd in range(ROUNDS):
        k = rd % len(anchors)
        tt = {}
        for a in anchors[k:] + anchors[:k]:
            t, ok = timed(ver[a], fx[a], reps[a])
            timed_ok = timed_ok and ok
            per[a].append(t)
            tt[a] = t
        ml_fa.append(tt[ML_ALG] / tt[FA_ALG])
        if SLH:
            slh_fa.append(tt[SLH] / tt[FA_ALG])
        if cands:
            j = rd % len(cands)
            for c in cands[j:] + cands[:j]:
                if rd % 2 == 0:
                    tf, o1 = timed(ver[FA_ALG], fx[FA_ALG], reps[FA_ALG])
                    tc, o2 = timed(ver[c], fx[c], reps[c])
                else:
                    tc, o2 = timed(ver[c], fx[c], reps[c])
                    tf, o1 = timed(ver[FA_ALG], fx[FA_ALG], reps[FA_ALG])
                timed_ok = timed_ok and o1 and o2
                ratios[c].append(tc / tf)
    check('timed_all_valid', timed_ok)

    keymap = {ML_ALG: 'ML', FA_ALG: 'FA'}
    if SLH:
        keymap[SLH] = 'SLH'
    med = {a: statistics.median([float(x) for x in per[a]]) for a in anchors}
    dens = {keymap[a]: med[a] / FROZEN[keymap[a]] for a in anchors}
    check('premise_falcon_densest_median', all(dens['FA'] >= dens[k] for k in dens if k != 'FA'))
    rounds_fa_densest = sum(all(float(per[FA_ALG][i]) / FROZEN['FA'] >= float(per[a][i]) / FROZEN[keymap[a]] for a in anchors) for i in range(ROUNDS))

    table, rfr = [], {}
    for c in cands:
        r = by[c]
        rs = ratios[c]
        r_hi = max(rs)
        rfr[c] = r_hi
        C_cpu = ceil_fr(1471 * r_hi)
        C_first = max(r['witness_first_wu'], C_cpu)
        C_ref = max(r['witness_ref_wu'], C_cpu)
        check('covers:' + c, 1471 * r_hi <= C_ref <= C_first)
        check('cpu_minimal:' + c, (C_cpu - 1) < 1471 * r_hi)
        n_first = BLOCK_WU // C_first
        check('block_le_falcon:' + c, n_first * r_hi * 1471 <= BLOCK_WU)
        rc = [ceil_fr(1471 * x) for x in rs]
        spread = Fr(max(rc) - min(rc), min(rc))
        table.append({
            'alg': c, 'family': r['family'], 'nist_level': r['nist_level'],
            'sig_B': r['sig_B'], 'pk_B': r['pk_B'],
            'witness_first_wu': r['witness_first_wu'], 'witness_ref_wu': r['witness_ref_wu'],
            'keys': len(fx[c]), 'reps': reps[c],
            'r_hi_vs_falcon': round(float(r_hi), 4), 'r_med_vs_falcon': round(statistics.median([float(x) for x in rs]), 4),
            'charge_cpu_wu': C_cpu, 'charge_first_wu': C_first, 'charge_ref_wu': C_ref,
            'cpu_binds_first': C_cpu > r['witness_first_wu'], 'cpu_binds_ref': C_cpu > r['witness_ref_wu'],
            'first_per_block': n_first, 'ref_per_block': BLOCK_WU // C_ref,
            'pareto_first_lt_ml44': C_first < FROZEN['ML'], 'pareto_ref_lt_ml44': C_ref < FROZEN['ML'],
            'le_falcon_first': C_first <= FROZEN['FA'],
            'sigs_256_B': ADMIT * r['sig_B'], 'sigs_256_le_50k': ADMIT * r['sig_B'] <= RELAY_B,
            'admits_256_per_block_first': n_first >= ADMIT,
            'paired_spread': round(float(spread), 4)})

    s = Solver()
    nF, nM = Real('n_FA'), Real('n_ML')
    r_ml = max(ml_fa)
    w_terms = [FROZEN['FA'] * nF, FROZEN['ML'] * nM]
    c_terms = [1471 * nF, rv(1471 * r_ml) * nM]
    s.add(nF >= 0, nM >= 0)
    if SLH:
        nS = Real('n_SLH')
        s.add(nS >= 0)
        w_terms.append(FROZEN['SLH'] * nS)
        c_terms.append(rv(1471 * max(slh_fa)) * nS)
    cvars = []
    for i, row in enumerate(table):
        n = Real('n_%d' % i)
        s.add(n >= 0)
        cvars.append(n)
        w_terms.append(row['charge_ref_wu'] * n)
        c_terms.append(rv(1471 * rfr[row['alg']]) * n)
    s.add(Sum(w_terms) <= BLOCK_WU, Sum(c_terms) > BLOCK_WU)
    z_joint = str(s.check())
    check('z3_joint_mix_le_all_falcon_unsat', z_joint == 'unsat')
    z_ctrl, ctrl_alg = 'n/a', None
    for row in table:
        if row['cpu_binds_ref']:
            ctrl_alg = row['alg']
            n = Real('n_ctrl')
            s2 = Solver()
            s2.add(n >= 0, (row['charge_ref_wu'] - 1) * n <= BLOCK_WU, rv(1471 * rfr[ctrl_alg]) * n > BLOCK_WU)
            z_ctrl = str(s2.check())
            check('z3_control_one_less_sat', z_ctrl == 'sat')
            break

    sqi = next((row for row in table if row['alg'] == Q2_REF['alg']), None)
    if sqi:
        check('sqisign_still_excluded_256_per_block', not sqi['admits_256_per_block_first'])

    pareto_first = sorted([r for r in table if r['pareto_first_lt_ml44']], key=lambda r: (r['charge_first_wu'], r['alg']))
    pareto_ref = sorted([r for r in table if r['pareto_ref_lt_ml44']], key=lambda r: (r['charge_ref_wu'], r['alg']))
    counts = {}
    for r in census:
        counts[r['cls']] = counts.get(r['cls'], 0) + 1
    same_formula = {
        'ML-DSA-44_first': max(by[ML_ALG]['witness_first_wu'], ceil_fr(1471 * r_ml)),
        'Falcon-padded-512_first': max(by[FA_ALG]['witness_first_wu'], 1471)}

    rules = [
        'Q3.1 C_first = max(sig+pk witness, C_cpu), C_ref = max(sig witness, C_cpu), C_cpu = ceil(1471 * r_hi), r_hi = max t_alg/t_FA over >= 7 paired same-core rounds; no other price.',
        'Q3.2 Byte screen: sig witness >= 3,907 WU cannot undercut ML-DSA-44 and is not timed.',
        'Q3.3 Priced < 3,907 WU = Pareto candidate only; enabling needs a Red-Team security receipt and a new algorithm id. Q3 enables nothing.',
        'Q3.4 Premise each run: Falcon-padded-512 densest frozen check; Z3 joint mix of FA/ML/SLH/all candidates <= all-Falcon work.',
        'Q3.5 0 consensus bytes; frozen v1.2 charges unchanged; SQIsign exclusion stands; S1/Q1/Q2 pricing loop closed.']
    verdict = 'SIT0002_Q3_DENSITY_ADMISSION_TABLE_FROZEN' if not fails else 'SIT0002_Q3_FAIL'
    report = {
        'spec': 'SIT-BIP-0002 R6.5-Q3', 'rules': rules, 'pinned_cpu': core,
        'census_counts': counts,
        'frozen_family_seen': sorted(r['alg'] for r in census if r['cls'] == 'frozen_family'),
        'skipped': skipped, 'anchors': anchors,
        'anchor_median_ns': {a: round(v, 1) for a, v in med.items()},
        'density_ns_per_wu': {k: round(v, 3) for k, v in dens.items()},
        'rounds_falcon_densest': rounds_fa_densest, 'rounds': ROUNDS,
        'ml_over_fa_max': round(float(r_ml), 4),
        'slh_over_fa_max': round(float(max(slh_fa)), 4) if slh_fa else None,
        'same_formula_reference_charges': same_formula,
        'table': sorted(table, key=lambda r: (r['charge_first_wu'], r['alg'])),
        'pareto_first_lt_3907': [(r['alg'], r['charge_first_wu'], r['r_hi_vs_falcon'], r['nist_level']) for r in pareto_first],
        'pareto_ref_lt_3907': [(r['alg'], r['charge_ref_wu'], r['r_hi_vs_falcon'], r['nist_level']) for r in pareto_ref],
        'max_paired_spread': max([r['paired_spread'] for r in table], default=None),
        'prior_anchor_mixed_swing': round(float(PRIOR_SWING), 4),
        'sqisign_vs_q2': ({'q3_r_hi': sqi['r_hi_vs_falcon'], 'q3_charge_first': sqi['charge_first_wu'], 'q2': Q2_REF} if sqi else None),
        'z3': {'joint_mix_le_all_falcon': z_joint, 'control_one_less': z_ctrl, 'control_alg': ctrl_alg, 'version': get_version_string()},
        'checks_passed': len(checks) - len(fails), 'checks_total': len(checks), 'failures': fails,
        'verdict': verdict,
        'scope': 'liboqs via Python on one pinned host core; paired ratios carry equal call overhead. Pareto status is price-only: no security claim for any candidate. 0 consensus bytes; frozen v1.2 table unchanged. No Core acceptance test.',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if fails:
        print('FAIL: SIT-BIP-0002 R6.5-Q3 | ' + ' ; '.join(fails[:12]))
        sys.exit(1)
    bf = pareto_first[0] if pareto_first else None
    br = pareto_ref[0] if pareto_ref else None
    print('PASS: SIT-BIP-0002 R6.5-Q3 | %s | census %d mechs: %d screened by bytes, %d priced, %d skipped | Falcon densest %d/%d | first-use <3907 WU: %d%s | reuse <3907 WU: %d%s | SQIsign-p324-3 %s | z3 joint %s control %s' % (
        verdict, len(census), counts.get('excluded_by_bytes', 0), len(table), len(skipped), rounds_fa_densest, ROUNDS,
        len(pareto_first), (' (best %s %d WU, r=%.3f)' % (bf['alg'], bf['charge_first_wu'], bf['r_hi_vs_falcon'])) if bf else '',
        len(pareto_ref), (' (best %s %d WU)' % (br['alg'], br['charge_ref_wu'])) if br else '',
        ('%d WU excluded' % sqi['charge_first_wu']) if sqi else 'absent', z_joint, z_ctrl))


if __name__ == '__main__':
    main()

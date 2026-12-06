#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Q4: canonical-encoding and adversarial-tail gate for the Q3 Pareto candidates.

Q3 (T2267) priced every small liboqs signature against Falcon-padded-512 by panel-mean verify time
and found 3 first-use and 10 reuse candidates under ML-DSA-44's frozen 3,907 WU. Two gaps remain
before any of them could receive an algorithm id:
  (a) Price by mean. A spender who grinds (key, signature) pairs can pick the slowest verifies, so an
      adversarial block can exceed the mean-priced work bound.
  (b) Encoding. If a verifier accepts a bit-flipped, truncated or extended signature, any relay can
      change the wtxid of a valid payment (mempool / BIP152 griefing) without the key.

Rule text:
  Q4.1 Consensus checks len(sig) and len(pk) against the algorithm's fixed lengths before verifying.
       A candidate whose verifier accepts any same-length single-bit flip of a valid signature, or
       whose signatures are not fixed-length, is REJECT_NONCANONICAL and loses Pareto status.
       Library acceptance of a length-changed signature is recorded as LENGTH_RULE_REQUIRED; the
       Q4.1 length check closes it.
  Q4.2 C_cpu = ceil(1471 * r_hi * tau). r_hi = max paired t_alg/t_FA over 7 same-core rounds (Q3).
       tau = max(1, panel max/mean, grind max/mean). Panel: 64 (key, sig) items over 8 keys, min of
       9 timings each. Grind: 128 signatures from one key; the slowest 8 of a first pass are
       re-timed in a fresh pass (min of 11) and compared with the fresh mean.
  Q4.3 C_first = max(sig+pk witness, C_cpu), C_ref = max(sig witness, C_cpu). Z3 checks jointly that
       no mix of FA / ML-DSA-44 / SLH-DSA and every surviving candidate at adversarial work exceeds
       all-Falcon work.
  Q4.4 Q4 enables nothing. Enabling needs a frozen external parameter spec and a Red-Team security
       receipt. 0 consensus bytes now; Q4.1 binds only future algorithm ids. The pricing series
       (S1, Q1-Q4) closes at turn 5 of 6; cross-CPU ratios arrive via bounty T-Q3-DENSITY-XCPU.
Exit 0 iff every check holds.
'''
import hashlib, json, math, os, subprocess, sys, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr

BLOCK_WU = 4_000_000
ML_FROZEN, FA_FROZEN, SLH_FROZEN = 3907, 1471, 28105
FA_ALG, ML_ALG = 'Falcon-padded-512', 'ML-DSA-44'
CANDS = ['MAYO-1', 'MAYO-2', 'MAYO-3', 'OV-Is', 'OV-Ip', 'OV-Is-pkc', 'OV-Ip-pkc',
         'OV-Is-pkc-skc', 'OV-Ip-pkc-skc', 'QRUOV-1q127L3-aes']
Q3_FIRST = {'MAYO-1': 1926, 'MAYO-2': 3171, 'MAYO-3': 3711}
Q3_REF = {'MAYO-2': 912, 'OV-Ip': 1205, 'OV-Is': 1205, 'MAYO-1': 1789, 'OV-Ip-pkc-skc': 2042,
          'OV-Ip-pkc': 2056, 'OV-Is-pkc-skc': 2277, 'OV-Is-pkc': 2280, 'QRUOV-1q127L3-aes': 3511,
          'MAYO-3': 3711}
N_KEYS, PER_KEY, GRIND, TOP, ROUNDS = 8, 8, 128, 8, 7
TARGET_NS = 8_000_000
T0 = time.time()
checks, fails = [], []


def check(name, cond):
    checks.append(name)
    if not cond:
        fails.append(name)
    return bool(cond)


def H(*a):
    return hashlib.sha256('|'.join(str(x) for x in a).encode()).digest()


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def f(x, d=4):
    return round(float(x), d)


def vf(v, m, s, p):
    try:
        return bool(v.verify(m, s, p))
    except Exception:
        return False


def lentest(alg):
    import oqs
    with oqs.Signature(alg) as s:
        pk = bytes(s.generate_keypair())
        m = H('SIT-Q4-len', alg)
        sig = bytes(s.sign(m))
    v = oqs.Signature(alg)
    out = {'base': vf(v, m, sig, pk), 'trunc1': vf(v, m, sig[:-1], pk),
           'ext_zero': vf(v, m, sig + bytes(1), pk), 'ext_rand': vf(v, m, sig + bytes([0xA5]), pk),
           'ext_32': vf(v, m, sig + bytes(32), pk)}
    print(json.dumps(out))


if len(sys.argv) == 3 and sys.argv[1] == '--lentest':
    lentest(sys.argv[2])
    sys.exit(0)

import oqs
from z3 import Real, Solver, Sum, RealVal, get_version_string


def run_lentest(alg):
    try:
        r = subprocess.run([sys.executable, os.path.abspath(__file__), '--lentest', alg],
                           capture_output=True, text=True, timeout=180)
    except Exception as e:
        return {'crash': 'timeout_or_error:' + str(e)[:40]}
    if r.returncode != 0:
        return {'crash': r.returncode}
    lines = [l for l in r.stdout.splitlines() if l.startswith('{')]
    return json.loads(lines[-1]) if lines else {'crash': 'no_output'}


def pin():
    try:
        cpus = sorted(os.sched_getaffinity(0))
        c = cpus[len(cpus) // 2]
        os.sched_setaffinity(0, {c})
        return c
    except Exception:
        return None


def rv(fr):
    fr = Fr(fr)
    return RealVal('%d/%d' % (fr.numerator, fr.denominator))


def slh_alg():
    en = set(oqs.get_enabled_sig_mechanisms())
    for c in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'):
        if c in en:
            return c
    return None


def details(a):
    with oqs.Signature(a) as s:
        d = s.details
    return int(d['length_signature']), int(d['length_public_key']), d.get('claimed_nist_level')


def panel(alg, n_keys, per_key, tag):
    items = []
    for k in range(n_keys):
        with oqs.Signature(alg) as s:
            pk = bytes(s.generate_keypair())
            for j in range(per_key):
                m = H('SIT-Q4', alg, tag, k, j)
                items.append((m, bytes(s.sign(m)), pk))
    return items


def correct(v, items, sig_len, step):
    sub = items[::step]
    n = len(items)
    valid = sum(vf(v, m, s, p) for m, s, p in items)
    wd = sum(vf(v, hashlib.sha256(m).digest(), s, p) for m, s, p in sub)
    wk = sum(vf(v, m, s, sub[(i + 1) % len(sub)][2]) for i, (m, s, p) in enumerate(sub))
    fixed = all(len(s) == sig_len for _, s, _ in items)
    return {'n': n, 'valid': valid, 'wrong_digest_accepted': wd, 'wrong_key_accepted': wk,
            'fixed_len': fixed, 'ok': valid == n and wd == 0 and wk == 0 and len(sub) >= 2}


def bitflips(v, item):
    m, s, p = item
    b = bytearray(s)
    acc = 0
    for i in range(len(b) * 8):
        b[i >> 3] ^= 1 << (i & 7)
        if vf(v, m, bytes(b), p):
            acc += 1
        b[i >> 3] ^= 1 << (i & 7)
    return acc, len(b) * 8


def per_item_min(v, items, reps):
    out = []
    for m, s, p in items:
        best = None
        for _ in range(reps):
            t0 = time.perf_counter_ns()
            ok = v.verify(m, s, p)
            dt = time.perf_counter_ns() - t0
            if not ok:
                return None
            if best is None or dt < best:
                best = dt
        out.append(best)
    return out


def tau_of(xs):
    return Fr(max(xs) * len(xs), sum(xs))


def grind(alg, v):
    with oqs.Signature(alg) as s:
        pk = bytes(s.generate_keypair())
        its = []
        for i in range(GRIND):
            m = H('SIT-Q4-grind', alg, i)
            its.append((m, bytes(s.sign(m)), pk))
    first = per_item_min(v, its, 5)
    fresh = per_item_min(v, its, 11)
    if first is None or fresh is None:
        return None
    top = sorted(range(GRIND), key=lambda i: -first[i])[:TOP]
    mean = Fr(sum(fresh), GRIND)
    return {'first_pass_tau': tau_of(first),
            'persist_top8': Fr(sum(fresh[i] for i in top), TOP) / mean,
            'tau_grind': Fr(max(fresh[i] for i in top)) / mean}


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
    return max(1, math.ceil(TARGET_NS / max(1.0, float(t) * len(items))))


def main():
    core = pin()
    en = set(oqs.get_enabled_sig_mechanisms())
    SLH = slh_alg()
    if not check('anchors_enabled', FA_ALG in en and ML_ALG in en and SLH is not None):
        print(json.dumps({'failures': fails}))
        print('FAIL: SIT-BIP-0002 R6.5-Q4 | anchors missing')
        sys.exit(1)
    det, fx, ver, controls = {}, {}, {}, {}
    for a, nk, pkk in ((FA_ALG, N_KEYS, PER_KEY), (ML_ALG, N_KEYS, PER_KEY), (SLH, 2, 1)):
        det[a] = details(a)
        fx[a] = panel(a, nk, pkk, 'anchor')
        ver[a] = oqs.Signature(a)
        c = correct(ver[a], fx[a], det[a][0], pkk)
        check('anchor_correct:' + a, c['ok'])
    for a in (FA_ALG, ML_ALG):
        acc, bits = bitflips(ver[a], fx[a][0])
        controls[a] = {'bitflip_accepted': acc, 'bits': bits, 'length': run_lentest(a)}

    rows, skipped = {}, {}
    for c in CANDS:
        if c not in en:
            skipped[c] = 'not_enabled'
            continue
        try:
            sig_len, pk_len, lvl = details(c)
            items = panel(c, N_KEYS, PER_KEY, 'cand')
        except Exception as e:
            skipped[c] = 'error:' + str(e)[:60]
            continue
        v = oqs.Signature(c)
        corr = correct(v, items, sig_len, PER_KEY)
        a0, bits = bitflips(v, items[0])
        a1, _ = bitflips(v, items[PER_KEY])
        lt = run_lentest(c)
        g = grind(c, v)
        pi = per_item_min(v, items, 9)
        if g is None or pi is None:
            skipped[c] = 'timing_verify_failed'
            continue
        len_flag = ('crash' in lt) or (not lt.get('base', False)) or any(lt.get(k) for k in ('trunc1', 'ext_zero', 'ext_rand', 'ext_32'))
        if (not corr['ok']) or a0 + a1 > 0 or not corr['fixed_len']:
            status = 'REJECT_NONCANONICAL'
        elif len_flag:
            status = 'LENGTH_RULE_REQUIRED'
        else:
            status = 'CANONICAL'
        tau_p = tau_of(pi)
        tau = max(Fr(1), tau_p, g['tau_grind'])
        rows[c] = {'alg': c, 'nist_level': lvl, 'sig_B': sig_len, 'pk_B': pk_len,
                   'correctness': corr, 'bitflip_accepted': a0 + a1, 'bits_flipped': 2 * bits,
                   'length_test': lt, 'status': status,
                   'tau_panel': f(tau_p), 'grind_first_pass_tau': f(g['first_pass_tau']),
                   'grind_persist_top8': f(g['persist_top8']), 'tau_grind': f(g['tau_grind']),
                   'tau': f(tau), '_tau': tau}
        fx[c], ver[c] = items, v
    check('at_least_one_candidate', len(rows) > 0)

    fa_pi = per_item_min(ver[FA_ALG], fx[FA_ALG], 9)
    check('falcon_panel_valid', fa_pi is not None)
    fa_tau = tau_of(fa_pi) if fa_pi else Fr(1)
    reps = {a: calib(ver[a], fx[a]) for a in fx}
    anchors = [FA_ALG, ML_ALG, SLH]
    ml_fa, slh_fa = [], []
    ratios = {c: [] for c in rows}
    cl = list(rows)
    timed_ok = True
    for rd in range(ROUNDS):
        k = rd % 3
        tt = {}
        for a in anchors[k:] + anchors[:k]:
            t, ok = timed(ver[a], fx[a], reps[a])
            timed_ok = timed_ok and ok
            tt[a] = t
        ml_fa.append(tt[ML_ALG] / tt[FA_ALG])
        slh_fa.append(tt[SLH] / tt[FA_ALG])
        if cl:
            j = rd % len(cl)
            for c in cl[j:] + cl[:j]:
                if rd % 2 == 0:
                    tf, o1 = timed(ver[FA_ALG], fx[FA_ALG], reps[FA_ALG])
                    tc, o2 = timed(ver[c], fx[c], reps[c])
                else:
                    tc, o2 = timed(ver[c], fx[c], reps[c])
                    tf, o1 = timed(ver[FA_ALG], fx[FA_ALG], reps[FA_ALG])
                timed_ok = timed_ok and o1 and o2
                ratios[c].append(tc / tf)
    check('timed_all_valid', timed_ok)
    r_ml, r_slh = max(ml_fa), max(slh_fa)
    check('premise_falcon_densest_max_round', FA_FROZEN * r_ml <= ML_FROZEN and FA_FROZEN * r_slh <= SLH_FROZEN)

    radv = {}
    for c, row in rows.items():
        r_hi = max(ratios[c])
        r_adv = r_hi * row['_tau']
        radv[c] = r_adv
        c3 = ceil_fr(FA_FROZEN * r_hi)
        c4 = ceil_fr(FA_FROZEN * r_adv)
        sig, pk = row['sig_B'], row['pk_B']
        wf = cs(sig) + sig + cs(pk) + pk
        wr = cs(sig) + sig
        cf4, cr4 = max(wf, c4), max(wr, c4)
        check('covers:' + c, FA_FROZEN * r_adv <= cr4 <= cf4)
        check('cpu_minimal:' + c, (c4 - 1) < FA_FROZEN * r_adv)
        check('q4_ge_q3_repro:' + c, c4 >= c3)
        alive = row['status'] != 'REJECT_NONCANONICAL'
        row.update({'r_hi_vs_falcon': f(r_hi), 'r_adv_vs_falcon': f(r_adv),
                    'witness_first_wu': wf, 'witness_ref_wu': wr,
                    'charge_cpu_q3_repro_wu': c3, 'charge_cpu_q4_wu': c4,
                    'charge_first_q4_wu': cf4, 'charge_ref_q4_wu': cr4,
                    'cpu_binds_ref': c4 > wr,
                    'q3_published_first_wu': Q3_FIRST.get(c), 'q3_published_ref_wu': Q3_REF.get(c),
                    'pareto_first_q4': alive and cf4 < ML_FROZEN,
                    'pareto_ref_q4': alive and cr4 < ML_FROZEN,
                    'first_per_block_q4': BLOCK_WU // cf4, 'ref_per_block_q4': BLOCK_WU // cr4})

    s = Solver()
    nF, nM, nS = Real('n_FA'), Real('n_ML'), Real('n_SLH')
    s.add(nF >= 0, nM >= 0, nS >= 0)
    w = [FA_FROZEN * nF, ML_FROZEN * nM, SLH_FROZEN * nS]
    cw = [FA_FROZEN * nF, rv(FA_FROZEN * r_ml) * nM, rv(FA_FROZEN * r_slh) * nS]
    for i, (c, row) in enumerate(rows.items()):
        if row['status'] == 'REJECT_NONCANONICAL':
            continue
        n = Real('n_%d' % i)
        s.add(n >= 0)
        w.append(row['charge_ref_q4_wu'] * n)
        cw.append(rv(FA_FROZEN * radv[c]) * n)
    s.add(Sum(w) <= BLOCK_WU, Sum(cw) > BLOCK_WU)
    z_joint = str(s.check())
    check('z3_joint_adversarial_mix_le_all_falcon_unsat', z_joint == 'unsat')
    z_ctrl, ctrl_alg = 'n/a', None
    for c, row in rows.items():
        if row['cpu_binds_ref'] and row['status'] != 'REJECT_NONCANONICAL':
            ctrl_alg = c
            n = Real('n_ctrl')
            s2 = Solver()
            s2.add(n >= 0, (row['charge_ref_q4_wu'] - 1) * n <= BLOCK_WU, rv(FA_FROZEN * radv[c]) * n > BLOCK_WU)
            z_ctrl = str(s2.check())
            check('z3_control_one_less_sat', z_ctrl == 'sat')
            break

    for row in rows.values():
        row.pop('_tau', None)
    pf = sorted([r for r in rows.values() if r['pareto_first_q4']], key=lambda r: (r['charge_first_q4_wu'], r['alg']))
    pr = sorted([r for r in rows.values() if r['pareto_ref_q4']], key=lambda r: (r['charge_ref_q4_wu'], r['alg']))
    lost_first = sorted(c for c in Q3_FIRST if c in rows and not rows[c]['pareto_first_q4'])
    lost_ref = sorted(c for c in Q3_REF if c in rows and not rows[c]['pareto_ref_q4'])
    counts = {}
    for r in rows.values():
        counts[r['status']] = counts.get(r['status'], 0) + 1
    tmax = max(rows.values(), key=lambda r: r['tau']) if rows else None
    pmax = max(rows.values(), key=lambda r: r['grind_persist_top8']) if rows else None
    rules = [
        'Q4.1 Consensus checks fixed len(sig) and len(pk) before verify; any accepted same-length bit flip or variable length = REJECT_NONCANONICAL; library acceptance of length changes = LENGTH_RULE_REQUIRED (closed by Q4.1).',
        'Q4.2 C_cpu = ceil(1471 * r_hi * tau), tau = max(1, panel max/mean over 64 items, re-timed slowest-8-of-128 max/fresh mean).',
        'Q4.3 C_first = max(sig+pk witness, C_cpu), C_ref = max(sig witness, C_cpu); Z3 joint FA/ML/SLH/candidates at adversarial work <= all-Falcon work.',
        'Q4.4 Enables nothing; needs frozen external parameter spec + Red-Team security receipt; 0 consensus bytes now; S1/Q1-Q4 pricing series closed at 5 of 6.']
    verdict = 'SIT0002_Q4_CANONICAL_TAIL_PRICED_FROZEN' if not fails else 'SIT0002_Q4_FAIL'
    report = {
        'spec': 'SIT-BIP-0002 R6.5-Q4', 'rules': rules, 'pinned_cpu': core,
        'controls': controls, 'falcon_tau_panel_informational': f(fa_tau),
        'ml_over_fa_max': f(r_ml), 'slh_over_fa_max': f(r_slh),
        'status_counts': counts, 'skipped': skipped,
        'table': sorted(rows.values(), key=lambda r: (r['charge_ref_q4_wu'], r['alg'])),
        'pareto_first_q4': [(r['alg'], r['charge_first_q4_wu'], r['tau'], r['status']) for r in pf],
        'pareto_ref_q4': [(r['alg'], r['charge_ref_q4_wu'], r['tau'], r['status']) for r in pr],
        'lost_vs_q3': {'first': lost_first, 'ref': lost_ref},
        'z3': {'joint_adversarial_mix_le_all_falcon': z_joint, 'control_one_less': z_ctrl,
               'control_alg': ctrl_alg, 'version': get_version_string()},
        'checks_passed': len(checks) - len(fails), 'checks_total': len(checks), 'failures': fails,
        'verdict': verdict,
        'scope': 'liboqs via Python on one pinned host core. Per-item timings include equal Python call overhead, which biases tau toward 1; grind covers signature choice under one key and key choice across 8 keys, not adaptive key search. Malleability is library-level single-bit and length mutation, not a SUF-CMA proof. 0 consensus bytes; frozen v1.2 table unchanged. No Core acceptance test.',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if fails:
        print('FAIL: SIT-BIP-0002 R6.5-Q4 | ' + ' ; '.join(fails[:12]))
        sys.exit(1)
    bf = pf[0] if pf else None
    br = pr[0] if pr else None
    print('PASS: SIT-BIP-0002 R6.5-Q4 | %s | %d candidates: canonical %d, length-rule %d, rejected %d | tau max %.4f (%s) | grind persist max %.4f (%s) | first-use <3907: %d%s | reuse <3907: %d%s | lost vs Q3 first %s ref %s | z3 joint %s control %s' % (
        verdict, len(rows), counts.get('CANONICAL', 0), counts.get('LENGTH_RULE_REQUIRED', 0), counts.get('REJECT_NONCANONICAL', 0),
        tmax['tau'] if tmax else 0, tmax['alg'] if tmax else '-', pmax['grind_persist_top8'] if pmax else 0, pmax['alg'] if pmax else '-',
        len(pf), (' (best %s %d WU)' % (bf['alg'], bf['charge_first_q4_wu'])) if bf else '',
        len(pr), (' (best %s %d WU)' % (br['alg'], br['charge_ref_q4_wu'])) if br else '',
        lost_first, lost_ref, z_joint, z_ctrl))


if __name__ == '__main__':
    main()

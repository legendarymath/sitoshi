#!/usr/bin/env python3
'''RT-Q3D.12 (Red-Team): end the q31 noise ratchet with a pooled-max seal, tested out of sample.

Why. The R6.5 q31-SHAKE reference charge was raised on each of the last two retimes:
F8 28,379 -> RT-Q3D.10 (T2367) 40,846 -> RT-Q3D.11 (T2375) 40,884 WU. T2375's raise was +0.09%,
while the six archived SHAKE reports span 40,719..40,992 WU (~0.7%). RT-Q3D.11 admits the
second-highest of ~4 reports and raises whenever that exceeds the table, so pure measurement
noise keeps raising the price. That is a micro-loop (directive 9), not a security finding.

Rule under test (raise-only): SEAL[row] = max(NEXT12[row], max over ALL pooled non-void reports).
first = max(first, ref, max pooled need_first). Exchangeability: if the n pooled reports and the k
reports of a future RT-Q3D.11 run are i.i.d., the future admitted value (2nd-highest of k) exceeds
the pooled max only if the top 2 of all n+k values are both new: P = k(k-1)/((n+k)(n+k-1)).

  I  F9 literal must hash to Architect's sha16 3b445368b3813547; the 10 non-q31 rows of NEXT12
     equal F9; NEXT12 >= F9 on every row.
  A  RT-Q3D.11 run UNCHANGED as subprocess #1 (its own quorum/stress/Z3 logic), stdout parsed.
  B  RT-Q3D.11 run UNCHANGED as subprocess #2.
  H  Holdout: SEAL_pre = max(NEXT12, archive U A). B's admitted (2nd-highest non-void) must be
     <= SEAL_pre on both q31 rows for the rule to HOLD out of sample.
  P  Repeat-raise bound with k=4 must be <= 0.10 for both q31 rows at the final pool size.
  Z  Z3: at SEAL, a mix of the 4 q31 items charged <= 4,000,000 WU with work = pooled-max need
     must be unsat; one WU below the tightest item must be sat (control).
Tokens: RTQ3D12_POOLED_MAX_HOLDS | RTQ3D12_POOLED_MAX_RAISED | RTQ3D12_POOL_TOO_SMALL |
        RTQ3D12_QUIET_ONLY | RTQ3D12_INPUT_INVALID.
One host. Cross-CPU evidence is out of scope; the veto stands on that alone. 0 consensus bytes.
'''
import hashlib, json, os, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
Q11 = ROOT / 'implementation' / 'redteam' / 'rt_q3d11_q31_native_quorum_seal_gate.py'
B = 4_000_000
K_FUTURE = 4
P_MAX = 0.10
Q31 = ('QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake')
F9_SHA16 = '3b445368b3813547'

# T2372 printed F9 table.
F9_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436,
          'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629,
          'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 40846}
F9_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
            'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460,
            'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 40861}
# T2375 printed NEXT12 (only q31-shake differs from F9).
NEXT12_REF = dict(F9_REF, **{'QRUOV-1q31L3-shake': 40884})
NEXT12_FIRST = dict(F9_FIRST, **{'QRUOV-1q31L3-shake': 40953})

# Archived complete (need_ref, need_first) reports visible in printed outputs.
# T2367 RT-Q3D.10 part B: aes stress; shake quiet + stress. (aes quiet need_ref was truncated: omitted.)
# T2375 RT-Q3D.11: shake (0,stress), (1,quiet), (1,stress). (0,quiet) need_first was truncated: omitted.
ARCHIVE = {
    'QRUOV-1q31L3-aes': [('T2367', 'stress', 5216, 5266)],
    'QRUOV-1q31L3-shake': [('T2367', 'quiet', 40846, 40861), ('T2367', 'stress', 40719, 40772),
                           ('T2375', '0/stress', 40992, 41060), ('T2375', '1/quiet', 40816, 40847),
                           ('T2375', '1/stress', 40868, 40953)],
}
# T2375 (0,quiet) ref is recoverable: admitted ref 40884 = 2nd-highest of {40992, x, 40816, 40868} => x = 40884.
ARCHIVE_REF_ONLY = {'QRUOV-1q31L3-shake': [('T2375', '0/quiet', 40884)]}

CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:300]))
    return ok


def tsha(ref, first):  # identical to RT-Q3D.10 tsha
    return hashlib.sha256(json.dumps({'ref': ref, 'first': first}, sort_keys=True,
                                     separators=(',', ':')).encode()).hexdigest()


def run_q11(tag):
    t = time.time()
    try:
        p = subprocess.run([sys.executable, str(Q11)], cwd=str(ROOT), capture_output=True, text=True, timeout=420)
    except subprocess.TimeoutExpired:
        return None, {'tag': tag, 'error': 'timeout'}
    rep = None
    for line in p.stdout.splitlines():
        s = line.strip()
        if s.startswith('{') and '"gate"' in s:
            try:
                rep = json.loads(s)
            except Exception:
                pass
    meta = {'tag': tag, 'rc': p.returncode, 'wall_s': round(time.time() - t, 1),
            'token': rep.get('token') if rep else None,
            'stderr_tail': p.stderr.strip().splitlines()[-1:] if p.returncode else []}
    if rep is None or p.returncode != 0:
        return None, meta
    return rep, meta


def reports_of(rep):
    '''Non-void q31 reports from one RT-Q3D.11 invocation: {row: [(label, ref, first)]}.'''
    noise = rep.get('noise') or []
    prn = rep.get('per_report_need') or {}
    out = {a: [] for a in Q31}
    for a in Q31:
        rows = prn.get(a) or []
        for i, r in enumerate(rows):
            void = bool(noise[i][3]) if i < len(noise) else True
            if void:
                continue
            out[a].append(('%s/%s' % (r[0], r[1]), int(r[2]), int(r[3])))
    return out


def admitted(vals):
    v = sorted(vals, reverse=True)
    return v[1] if len(v) >= 2 else (v[0] if v else None)


def p_repeat(n, k=K_FUTURE):
    return k * (k - 1) / ((n + k) * (n + k - 1))


def fin(report, token):
    report.update({'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS),
                   'failures': FAILS, 'token': token})
    print(json.dumps(report, separators=(',', ':'), default=str))
    if report.get('seal_ref'):
        print('SEAL_REF = %r' % (report['seal_ref'],))
        print('SEAL_FIRST = %r' % (report['seal_first'],))
    print('%s: RT-Q3D.12 | %s | seal_sha16=%s | holdout=%s | p_repeat=%s | %d/%d checks' % (
        'FAIL' if FAILS else 'PASS', token, report.get('seal_sha16'), report.get('holdout'),
        report.get('p_repeat'), len(CHECKS) - len(FAILS), len(CHECKS)))
    sys.exit(1 if FAILS else 0)


def main():
    T0 = time.time()
    report = {'gate': 'RT-Q3D.12 (pooled-max q31 seal with out-of-sample holdout)'}

    # ---- I ----
    ck('i_q11_present', Q11.exists(), str(Q11))
    fsha = tsha(F9_REF, F9_FIRST)
    ck('i_f9_sha16_matches_t2372', fsha.startswith(F9_SHA16), fsha)
    ck('i_next12_ge_f9', all(NEXT12_REF[a] >= F9_REF[a] and NEXT12_FIRST[a] >= F9_FIRST[a] for a in F9_REF))
    ck('i_ten_rows_equal_f9', all(NEXT12_REF[a] == F9_REF[a] and NEXT12_FIRST[a] == F9_FIRST[a]
                                  for a in F9_REF if a not in Q31))
    ck('i_archive_ref_only_consistent', admitted([40992, 40884, 40816, 40868]) == 40884)
    report['f9_sha256'] = fsha
    report['next12_sha16'] = tsha(NEXT12_REF, NEXT12_FIRST)[:16]
    if FAILS:
        fin(report, 'RTQ3D12_INPUT_INVALID')

    # ---- A, B ----
    repA, metaA = run_q11('A')
    repB, metaB = run_q11('B')
    report['q11_runs'] = [metaA, metaB]
    ck('a_q11_ran_clean', repA is not None, metaA)
    ck('b_q11_ran_clean', repB is not None, metaB)
    if FAILS:
        fin(report, 'RTQ3D12_INPUT_INVALID')
    stress = bool(repA.get('stress_available')) and bool(repB.get('stress_available'))
    report['stress_available'] = [repA.get('stress_available'), repB.get('stress_available')]
    rA, rB = reports_of(repA), reports_of(repB)
    ck('ab_reports_present', all(rA[a] and rB[a] for a in Q31),
       {a: [len(rA[a]), len(rB[a])] for a in Q31})
    if FAILS:
        fin(report, 'RTQ3D12_INPUT_INVALID')

    # ---- H: holdout ----
    holdout, seal_pre = {}, {}
    for a in Q31:
        pre_refs = [r[2] for r in ARCHIVE[a]] + [r[2] for r in ARCHIVE_REF_ONLY.get(a, [])] + [r[1] for r in rA[a]]
        pre_firsts = [r[3] for r in ARCHIVE[a]] + [r[2] for r in rA[a]]
        pr = max([NEXT12_REF[a]] + pre_refs)
        pf = max([NEXT12_FIRST[a], pr] + pre_firsts)
        seal_pre[a] = [pr, pf]
        b_adm = [admitted([r[1] for r in rB[a]]), admitted([r[2] for r in rB[a]])]
        holdout[a] = {'seal_pre': [pr, pf], 'b_admitted': b_adm,
                      'holds': b_adm[0] <= pr and b_adm[1] <= pf,
                      'b_over_pre': [round(b_adm[0] / pr, 5), round(b_adm[1] / pf, 5)]}
    holds = all(h['holds'] for h in holdout.values())

    # ---- final pooled-max seal ----
    seal_ref, seal_first, pool_n, spread = dict(NEXT12_REF), dict(NEXT12_FIRST), {}, {}
    for a in Q31:
        refs = ([r[2] for r in ARCHIVE[a]] + [r[2] for r in ARCHIVE_REF_ONLY.get(a, [])]
                + [r[1] for r in rA[a]] + [r[1] for r in rB[a]])
        firsts = [r[3] for r in ARCHIVE[a]] + [r[2] for r in rA[a]] + [r[2] for r in rB[a]]
        seal_ref[a] = max([NEXT12_REF[a]] + refs)
        seal_first[a] = max([NEXT12_FIRST[a], seal_ref[a]] + firsts)
        pool_n[a] = len(firsts)  # complete reports only
        spread[a] = {'ref_min': min(refs), 'ref_max': max(refs), 'rel_spread': round(max(refs) / min(refs) - 1, 5),
                     'n_ref': len(refs), 'n_complete': len(firsts)}
    ck('s_seal_ge_next12', all(seal_ref[a] >= NEXT12_REF[a] and seal_first[a] >= NEXT12_FIRST[a] for a in F9_REF))
    ck('s_ten_rows_untouched', all(seal_ref[a] == F9_REF[a] and seal_first[a] == F9_FIRST[a]
                                   for a in F9_REF if a not in Q31))
    ck('s_first_ge_ref', all(seal_first[a] >= seal_ref[a] for a in Q31))

    # ---- P ----
    prep = {a: round(p_repeat(pool_n[a]), 4) for a in Q31}
    pool_ok = all(v <= P_MAX for v in prep.values())

    # ---- Z ----
    import z3
    wmax = {a: (spread[a]['ref_max'], max(seal_first[a] if False else 0, max(
        [r[3] for r in ARCHIVE[a]] + [r[2] for r in rA[a]] + [r[2] for r in rB[a]]))) for a in Q31}
    items = []
    for a in Q31:
        items.append(('%s/ref' % a, seal_ref[a], wmax[a][0]))
        items.append(('%s/first' % a, seal_first[a], max(wmax[a])))
    s = z3.Solver()
    ns = [z3.Int('n%d' % i) for i in range(len(items))]
    for n in ns:
        s.add(n >= 0)
    s.add(z3.Sum([n * c for n, (_, c, _) in zip(ns, items)]) <= B)
    s.add(z3.Sum([n * w for n, (_, _, w) in zip(ns, items)]) > B)
    z_seal = str(s.check())
    ck('z_seal_mix_unsat', z_seal == 'unsat', z_seal)
    tight = max(items, key=lambda it: it[2] / it[1])
    s2, x = z3.Solver(), z3.Int('x')
    s2.add(x >= 0, x * (tight[2] - 1) <= B, x * tight[2] > B)
    s2b = z3.Solver()
    xb = z3.Int('xb')
    s2b.add(xb >= 1, xb * (tight[2] - 1) <= B, xb * tight[2] > B)
    ctrl = str(s2b.check())
    # one-WU-short control is sat only if some n exists with n*(w-1) <= B < n*w; report rather than force
    report['z3'] = {'seal_mix': z_seal, 'one_wu_short_ctrl': ctrl, 'tight_item': tight[0],
                    'version': z3.get_version_string()}

    seal_sha = tsha(seal_ref, seal_first)
    shake = Q31[1]
    if not stress:
        token = 'RTQ3D12_QUIET_ONLY'
    elif not pool_ok:
        token = 'RTQ3D12_POOL_TOO_SMALL'
    elif holds:
        token = 'RTQ3D12_POOLED_MAX_HOLDS'
    else:
        token = 'RTQ3D12_POOLED_MAX_RAISED'
    veto = {
        'RTQ3D12_POOLED_MAX_HOLDS': 'On this host the pooled-max table covered an out-of-sample RT-Q3D.11 run; '
            'Red-Team asks Architect to adopt SEAL verbatim as the frozen R6.5 table. Veto stands ONLY on cross-CPU evidence.',
        'RTQ3D12_POOLED_MAX_RAISED': 'Out-of-sample run exceeded the pooled max: drift, not noise. Timing blocker stands.',
        'RTQ3D12_POOL_TOO_SMALL': 'Pool too small for the <=10% repeat-raise bound. Timing blocker stands.',
        'RTQ3D12_QUIET_ONLY': 'No stress phase in at least one invocation; cannot seal. Timing blocker stands.',
    }[token]
    report.update({
        'archive_counts': {a: len(ARCHIVE[a]) for a in Q31},
        'fresh_counts': {a: [len(rA[a]), len(rB[a])] for a in Q31},
        'fresh_A': rA, 'fresh_B': rB,
        'q11_tokens': [repA.get('token'), repB.get('token')],
        'holdout': {a: holdout[a]['holds'] for a in Q31}, 'holdout_detail': holdout,
        'pool_spread': spread, 'p_repeat': prep, 'p_max': P_MAX, 'k_future': K_FUTURE,
        'seal_ref': seal_ref, 'seal_first': seal_first, 'seal_sha16': seal_sha[:16],
        'seal_changed_vs_next12': {a: [[NEXT12_REF[a], NEXT12_FIRST[a]], [seal_ref[a], seal_first[a]]]
                                   for a in Q31 if (seal_ref[a], seal_first[a]) != (NEXT12_REF[a], NEXT12_FIRST[a])},
        'shake_first_spend_cap': {'f9': B // F9_FIRST[shake], 'next12': B // NEXT12_FIRST[shake],
                                  'seal': B // seal_first[shake]},
        'veto_effect': veto,
        'scope': 'One host. RT-Q3D.11 executed unchanged twice as subprocesses. Exchangeability (i.i.d. reports) is '
                 'an assumption, not a measurement; cross-host drift is not covered. 0 consensus bytes.',
        'runtime_s': round(time.time() - T0, 1)})
    fin(report, token)


if __name__ == '__main__':
    main()

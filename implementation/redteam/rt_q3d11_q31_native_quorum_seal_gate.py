#!/usr/bin/env python3
'''RT-Q3D.11 (Red-Team): seal the q31 rows of the RT-Q3D.10 NEXT table with R1's quorum rule fed by
NATIVE reports, and show that R1's F7-fed q31 prices break the block budget.

Why. RT-Q3D.10 (T2367) closed 2/2 RT-Q3D.5 runs on the 10 E2-priced rows with no open gate and printed
the raise-only NEXT table (sha16 3b445368b3813547): q31-aes ref 3,805->5,216, q31-shake 28,379->
40,846/40,861 WU. In parallel, Architect's R1 (T2364) admitted q31 at 3,839/28,500 WU using three F7
reports, which measure cost relative to the QRUOV-q127 anchor. Both cannot be right. If the native numbers
hold, R1's quorum rule is fine and its input harness is the problem.

  C  NEXT rebuilt from F8 (via RT-Q3D.10's literals) + T2367's changed rows; sha16 must match;
     NEXT >= F8 on every row; the 10 non-q31 rows equal F8; R1 >= F8 (raise-only sanity).
  B  RT-Q3D.10's part_b reused UNCHANGED (same RT-Q3D.3 harness, tau = max E2 tau, 1 quiet + 1
     shared-L3 stress phase), only with its module tables pointed at NEXT and its row tuple extended
     with QRUOV-q127 as an anchor diagnostic. Up to 2 runs give up to 4 phase reports.
  R  R1's aggregator on native reports: dedup, >= 3 distinct non-void reports, admitted = 2nd-highest.
     Seal iff admitted need_ref/need_first <= NEXT for both q31 rows.
  Z  Z3 over the 4 q31 charged items: (i) at NEXT with admitted work must be unsat; (ii) at R1 and F8
     prices with MIN observed work (most charitable to R1) is expected sat; the exact single-row
     counterexample (n = floor(B/charge)) is printed with its work/budget ratio.
  S  F7 shape gap: native need_q31/need_q127 vs F7 implied need_q31/3,424.
Tokens: RTQ3D11_NEXT_SEALED | RTQ3D11_RAISE_REQUIRED | RTQ3D11_QUORUM_SHORT | RTQ3D11_QUIET_ONLY_NO_RAISE.
Exit 0 iff the harness is valid. q127 is diagnostic only (max E2 tau is conservative for it).
One host; 0 consensus bytes.

Harness fix (after VERIFY_FAILED 'not enough cores for stressors', cpus=1). RT-Q3D.7 choose_cores()
calls sys.exit when the host has no free core for its 2 stressors; SystemExit is not an Exception, so
the gate died before any timing. Also RT-Q3D.3 pin() narrows process affinity to one core and never
restores it, so a second part_b run would hit the same exit on any host. Now: the starting affinity is
restored before every run; stressor placement is probed first with RT-Q3D.7's own rule (its stdout
captured, SystemExit caught). If placement works, RT-Q3D.10 part_b runs unchanged. If not,
part_b_local (a line-for-line copy of part_b with the phase list as a parameter) runs two QUIET phases
per run: same report count, nothing is labelled stress. Quorum, raise rule and Z3 are unchanged. A host
without a stress phase may print RAISE_REQUIRED or QUORUM_SHORT but never NEXT_SEALED; it prints
RTQ3D11_QUIET_ONLY_NO_RAISE instead and the veto stands until a >= 3-core host seals.
'''
import contextlib, hashlib, importlib.util, io, json, os, random, statistics, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RT = ROOT / 'implementation' / 'redteam'
Q10 = RT / 'rt_q3d10_f8_twelve_row_forward_timing_gate.py'
Q3 = RT / 'rt_q3d3_e2_adjudication_gate.py'
Q7 = RT / 'rt_q3d7_memory_pressure_covering_table_gate.py'
B = 4_000_000
RUNS = 2
GUARD_S = 110
Q127 = 'QRUOV-1q127L3-aes'
Q31 = ('QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake')
ROWS = (Q127,) + Q31
NEXT_SHA16 = '3b445368b3813547'
QUIET_ONLY_PHASES = ('quiet', 'quiet2')
# T2367 changed rows (RT-Q3D.10 NEXT_REF / NEXT_FIRST).
T2367_CHANGED = {'QRUOV-1q31L3-aes': (5216, 23802), 'QRUOV-1q31L3-shake': (40846, 40861)}
# T2364 printed R1_REF (only q31 rows differ from F8).
R1_Q31_REF = {'QRUOV-1q31L3-aes': 3839, 'QRUOV-1q31L3-shake': 28500}

CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def fl(x, n=4):
    return round(float(x), n) if x is not None else None


def restore_affinity(aff0):
    try:
        os.sched_setaffinity(0, aff0)
    except Exception:
        pass


def stress_probe(q7):
    '''RT-Q3D.7 placement rule, non-fatal: True iff q7.choose_cores() finds STRESS_PROCS cores.'''
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            core, s_cores, _sib, l3n, src = q7.choose_cores()
        return True, {'core': core, 'stress_cores': s_cores, 'l3_cpus': l3n, 'src': src}
    except SystemExit:
        tail = buf.getvalue().strip().splitlines()
        return False, {'cpus': len(os.sched_getaffinity(0)), 'q7_said': tail[-1] if tail else None}


def part_b_local(q3, q10, phase_names):
    '''Line-for-line copy of RT-Q3D.10 part_b with the phase list as a parameter. Used only when RT-Q3D.7
    cannot place stressors on this host; every phase here is quiet (no stressor is started).'''
    kc = q3.ast_consts(q3.E2, {'TAU_Q5', 'E1_K'})
    if set(kc) != {'TAU_Q5', 'E1_K'}:
        raise RuntimeError('E2 TAU_Q5/E1_K unreadable')
    tau = max(Fr(str(v)) for v in kc['TAU_Q5'].values())
    lf = max(1 + q3.LOAD_COEF * (Fr(str(v)) - 1) for v in kc['E1_K'].values())
    pinned = q3.pin()
    lib = q3.build_lib(tempfile.mkdtemp(prefix='rtq3d11_'))
    FA, FA_W, N_FA, R_CAP = q3.FA, q3.FA_W, q3.N_FA, q3.R_CAP
    F_FIRST, F_REF, ROWS_T = q10.F8_FIRST, q10.F8_REF, q10.Q31
    handles = []

    def handle(a):
        h = lib.sig_new(a.encode())
        if not h:
            raise RuntimeError('OQS_SIG_new failed ' + a)
        handles.append(h)
        return h
    hf = handle(FA)
    Pfa, Pfa2 = q3.Pool(FA, q3.NK, q3.PER, 1), q3.Pool(FA, q3.NK, q3.PER, 2)
    base = q3.Block(Pfa, hf, 'spread', 'perinput', N_FA, N_FA, lambda i: i, N_FA * FA_W, 10)
    ctrl = q3.Block(Pfa2, hf, 'spread', 'perinput', N_FA, N_FA, lambda i: i, N_FA * FA_W, 14)
    cb, pools = {}, []
    for idx, a in enumerate(ROWS_T):
        cf, cr = F_FIRST[a], F_REF[a]
        P = q3.Pool(a, q3.NK, q3.PER, 900 + idx)
        pools.append(P)
        h, seed, bl = handle(a), 91000 + 2000 * idx, []
        N = B // cf
        if N >= 1:
            bl.append(q3.Block(P, h, 'spread', 'perinput', N, N, lambda i: i, N * cf, seed))
        nr = (B - cf) // cr
        bl.append(q3.Block(P, h, 'dense', 'perinput', 1, 1 + nr, lambda i: 0, cf + nr * cr, seed + 1))
        m_max = min(B // (cf + cr), 1024)
        for m in sorted({m for m in (16, 64, 256) if m < m_max} | ({m_max} if m_max >= 2 else set())):
            nr = (B - m * cf) // cr
            if nr < m:
                continue
            bl.append(q3.Block(P, h, 'rr%d' % m, 'perinput', m, m + nr, lambda i, m=m: i % m,
                               m * cf + nr * cr, seed + 2 + m))
        for b in bl:
            if b.charged > B:
                raise RuntimeError('q31 block over weight %s/%s' % (a, b.shape))
        cb[a] = bl
    blocks = [base, ctrl] + [b for a in ROWS_T for b in cb[a]]
    for b in blocks:
        b.run(lib)
    phases = {}
    for pi, ph in enumerate(phase_names):
        for b in blocks:
            b.t = []
        for rd in range(q3.ROUNDS):
            order = list(blocks)
            random.Random(31000 + 100 * pi + rd).shuffle(order)
            for b in order:
                b.t.append(b.run(lib))
        noise = max(abs(Fr(x, y) - 1) for x, y in zip(ctrl.t, base.t))
        cap_tol, tol = R_CAP * (1 + noise), max(Fr(2, 100), noise)
        rows = {}
        for a in ROWS_T:
            cf, cr = F_FIRST[a], F_REF[a]
            rho_d, rho_rr, rho_sp, shp, g1_ref, g1_first = None, Fr(0), None, [], 0, 0
            for b in cb[a]:
                Rb = statistics.median([Fr(t, s) for t, s in zip(b.t, base.t)])
                rb = statistics.median([Fr(t, b.n) / Fr(s, N_FA) for t, s in zip(b.t, base.t)])
                ra = Rb * tau
                if ra > cap_tol:
                    f = ra / cap_tol
                    if b.shape == 'spread':
                        g1_first = max(g1_first, ceil_fr(cf * f))
                    else:
                        g1_ref = max(g1_ref, ceil_fr(cr * f))
                if b.shape == 'spread':
                    rho_sp = rb
                elif b.shape == 'dense':
                    rho_d = rb
                else:
                    rho_rr = max(rho_rr, rb)
                shp.append([b.shape, b.n, round(float(ra), 4)])
            rho_ref = max(rho_d or Fr(0), rho_rr)
            rho_sp = rho_sp if rho_sp is not None else rho_ref
            ms_ref = B * tau * rho_ref / N_FA / R_CAP
            ms_first = B * tau * rho_sp / N_FA / R_CAP
            fix_ref = ceil_fr(FA_W * tau * rho_ref * lf)
            fix_first = ceil_fr(FA_W * tau * rho_sp * lf)
            need_ref = max(ceil_fr(q10.MARGIN * (ms_ref + q10.ULP)), ceil_fr(Fr(fix_ref) / (1 + tol)), g1_ref)
            need_first = max(ceil_fr(q10.MARGIN * (ms_first + q10.ULP)), ceil_fr(Fr(fix_first) / (1 + tol)), g1_first)
            rows[a] = {'ms_ref': ms_ref, 'ms_first': ms_first, 'need_ref': need_ref, 'need_first': need_first,
                       'ref_headroom': round(float(Fr(cr) / ms_ref), 4) if ms_ref else None,
                       'first_headroom': round(float(Fr(cf) / ms_first), 4) if ms_first else None,
                       'fix_rule': [fix_ref, fix_first], 'g1_raise': [g1_ref, g1_first], 'shapes_R_adv': shp}
        phases[ph] = {'noise': noise, 'void': noise > q10.NOISE_MAX, 'cap_tol': cap_tol, 'fix_tol': tol,
                      'stress_bw': None, 'rows': rows}
    for h in handles:
        lib.sig_free(h)
    return {'tau': tau, 'lf': lf, 'core': pinned, 'stress_cores': [], 'stress_src': 'unavailable',
            'phases': phases}


def items_for(ref, first, wr, wf):
    out = []
    for a in Q31:
        out.append(('%s/ref' % a, ref[a], Fr(wr[a])))
        out.append(('%s/first' % a, first[a], Fr(max(wf[a], wr[a]))))
    return out


def z3_mix(z3, items):
    s = z3.Solver()
    ns = [z3.Int('n%d' % k) for k in range(len(items))]
    for n in ns:
        s.add(n >= 0)
    s.add(z3.Sum([n * c for n, (_, c, _) in zip(ns, items)]) <= B)
    s.add(z3.Sum([z3.ToReal(n) * z3.RealVal('%d/%d' % (w.numerator, w.denominator))
                  for n, (_, _, w) in zip(ns, items)]) > B)
    return str(s.check())


def single_row_witness(items):
    best = None
    for name, c, w in items:
        n = B // c
        if n < 1:
            continue
        r = n * w / B
        if best is None or r > best['work_over_budget_fr']:
            best = {'item': name, 'n': n, 'charge_each': c, 'charged_total': n * c,
                    'work_total_wu': fl(n * w, 1), 'work_over_budget_fr': r}
    if best:
        best['work_over_budget'] = fl(best.pop('work_over_budget_fr'))
    return best


def fin(report, token, nref, nfirst):
    report.update({'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS),
                   'failures': FAILS, 'token': token})
    print(json.dumps(report, separators=(',', ':'), default=str))
    print('NEXT12_REF = %r' % (nref,))
    print('NEXT12_FIRST = %r' % (nfirst,))
    print('%s: RT-Q3D.11 | %s | stress=%s | reports=%s | admitted=%s | r1_attack=%s | %d/%d checks' % (
        'FAIL' if FAILS else 'PASS', token, report.get('stress_available'), report.get('reports_valid_distinct'),
        report.get('admitted_q31'), report.get('r1_attack_witness'), len(CHECKS) - len(FAILS), len(CHECKS)))
    sys.exit(1 if FAILS else 0)


def main():
    T0 = time.time()
    report = {'gate': 'RT-Q3D.11 (native-quorum seal of NEXT q31 rows + R1 underpricing attack)'}
    miss = [str(p) for p in (Q10, Q3, Q7) if not p.exists()]
    if not ck('sources_present', not miss, miss):
        fin(report, 'RTQ3D11_INPUT_INVALID', None, None)
    q10 = load(Q10, 'q10_for_q11')
    F8_REF, F8_FIRST = dict(q10.F8_REF), dict(q10.F8_FIRST)

    # ---- C ----
    NEXT_REF, NEXT_FIRST = dict(F8_REF), dict(F8_FIRST)
    for a, (r, f) in T2367_CHANGED.items():
        NEXT_REF[a], NEXT_FIRST[a] = r, f
    nsha = q10.tsha(NEXT_REF, NEXT_FIRST)
    ck('c_next_sha16_matches_t2367', nsha.startswith(NEXT_SHA16), nsha)
    ck('c_next_ge_f8', all(NEXT_REF[a] >= F8_REF[a] and NEXT_FIRST[a] >= F8_FIRST[a] for a in F8_REF))
    ck('c_ten_rows_unchanged', all(NEXT_REF[a] == F8_REF[a] and NEXT_FIRST[a] == F8_FIRST[a]
                                   for a in F8_REF if a not in Q31))
    R1_REF = dict(F8_REF, **R1_Q31_REF)
    R1_FIRST = {a: max(F8_FIRST[a], R1_REF[a]) for a in F8_REF}
    ck('c_r1_ge_f8', all(R1_REF[a] >= F8_REF[a] for a in F8_REF))
    report['next_sha256'] = nsha
    if FAILS:
        fin(report, 'RTQ3D11_INPUT_INVALID', None, None)

    # ---- B: RT-Q3D.10 part_b unchanged (or quiet-only copy if no stress cores), pointed at NEXT ----
    q3 = load(Q3, 'q3_for_q11')
    q7 = load(Q7, 'q7_for_q11')
    q10.F8_REF, q10.F8_FIRST, q10.Q31 = dict(NEXT_REF), dict(NEXT_FIRST), ROWS
    aff0 = set(os.sched_getaffinity(0))
    raw, run_s, errs, probes, modes = [], [], [], [], []
    for i in range(RUNS):
        if i > 0 and time.time() - T0 > GUARD_S:
            break
        restore_affinity(aff0)  # q3.pin() narrowed affinity in the previous run
        ok_stress, pinfo = stress_probe(q7)
        probes.append(pinfo)
        t = time.time()
        try:
            if ok_stress:
                pb = q10.part_b(q3, q7)
                modes.append('quiet+stress')
            else:
                pb = part_b_local(q3, q10, QUIET_ONLY_PHASES)
                modes.append('quiet_only')
        except Exception as e:
            errs.append('%s: %s' % (type(e).__name__, e))
            continue
        run_s.append(round(time.time() - t, 1))
        for ph, p in pb['phases'].items():
            if ph == 'stress':
                ck('b_run%d_stressors_alive' % i, all(x.get('alive_at_end') and x.get('gb_per_s') is not None
                                                     for x in (p['stress_bw'] or [{}])), p['stress_bw'])
            raw.append({'run': i, 'phase': ph, 'noise': p['noise'], 'void': p['void'], 'rows': p['rows'],
                        'tau': pb['tau']})
    restore_affinity(aff0)
    report['stress_probe'] = probes
    report['run_modes'] = modes
    ck('b_part_b_ran', bool(raw), errs)
    ck('b_rows_present', all(set(ROWS) <= set(r['rows']) for r in raw))
    if FAILS:
        fin(report, 'RTQ3D11_INPUT_INVALID', None, None)
    stress_valid = any(r['phase'] == 'stress' and not r['void'] for r in raw)
    report['stress_available'] = stress_valid

    seen, valid = set(), []
    for r in raw:
        if r['void']:
            continue
        key = hashlib.sha256(json.dumps({a: [str(r['rows'][a]['ms_ref']), str(r['rows'][a]['ms_first'])]
                                         for a in ROWS}, sort_keys=True).encode()).hexdigest()
        if key in seen:
            continue
        seen.add(key)
        valid.append(r)

    def admitted(a, k):
        v = sorted((r['rows'][a][k] for r in valid), reverse=True)
        return v[1] if len(v) >= 3 else None

    def extreme(a, k, fn):
        v = [r['rows'][a][k] for r in valid] or [r['rows'][a][k] for r in raw]
        return fn(v)

    adm = {a: {k: admitted(a, k) for k in ('need_ref', 'need_first', 'ms_ref', 'ms_first')} for a in ROWS}
    mx = {a: {k: extreme(a, k, max) for k in ('need_ref', 'need_first', 'ms_ref', 'ms_first')} for a in ROWS}
    mn = {a: {k: extreme(a, k, min) for k in ('ms_ref', 'ms_first')} for a in ROWS}
    quorum = len(valid) >= 3

    # ---- Z ----
    import z3
    z_next = None
    if quorum:
        z_next = z3_mix(z3, items_for(NEXT_REF, NEXT_FIRST, {a: adm[a]['ms_ref'] for a in Q31},
                                      {a: adm[a]['ms_first'] for a in Q31}))
    wr_min = {a: mn[a]['ms_ref'] for a in Q31}
    wf_min = {a: mn[a]['ms_first'] for a in Q31}
    it_r1 = items_for(R1_REF, R1_FIRST, wr_min, wf_min)
    it_f8 = items_for(F8_REF, F8_FIRST, wr_min, wf_min)
    z_r1, z_f8 = z3_mix(z3, it_r1), z3_mix(z3, it_f8)
    w_r1, w_f8 = single_row_witness(it_r1), single_row_witness(it_f8)
    # control: tightest NEXT item one WU below its work must be sat
    wsrc = {a: (adm[a]['ms_ref'] if quorum else mx[a]['ms_ref']) for a in Q31}
    tight = max(Q31, key=lambda a: Fr(wsrc[a]) / NEXT_REF[a])
    cc = ceil_fr(wsrc[tight]) - 1
    s2, x = z3.Solver(), z3.Real('x')
    w = Fr(wsrc[tight])
    s2.add(x >= 0, cc * x <= B, x * z3.RealVal('%d/%d' % (w.numerator, w.denominator)) > B)
    ck('z_one_wu_short_ctrl_sat', str(s2.check()) == 'sat')

    # ---- S: F7 shape gap ----
    shape = {}
    base_q127 = adm[Q127]['need_ref'] if quorum else mx[Q127]['need_ref']
    for a in Q31:
        nat = adm[a]['need_ref'] if quorum else mx[a]['need_ref']
        f7_need = F8_REF[a]  # F8 = ceil(F6 price / F7 cov): F7's implied 1.05*work
        shape[a] = {'native_need_ref': nat, 'f7_implied_need_ref': f7_need, 'r1_ref': R1_REF[a],
                    'native_over_r1': fl(Fr(nat) / R1_REF[a]),
                    'native_shape_vs_q127': fl(Fr(nat) / base_q127) if base_q127 else None,
                    'f7_shape_vs_q127': fl(Fr(f7_need) / F8_REF[Q127]),
                    'shape_gap': fl((Fr(nat) / base_q127) / (Fr(f7_need) / F8_REF[Q127])) if base_q127 else None}

    # ---- verdict ----
    need_raise = {}
    if quorum:
        for a in Q31:
            if adm[a]['need_ref'] > NEXT_REF[a] or adm[a]['need_first'] > NEXT_FIRST[a]:
                need_raise[a] = [max(NEXT_REF[a], adm[a]['need_ref']),
                                 max(NEXT_FIRST[a], adm[a]['need_first'], adm[a]['need_ref'])]
    n12r, n12f = dict(NEXT_REF), dict(NEXT_FIRST)
    for a, (r, f) in need_raise.items():
        n12r[a], n12f[a] = r, f
    if not quorum:
        token = 'RTQ3D11_QUORUM_SHORT'
    elif need_raise or z_next != 'unsat':
        token = 'RTQ3D11_RAISE_REQUIRED'
    elif not stress_valid:
        token = 'RTQ3D11_QUIET_ONLY_NO_RAISE'
    else:
        token = 'RTQ3D11_NEXT_SEALED'
    if token == 'RTQ3D11_NEXT_SEALED':
        veto = ('R6.5 timing blocker closes on this host for the 12-row table sha16 %s; R1 must take '
                'native-harness reports for q31 (F7 shape under-reads q31). Cross-CPU stays open.' % NEXT_SHA16)
    elif token == 'RTQ3D11_QUIET_ONLY_NO_RAISE':
        veto = ('Timing blocker stands: this host could not place RT-Q3D.7 shared-L3 stressors (%s), so no '
                'stress phase ran. Quiet-only quorum shows no raise over NEXT; sealing needs a rerun on a host '
                'with >= 3 usable cores.' % (probes[-1] if probes else None))
    else:
        veto = 'Timing blocker stands; NEXT12 is the raise-only next table.'
    shake = Q31[1]
    report.update({
        'runs': len(run_s), 'run_s': run_s, 'reports_total': len(raw),
        'reports_valid_distinct': len(valid), 'quorum': quorum,
        'noise': [[r['run'], r['phase'], fl(r['noise']), r['void']] for r in raw],
        'tau': fl(raw[0]['tau']),
        'admitted_q31': {a: [adm[a]['need_ref'], adm[a]['need_first']] for a in Q31},
        'admitted_q127_diag': [adm[Q127]['need_ref'], adm[Q127]['need_first']],
        'max_need': {a: [mx[a]['need_ref'], mx[a]['need_first']] for a in ROWS},
        'per_report_need': {a: [[r['run'], r['phase'], r['rows'][a]['need_ref'], r['rows'][a]['need_first']]
                                for r in raw] for a in ROWS},
        'z3': {'next_admitted_work': z_next, 'r1_min_work': z_r1, 'f8_min_work': z_f8,
               'version': z3.get_version_string()},
        'r1_attack_witness': w_r1, 'f8_attack_witness': w_f8,
        'f7_shape_gap': shape,
        'raise_over_next': need_raise,
        'shake_only_first_spend_cap': {'next': B // n12f[shake], 'r1': B // R1_FIRST[shake],
                                       'f8': B // F8_FIRST[shake], 't2354_mined': 123},
        'ten_row_evidence': 'RT-Q3D.10 (T2367): runs_closed 2/2, open_gates [], no change to the 10 E2-priced rows.',
        'veto_effect': veto,
        'scope': 'One host. RT-Q3D.10 part_b unchanged when stressors can be placed (tables pointed at NEXT, '
                 'q127 added as diagnostic); otherwise a parameterized copy runs quiet phases only and cannot '
                 'seal. Attack uses min observed work. 0 consensus bytes.',
        'runtime_s': round(time.time() - T0, 1)})
    fin(report, token, n12r, n12f)


if __name__ == '__main__':
    main()

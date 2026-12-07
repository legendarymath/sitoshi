#!/usr/bin/env python3
'''RT-Q3D.10 (Red-Team): forward-time Architect's F8 R6.5 table (all 12 rows) and explain open runs.

Why. RT-Q3D.9 (T2351) raised no row, yet only 1 of its 2 RT-Q3D.5 runs printed CLOSED; RT-Q3D.8 keeps
only the token, so the failing gate (G1 cap, G2 Z3, G3 fix rule, G5 noise) was never seen. F7 (T2356)
then showed OV-Is and both q31 rows drifting under F6, and F8 (T2360) ratcheted them up. F8 >= F6 on
every row, so timing F8 also answers the F6 question.

  C1 rebuild F8 from the F8 file's literals (F6_REF + F7_DRIFT_PRICE, first = max(byte floor, ref));
     it must equal the T2360 print, sha16 cd92249b744c3a65, F6 sha must match, sizes match liboqs.
  A  RT-Q3D.8 imported unchanged except: F5P/F5_SHA16 point at the 10 E2-priced F8 rows, and run_q5 is
     wrapped (same call, same return) to keep each RT-Q3D.5 report: gates, breaks, fix_over, noise.
     G3 fix-rule needs fold in as ceil(need/(1+tol)); G1 breaks fold in as price*R_adv/cap_tol.
  B  QRUOV-q31 aes/shake timed natively with RT-Q3D.3's harness (same Falcon baseline, spread/dense/rr
     shapes as RT-Q3D.5) at tau = max E2 TAU_Q5, lf = max E2 load factor; 1 quiet + 1 shared-L3 stress
     phase; a phase with Falcon control noise > 5% is void.
  Z  Z3: no integer mix of all 24 charged checks (12 ref + 12 first) within 4,000,000 WU exceeds
     4,000,000 at worst observed work under the next table (unsat); real-valued control sat.
Token RTQ3D10_F8_SEALED iff RT-Q3D.8 seals the 10 rows, Part B needs no raise and Z is unsat.
The next 12-row table always prints as the last lines. Exit 0 iff the harness is valid.
Raise-only (F8 rule R compatible); single host; 0 consensus bytes.
'''
import contextlib, hashlib, importlib.util, io, json, random, shutil, statistics, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RT = ROOT / 'implementation' / 'redteam'
D = ROOT / 'specs' / 'drafts'
Q8 = RT / 'rt_q3d8_f5_forward_timing_gate.py'
Q3 = RT / 'rt_q3d3_e2_adjudication_gate.py'
Q7 = RT / 'rt_q3d7_memory_pressure_covering_table_gate.py'
F5P = D / 'sit_bip_0002_r6_5_f5_merged_covering_literals.py'
F8P = D / 'sit_bip_0002_r6_5_f8_monotone_ratchet_freeze.py'
F6_SHA = 'f4dc88111a1dd5387478be698b11bc71360952cc202cf8d76807381eb1e0f2c1'
F8_SHA16 = 'cd92249b744c3a65'
Q31 = ('QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake')
PAIRS = (('OV-Ip-pkc', 'OV-Ip-pkc-skc'), ('OV-Is-pkc', 'OV-Is-pkc-skc'))
B = 4_000_000
MARGIN = Fr(105, 100)
NOISE_MAX = Fr(5, 100)
ULP = Fr(5, 100000)
CLOSED = 'RTQ3D5_E4_CLOSED'
# T2360 printed F8 table.
F8_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436,
          'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629,
          'QRUOV-1q31L3-aes': 3805, 'QRUOV-1q31L3-shake': 28379}
F8_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
            'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460,
            'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 28379}

CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def tsha(ref, first):
    return hashlib.sha256(json.dumps({'ref': ref, 'first': first}, sort_keys=True,
                                     separators=(',', ':')).encode()).hexdigest()


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def pair_up(tab):
    out = dict(tab)
    for a, b in PAIRS:
        if a in out and b in out:
            out[a] = out[b] = max(out[a], out[b])
    return out


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def parse_inner(text):
    lines = text.strip().splitlines()
    if not lines:
        return None, ''
    last, body = lines[-1], lines[:-1]
    for s in range(len(body)):
        if not body[s].startswith('{'):
            continue
        for e in range(len(body) - 1, s - 1, -1):
            if body[e].rstrip().endswith('}'):
                try:
                    return json.loads('\n'.join(body[s:e + 1])), last
                except Exception:
                    break
    return None, last


def fin(report, token, nref, nfirst):
    report.update({'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS),
                   'failures': FAILS, 'token': token})
    print(json.dumps(report, separators=(',', ':'), default=str))
    print('NEXT_REF = %r' % (nref,))
    print('NEXT_FIRST = %r' % (nfirst,))
    nsha = tsha(nref, nfirst) if nref and nfirst else 'none'
    print('%s: RT-Q3D.10 | %s | runs_closed=%s | open_gates=%s | changed=%s | next_sha16=%s | %d/%d checks' % (
        'FAIL' if FAILS else 'PASS', token, report.get('runs_closed'), report.get('open_gates'),
        report.get('changed_rows'), nsha[:16], len(CHECKS) - len(FAILS), len(CHECKS)))
    sys.exit(1 if FAILS else 0)


def part_b(q3, q7):
    kc = q3.ast_consts(q3.E2, {'TAU_Q5', 'E1_K'})
    if set(kc) != {'TAU_Q5', 'E1_K'}:
        raise RuntimeError('E2 TAU_Q5/E1_K unreadable')
    tau = max(Fr(str(v)) for v in kc['TAU_Q5'].values())
    lf = max(1 + q3.LOAD_COEF * (Fr(str(v)) - 1) for v in kc['E1_K'].values())
    core, s_cores, _sib, _l3n, src = q7.choose_cores()
    pinned = q3.pin()
    lib = q3.build_lib(tempfile.mkdtemp(prefix='rtq3d10_'))
    FA, FA_W, N_FA, R_CAP = q3.FA, q3.FA_W, q3.N_FA, q3.R_CAP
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
    for idx, a in enumerate(Q31):
        cf, cr = F8_FIRST[a], F8_REF[a]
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
    blocks = [base, ctrl] + [b for a in Q31 for b in cb[a]]
    for b in blocks:
        b.run(lib)
    phases = {}
    for pi, ph in enumerate(('quiet', 'stress')):
        procs, stmp, bw = None, None, None
        if ph == 'stress':
            stmp = tempfile.mkdtemp(prefix='rtq3d10_s_')
            procs = q7.start_stress(s_cores, stmp)
        try:
            for b in blocks:
                b.t = []
            for rd in range(q3.ROUNDS):
                order = list(blocks)
                random.Random(31000 + 100 * pi + rd).shuffle(order)
                for b in order:
                    b.t.append(b.run(lib))
        finally:
            if procs:
                bw = q7.stop_stress(procs)
            if stmp:
                shutil.rmtree(stmp, ignore_errors=True)
        noise = max(abs(Fr(x, y) - 1) for x, y in zip(ctrl.t, base.t))
        cap_tol, tol = R_CAP * (1 + noise), max(Fr(2, 100), noise)
        rows = {}
        for a in Q31:
            cf, cr = F8_FIRST[a], F8_REF[a]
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
            need_ref = max(ceil_fr(MARGIN * (ms_ref + ULP)), ceil_fr(Fr(fix_ref) / (1 + tol)), g1_ref)
            need_first = max(ceil_fr(MARGIN * (ms_first + ULP)), ceil_fr(Fr(fix_first) / (1 + tol)), g1_first)
            rows[a] = {'ms_ref': ms_ref, 'ms_first': ms_first, 'need_ref': need_ref, 'need_first': need_first,
                       'ref_headroom': round(float(Fr(cr) / ms_ref), 4) if ms_ref else None,
                       'first_headroom': round(float(Fr(cf) / ms_first), 4) if ms_first else None,
                       'fix_rule': [fix_ref, fix_first], 'g1_raise': [g1_ref, g1_first], 'shapes_R_adv': shp}
        phases[ph] = {'noise': noise, 'void': noise > NOISE_MAX, 'cap_tol': cap_tol, 'fix_tol': tol,
                      'stress_bw': bw, 'rows': rows}
    for h in handles:
        lib.sig_free(h)
    return {'tau': tau, 'lf': lf, 'core': pinned, 'stress_cores': s_cores, 'stress_src': src, 'phases': phases}


def main():
    T0 = time.time()
    report = {'gate': 'RT-Q3D.10 (12-row forward timing of SIT-BIP-0002 R6.5-F8 + open-gate attribution)'}
    miss = [str(p) for p in (Q8, Q3, Q7, F5P, F8P) if not p.exists()]
    if miss:
        ck('sources_present', False, miss)
        fin(report, 'RTQ3D10_INPUT_INVALID', None, None)
    q8 = load(Q8, 'q8_for_q10')
    report['source_sha256_16'] = {k: q8.sha16(v) for k, v in {'RTQ3D8': Q8, 'RTQ3D3': Q3, 'RTQ3D7': Q7,
                                                               'F5': F5P, 'F8': F8P}.items()}

    # ---- C1 ----
    f6r, f6f = q8.literal(F8P, 'F6_REF'), q8.literal(F8P, 'F6_FIRST')
    f6s, drift = q8.literal(F8P, 'F6_SIZES'), q8.literal(F8P, 'F7_DRIFT_PRICE')
    F4C = q8.literal(F5P, 'F4_COVER_REF')
    if not all(isinstance(x, dict) for x in (f6r, f6f, f6s, drift, F4C)):
        ck('c1_literals_readable', False)
        fin(report, 'RTQ3D10_INPUT_INVALID', None, None)
    ck('c1_f6_sha_full', tsha(f6r, f6f) == F6_SHA, tsha(f6r, f6f))
    r8 = dict(f6r)
    for a, p in drift.items():
        r8[a] = max(r8[a], int(p))
    fr8 = {a: max(cs(s) + s + cs(pk) + pk, r8[a]) for a, (s, pk) in f6s.items()}
    ck('c1_f8_rebuild_equals_t2360_print', r8 == F8_REF and fr8 == F8_FIRST,
       {a: (r8.get(a), F8_REF.get(a), fr8.get(a), F8_FIRST.get(a)) for a in F8_REF
        if r8.get(a) != F8_REF[a] or fr8.get(a) != F8_FIRST[a]})
    f8sha = tsha(F8_REF, F8_FIRST)
    ck('c1_f8_sha16', f8sha.startswith(F8_SHA16), f8sha)
    ck('c1_f8_ge_f6', all(F8_REF[a] >= f6r[a] and F8_FIRST[a] >= f6f[a] for a in f6r))
    ck('c1_pairs_equal', all(F8_REF[a] == F8_REF[b] for a, b in PAIRS))
    import oqs
    sz = {}
    for a in F8_REF:
        with oqs.Signature(a) as s:
            sz[a] = (int(s.details['length_signature']), int(s.details['length_public_key']))
    ck('c1_sizes_match_liboqs', all(tuple(f6s[a]) == sz[a] for a in F8_REF), sz)
    report['f8_sha256'] = f8sha
    if FAILS:
        fin(report, 'RTQ3D10_INPUT_INVALID', None, None)

    # ---- A: RT-Q3D.8 on the 10 E2-priced rows ----
    ref10 = {a: v for a, v in F8_REF.items() if a not in Q31}
    first10 = {a: v for a, v in F8_FIRST.items() if a not in Q31}
    sha10 = tsha(ref10, first10)
    tmp = Path(tempfile.mkdtemp(prefix='rtq3d10_cand_'))
    cand = tmp / 'f8_ten_row_literals.py'
    cand.write_text('# RT-Q3D.10: F8 minus q31 rows (sha %s)\nFROZEN_REF = %r\nFROZEN_FIRST = %r\nF4_COVER_REF = %r\n'
                    % (sha10, ref10, first10, dict(F4C)))
    q8.F5P, q8.F5_SHA16 = cand, sha10[:16]
    captured, orig = [], q8.run_q5

    def wrapped(q6, q5s, root, tag):
        r = orig(q6, q5s, root, tag)
        captured.append(r)
        return r
    q8.run_q5 = wrapped
    buf, rc = io.StringIO(), 0
    try:
        with contextlib.redirect_stdout(buf):
            try:
                q8.main()
            except SystemExit as e:
                rc = e.code if isinstance(e.code, int) else (0 if e.code is None else 1)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    inner, last = parse_inner(buf.getvalue())
    inner = inner or {}
    ck('a_q8_exit0', rc == 0, last or buf.getvalue()[-300:])
    ck('a_q8_timed_f8_ten_rows', inner.get('f5_table_sha256') == sha10, inner.get('f5_table_sha256'))
    ck('a_two_runs_captured_with_gates', len(captured) == 2 and all(isinstance(r.get('gates'), dict) for r in captured),
       [sorted(r) for r in captured][:2])

    runs_info, fold_ref, fold_first = [], {}, {}
    for r in captured:
        g = r.get('gates') or {}
        failed = sorted(k for k, v in g.items() if not v)
        runs_info.append({'mode': r.get('_mode'), 'token': r.get('token'), 'failed_gates': failed,
                          'noise': r.get('control_noise'), 'cap_tol': r.get('cap_tol'), 'fix_tol': r.get('fix_tol'),
                          'breaks': (r.get('breaks') or [])[:8], 'marginal': (r.get('marginal') or [])[:6],
                          'z3_sat': r.get('z3_sat'), 'fix_over': r.get('fix_over'), 'worst': r.get('worst'),
                          'explained': r.get('token') == CLOSED or bool(failed)})
        tol = Fr(str(r.get('fix_tol') if r.get('fix_tol') is not None else '0.02')) - ULP
        tab = {t['alg']: t for t in r.get('table') or []}
        for fo in r.get('fix_over') or []:
            a = fo['alg']
            for kind, _chg, need in fo['over']:
                d = fold_ref if kind == 'ref' else fold_first
                d[a] = max(d.get(a, 0), ceil_fr(Fr(int(need)) / (1 + tol)))
        ct = Fr(str(r['cap_tol'])) if r.get('cap_tol') is not None else None
        for tg in r.get('breaks') or []:
            a, shape = tg.rsplit('/', 1)
            row = next((s for s in (tab.get(a) or {}).get('shapes', []) if s['shape'] == shape), None)
            if row is None or ct is None:
                continue
            f = (Fr(str(row['R_adv_tau'])) + ULP) / ct
            if shape == 'spread':
                fold_first[a] = max(fold_first.get(a, 0), ceil_fr(Fr(int(tab[a]['floor_first_wu'])) * f))
            else:
                fold_ref[a] = max(fold_ref.get(a, 0), ceil_fr(Fr(int(tab[a]['frozen_ref_wu'])) * f))
    inr, inf = inner.get('next_ref') or {}, inner.get('next_first') or {}
    n10r = pair_up({a: max(ref10[a], int(inr.get(a, 0)), fold_ref.get(a, 0)) for a in ref10})
    n10f = {a: max(first10[a], int(inf.get(a, 0)), fold_first.get(a, 0), n10r[a]) for a in ref10}
    need_r10, need_f10 = inner.get('need_ref_wu') or {}, inner.get('need_first_wu') or {}

    # ---- B: q31 native ----
    q3 = load(Q3, 'q3_for_q10')
    q7 = load(Q7, 'q7_for_q10')
    pb = None
    try:
        pb = part_b(q3, q7)
    except Exception as e:
        ck('b_q31_native_ran', False, '%s: %s' % (type(e).__name__, e))
    nq_r, nq_f, b_rows, b_void = {}, {}, {}, True
    if pb:
        ck('b_q31_native_ran', True)
        ck('b_stressors_alive', all(x.get('alive_at_end') and x.get('gb_per_s') is not None
                                    for x in (pb['phases']['stress']['stress_bw'] or [{}])), pb['phases']['stress']['stress_bw'])
        valid = [p for p in pb['phases'].values() if not p['void']]
        b_void = not valid
        for a in Q31:
            nr_ = max([F8_REF[a]] + [p['rows'][a]['need_ref'] for p in valid])
            nf_ = max([F8_FIRST[a], nr_] + [p['rows'][a]['need_first'] for p in valid])
            nq_r[a], nq_f[a] = nr_, nf_
            b_rows[a] = {ph: {k: (round(float(v), 2) if isinstance(v, Fr) else v) for k, v in p['rows'][a].items()}
                         for ph, p in pb['phases'].items()}
    else:
        nq_r = {a: F8_REF[a] for a in Q31}
        nq_f = {a: F8_FIRST[a] for a in Q31}
    next_ref = dict(n10r, **nq_r)
    next_first = dict(n10f, **nq_f)
    changed = {a: [[F8_REF[a], F8_FIRST[a]], [next_ref[a], next_first[a]]] for a in F8_REF
               if next_ref[a] != F8_REF[a] or next_first[a] != F8_FIRST[a]}

    # ---- Z ----
    import z3
    work_r = {a: Fr(int(need_r10[a])) / MARGIN for a in ref10 if a in need_r10}
    work_f = {a: Fr(int(need_f10[a])) / MARGIN for a in ref10 if a in need_f10}
    if pb:
        for a in Q31:
            ps = [p for p in pb['phases'].values() if not p['void']] or list(pb['phases'].values())
            work_r[a] = max(p['rows'][a]['ms_ref'] for p in ps)
            work_f[a] = max(max(p['rows'][a]['ms_first'] for p in ps), work_r[a])
    its = [(next_ref[a], w) for a, w in work_r.items()] + [(next_first[a], w) for a, w in work_f.items()]
    sv = z3.Solver()
    ns = [z3.Int('n%d' % k) for k in range(len(its))]
    for n in ns:
        sv.add(n >= 0)
    sv.add(z3.Sum([n * c for n, (c, _) in zip(ns, its)]) <= B)
    sv.add(z3.Sum([z3.ToReal(n) * z3.RealVal('%d/%d' % (Fr(w).numerator, Fr(w).denominator))
                   for n, (_, w) in zip(ns, its)]) > B)
    z_main = str(sv.check()) if its else 'no_items'
    tight = max(its, key=lambda cw: Fr(cw[1]) / cw[0]) if its else None
    z_ctrl = None
    if tight:
        cc = ceil_fr(tight[1]) - 1
        s2, x = z3.Solver(), z3.Real('x')
        s2.add(x >= 0, cc * x <= B, x * z3.RealVal('%d/%d' % (Fr(tight[1]).numerator, Fr(tight[1]).denominator)) > B)
        z_ctrl = str(s2.check())
    ck('z_rows_covered', len(work_r) == 12 and len(work_f) == 12, sorted(set(F8_REF) - set(work_r)))
    ck('z_all24_unsat_at_next', z_main == 'unsat', z_main)
    ck('z_one_wu_short_ctrl_sat', z_ctrl == 'sat', z_ctrl)

    closed = sum(1 for r in runs_info if r['token'] == CLOSED)
    open_runs = [r for r in runs_info if r['token'] != CLOSED]
    open_gates = sorted({g for r in open_runs for g in r['failed_gates']})
    q8_sealed = inner.get('token') == 'RTQ3D8_F5_SEALED'
    if q8_sealed and not changed and not b_void and z_main == 'unsat' and not FAILS:
        token = 'RTQ3D10_F8_SEALED'
    elif changed:
        token = 'RTQ3D10_RAISE_REQUIRED'
    elif b_void or (open_runs and all(set(r['failed_gates']) <= {'G5_noise_ok'} for r in open_runs)):
        token = 'RTQ3D10_NOISE_VOID'
    else:
        token = 'RTQ3D10_OPEN_UNEXPLAINED'
    report.update({
        'f8_ten_row_sha256': sha10, 'q8_inner': {'token': inner.get('token'), 'raised': inner.get('raised_algs'),
                                                   'headroom_below_1': inner.get('headroom_below_1'),
                                                   'over_need_ref': inner.get('f5_over_need_ref'), 'last_line': last},
        'runs': len(runs_info), 'runs_closed': '%d/%d' % (closed, len(runs_info)), 'open_gates': open_gates,
        'runs_info': runs_info, 'g3_g1_fold': {'ref': fold_ref, 'first': fold_first},
        'q31_native': None if not pb else {'tau': round(float(pb['tau']), 4), 'lf': round(float(pb['lf']), 4),
                                           'core': pb['core'], 'stress_cores': pb['stress_cores'],
                                           'noise': {ph: round(float(p['noise']), 4) for ph, p in pb['phases'].items()},
                                           'void': {ph: p['void'] for ph, p in pb['phases'].items()},
                                           'rows': b_rows},
        'z3': {'all24_at_next': z_main, 'ctrl': z_ctrl, 'version': z3.get_version_string()},
        'changed_rows': changed,
        'veto_effect': ('R6.5 timing blocker closes on this host for F8 sha16 %s; cross-CPU (T-R65-F7-XCPU) stays open.' % F8_SHA16)
                       if token == 'RTQ3D10_F8_SEALED' else
                       'Timing blocker stands; NEXT_REF/NEXT_FIRST is the raise-only next table (F8 rule R compatible).',
        'scope': 'One host. RT-Q3D.8/RT-Q3D.5 unchanged (run_q5 only observed). q31 timed natively at max E2 tau. 0 consensus bytes.',
        'runtime_s': round(time.time() - T0, 1)})
    fin(report, token, next_ref, next_first)


if __name__ == '__main__':
    main()

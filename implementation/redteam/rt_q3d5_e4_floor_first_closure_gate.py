#!/usr/bin/env python3
'''RT-Q3D.5: close RT-Q3D on SIT-BIP-0002 R6.5-E4 with timing-free first-spend charges.

E4 (T2307) froze the reference charges as constants, but its first-spend charge is still
cf = max(live E2 charge_first, FROZEN_REF), so the consensus price of a first spend depends on a
timing run. RT-Q3D.4 (T2310) also showed that the q31 QRUOV profiles cannot ride on the q127 price
(QRUOV-1q31L3-shake needed 31,134 WU per reference).
RT-Q3D.5 asks whether E4 closes with no timing input at all:
  C_ref(a)   = FROZEN_REF[a]                           (E4 constant, AST-read from E4)
  C_first(a) = max(witness(sig) + witness(pk), C_ref)  (byte floor; the cheapest an adversary pays)
For each frozen candidate it times spread, dense and rr{16,64,256,m_max} blocks of <=4,000,000
charged WU at those floors, every input in its own buffer, every disclosed key in its own memory,
against the 2,719-input per-input Falcon block, through RT-Q3D.3's native harness unchanged.
Gates for the token RTQ3D5_E4_CLOSED:
  G1 no shape has median(R)*tau above 1.01764*(1+noise);
  G2 Z3: no integer mix of first spends and references within 4,000,000 WU exceeds the strict cap
     at measured per-input work (control at the tightest minimum charge minus 1 WU must be sat);
  G3 the council fix rule ceil(1471*tau*rho*lf) asks for no more than charge*(1+tol),
     tol = max(0.02, noise);
  G4 E4 prices exactly one QRUOV profile, QRUOV-1q127L3-aes, and no q31 profile;
  G5 Falcon-vs-Falcon control noise <= 5%.
Exit 0 iff the harness is valid; the token, not the exit code, carries the verdict.
'''
import hashlib, importlib.util, json, random, statistics, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
Q3_PATH = HERE / 'rt_q3d3_e2_adjudication_gate.py'
E4 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_e4_frozen_charge_rtq3d_closure.py'
QRUOV_PRICED = 'QRUOV-1q127L3-aes'
Q31 = ('QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake')
M_PICK = (16, 64, 256)
M_CAP = 1024
NOISE_MAX = Fr(5, 100)


def die(msg, extra=None):
    print(json.dumps({'harness_failure': msg, 'extra': extra}, default=str))
    print('FAIL: RT-Q3D.5 harness | ' + msg)
    sys.exit(1)


def sha(p):
    try:
        return hashlib.sha256(Path(p).read_bytes()).hexdigest()[:16]
    except Exception:
        return None


def load_q3():
    if not Q3_PATH.exists():
        die('RT-Q3D.3 harness not found', str(Q3_PATH))
    spec = importlib.util.spec_from_file_location('rt_q3d3_gate_q3d5', str(Q3_PATH))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.die = die
    return mod


def main():
    T0 = time.time()
    q3 = load_q3()
    import oqs
    from z3 import Int, Real, Solver, ToReal, get_version_string
    B, FA, FA_W, N_FA, R_CAP = q3.B, q3.FA, q3.FA_W, q3.N_FA, q3.R_CAP
    if not E4.exists():
        die('E4 source not found', str(E4))
    e4c = q3.ast_consts(E4, {'FROZEN_REF'})
    if 'FROZEN_REF' not in e4c:
        die('E4 FROZEN_REF not parseable')
    frozen = {str(k): int(v) for k, v in e4c['FROZEN_REF'].items()}
    kc = q3.ast_consts(q3.E2, {'CANDS', 'TAU_Q5', 'E1_K'})
    if set(kc) != {'CANDS', 'TAU_Q5', 'E1_K'}:
        die('E2 constants not found', sorted(kc))
    no_tau = [a for a in frozen if a not in kc['TAU_Q5'] or a not in kc['E1_K']]
    if no_tau:
        die('frozen candidate without tau or E1_K in E2', no_tau)
    en = set(oqs.get_enabled_sig_mechanisms())
    if FA not in en:
        die('Falcon-padded-512 not enabled')
    not_en = [a for a in frozen if a not in en]
    if not_en:
        die('frozen candidate not enabled in liboqs', not_en)
    qruov_priced = sorted(a for a in frozen if 'QRUOV' in a)
    q31_priced = [a for a in frozen if a in Q31]

    rep, e2src = q3.run_e2()
    e2cf = {}
    for r in (rep or {}).get('table', []):
        try:
            e2cf[r['alg']] = int(r['charge_first_e2_wu'])
        except Exception:
            pass

    core = q3.pin()
    try:
        lib = q3.build_lib(tempfile.mkdtemp(prefix='q3d5_'))
    except Exception as e:
        die('native build failed: %s' % str(e)[:80])

    cands, notes = {}, []
    for a in sorted(frozen, key=frozen.get):
        sl, pl = q3.details(a)
        wr = q3.cs(sl) + sl
        wf = wr + q3.cs(pl) + pl
        cr = frozen[a]
        if cr < wr:
            notes.append({'alg': a, 'frozen_ref_below_sig_witness': [cr, wr]})
            cr = wr
        cf = max(wf, cr)
        cands[a] = {'cr': cr, 'cf': cf, 'wr': wr, 'wf': wf, 'sig': sl, 'pk': pl,
                    'tau': Fr(str(kc['TAU_Q5'][a])),
                    'lf': 1 + q3.LOAD_COEF * (Fr(str(kc['E1_K'][a])) - 1),
                    'e2_cf': e2cf.get(a)}

    handles = []

    def handle(a):
        h = lib.sig_new(a.encode())
        if not h:
            die('OQS_SIG_new failed: ' + a)
        handles.append(h)
        return h

    Block = q3.Block
    Pfa, Pfa2 = q3.Pool(FA, q3.NK, q3.PER, 1), q3.Pool(FA, q3.NK, q3.PER, 2)
    hf = handle(FA)
    base = Block(Pfa, hf, 'spread', 'perinput', N_FA, N_FA, lambda i: i, N_FA * FA_W, 10)
    ctrl = Block(Pfa2, hf, 'spread', 'perinput', N_FA, N_FA, lambda i: i, N_FA * FA_W, 14)
    blocks, cb, mmax = [base, ctrl], {}, {}
    for idx, (a, c) in enumerate(cands.items()):
        P = q3.Pool(a, q3.NK, q3.PER, 700 + idx)
        h = handle(a)
        cf, cr, seed = c['cf'], c['cr'], 70000 + 2000 * idx
        bl = []
        N = B // cf
        if N >= 1:
            bl.append(Block(P, h, 'spread', 'perinput', N, N, lambda i: i, N * cf, seed))
        nr = (B - cf) // cr
        bl.append(Block(P, h, 'dense', 'perinput', 1, 1 + nr, lambda i: 0, cf + nr * cr, seed + 1))
        m_max = min(B // (cf + cr), M_CAP)
        ms = sorted({m for m in M_PICK if m < m_max} | ({m_max} if m_max >= 2 else set()))
        for m in ms:
            nr = (B - m * cf) // cr
            if nr < m:
                continue
            bl.append(Block(P, h, 'rr%d' % m, 'perinput', m, m + nr, lambda i, m=m: i % m,
                            m * cf + nr * cr, seed + 2 + m))
        for b in bl:
            if b.charged > B:
                die('block over weight: %s/%s' % (a, b.shape))
        mmax[a] = m_max
        cb[a] = bl
        blocks += bl

    for b in blocks:
        b.run(lib)
    for rd in range(q3.ROUNDS):
        order = list(blocks)
        random.Random(29000 + rd).shuffle(order)
        for b in order:
            b.t.append(b.run(lib))
    for h in handles:
        lib.sig_free(h)

    noise = max(abs(Fr(x, y) - 1) for x, y in zip(ctrl.t, base.t))
    cap_tol = R_CAP * (1 + noise)
    tol = max(Fr(2, 100), noise)

    def R(b):
        return statistics.median([Fr(t, s) for t, s in zip(b.t, base.t)])

    def rho(b):
        return statistics.median([Fr(t, b.n) / Fr(s, N_FA) for t, s in zip(b.t, base.t)])

    def verdict(x):
        return 'BREAKS_1.2x_CAP' if x > cap_tol else ('MARGINAL' if x > R_CAP else 'HOLDS')

    table, breaks, marginal, z3_sat, fix_over = [], [], [], [], []
    worst, tight = None, None
    for idx, (a, c) in enumerate(cands.items()):
        tau, lf = c['tau'], c['lf']
        rows, rho_d, rho_rr, rho_sp = [], None, Fr(0), None
        for b in cb[a]:
            Rb = R(b)
            ra, rb = Rb * tau, rho(b)
            v = verdict(ra)
            tag = '%s/%s' % (a, b.shape)
            if v == 'BREAKS_1.2x_CAP':
                breaks.append(tag)
            elif v == 'MARGINAL':
                marginal.append(tag)
            if b.shape == 'spread':
                rho_sp = rb
            elif b.shape == 'dense':
                rho_d = rb
            else:
                rho_rr = max(rho_rr, rb)
            if worst is None or ra > worst[1]:
                worst = (tag, ra)
            rows.append({'shape': b.shape, 'inputs': b.n, 'charged_wu': b.charged, 'R_med': q3.f(Rb),
                         'R_adv_tau': q3.f(ra), 'rho_med': q3.f(rb), 'verdict': v})
        rho_ref = max(rho_d or Fr(0), rho_rr)
        if rho_sp is None:
            rho_sp = rho_ref
        u_first, u_ref = tau * rho_sp / N_FA, tau * rho_ref / N_FA
        min_first, min_ref = B * u_first / R_CAP, B * u_ref / R_CAP
        sv = Solver()
        nf, nr = Int('nf_%d' % idx), Int('nr_%d' % idx)
        sv.add(nf >= 0, nr >= 0, c['cf'] * nf + c['cr'] * nr <= B,
               q3.rv(u_first) * ToReal(nf) + q3.rv(u_ref) * ToReal(nr) > q3.rv(R_CAP))
        zr = str(sv.check())
        if zr != 'unsat':
            z3_sat.append({'alg': a, 'z3': zr})
        for kind, mn, chg, u in (('first', min_first, c['cf'], u_first), ('ref', min_ref, c['cr'], u_ref)):
            if mn > 0 and (tight is None or mn / chg > tight[2] / tight[3]):
                tight = (a, kind, mn, chg, u)
        need_ref = q3.ceil_fr(FA_W * tau * rho_ref * lf)
        need_first = q3.ceil_fr(FA_W * tau * rho_sp * lf)
        over = []
        if need_ref > c['cr'] * (1 + tol):
            over.append(('ref', c['cr'], need_ref))
        if need_first > c['cf'] * (1 + tol):
            over.append(('first', c['cf'], need_first))
        if over:
            fix_over.append({'alg': a, 'over': over})
        table.append({'alg': a, 'sig_B': c['sig'], 'pk_B': c['pk'], 'tau': q3.f(tau), 'load_factor': q3.f(lf),
                      'frozen_ref_wu': c['cr'], 'floor_first_wu': c['cf'], 'e2_live_first_wu': c['e2_cf'],
                      'e2_first_above_floor_wu': (c['e2_cf'] - c['cf']) if c['e2_cf'] is not None else None,
                      'm_max_keys': mmax[a], 'shapes': rows,
                      'rho_dense': q3.f(rho_d), 'rho_rr_max': q3.f(rho_rr), 'rho_spread': q3.f(rho_sp),
                      'min_safe_ref_wu': q3.f(min_ref, 1), 'min_safe_first_wu': q3.f(min_first, 1),
                      'ref_headroom': q3.f(Fr(c['cr']) / min_ref) if min_ref else None,
                      'first_headroom': q3.f(Fr(c['cf']) / min_first) if min_first else None,
                      'fix_rule_ref_wu': need_ref, 'fix_rule_first_wu': need_first, 'z3_mix': zr})

    z_ctrl = None
    if tight is not None:
        cc = q3.ceil_fr(tight[2]) - 1
        if cc > 0:
            n = Real('n_ctrl')
            s2 = Solver()
            s2.add(n >= 0, cc * n <= B, q3.rv(tight[4]) * n > q3.rv(R_CAP))
            z_ctrl = str(s2.check())
            if z_ctrl != 'sat':
                die('z3 one-WU-short control not sat', {'tight': tight[:2], 'z3': z_ctrl})

    gates = {'G1_no_cap_break': not breaks,
             'G2_z3_mix_unsat': not z3_sat,
             'G3_fix_rule_within_tol': not fix_over,
             'G4_qruov_q127_only': qruov_priced == [QRUOV_PRICED] and not q31_priced,
             'G5_noise_ok': noise <= NOISE_MAX}
    token = 'RTQ3D5_E4_CLOSED' if all(gates.values()) else 'RTQ3D5_E4_OPEN'
    e2_dep = [(t['alg'], t['e2_first_above_floor_wu']) for t in table
              if t['e2_first_above_floor_wu'] not in (None, 0)]
    report = {
        'spec': 'RT-Q3D.5 (SIT-BIP-0002 R6.5-E4 frozen refs + byte-floor first spends, no timing input)',
        'cpu': core, 'rounds': q3.ROUNDS, 'falcon_block_inputs': N_FA, 'real_keys_per_pool': q3.NK,
        'source_sha256_16': {'E4': sha(E4), 'E2': sha(q3.E2), 'RTQ3D3': sha(Q3_PATH), 'self': sha(__file__)},
        'e2_source': e2src, 'e2_first_differs_from_floor': e2_dep,
        'cap_rel': q3.f(R_CAP, 5), 'control_noise': q3.f(noise, 5), 'cap_tol': q3.f(cap_tol, 5),
        'fix_tol': q3.f(tol, 4), 'notes': notes,
        'table': table, 'breaks': breaks, 'marginal': marginal, 'z3_sat': z3_sat, 'fix_over': fix_over,
        'worst': [worst[0], q3.f(worst[1])] if worst else None,
        'qruov': {'priced': qruov_priced, 'q31_priced': q31_priced,
                  'q31_enabled_unpriced': [a for a in Q31 if a in en]},
        'z3': {'control_one_less': z_ctrl, 'control': list(tight[:2]) if tight else None,
               'version': get_version_string()},
        'gates': gates, 'token': token,
        'proposed_rule': 'C_first = max(witness(sig)+witness(pk), FROZEN_REF); C_ref = FROZEN_REF; no live timing input',
        'scope': 'One host, one pinned core, native OQS_SIG_verify via the unchanged RT-Q3D.3 harness. Disclosed keys are byte copies of 8 real keys in distinct memory. Single-candidate blocks; cross-CPU via T-Q3D3-RR-CACHE-XCPU. Enables nothing; 0 consensus bytes.',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print('PASS: RT-Q3D.5 harness | %s | %d candidates | breaks %d %s | marginal %d | z3 sat %d | fix over %d | worst %s | e2-first deps %d | noise %.4f | control %s | %.1fs' % (
        token, len(table), len(breaks), breaks[:6], len(marginal), len(z3_sat), len(fix_over),
        report['worst'], len(e2_dep), float(noise), z_ctrl, time.time() - T0))
    sys.exit(0)


if __name__ == '__main__':
    main()

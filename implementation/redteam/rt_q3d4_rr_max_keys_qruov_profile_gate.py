#!/usr/bin/env python3
'''RT-Q3D.4: block-maximal key cycling and QRUOV profile identity, at SIT-BIP-0002 R6.5-E2 charges.

RT-Q3D.3 (T2306) upheld E2: 0 cap breaks across 10 candidates, worst OV-Ip/dense 0.8804 against
the 1.01764 cap. Two gaps remain in that receipt.
  G1 Its round-robin shapes stopped at 8 disclosed keys. A block can disclose up to
     floor(4,000,000 / (C_first + C_ref)) keys and still give each one a reference: about 9 OV-Is,
     about 90 OV-Ip, about 1,000 MAYO-1 keys, i.e. roughly 3.5-4 MB of distinct key bytes, beyond L2
     on most CPUs. T2306 already shows rho rising from rr4 to rr8 for one candidate (1.722 -> 1.871).
  G2 The relay tests (T2299, T2303) used QRUOV-1q31L3-aes/shake; E2 prices only QRUOV-1q127L3-aes.
     If enablement names QRUOV generically, the q31 profiles ride on a price nobody timed.
Method: import RT-Q3D.3's native harness unchanged and its E2 charge source. For each candidate time
spread, dense and rr{16,64,256,m_max} blocks of <=4,000,000 charged WU, every input in its own
witness buffer and every disclosed key in its own memory, against the 2,719-input per-input Falcon
block. Probe q31 profiles at the q127 E2 price (own witness sizes as floors, q127 tau and load factor).
Cap breaks if median(R)*tau > 1.01764*(1+noise).
Fix RT-Q3D.4:
  C_ref   = max(C_E2_ref, sig witness, ceil(1471*tau*max(rho_dense, rho_rr*)*lf))
  C_first = max(C_E2_first, sig+pk witness, C_ref, ceil(1471*tau*rho_spread*lf))
Each rr_max result is also projected onto the E3 (T2302) raised reference charges.
Exit 0 iff the harness is valid; verdicts are reported, not used as the exit code.
'''
import importlib.util, json, random, statistics, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
Q3_PATH = HERE / 'rt_q3d3_e2_adjudication_gate.py'
E3_REF_T2302 = {'MAYO-1': 1997, 'MAYO-2': 1041, 'MAYO-3': 4629, 'OV-Ip': 782, 'OV-Ip-pkc': 2370,
                'OV-Ip-pkc-skc': 2430, 'OV-Is': 1027, 'OV-Is-pkc': 2756, 'OV-Is-pkc-skc': 2799}
QRUOV_PRICED = 'QRUOV-1q127L3-aes'
QRUOV_Q31 = ('QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake')
M_PICK = (16, 64, 256)
M_CAP = 1024


def die(msg, extra=None):
    print(json.dumps({'harness_failure': msg, 'extra': extra}, default=str))
    print('FAIL: RT-Q3D.4 harness | ' + msg)
    sys.exit(1)


def load_q3():
    if not Q3_PATH.exists():
        die('RT-Q3D.3 harness not found', str(Q3_PATH))
    spec = importlib.util.spec_from_file_location('rt_q3d3_gate', str(Q3_PATH))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.die = die
    return mod


def main():
    T0 = time.time()
    q3 = load_q3()
    import oqs
    from z3 import Int, Real, Solver, ToReal, get_version_string
    B, FA, FA_W, N_FA = q3.B, q3.FA, q3.FA_W, q3.N_FA
    en = set(oqs.get_enabled_sig_mechanisms())
    if FA not in en:
        die('Falcon-padded-512 not enabled')
    names = {'CANDS', 'TAU_Q5', 'E1_REF', 'E1_K'}
    kc = q3.ast_consts(q3.E2, names)
    if set(kc) != names:
        die('E2 frozen constants not found', sorted(kc))
    rep, e2src = q3.run_e2()
    e2tab = {}
    for r in (rep or {}).get('table', []):
        try:
            e2tab[r['alg']] = (int(r['charge_first_e2_wu']), int(r['charge_ref_e2_wu']))
        except Exception:
            pass
    core = q3.pin()
    try:
        lib = q3.build_lib(tempfile.mkdtemp(prefix='q3d4_'))
    except Exception as e:
        die('native build failed: %s' % str(e)[:80])

    def charges(a, price_as):
        sl, pl = q3.details(a)
        wr = q3.cs(sl) + sl
        wf = wr + q3.cs(pl) + pl
        if price_as in e2tab:
            cf, cr, src = e2tab[price_as][0], e2tab[price_as][1], 'e2_live'
        else:
            cr = int(kc['E1_REF'][price_as])
            cf, src = cr, 'e1_ast_fallback'
        cr = max(cr, wr)
        cf = max(cf, wf, cr)
        return dict(cf=cf, cr=cr, wf=wf, wr=wr, sig=sl, pk=pl, src=src, priced_as=price_as,
                    tau=Fr(str(kc['TAU_Q5'][price_as])),
                    lf=1 + q3.LOAD_COEF * (Fr(str(kc['E1_K'][price_as])) - 1))

    cands, probes = {}, []
    for a in kc['CANDS']:
        if a in en:
            cands[a] = charges(a, a)
    if not cands:
        die('no candidate enabled in liboqs')
    q31_named_in_e2 = [a for a in QRUOV_Q31 if a in kc['CANDS']]
    q31_enabled = [a for a in QRUOV_Q31 if a in en]
    if QRUOV_PRICED in cands:
        for a in QRUOV_Q31:
            if a in en and a not in kc['CANDS']:
                cands[a] = charges(a, QRUOV_PRICED)
                probes.append(a)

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
        P = q3.Pool(a, q3.NK, q3.PER, 400 + idx)
        h = handle(a)
        cf, cr, seed = c['cf'], c['cr'], 50000 + 2000 * idx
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
        random.Random(19000 + rd).shuffle(order)
        for b in order:
            b.t.append(b.run(lib))
    for h in handles:
        lib.sig_free(h)

    R_CAP = q3.R_CAP
    noise = max(abs(Fr(x, y) - 1) for x, y in zip(ctrl.t, base.t))
    cap_tol = R_CAP * (1 + noise)

    def R(b):
        return statistics.median([Fr(t, s) for t, s in zip(b.t, base.t)])

    def rho(b):
        return statistics.median([Fr(t, b.n) / Fr(s, N_FA) for t, s in zip(b.t, base.t)])

    def verdict(x):
        return 'BREAKS_1.2x_CAP' if x > cap_tol else ('MARGINAL' if x > R_CAP else 'HOLDS')

    table, breaks, marginal, fixes, probe_out = [], [], [], [], []
    worst, tight = None, None
    for idx, (a, c) in enumerate(cands.items()):
        tau, lf, is_probe = c['tau'], c['lf'], a in probes
        rows, shape_breaks = [], []
        rho_d, rho_rr, rho_sp, rr_top = None, Fr(0), None, None
        for b in cb[a]:
            Rb = R(b)
            ra, rb = Rb * tau, rho(b)
            v = verdict(ra)
            tag = '%s/%s' % (a, b.shape)
            if v == 'BREAKS_1.2x_CAP':
                shape_breaks.append(tag)
            elif v == 'MARGINAL' and not is_probe:
                marginal.append(tag)
            if b.shape == 'spread':
                rho_sp = rb
            elif b.shape == 'dense':
                rho_d = rb
            else:
                rho_rr = max(rho_rr, rb)
                m = int(b.shape[2:])
                if rr_top is None or m > rr_top[0]:
                    rr_top = (m, b, rb)
            rows.append({'shape': b.shape, 'inputs': b.n, 'charged_wu': b.charged, 'R_med': q3.f(Rb),
                         'R_adv_tau': q3.f(ra), 'rho_med': q3.f(rb), 'verdict': v})
            if not is_probe and (worst is None or ra > worst[1]):
                worst = (tag, ra)
        if not is_probe:
            breaks += shape_breaks
        rho_ref = max(rho_d or Fr(0), rho_rr)
        if rho_sp is None:
            rho_sp = rho_ref
        ref_need = FA_W * tau * rho_ref * lf
        first_need = FA_W * tau * rho_sp * lf
        c_ref = max(c['cr'], c['wr'], q3.ceil_fr(ref_need))
        c_first = max(c['cf'], c['wf'], c_ref, q3.ceil_fr(first_need))
        sv = Solver()
        nf, nrr = Int('nf_%d' % idx), Int('nr_%d' % idx)
        sv.add(nf >= 0, nrr >= 0, c_first * nf + c_ref * nrr <= B,
               q3.rv(first_need) * ToReal(nf) + q3.rv(ref_need) * ToReal(nrr) > B)
        z_fix = str(sv.check())
        if z_fix != 'unsat':
            die('z3: fixed charges admit an over-work mix', {'alg': a, 'z3': z_fix})
        for kind, need, chg in (('first', first_need, c_first), ('ref', ref_need, c_ref)):
            if need > 0 and (tight is None or need / chg > tight[2] / tight[3]):
                tight = (a, kind, need, chg)
        raised = c_ref > c['cr'] or c_first > c['cf']
        if raised and not is_probe:
            fixes.append({'alg': a, 'ref': [c['cr'], c_ref], 'first': [c['cf'], c_first]})
        growth = (rr_top[2] / rho_d) if (rr_top is not None and rho_d) else None
        e3 = None
        if a in E3_REF_T2302 and rr_top is not None:
            cr3 = max(E3_REF_T2302[a], c['cr'])
            cf3 = max(c['cf'], cr3)
            m = rr_top[0]
            if m * cf3 <= B:
                n3 = m + (B - m * cf3) // cr3
                e3 = {'ref_wu': cr3, 'first_wu': cf3, 'rr_inputs': n3,
                      'projected_R_adv': q3.f(Fr(n3) * rr_top[2] * tau / N_FA)}
        row = {'alg': a, 'probe_priced_as': c['priced_as'] if is_probe else None, 'charge_src': c['src'],
               'sig_B': c['sig'], 'pk_B': c['pk'], 'tau': q3.f(tau), 'load_factor': q3.f(lf),
               'charge_ref_in_wu': c['cr'], 'charge_first_in_wu': c['cf'],
               'm_max_keys': mmax[a], 'rr_max_key_bytes': (rr_top[0] * c['pk']) if rr_top else 0,
               'shapes': rows, 'rho_dense': q3.f(rho_d), 'rho_rr_max': q3.f(rho_rr), 'rho_spread': q3.f(rho_sp),
               'rho_growth_rrtop_over_dense': q3.f(growth), 'need_ref_wu': q3.f(ref_need, 1),
               'need_first_wu': q3.f(first_need, 1), 'charge_ref_q3d4_wu': c_ref,
               'charge_first_q3d4_wu': c_first, 'raised': raised, 'e3_projection': e3, 'z3_fixed_mix': z_fix}
        table.append(row)
        if is_probe:
            probe_out.append({'profile': a, 'priced_as': QRUOV_PRICED, 'covers': (not shape_breaks) and not raised,
                              'breaks': shape_breaks, 'charge_ref_needed_wu': c_ref, 'charge_first_needed_wu': c_first,
                              'q127_charge_ref_wu': c['cr'], 'q127_charge_first_wu': c['cf']})

    z_ctrl = None
    if tight is not None:
        cc = q3.ceil_fr(tight[2]) - 1
        if cc > 0:
            n = Real('n_ctrl')
            s2 = Solver()
            s2.add(n >= 0, cc * n <= B, q3.rv(tight[2]) * n > B)
            z_ctrl = str(s2.check())
            if z_ctrl != 'sat':
                die('z3 one-WU-short control not sat', {'tight': tight[:2], 'z3': z_ctrl})

    if breaks:
        adj = 'RR_MAX_BREAKS_E2'
    elif marginal:
        adj = 'RR_MAX_MARGINAL_WITHIN_NOISE'
    else:
        adj = 'RR_MAX_HOLDS_AT_E2'
    if not probes:
        pv = 'Q31_NOT_PROBED'
    elif all(p['covers'] for p in probe_out):
        pv = 'Q127_PRICE_COVERS_Q31'
    else:
        pv = 'Q31_NEEDS_OWN_PRICE'
    report = {
        'spec': 'RT-Q3D.4 (block-maximal key cycling + QRUOV profile identity at SIT-BIP-0002 R6.5-E2 charges)',
        'cpu': core, 'rounds': q3.ROUNDS, 'falcon_block_inputs': N_FA, 'real_keys_per_pool': q3.NK,
        'e2_source': e2src, 'e2_live_verdict': (rep or {}).get('verdict'),
        'cap_rel': q3.f(R_CAP, 5), 'control_noise': q3.f(noise, 5), 'cap_tol': q3.f(cap_tol, 5),
        'table': table, 'breaks': breaks, 'marginal': marginal, 'fixes': fixes,
        'worst': [worst[0], q3.f(worst[1])] if worst else None,
        'qruov_profile': {'priced': QRUOV_PRICED, 'q31_enabled': q31_enabled, 'q31_named_in_e2': q31_named_in_e2,
                          'probes': probe_out, 'verdict': pv},
        'z3': {'fixed_mix_all_unsat': True, 'control_one_less': z_ctrl,
               'control': list(tight[:2]) if tight else None, 'version': get_version_string()},
        'adjudication': adj,
        'scope': 'One host, one pinned core, native OQS_SIG_verify via the unchanged RT-Q3D.3 harness. Disclosed keys are byte copies of 8 real keys in distinct memory. E3 columns are projections from measured rho, not timed. Enables nothing; 0 consensus bytes.',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print('PASS: RT-Q3D.4 harness | %s | %s | %d candidates + %d q31 probes | breaks %d %s | marginal %d | worst %s | fixes %d | noise %.4f | z3 fixed unsat, control %s | %.1fs' % (
        adj, pv, len(table) - len(probes), len(probes), len(breaks), breaks[:6], len(marginal),
        report['worst'], len(fixes), float(noise), z_ctrl, time.time() - T0))
    sys.exit(0)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''RT-Q3D.3: adjudicate SIT-BIP-0002 R6.5-E2 (T2295) against RT-Q3D.2 (T2296) on the same charges.

T2295 E2 passed at the E1 charges with no raise (E2 binds []). T2296 RT-Q3D.2 timed the same E1
charges and found OV-Ip/dense, OV-Ip-pkc/dense and OV-Ip-pkc-skc/dense over the 1.2x cap. Both
cannot be right. Static reading of E2 shows four method differences:
  M1 E2's block cap check compares the honest block ratio D2 with 1.01764 and never multiplies by
     tau_Q5, although tau (the adversary's slowest-signature grind) is already in its price;
  M2 E2 divides dense blocks by a dense one-key Falcon block, not by the 2,719-input spread Falcon
     block that defines the 1.179201x honest multiple;
  M3 E2 reuses a contiguous pool of <=256 signatures; a real block has one witness buffer per input;
  M4 E2 never times round-robin references over several disclosed keys, so a block that discloses
     8 big OV keys and alternates references across them is unpriced.
Self-correction: RT-Q3D.2's fix took rho over spread blocks too, so cold first-spend cost raised the
reference charge. RT-Q3D.3 prices references from dense and rr shapes only, first spends from spread.

Method: E2 runs live before pinning (fallback: E1 constants parsed from E2 source, which E2 never
lowers). Its charges are timed in one pinned process: E2 method -> +tau -> +spread Falcon baseline
-> +per-input witness buffers, plus rr2/rr4/rr8 shapes.
Cap breaks if median(R)*tau > 1.01764*(1+noise), R against the per-input 2,719-input Falcon block.
Fix RT-Q3D.3:
  C_ref   = max(C_E2_ref, sig witness, ceil(1471*tau*max(rho_dense, rho_rr*)*lf_E1))
  C_first = max(C_E2_first, sig+pk witness, C_ref, ceil(1471*tau*rho_spread*lf_E1))
Exit 0 iff the harness is valid; verdicts are reported, not used as the exit code.

Harness fix (after VERIFY_FAILED 'verify failed in dense/pooled at input 0'): a pooled Block stored
raw addresses into Pool.buf but held no reference to the Pool. Candidate pools were bound only to
the loop variable P, so each was freed when P was rebound and its dense/pooled block read freed
memory. Every Block now keeps its Pool alive (self.pool).
'''
import ast, ctypes as ct, json, os, random, statistics, subprocess, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path
import oqs
from z3 import Int, Real, Solver, RealVal, ToReal, get_version_string

NL = chr(10)
ROOT = Path(__file__).resolve().parents[2]
E2 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_e2_block_shaped_enablement_gate.py'
B = 4_000_000
FA, FA_W = 'Falcon-padded-512', 1471
ML_REF = 3907
N_FA = B // FA_W
R_CAP = Fr(6, 5) / Fr(1179201, 1000000)
LOAD_COEF = Fr(105, 100)
ROUNDS, PER, NK = 5, 32, 8

NATIVE = r'''
#include <oqs/oqs.h>
#include <stdint.h>
#include <time.h>
void *sig_new(const char *a) { return OQS_SIG_new(a); }
void sig_free(void *s) { if (s) OQS_SIG_free((OQS_SIG *)s); }
int64_t run_block(void *v, size_t n, void **pk, void **sg, const size_t *sl, void **m) {
    OQS_SIG *s = (OQS_SIG *)v;
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    for (size_t i = 0; i < n; i++)
        if (OQS_SIG_verify(s, (const uint8_t *)m[i], 32, (const uint8_t *)sg[i], sl[i],
                           (const uint8_t *)pk[i]) != OQS_SUCCESS) return -1 - (int64_t)i;
    clock_gettime(CLOCK_MONOTONIC, &b);
    return (int64_t)(b.tv_sec - a.tv_sec) * 1000000000LL + (int64_t)(b.tv_nsec - a.tv_nsec);
}
'''


def die(msg, extra=None):
    print(json.dumps({'harness_failure': msg, 'extra': extra}, default=str))
    print('FAIL: RT-Q3D.3 harness | ' + msg)
    sys.exit(1)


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


def f(x, d=4):
    return None if x is None else round(float(x), d)


def rv(x):
    x = Fr(x)
    return RealVal('%d/%d' % (x.numerator, x.denominator))


def details(a):
    with oqs.Signature(a) as s:
        d = s.details
    return int(d['length_signature']), int(d['length_public_key'])


def ast_consts(path, names):
    out = {}
    try:
        tree = ast.parse(path.read_text(encoding='utf-8'))
    except Exception:
        return out
    for node in tree.body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
                and node.targets[0].id in names):
            try:
                out[node.targets[0].id] = ast.literal_eval(node.value)
            except Exception:
                pass
    return out


def audit_e2():
    try:
        src = E2.read_text(encoding='utf-8')
    except Exception:
        return {'readable': False}
    cap = [l.strip() for l in src.splitlines() if 'block_cap:' in l]
    return {'readable': True, 'cap_check_line': cap[0] if cap else None,
            'M1_cap_check_omits_tau': bool(cap) and 'tau' not in cap[0],
            'M2_dense_baseline_same_shape': "J[('FA', sh)]" in src,
            'M2b_mixed_block_vs_falcon_dense': "J[('FA', 'dense')]" in src,
            'M3_reuses_signature_pool': 'DENSE_SIGS' in src,
            'M4_tests_round_robin_keys': "'rr'" in src}


def run_e2():
    try:
        p = subprocess.run([sys.executable, str(E2)], cwd=str(ROOT), capture_output=True, text=True, timeout=150)
    except Exception as e:
        return None, 'run_error:' + str(e)[:60]
    lines = p.stdout.splitlines()
    try:
        a = lines.index('{')
        b = len(lines) - 1 - lines[::-1].index('}')
        return json.loads(NL.join(lines[a:b + 1])), 'live_rc%d' % p.returncode
    except Exception as e:
        return None, 'parse_error_rc%d:%s' % (p.returncode, str(e)[:60])


def build_lib(tmp):
    src, so = Path(tmp) / 'q3d3.c', Path(tmp) / 'q3d3.so'
    src.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['cc', '-std=gnu11', '-O2', '-fPIC', '-shared', str(src), '-I/usr/local/include',
                    '-L/usr/local/lib', '-L/usr/local/lib64', '-Wl,-rpath,/usr/local/lib',
                    '-Wl,-rpath,/usr/local/lib64', '-loqs', '-lcrypto', '-pthread', '-o', str(so)],
                   check=True, timeout=180)
    lib = ct.CDLL(str(so))
    P, S = ct.c_void_p, ct.c_size_t
    lib.sig_new.argtypes, lib.sig_new.restype = [ct.c_char_p], P
    lib.sig_free.argtypes, lib.sig_free.restype = [P], None
    lib.run_block.argtypes = [P, S, ct.POINTER(P), ct.POINTER(P), ct.POINTER(S), ct.POINTER(P)]
    lib.run_block.restype = ct.c_int64
    return lib


class Pool:
    def __init__(self, alg, nk, per, seed):
        rnd = random.Random(seed)
        self.per, self.pks, self.by = per, [], []
        for _ in range(nk):
            with oqs.Signature(alg) as s:
                pk = s.generate_keypair()
                items = []
                for _ in range(per):
                    m = rnd.randbytes(32)
                    items.append((m, s.sign(m)))
                m0, s0 = items[0]
                bad = bytes([m0[0] ^ 1]) + m0[1:]
                if not s.verify(m0, s0, pk) or s.verify(bad, s0, pk):
                    die('pool control failed: ' + alg)
            self.pks.append(pk)
            self.by.append(items)
        parts, offs, o = [], {}, 0
        for k, items in enumerate(self.by):
            for j, (m, sg) in enumerate(items):
                offs[(k, j)] = (o, o + len(sg), len(sg))
                parts += [sg, m]
                o += len(sg) + 32
        blob = b''.join(parts)
        self.buf = ct.create_string_buffer(blob, len(blob))
        base = ct.addressof(self.buf)
        self.off = {kj: (base + a, base + b, L) for kj, (a, b, L) in offs.items()}


class Block:
    def __init__(self, P, h, shape, mode, n_slots, n, slot_of, charged, seed):
        K = len(P.pks)
        # Pooled blocks hold raw addresses into P.buf: keep the Pool alive for the Block's lifetime.
        self.pool = P
        self.shape, self.mode, self.h, self.n, self.charged, self.t = shape, mode, h, n, charged, []
        slots = [ct.create_string_buffer(P.pks[s % K], len(P.pks[s % K])) for s in range(n_slots)]
        order = list(range(n))
        random.Random(seed).shuffle(order)
        keep, pk_p, sg_p, m_p, sl = list(slots), [], [], [], []
        for i in order:
            s = slot_of(i)
            k, j = s % K, i % P.per
            if mode == 'pooled':
                a_s, a_m, L = P.off[(k, j)]
            else:
                m, sg = P.by[k][j]
                sb, mb = ct.create_string_buffer(sg, len(sg)), ct.create_string_buffer(m, 32)
                keep += [sb, mb]
                a_s, a_m, L = ct.addressof(sb), ct.addressof(mb), len(sg)
            pk_p.append(ct.addressof(slots[s]))
            sg_p.append(a_s)
            m_p.append(a_m)
            sl.append(L)
        self.keep = keep
        self.pk = (ct.c_void_p * n)(*pk_p)
        self.sg = (ct.c_void_p * n)(*sg_p)
        self.m = (ct.c_void_p * n)(*m_p)
        self.sl = (ct.c_size_t * n)(*sl)

    def run(self, lib):
        r = lib.run_block(self.h, self.n, self.pk, self.sg, self.sl, self.m)
        if r < 0:
            die('verify failed in %s/%s at input %d' % (self.shape, self.mode, -1 - r))
        return max(1, int(r))


def shapes(P, h, cf, cr, seed):
    out = []
    N = B // cf
    if N >= 1:
        out.append(Block(P, h, 'spread', 'perinput', N, N, lambda i: i, N * cf, seed))
    nr = (B - cf) // cr
    out.append(Block(P, h, 'dense', 'perinput', 1, 1 + nr, lambda i: 0, cf + nr * cr, seed + 1))
    out.append(Block(P, h, 'dense', 'pooled', 1, 1 + nr, lambda i: 0, cf + nr * cr, seed + 1))
    for m in (2, 4, 8):
        if m * cf >= B:
            continue
        nr = (B - m * cf) // cr
        if nr < m:
            continue
        out.append(Block(P, h, 'rr%d' % m, 'perinput', m, m + nr, lambda i, m=m: i % m, m * cf + nr * cr, seed + 2 + m))
    return out


def main():
    T0 = time.time()
    en = set(oqs.get_enabled_sig_mechanisms())
    if FA not in en:
        die('Falcon-padded-512 not enabled')
    kc = ast_consts(E2, {'CANDS', 'TAU_Q5', 'E1_REF', 'E1_K'})
    if set(kc) != {'CANDS', 'TAU_Q5', 'E1_REF', 'E1_K'}:
        die('E2 frozen constants not found', sorted(kc))
    audit = audit_e2()
    rep, e2src = run_e2()
    e2tab = {}
    for r in (rep or {}).get('table', []):
        try:
            e2tab[r['alg']] = (int(r['charge_first_e2_wu']), int(r['charge_ref_e2_wu']))
        except Exception:
            pass
    core = pin()
    tmp = tempfile.mkdtemp(prefix='q3d3_')
    try:
        lib = build_lib(tmp)
    except Exception as e:
        die('native build failed: %s' % str(e)[:80])
    cands = {}
    for a in kc['CANDS']:
        if a not in en:
            continue
        sl, pl = details(a)
        wr = cs(sl) + sl
        wf = wr + cs(pl) + pl
        if a in e2tab:
            cf, cr, srcc = e2tab[a][0], e2tab[a][1], 'e2_live'
        else:
            cr = max(int(kc['E1_REF'][a]), wr)
            cf, srcc = max(wf, cr), 'e1_ast_fallback'
        cr = max(cr, wr)
        cf = max(cf, wf, cr)
        cands[a] = dict(cf=cf, cr=cr, wf=wf, wr=wr, tau=Fr(str(kc['TAU_Q5'][a])),
                        lf=1 + LOAD_COEF * (Fr(str(kc['E1_K'][a])) - 1), src=srcc, sig=sl, pk=pl)
    if not cands:
        die('no candidate enabled in liboqs')

    handles = {}

    def handle(a):
        h = lib.sig_new(a.encode())
        if not h:
            die('OQS_SIG_new failed: ' + a)
        handles[a] = h
        return h

    Pfa, Pfa2 = Pool(FA, NK, PER, 1), Pool(FA, NK, PER, 2)
    hf = handle(FA)
    fa = {'sp_pi': Block(Pfa, hf, 'spread', 'perinput', N_FA, N_FA, lambda i: i, N_FA * FA_W, 10),
          'sp_po': Block(Pfa, hf, 'spread', 'pooled', N_FA, N_FA, lambda i: i, N_FA * FA_W, 11),
          'dn_po': Block(Pfa, hf, 'dense', 'pooled', 1, N_FA, lambda i: 0, N_FA * FA_W, 12),
          'dn_pi': Block(Pfa, hf, 'dense', 'perinput', 1, N_FA, lambda i: 0, N_FA * FA_W, 13),
          'ctrl': Block(Pfa2, hf, 'spread', 'perinput', N_FA, N_FA, lambda i: i, N_FA * FA_W, 14)}
    blocks, cb = list(fa.values()), {}
    for idx, (a, c) in enumerate(cands.items()):
        P = Pool(a, NK, PER, 100 + idx)
        bl = shapes(P, handle(a), c['cf'], c['cr'], 1000 + 100 * idx)
        for b in bl:
            if b.charged > B:
                die('block over weight: %s/%s' % (a, b.shape))
        cb[a] = {(b.shape, b.mode): b for b in bl}
        blocks += bl
    for b in blocks:
        b.run(lib)
    for rd in range(ROUNDS):
        order = list(blocks)
        random.Random(9000 + rd).shuffle(order)
        for b in order:
            b.t.append(b.run(lib))
    for h in handles.values():
        lib.sig_free(h)

    base = fa['sp_pi']
    noise = max(abs(Fr(c, s) - 1) for c, s in zip(fa['ctrl'].t, base.t))
    cap_tol = R_CAP * (1 + noise)

    def R(b, ref):
        return statistics.median([Fr(t, s) for t, s in zip(b.t, ref.t)])

    def rho(b):
        return statistics.median([Fr(t, b.n) / Fr(s, N_FA) for t, s in zip(b.t, base.t)])

    def verdict(x):
        return 'BREAKS_1.2x_CAP' if x > cap_tol else ('MARGINAL' if x > R_CAP else 'HOLDS')

    table, breaks, marginal, fixes, attrib = [], [], [], [], {}
    worst = None
    tight = None
    for idx, (a, c) in enumerate(cands.items()):
        bl, tau, lf = cb[a], c['tau'], c['lf']
        dpo, dpi = bl[('dense', 'pooled')], bl[('dense', 'perinput')]
        steps = {'e2_method': R(dpo, fa['dn_po']), 'plus_tau': R(dpo, fa['dn_po']) * tau,
                 'plus_spread_baseline': R(dpo, fa['sp_po']) * tau, 'rt_method_perinput': R(dpi, base) * tau}
        first_cross = next((k for k in ('e2_method', 'plus_tau', 'plus_spread_baseline', 'rt_method_perinput')
                            if steps[k] > cap_tol), None)
        attrib[a] = first_cross
        shp, rho_ref, rho_first = [], Fr(0), None
        for (sh, mode), b in sorted(bl.items()):
            if mode != 'perinput':
                continue
            Rb = R(b, base)
            radv, rb = Rb * tau, rho(b)
            v = verdict(radv)
            tag = '%s/%s' % (a, sh)
            if v == 'BREAKS_1.2x_CAP':
                breaks.append(tag)
            elif v == 'MARGINAL':
                marginal.append(tag)
            if sh == 'spread':
                rho_first = rb
            else:
                rho_ref = max(rho_ref, rb)
            shp.append({'shape': sh, 'inputs': b.n, 'charged_wu': b.charged, 'R_med': f(Rb),
                        'R_adv_tau': f(radv), 'rho_med': f(rb), 'verdict': v})
            if worst is None or radv > worst[1]:
                worst = (tag, radv)
        if rho_first is None:
            rho_first = rho_ref
        ref_need = FA_W * tau * rho_ref * lf
        first_need = FA_W * tau * rho_first * lf
        c_ref = max(c['cr'], c['wr'], ceil_fr(ref_need))
        c_first = max(c['cf'], c['wf'], c_ref, ceil_fr(first_need))
        n_sp = B // c_first
        n_dn = 1 + (B - c_first) // c_ref
        proj_sp = Fr(n_sp) * rho_first * tau / N_FA
        proj_dn = (rho_first + Fr(n_dn - 1) * rho_ref) * tau / N_FA
        sv = Solver()
        nf, nr = Int('nf_%d' % idx), Int('nr_%d' % idx)
        sv.add(nf >= 0, nr >= 0, c_first * nf + c_ref * nr <= B,
               rv(first_need) * ToReal(nf) + rv(ref_need) * ToReal(nr) > B)
        z_fix = str(sv.check())
        if z_fix != 'unsat':
            die('z3: fixed charges admit an over-work mix', {'alg': a, 'z3': z_fix})
        for kind, need, chg in (('first', first_need, c_first), ('ref', ref_need, c_ref)):
            if need > 0 and (tight is None or need / chg > tight[3] / tight[4]):
                tight = (a, kind, None, need, chg)
        raised = c_ref > c['cr'] or c_first > c['cf']
        if raised:
            fixes.append({'alg': a, 'ref': [c['cr'], c_ref], 'first': [c['cf'], c_first]})
        table.append({'alg': a, 'charge_src': c['src'], 'sig_B': c['sig'], 'pk_B': c['pk'],
                      'tau_q5': f(tau), 'load_factor': f(lf),
                      'charge_ref_in_wu': c['cr'], 'charge_first_in_wu': c['cf'],
                      'method_steps_dense': {k: f(v) for k, v in steps.items()},
                      'first_step_over_cap': first_cross, 'shapes': shp,
                      'rho_ref': f(rho_ref), 'rho_first': f(rho_first),
                      'need_ref_wu': f(ref_need, 1), 'need_first_wu': f(first_need, 1),
                      'charge_ref_q3d3_wu': c_ref, 'charge_first_q3d3_wu': c_first, 'raised': raised,
                      'projected_R_spread_at_fix': f(proj_sp), 'projected_R_dense_at_fix': f(proj_dn),
                      'projected_holds': proj_sp <= R_CAP and proj_dn <= R_CAP,
                      'pareto_ref_vs_mldsa': c_ref < ML_REF, 'z3_fixed_mix': z_fix})

    z_ctrl = None
    if tight is not None:
        cc = ceil_fr(tight[3]) - 1
        if cc > 0:
            n = Real('n_ctrl')
            s2 = Solver()
            s2.add(n >= 0, cc * n <= B, rv(tight[3]) * n > B)
            z_ctrl = str(s2.check())
            if z_ctrl != 'sat':
                die('z3 one-WU-short control not sat', {'tight': tight[:2], 'z3': z_ctrl})

    m_map = {'e2_method': 'E2_itself', 'plus_tau': 'M1', 'plus_spread_baseline': 'M2',
             'rt_method_perinput': 'M3'}
    rr_breaks = [x for x in breaks if '/rr' in x]
    if breaks:
        adj = 'RT_Q3D2_UPHELD_E2_UNDERPRICES'
    elif marginal:
        adj = 'UNRESOLVED_WITHIN_NOISE'
    else:
        adj = 'E2_UPHELD_RT_Q3D2_NOT_REPRODUCED'
    report = {
        'spec': 'RT-Q3D.3 (adjudicates SIT-BIP-0002 R6.5-E2 T2295 vs RT-Q3D.2 T2296)',
        'cpu': core, 'rounds': ROUNDS, 'falcon_block_inputs': N_FA, 'keys_per_pool': NK, 'sigs_per_key': PER,
        'e2_source': e2src, 'e2_live_verdict': (rep or {}).get('verdict'), 'e2_binds': (rep or {}).get('e2_binds'),
        'e2_static_audit': audit,
        'cap_rel': f(R_CAP, 5), 'control_noise': f(noise, 5), 'cap_tol': f(cap_tol, 5),
        'falcon_ref_ratios': {'spread_pooled': f(R(fa['sp_po'], base)), 'dense_pooled': f(R(fa['dn_po'], base)),
                              'dense_perinput': f(R(fa['dn_pi'], base))},
        'table': table, 'breaks': breaks, 'marginal': marginal, 'rr_breaks_M4': rr_breaks,
        'attribution': {a: (m_map.get(v) if v else None) for a, v in attrib.items()},
        'worst': [worst[0], f(worst[1])] if worst else None,
        'fixes': fixes,
        'z3': {'fixed_mix_all_unsat': True, 'control_one_less': z_ctrl,
               'control': list(tight[:2]) if tight else None, 'version': get_version_string()},
        'adjudication': adj,
        'scope': 'One host, one pinned core, native OQS_SIG_verify only. Charges from live E2 when it parses, else E1 constants from E2 source. Fix is a proposal; enables nothing; 0 consensus bytes.',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print('PASS: RT-Q3D.3 harness | %s | %d candidates | breaks %d %s | marginal %d | worst %s | fixes raise %d | noise %.4f | z3 fixed unsat, control %s | %.1fs' % (
        adj, len(table), len(breaks), breaks[:6], len(marginal), report['worst'], len(fixes),
        float(noise), z_ctrl, time.time() - T0))
    sys.exit(0)


if __name__ == '__main__':
    main()

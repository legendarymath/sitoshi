#!/usr/bin/env python3
'''RT-Q3D.2: block-shaped native re-timing of SIT-BIP-0002 R6.5-Q5 and R6.5-E1 charges.

Why .2: the T2291 run printed src=q5_unavailable. Q5 was started after this process pinned itself
to one core, and Q5 stdout begins with a non-JSON liboqs-python line, so json.loads failed and the
gate fell back to the stale Q4 table with tau=1. Its 7 cap breaks priced Q4, not Q5.
This version:
  * takes Q5 frozen charges and tau (T2277) by AST-parsing the constants E1 already freezes
    (no execution, no re-timing can move them); a live Q5 run only reports drift and r_hi;
  * runs Q5 and E1 as subprocesses BEFORE pinning and parses the indented JSON block robustly;
  * times every candidate at the Q5 charge and at the E1 (SMT-loaded) charge, plus ML-DSA-44 and
    SLH-DSA-128s at frozen v1.2 charges, in spread / dense / rr blocks of <= 4,000,000 WU;
  * prices the composed fix RT-Q3D.2:
    C_ref = max(sig witness, Q5, E1, ceil(1471 * tau * max(r_hi, rho_block_max) * load_factor_E1)).
Cap breaks if median R*tau > (1.2/1.179201)*(1+noise), R = block time / all-Falcon spread block time.
Exit 0 iff the harness is valid; verdicts are reported, not used as the exit code.
'''
import ast, ctypes as ct, hashlib, json, os, random, statistics, subprocess, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path
import oqs
from z3 import Real, Solver, get_version_string

NL = chr(10)
ROOT = Path(__file__).resolve().parents[2]
Q5 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_q5_native_density_freeze.py'
E1 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_e1_smt_loaded_enablement_gate.py'
B = 4_000_000
FA, FA_W = 'Falcon-padded-512', 1471
ML, ML_FIRST, ML_REF = 'ML-DSA-44', 3973, 3907
SLH_W = 28105
HONEST_FA = Fr(1179201, 1000000)
R_CAP = Fr(6, 5) / HONEST_FA
N_FA = B // FA_W
ROUNDS = 5
LOAD_COEF = Fr(105, 100)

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
    print('FAIL: RT-Q3D.2 harness | ' + msg)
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


def fr_or_none(x):
    return None if x is None else Fr(str(x))


def sha(p):
    try:
        return hashlib.sha256(p.read_bytes()).hexdigest()[:16]
    except Exception:
        return None


def details(a):
    with oqs.Signature(a) as s:
        d = s.details
    return int(d['length_signature']), int(d['length_public_key'])


def slh_alg(en):
    for c in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'):
        if c in en:
            return c
    return None


def frozen_q5():
    want = {'Q5_REF', 'Q5_FIRST', 'TAU_Q5'}
    out = {}
    try:
        tree = ast.parse(E1.read_text(encoding='utf-8'))
    except Exception:
        return out
    for node in tree.body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
                and node.targets[0].id in want):
            out[node.targets[0].id] = ast.literal_eval(node.value)
    return out


def run_report(path, timeout=300):
    try:
        p = subprocess.run([sys.executable, str(path)], cwd=str(ROOT), capture_output=True, text=True, timeout=timeout)
    except Exception as e:
        return None, 'run_error:' + str(e)[:60], ''
    lines = p.stdout.splitlines()
    tail = lines[-1][:200] if lines else ''
    try:
        a = lines.index('{')
        b = len(lines) - 1 - lines[::-1].index('}')
        return json.loads(NL.join(lines[a:b + 1])), 'live_rc%d' % p.returncode, tail
    except Exception as e:
        return None, 'parse_error_rc%d:%s' % (p.returncode, str(e)[:60]), tail


def build_lib(tmp):
    src, so = Path(tmp) / 'q3d.c', Path(tmp) / 'q3d.so'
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


def pool(alg, nk, per, seed):
    rnd = random.Random(seed)
    pks, by_key = [], []
    for _ in range(nk):
        with oqs.Signature(alg) as s:
            pk = s.generate_keypair()
            items = []
            for _ in range(per):
                m = bytes(rnd.getrandbits(8) for _ in range(32))
                sg = s.sign(m)
                bad = bytearray(m)
                bad[0] ^= 1
                if not s.verify(m, sg, pk) or s.verify(bytes(bad), sg, pk):
                    die('pool control failed: ' + alg)
                items.append((m, sg))
        pks.append(pk)
        by_key.append(items)
    return pks, by_key


class Block:
    def __init__(self, label, alg, shape, handle, pks, by_key, n_slots, n, slot_of, charged, seed):
        K = len(pks)
        self.label, self.alg, self.shape, self.h, self.n, self.charged = label, alg, shape, handle, n, charged
        slots = [ct.create_string_buffer(pks[s % K], len(pks[s % K])) for s in range(n_slots)]
        order = list(range(n))
        random.Random(seed).shuffle(order)
        keep, pk_p, sg_p, m_p, sl = list(slots), [], [], [], []
        for i in order:
            s = slot_of(i)
            its = by_key[s % K]
            m, sg = its[i % len(its)]
            sb, mb = ct.create_string_buffer(sg, len(sg)), ct.create_string_buffer(m, 32)
            keep += [sb, mb]
            pk_p.append(ct.addressof(slots[s]))
            sg_p.append(ct.addressof(sb))
            m_p.append(ct.addressof(mb))
            sl.append(len(sg))
        self.keep = keep
        self.pk = (ct.c_void_p * n)(*pk_p)
        self.sg = (ct.c_void_p * n)(*sg_p)
        self.m = (ct.c_void_p * n)(*m_p)
        self.sl = (ct.c_size_t * n)(*sl)
        self.t = []

    def run(self, lib):
        r = lib.run_block(self.h, self.n, self.pk, self.sg, self.sl, self.m)
        if r < 0:
            die('verify failed in %s/%s at input %d' % (self.label, self.shape, -1 - r))
        return max(1, int(r))


def shapes(label, alg, h, pks, by_key, cf, cr, seed):
    out = []
    if cf > B:
        return out
    N = B // cf
    out.append(Block(label, alg, 'spread', h, pks, by_key, N, N, lambda i: i, N * cf, seed))
    nr = (B - cf) // cr
    out.append(Block(label, alg, 'dense', h, pks, by_key, 1, 1 + nr, lambda i: 0, cf + nr * cr, seed + 1))
    m = max(1, min(8, max(2, (B // 4) // cf), B // cf))
    nr = (B - m * cf) // cr
    out.append(Block(label, alg, 'rr', h, pks, by_key, m, m + nr, lambda i, m=m: i % m, m * cf + nr * cr, seed + 2))
    return out


def z3_checks():
    r, tau, C, n, rp, rw = Real('r'), Real('tau'), Real('C'), Real('n'), Real('rp'), Real('rw')
    s = Solver()
    s.add(r > 0, tau >= 1, C >= FA_W * r * tau, n >= 0, C * n <= B, FA_W * r * tau * n > B)
    taut = str(s.check())
    s2 = Solver()
    s2.add(rp > 0, tau >= 1, C >= FA_W * rp * tau, rw > rp, n >= 0, C * n <= B, FA_W * rw * tau * n > B)
    split = str(s2.check())
    return taut, split


def main():
    T0 = time.time()
    en = set(oqs.get_enabled_sig_mechanisms())
    SLH = slh_alg(en)
    if FA not in en or ML not in en or SLH is None:
        die('anchors missing')
    taut, split = z3_checks()
    if taut != 'unsat' or split != 'sat':
        die('z3 premise', {'tautology': taut, 'split': split})
    fz = frozen_q5()
    if set(fz) != {'Q5_REF', 'Q5_FIRST', 'TAU_Q5'}:
        die('frozen Q5 constants not found in E1 source', sorted(fz))
    q5rep, q5src, q5tail = run_report(Q5)
    e1rep, e1src, e1tail = run_report(E1)
    core = pin()
    live = {r['alg']: r for r in (q5rep or {}).get('table', []) if isinstance(r, dict) and 'alg' in r}
    drift = {a: [int(fz['Q5_REF'][a]), int(live[a]['charge_ref_q5_wu'])] for a in fz['Q5_REF']
             if a in live and 'charge_ref_q5_wu' in live[a] and int(live[a]['charge_ref_q5_wu']) != int(fz['Q5_REF'][a])}
    e1 = {}
    for r in (e1rep or {}).get('table', []):
        try:
            e1[r['alg']] = dict(cf=int(r['charge_first_e1_wu']), cr=int(r['charge_ref_e1_wu']),
                                lf=Fr(str(r['load_factor'])))
        except Exception:
            pass
    cands = {}
    for a, ref in fz['Q5_REF'].items():
        if a not in en:
            continue
        sl, pl = details(a)
        wf, wr = cs(sl) + sl + cs(pl) + pl, cs(sl) + sl
        cr = max(int(ref), wr)
        cf = max(wf, int(fz['Q5_FIRST'].get(a, 0)), cr)
        sets = {'Q5': (cf, cr)}
        if a in e1:
            sets['E1'] = (max(e1[a]['cf'], wf, cr), max(e1[a]['cr'], wr))
        cands[a] = dict(tau=Fr(str(fz['TAU_Q5'][a])), wf=wf, wr=wr,
                        rhi=fr_or_none(live.get(a, {}).get('r_hi_native_vs_falcon')), sets=sets)
    if not cands:
        die('no Q5 candidate enabled in liboqs')
    ml_r = fr_or_none((q5rep or {}).get('ml_over_fa_native_max'))
    slh_r = fr_or_none((q5rep or {}).get('slh_over_fa_native_max'))
    ml_k = fr_or_none((e1rep or {}).get('ml_k'))
    slh_k = fr_or_none((e1rep or {}).get('slh_k'))

    tmp = tempfile.mkdtemp(prefix='q3d2_')
    try:
        lib = build_lib(tmp)
    except Exception as e:
        die('native build failed: %s' % str(e)[:80])
    handles, blocks, pair_blocks = {}, [], {}
    fa_pks, fa_bk = pool(FA, 8, 8, 1)
    fa2_pks, fa2_bk = pool(FA, 8, 8, 2)
    handles[FA] = lib.sig_new(FA.encode())
    fa_blocks = shapes('FA', FA, handles[FA], fa_pks, fa_bk, FA_W, FA_W, 10)
    fa_ctrl = Block('FA', FA, 'spread_ctrl', handles[FA], fa2_pks, fa2_bk, N_FA, N_FA, lambda i: i, N_FA * FA_W, 13)
    blocks += fa_blocks + [fa_ctrl]
    fa_spread = fa_blocks[0]
    fa_same = {b.shape: b for b in fa_blocks}
    jobs = [(a, 4, 8, sorted(set(c['sets'].values()))) for a, c in cands.items()]
    jobs += [(ML, 4, 8, [(ML_FIRST, ML_REF)]), (SLH, 2, 2, [(SLH_W, SLH_W)])]
    for k, (a, nk, per, pairs) in enumerate(jobs):
        pks, bk = pool(a, nk, per, 100 + k)
        handles[a] = lib.sig_new(a.encode())
        if not handles[a]:
            die('OQS_SIG_new failed: ' + a)
        for j, (cf, cr) in enumerate(pairs):
            bl = shapes(a, a, handles[a], pks, bk, cf, cr, 1000 + 100 * k + 10 * j)
            if not bl:
                die('no block fits for %s at %d/%d' % (a, cf, cr))
            for b in bl:
                if b.charged > B:
                    die('block over weight: %s/%s' % (a, b.shape))
            pair_blocks[(a, cf, cr)] = bl
            blocks += bl
    for b in blocks:
        b.run(lib)
    for rd in range(ROUNDS):
        order = list(blocks)
        random.Random(7000 + rd).shuffle(order)
        for b in order:
            b.t.append(b.run(lib))
    for h in handles.values():
        lib.sig_free(h)

    noise = max(abs(Fr(c, s) - 1) for c, s in zip(fa_ctrl.t, fa_spread.t))
    fa_per = [Fr(t, fa_spread.n) for t in fa_spread.t]

    def judge(b, tau):
        R = statistics.median([Fr(t, s) for t, s in zip(b.t, fa_spread.t)])
        Rs = statistics.median([Fr(t, s) for t, s in zip(b.t, fa_same[b.shape].t)])
        rho = statistics.median([Fr(t, b.n) / fp for t, fp in zip(b.t, fa_per)])
        Radv = R * tau
        if Radv > R_CAP * (1 + noise):
            v = 'BREAKS_1.2x_CAP'
        elif Radv > 1 + noise:
            v = 'EXCEEDS_ALL_FALCON'
        else:
            v = 'HOLDS'
        return ({'shape': b.shape, 'inputs': b.n, 'charged_wu': b.charged, 'R_vs_fa_spread': f(R),
                 'R_vs_fa_same_shape': f(Rs), 'R_adv': f(Radv), 'rho_per_verify': f(rho), 'verdict': v}, rho, v)

    sets_out = {s: {'breaks_cap': [], 'exceeds_all_falcon': []} for s in ('Q5', 'E1', 'FROZEN_V12')}
    table = []
    for a, c in cands.items():
        by_set, rhos = {}, []
        for sname, (cf, cr) in c['sets'].items():
            shp = []
            for b in pair_blocks[(a, cf, cr)]:
                d, rho, v = judge(b, c['tau'])
                rhos.append(rho)
                shp.append(d)
                tag = '%s/%s' % (a, b.shape)
                if v == 'BREAKS_1.2x_CAP':
                    sets_out[sname]['breaks_cap'].append(tag)
                if v != 'HOLDS':
                    sets_out[sname]['exceeds_all_falcon'].append(tag)
            by_set[sname] = {'charge_first_wu': cf, 'charge_ref_wu': cr, 'shapes': shp}
        rho_max = max(rhos)
        base = max([rho_max] + ([c['rhi']] if c['rhi'] is not None else []))
        lf = e1[a]['lf'] if a in e1 else Fr(1)
        cfix = ceil_fr(FA_W * base * c['tau'] * lf)
        cr_fix = max([c['wr'], cfix] + [p[1] for p in c['sets'].values()])
        cf_fix = max([c['wf'], cr_fix] + [p[0] for p in c['sets'].values()])
        pred = Fr(B // cr_fix) * base * c['tau'] * lf / N_FA
        if pred > Fr(B, FA_W * N_FA):
            die('fix charge self-check failed: ' + a, f(pred, 6))
        table.append({'alg': a, 'tau_q5': f(c['tau']), 'r_hot_q5_live': f(c['rhi']), 'rho_block_max': f(rho_max),
                      'block_over_hot': f(rho_max / c['rhi']) if c['rhi'] else None,
                      'load_factor_e1': f(lf), 'charge_first_q5_wu': c['sets']['Q5'][0],
                      'charge_ref_q5_wu': c['sets']['Q5'][1],
                      'charge_ref_e1_wu': c['sets']['E1'][1] if 'E1' in c['sets'] else None,
                      'charge_ref_rtq3d2_wu': cr_fix, 'charge_first_rtq3d2_wu': cf_fix,
                      'pred_multiple_vs_all_falcon_at_fix': f(pred, 6), 'by_set': by_set})
    anchors = []
    for a, cf, cr, rl, kk in ((ML, ML_FIRST, ML_REF, ml_r, ml_k), (SLH, SLH_W, SLH_W, slh_r, slh_k)):
        shp, rhos = [], []
        for b in pair_blocks[(a, cf, cr)]:
            d, rho, v = judge(b, Fr(1))
            rhos.append(rho)
            shp.append(d)
            tag = '%s/%s' % (a, b.shape)
            if v == 'BREAKS_1.2x_CAP':
                sets_out['FROZEN_V12']['breaks_cap'].append(tag)
            if v != 'HOLDS':
                sets_out['FROZEN_V12']['exceeds_all_falcon'].append(tag)
        rho_max = max(rhos)
        base = max([rho_max] + ([rl] if rl is not None else []))
        lf = 1 + LOAD_COEF * (kk - 1) if (kk is not None and kk > 1) else Fr(1)
        need = ceil_fr(FA_W * base * lf)
        anchors.append({'alg': a, 'frozen_ref_wu': cr, 'rho_block_max': f(rho_max), 'r_hot_q5_live': f(rl),
                        'k_e1': f(kk), 'need_wu_rtq3d2': need, 'frozen_covers': cr >= need, 'shapes': shp})

    status = {}
    for s, v in sets_out.items():
        if s == 'E1' and not e1:
            status[s] = 'NOT_RUN'
        else:
            status[s] = 'BREAKS_CAP' if v['breaks_cap'] else ('EXCEEDS_ALL_FALCON' if v['exceeds_all_falcon'] else 'HOLDS')
    frozen_short = [x['alg'] for x in anchors if not x['frozen_covers']]
    raises = sorted((t['alg'], t['charge_ref_q5_wu'], t['charge_ref_e1_wu'], t['charge_ref_rtq3d2_wu']) for t in table
                    if t['charge_ref_rtq3d2_wu'] > max(t['charge_ref_q5_wu'], t['charge_ref_e1_wu'] or 0))
    pareto_ref = sorted((t['charge_ref_rtq3d2_wu'], t['alg']) for t in table if t['charge_ref_rtq3d2_wu'] < ML_REF)
    pareto_first = sorted((t['charge_first_rtq3d2_wu'], t['alg']) for t in table if t['charge_first_rtq3d2_wu'] < ML_REF)
    verdict = 'RTQ3D2 ' + ' '.join('%s:%s' % (k, v) for k, v in status.items())
    report = {'gate': 'RT-Q3D.2 (block-shaped native re-timing of R6.5-Q5 and R6.5-E1)',
              't2291_note': 'T2291 priced stale Q4 charges with tau=1 (Q5 JSON parse failed after pinning); its breaks are not Q5 evidence.',
              'charges_source': {'q5_frozen': 'ast:E1 constants', 'q5_live': q5src, 'q5_tail': q5tail,
                                 'e1_live': e1src, 'e1_tail': e1tail, 'q5_sha16': sha(Q5), 'e1_sha16': sha(E1)},
              'q5_live_vs_frozen_ref_drift': drift, 'pinned_cpu': core, 'rounds': ROUNDS, 'R_cap': f(R_CAP, 6),
              'fa_spread_block_ms_median': round(statistics.median(fa_spread.t) / 1e6, 3),
              'falcon_ctrl_noise': f(noise),
              'z3': {'q5_lemma_same_ratio': taut, 'split_price_work_ratio': split, 'version': get_version_string()},
              'status_by_charge_set': status, 'sets': sets_out, 'table': table, 'anchors_v12': anchors,
              'frozen_v12_short': frozen_short, 'rtq3d2_raises_q5_e1_fix': raises,
              'pareto_ref_after_fix': pareto_ref, 'pareto_first_after_fix': pareto_first, 'verdict': verdict,
              'scope': 'One host, one pinned core, liboqs via compiled C. Key copies are byte copies of 2-8 real keys in distinct memory; signatures honest; grind applied via frozen Q5 tau; E1 load factor applied only in the fix rule. Not a Core acceptance test.',
              'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print('RECEIPT: RT-Q3D.2 | %s | q5 %s e1 %s | Q5 breaks %s | E1 breaks %s | v12 short %s | raises %s | pareto ref %s | noise %.4f | z3 %s/%s' % (
        verdict, q5src, e1src, sets_out['Q5']['breaks_cap'][:8], sets_out['E1']['breaks_cap'][:8], frozen_short,
        raises[:10], pareto_ref[:10], float(noise), taut, split))


if __name__ == '__main__':
    main()

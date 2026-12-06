#!/usr/bin/env python3
'''RT-Q3D: block-shaped native re-timing of SIT-BIP-0002 R6.5-Q5 charges.

Q5 (T2277) prices each small-signature candidate as C = ceil(1471 * r_hi * tau) where r_hi is a
hot-loop native ratio over 8 keys. Its joint Z3 lemma uses the same r on the price side and the
work side, so it is unsat by construction (proved below). This gate measures what the lemma
cannot: real blocks filled to <= 4,000,000 WU at Q5's live charges, timed natively.

Shapes (each input carries its own signature and message copy; order shuffled):
  spread : floor(B/C_first) first-use inputs, each with its own key copy in distinct memory
  dense  : 1 key disclosed + floor((B-C_first)/C_ref) references to it
  rr     : m in [2,8] keys disclosed + references round-robin across them
Baseline: 2,719-input all-Falcon spread block (the block behind the 1.179201x multiple).
R = T_block / T_FA_spread (paired per round, median over rounds). R_adv = R * tau (grinding).
Cap breaks if R_adv > (1.2/1.179201) * (1+noise); Q5.5's claim fails if R_adv > 1+noise.
noise = max |T_FA_spread2/T_FA_spread - 1| over rounds (independent Falcon corpus).
Fix RT-Q3D.1: C_fix = ceil(1471 * max(r_hi, rho_shapes) * tau), rho = per-verify block ratio.
Exit 0 iff the harness is valid (all verifies pass, negatives reject, Z3 checks as expected).
The verdict is reported, not used as the exit code.
'''
import ctypes as ct, json, math, os, random, statistics, subprocess, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path
import oqs
from z3 import Real, Solver, get_version_string

ROOT = Path(__file__).resolve().parents[2]
Q5 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_q5_native_density_freeze.py'
B = 4_000_000
FA, FA_W = 'Falcon-padded-512', 1471
ML, ML_FIRST, ML_REF = 'ML-DSA-44', 3973, 3907
SLH_W = 28105
HONEST_FA = Fr(1179201, 1000000)
R_CAP = Fr(6, 5) / HONEST_FA
ROUNDS = 5
Q4_FIRST = {'MAYO-1': 1926, 'MAYO-2': 3171, 'MAYO-3': 3673}
Q4_REF = {'MAYO-2': 812, 'OV-Ip': 1051, 'OV-Is': 1076, 'MAYO-1': 1600, 'OV-Ip-pkc-skc': 1859,
          'OV-Ip-pkc': 1863, 'OV-Is-pkc-skc': 2069, 'OV-Is-pkc': 2075, 'QRUOV-1q127L3-aes': 2584,
          'MAYO-3': 3407}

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
    print('FAIL: RT-Q3D harness | ' + msg)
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


def details(a):
    with oqs.Signature(a) as s:
        d = s.details
    return int(d['length_signature']), int(d['length_public_key'])


def slh_alg(en):
    for c in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'):
        if c in en:
            return c
    return None


def q5_table():
    try:
        p = subprocess.run([sys.executable, str(Q5)], cwd=str(ROOT), capture_output=True, text=True, timeout=300)
        lines = p.stdout.strip().splitlines()
        if lines and lines[-1].startswith(('PASS', 'FAIL')):
            lines = lines[:-1]
        rep = json.loads('\n'.join(lines))
        if rep.get('table'):
            return rep, 'q5_live_rc%d' % p.returncode
    except Exception as e:
        return None, 'q5_unavailable:%s' % str(e)[:60]
    return None, 'q5_no_table'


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
    core = pin()
    en = set(oqs.get_enabled_sig_mechanisms())
    SLH = slh_alg(en)
    if FA not in en or ML not in en or SLH is None:
        die('anchors missing')
    taut, split = z3_checks()
    if taut != 'unsat' or split != 'sat':
        die('z3 premise', {'tautology': taut, 'split': split})
    rep, src = q5_table()
    rows = {}
    if rep:
        for r in rep['table']:
            a = r['alg']
            if a in en:
                rh = r.get('r_hi_native_vs_falcon')
                rows[a] = dict(cf=int(r['charge_first_q5_wu']), cr=int(r['charge_ref_q5_wu']),
                               tau=Fr(str(r.get('tau', 1))), rhi=Fr(str(rh)) if rh is not None else None,
                               wr=cs(int(r['sig_B'])) + int(r['sig_B']))
    else:
        for a, cr in Q4_REF.items():
            if a in en:
                sl, pl = details(a)
                rows[a] = dict(cf=max(cs(sl) + sl + cs(pl) + pl, Q4_FIRST.get(a, 0)), cr=cr, tau=Fr(1), rhi=None, wr=cs(sl) + sl)
    if not rows:
        die('no candidate rows', src)
    ml_r = Fr(str(rep['ml_over_fa_native_max'])) if rep and rep.get('ml_over_fa_native_max') else None
    slh_r = Fr(str(rep['slh_over_fa_native_max'])) if rep and rep.get('slh_over_fa_native_max') else None
    anchors = {ML: dict(cf=ML_FIRST, cr=ML_REF, tau=Fr(1), rhi=ml_r, wr=ML_REF, frozen=True),
               SLH: dict(cf=SLH_W, cr=SLH_W, tau=Fr(1), rhi=slh_r, wr=SLH_W, frozen=True)}

    tmp = tempfile.mkdtemp(prefix='q3d_')
    try:
        lib = build_lib(tmp)
    except Exception as e:
        die('native build failed: %s' % str(e)[:80])
    handles = {}
    blocks = []
    fa_pks, fa_bk = pool(FA, 8, 8, 1)
    fa2_pks, fa2_bk = pool(FA, 8, 8, 2)
    handles[FA] = lib.sig_new(FA.encode())
    fa_blocks = shapes('FA', FA, handles[FA], fa_pks, fa_bk, FA_W, FA_W, 10)
    fa_ctrl = Block('FA', FA, 'spread_ctrl', handles[FA], fa2_pks, fa2_bk, B // FA_W, B // FA_W, lambda i: i, (B // FA_W) * FA_W, 13)
    blocks += fa_blocks + [fa_ctrl]
    fa_spread = fa_blocks[0]
    cand_blocks = {}
    allrows = dict(rows)
    allrows.update(anchors)
    for k, (a, r) in enumerate(allrows.items()):
        nk, per = (2, 2) if a == SLH else (4, 8)
        pks, bk = pool(a, nk, per, 100 + k)
        handles[a] = lib.sig_new(a.encode())
        if not handles[a]:
            die('OQS_SIG_new failed: ' + a)
        bl = shapes(a, a, handles[a], pks, bk, r['cf'], r['cr'], 1000 + 10 * k)
        for b in bl:
            if b.charged > B:
                die('block over weight: %s/%s' % (a, b.shape))
        cand_blocks[a] = bl
        blocks += bl
    for b in blocks:
        b.run(lib)
    for rd in range(ROUNDS):
        order = list(blocks)
        random.Random(7000 + rd).shuffle(order)
        for b in order:
            b.t.append(b.run(lib))

    ctrl = [Fr(c, s) for c, s in zip(fa_ctrl.t, fa_spread.t)]
    noise = max(abs(x - 1) for x in ctrl)
    fa_same = {b.shape: b for b in fa_blocks}
    fa_per = [Fr(t, fa_spread.n) for t in fa_spread.t]
    table, breaks_cap, breaks_q55 = [], [], []
    for a, bl in cand_blocks.items():
        r = allrows[a]
        tau = r['tau']
        shp, rhos = [], []
        for b in bl:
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
            if v == 'BREAKS_1.2x_CAP':
                breaks_cap.append('%s/%s' % (a, b.shape))
            if v != 'HOLDS':
                breaks_q55.append('%s/%s' % (a, b.shape))
            rhos.append(rho)
            shp.append({'shape': b.shape, 'inputs': b.n, 'charged_wu': b.charged,
                        'R_vs_fa_spread': f(R), 'R_vs_fa_same_shape': f(Rs), 'R_adv': f(Radv),
                        'rho_per_verify': f(rho), 'verdict': v})
        worst = max(rhos)
        base = max([worst] + ([r['rhi']] if r['rhi'] is not None else []))
        cfix = ceil_fr(FA_W * base * tau)
        cref_fix = max(r['wr'], cfix)
        table.append({'alg': a, 'frozen_v12': bool(r.get('frozen')), 'tau': f(tau),
                      'r_hot_q5': f(r['rhi']), 'rho_block_max': f(worst),
                      'block_over_hot': f(worst / r['rhi']) if r['rhi'] else None,
                      'charge_first_q5': r['cf'], 'charge_ref_q5': r['cr'],
                      'charge_ref_rtq3d1': max(r['cr'], cref_fix), 'raise_wu': max(0, cref_fix - r['cr']),
                      'shapes': shp})
    for h in handles.values():
        lib.sig_free(h)
    raised = sorted([(t['alg'], t['charge_ref_q5'], t['charge_ref_rtq3d1']) for t in table if t['raise_wu'] > 0])
    if breaks_cap:
        verdict = 'RTQ3D_BREAKS_CAP'
    elif breaks_q55:
        verdict = 'RTQ3D_Q55_CLAIM_FAILS_CAP_HOLDS'
    else:
        verdict = 'RTQ3D_Q5_HOLDS_BLOCK_SHAPED'
    report = {'gate': 'RT-Q3D (block-shaped native re-timing of R6.5-Q5)', 'charges_source': src,
              'pinned_cpu': core, 'rounds': ROUNDS, 'R_cap': f(R_CAP, 6),
              'fa_spread_block_ms_median': round(statistics.median(fa_spread.t) / 1e6, 3),
              'fa_dense_over_spread': f(statistics.median([Fr(d, s) for d, s in zip(fa_same['dense'].t, fa_spread.t)])),
              'falcon_ctrl_noise': f(noise),
              'z3': {'q5_lemma_same_ratio': taut, 'split_price_work_ratio': split, 'version': get_version_string()},
              'table': table, 'breaks_cap': breaks_cap, 'exceeds_all_falcon': breaks_q55,
              'rtq3d1_raises': raised, 'verdict': verdict,
              'scope': 'One host, one pinned core, liboqs via compiled C. Key copies are byte copies of 2-8 real keys in distinct memory; signatures honest, adversarial grind applied via Q5 tau. ML-DSA/SLH-DSA use tau=1 and frozen v1.2 charges. Not a Core acceptance test. Cross-CPU via T-Q3D-NATIVE-XCPU.',
              'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print('RECEIPT: RT-Q3D | %s | src %s | cap-breaks %d %s | over-all-Falcon %d | RT-Q3D.1 raises %s | noise %.4f | z3 lemma %s split %s' % (
        verdict, src, len(breaks_cap), breaks_cap[:6], len(breaks_q55), raised[:6], float(noise), taut, split))


if __name__ == '__main__':
    main()

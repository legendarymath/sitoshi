#!/usr/bin/env python3
'''Red-Team FN-DSA-S2: release gate for SIT-BIP-0002 R6.5.F6 (Falcon-512 1,471 WU, FE-1 tapleaf 0xc4 1,641 WU).

F6 (T2072) froze Falcon at 1,471 WU and FE-1 at 1,641 WU on d_max = 1.63978% (SHA3 sibling control) with the
1.05 spread rule: 1.05*d <= G_MIX(1471) = 1471*alpha - 1 = 1.76378%, so every H3 binding delta must stay at or
below 1.67979%. Red-Team T3 (T2075) independently required 1,471 WU. Every Falcon sibling load measured so far
ran as a liboqs-python loop (24.5k-28.5k verifies/s/sibling, Python overhead included). An attacker gets no
Python overhead: Bitcoin Core's -par script-check threads call native C verifiers. S2 closes the two load-model
gaps left in T2/T3 scope before Red-Team lifts its Falcon/FE-1 performance veto:
  N  siblings run a compiled C loop calling liboqs OQS_SIG_verify over 96 distinct Falcon keys.
  K  siblings run a compiled C loop over liboqs OQS_SHA3_shake256 (1,088-byte squeezes). A ground signature only
     adds HashToPoint Keccak, so an all-Keccak sibling bounds verification of ground signatures from above.
     Falls back to a hashlib SHAKE256 loop if the symbol is not exported (recorded).
  D  T3's Python 96-key load (continuity).  A  idle siblings.
Plan A/N/K/D/N/K/A, H3 unchanged, 8 primaries on one thread of 8 distinct physical cores, load only on their
siblings. Prices are recomputed on d_max over every archived delta (F6 ARCH + T3 live) and every live delta:
  R1 Falcon mixed:  1.05*d_max <= G_MIX(1471)
  R2 Falcon floor:  floor(4e6/1471) * (1 + 1.05*d_max) <= LIM
  R3 FE-1 measured: 1602*alpha + 1.5*1.05*d_max <= 1641*alpha
  R4 FE-1 rule:     F6 fe_work(1471) <= 1641*alpha
  R5 schedules:     max(r,1)*(1+1.05*d_max) <= 1+G_MIX holds for the 1-block and 8-block readers
Exit 0 iff the harness is well posed (H3 rc 0 on every run, every load worker active with 0 verify failures,
native self-tests pass or are recorded unavailable, Z3 agrees with exact arithmetic).
Verdict FNDSA_S2_RELEASED_FALCON_1471_FE1_1641 lifts the Red-Team performance veto on Falcon and FE-1.
0 consensus bytes.
'''
import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from math import ceil
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
T3P = 'implementation/redteam/fn_dsa_512_t3_mixed_model_selfload_reprice_audit.py'
F6P = 'specs/drafts/sit_bip_0002_fn_dsa_f6_contended_schedule_freeze.py'
F5P = 'specs/drafts/sit_bip_0002_fn_dsa_f5_smt_contended_reprice.py'
R69P = 'specs/drafts/sit_bip_0304_r6_9_fe1_charge_of_record_freeze.py'
BLOCK = 4_000_000
ALPHA = F(3459, 5000000)
LIM = ALPHA * BLOCK
MARGIN = F(21, 20)
ANCHOR = 1602
C_F, C_FE = 1471, 1641
G = C_F * ALPHA - 1
assert G == F(88189, 5000000)
T3_LIVE = {'T2075_A': [F('0.0133003'), F('0.0132255')],
           'T2075_D': [F('0.0161299'), F('0.0161114')],
           'T2075_V': [F('0.0161236')]}
SCHED = {1: F(1), 8: F('0.9970790279350639'), 9: F('1.0091603432916643'), 10: F('1.038887113880584')}
PLAN = ['A', 'N', 'K', 'D', 'N', 'K', 'A']
NKEYS = 96
K_CORES = 8
FAILS = []

FALCON_C = r'''
#define _GNU_SOURCE
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <oqs/oqs.h>

static void put(const char *p, long n, long b) {
    char t[4096];
    snprintf(t, sizeof t, "%s.t", p);
    FILE *f = fopen(t, "w");
    if (!f) return;
    fprintf(f, "%ld %ld", n, b);
    fclose(f);
    rename(t, p);
}

int main(int argc, char **argv) {
    if (argc < 5) return 2;
    cpu_set_t cs;
    CPU_ZERO(&cs);
    CPU_SET(atoi(argv[1]), &cs);
    if (sched_setaffinity(0, sizeof cs, &cs) != 0) return 7;
    OQS_init();
    OQS_SIG *g = OQS_SIG_new(argv[2]);
    if (!g) return 3;
    int k = atoi(argv[4]);
    if (k < 1) return 2;
    size_t lp = g->length_public_key, ls = g->length_signature;
    uint8_t *pk = malloc(lp * (size_t)k), *sk = malloc(g->length_secret_key);
    uint8_t *sig = malloc(ls * (size_t)k), *m = malloc(32 * (size_t)k);
    size_t *sl = malloc(sizeof(size_t) * (size_t)k);
    if (!pk || !sk || !sig || !m || !sl) return 4;
    for (int i = 0; i < k; i++) {
        if (OQS_SIG_keypair(g, pk + (size_t)i * lp, sk) != OQS_SUCCESS) return 4;
        OQS_randombytes(m + 32 * (size_t)i, 32);
        sl[i] = ls;
        if (OQS_SIG_sign(g, sig + (size_t)i * ls, &sl[i], m + 32 * (size_t)i, 32, sk) != OQS_SUCCESS) return 5;
    }
    if (argc > 5 && strcmp(argv[5], "selftest") == 0) {
        for (int i = 0; i < k; i++)
            if (OQS_SIG_verify(g, m + 32 * (size_t)i, 32, sig + (size_t)i * ls, sl[i], pk + (size_t)i * lp) != OQS_SUCCESS) return 6;
        m[0] ^= 1;
        if (OQS_SIG_verify(g, m, 32, sig, sl[0], pk) == OQS_SUCCESS) return 8;
        printf("ok %d %zu\n", k, ls);
        return 0;
    }
    long n = 0, b = 0, p = 0;
    put(argv[3], 0, 0);
    for (;;) {
        for (int i = 0; i < k; i++) {
            if (OQS_SIG_verify(g, m + 32 * (size_t)i, 32, sig + (size_t)i * ls, sl[i], pk + (size_t)i * lp) != OQS_SUCCESS) b++;
            n++;
        }
        if (++p % 16 == 0) put(argv[3], n, b);
    }
}
'''

KECCAK_C = r'''
#define _GNU_SOURCE
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
void OQS_SHA3_shake256(uint8_t *output, size_t outlen, const uint8_t *input, size_t inplen);

static void put(const char *p, long n) {
    char t[4096];
    snprintf(t, sizeof t, "%s.t", p);
    FILE *f = fopen(t, "w");
    if (!f) return;
    fprintf(f, "%ld 0", n);
    fclose(f);
    rename(t, p);
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    if (strcmp(argv[1], "selftest") == 0) {
        uint8_t in[32] = {0}, out[32];
        OQS_SHA3_shake256(out, 32, in, 32);
        for (int i = 0; i < 32; i++) printf("%02x", out[i]);
        printf("\n");
        return 0;
    }
    cpu_set_t cs;
    CPU_ZERO(&cs);
    CPU_SET(atoi(argv[1]), &cs);
    if (sched_setaffinity(0, sizeof cs, &cs) != 0) return 7;
    uint8_t x[32] = {0}, out[1088];
    long n = 0;
    put(argv[2], 0);
    for (;;) {
        for (int j = 0; j < 65536; j++) {
            OQS_SHA3_shake256(out, sizeof out, x, 32);
            memcpy(x, out, 32);
            n++;
        }
        put(argv[2], n);
    }
}
'''

KPY = '''import os, sys, hashlib
os.sched_setaffinity(0, {int(sys.argv[1])})
path = sys.argv[2]
open(path + '.t', 'w').write('0 0')
os.replace(path + '.t', path)
x = os.urandom(32)
n = 0
while True:
    for _ in range(4096):
        x = hashlib.shake_256(x).digest(1088)[:32]
        n += 1
    open(path + '.t', 'w').write('%d 0' % n)
    os.replace(path + '.t', path)
'''


def log(*a):
    print('[rt-fndsa-s2 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


def need(ok, msg):
    if not ok:
        FAILS.append(msg)
    return ok


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def load(p, name):
    spec = importlib.util.spec_from_file_location(name, str(ROOT / p))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def pct(x):
    return round(100 * float(x), 5)


def compile_c(src, name, tmp):
    cc = shutil.which('gcc') or shutil.which('cc')
    if not cc:
        return None, 'no C compiler'
    c = tmp / (name + '.c')
    c.write_text(src)
    exe = tmp / name
    base = [cc, '-O2', '-o', str(exe), str(c), '-I/usr/local/include']
    tails = [['-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs'],
             ['-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs', '-lcrypto', '-lpthread'],
             ['-loqs'], ['-loqs', '-lcrypto', '-lpthread']]
    err = ''
    for t in tails:
        try:
            cp = subprocess.run(base + t, capture_output=True, text=True, timeout=120)
        except Exception as e:
            err = repr(e)
            continue
        if cp.returncode == 0:
            return exe, 'linked: ' + ' '.join(t)
        err = (cp.stderr or '')[-300:]
    return None, err


def build(tmp, alg, cpu):
    info = {}
    fexe, finfo = compile_c(FALCON_C, 's2_falcon', tmp)
    info['falcon_build'] = finfo
    fok = False
    if fexe:
        try:
            cp = subprocess.run([str(fexe), str(cpu), alg, str(tmp / 'st'), '4', 'selftest'],
                                capture_output=True, text=True, timeout=120)
            fok = cp.returncode == 0 and cp.stdout.startswith('ok ')
            info['falcon_selftest'] = {'rc': cp.returncode, 'out': cp.stdout.strip()[:80]}
        except Exception as e:
            info['falcon_selftest'] = {'error': repr(e)[:200]}
    kexe, kinfo = compile_c(KECCAK_C, 's2_keccak', tmp)
    info['keccak_build'] = kinfo
    kok = False
    if kexe:
        try:
            cp = subprocess.run([str(kexe), 'selftest', 'x'], capture_output=True, text=True, timeout=60)
            ref = hashlib.shake_256(bytes(32)).hexdigest(32)
            kok = cp.returncode == 0 and cp.stdout.strip() == ref
            info['keccak_selftest'] = {'rc': cp.returncode, 'matches_hashlib': kok}
        except Exception as e:
            info['keccak_selftest'] = {'error': repr(e)[:200]}
    info['falcon_native'] = fok
    info['keccak_native'] = kok
    return (fexe if fok else None), (kexe if kok else None), info


def run_loaded(i, arm, t1, jobs, prim):
    procs, cnt = [], []
    for p, argv in jobs:
        cnt.append(p)
        procs.append(subprocess.Popen(argv, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL))
    dl = time.time() + 45
    while time.time() < dl and not all(p.exists() for p in cnt):
        time.sleep(0.1)
    ready = all(p.exists() for p in cnt)
    time.sleep(0.5)
    t_start = time.time()
    vstat = []
    rc, hj, dt = -1, {}, None
    try:
        rc, hj, dt = t1.run_h3(prim)
    finally:
        el = time.time() - t_start
        for p in cnt:
            try:
                n, bad = map(int, p.read_text().split())
            except Exception:
                n, bad = -1, -1
            vstat.append((n, bad))
        for pr in procs:
            pr.kill()
        for pr in procs:
            try:
                pr.wait(timeout=5)
            except Exception:
                pass
    M = (hj or {}).get('model') or {}
    b = M.get('binding_delta')
    row = {'arm': arm, 'rc': rc, 'verdict': (hj or {}).get('verdict'), 'runtime_s': dt,
           'binding_delta': float(b) if b is not None else None}
    need(rc == 0 and not (hj or {}).get('fails') and b is not None,
         'run %d arm %s rc %s verdict %s' % (i, arm, rc, row['verdict']))
    tot = sum(n for n, _ in vstat if n > 0)
    row['load_ready'] = ready
    row['load_ops_total'] = tot
    row['load_verifies_per_s_per_sibling'] = round(tot / max(el, 1e-9) / max(len(vstat), 1), 1)
    row['load_bad'] = sum(bd for _, bd in vstat if bd > 0)
    need(ready, 'run %d arm %s load not ready in 45 s' % (i, arm))
    need(all(n > 0 for n, _ in vstat), 'run %d arm %s idle load worker %s' % (i, arm, vstat))
    need(row['load_bad'] == 0, 'run %d arm %s load verify failures' % (i, arm))
    return row, b


def Q(x):
    import z3
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def z_single(c, w):
    import z3
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n >= 0, n * c <= BLOCK, z3.ToReal(n) * Q(w) > Q(LIM))
    return str(s.check())


def z_mixed(wf, wfe):
    import z3
    a, b = z3.Ints('a b')
    wo, xo = z3.Reals('wo xo')
    s = z3.Solver()
    s.add(a >= 0, b >= 0, wo >= 0, xo >= 0, xo <= wo * Q(ALPHA))
    s.add(z3.ToReal(a) * C_F + z3.ToReal(b) * C_FE + wo <= BLOCK)
    s.add(z3.ToReal(a) * Q(wf) + z3.ToReal(b) * Q(wfe) + xo > Q(LIM))
    return str(s.check())


def ex_single(c, w):
    return 'sat' if (BLOCK // c) * w > LIM else 'unsat'


def bail(out, why):
    out['fails'] = FAILS
    print(json.dumps(out, indent=1, default=str))
    print('FAIL: FN-DSA-S2 | %s | %s' % (why, FAILS))
    return 1


def main():
    out = {'audit': 'Red-Team FN-DSA-S2: R6.5.F6 release gate under native C sibling load',
           'file_sha256': {k: sha(p) for k, p in (('T3', T3P), ('F6', F6P), ('F5', F5P), ('R69', R69P))},
           'g_mix_1471_pct': pct(G), 'ceiling_pct': pct(G / MARGIN)}
    src = {p: ((ROOT / p).read_text(errors='replace') if (ROOT / p).exists() else '') for p in (T3P, F6P, F5P, R69P)}
    pins = {'f6_charges_1471_1641': 'C_F, C_FE = 1471, 1641' in src[F6P],
            'f6_margin_105': 'MARGIN = F(105, 100)' in src[F6P],
            'f6_alpha': 'ALPHA = F(3459, 5000000)' in src[F6P],
            'f5_charges_1471_1641': 'C_F_NEW, C_FE_NEW = 1471, 1641' in src[F5P],
            'r69_anchor_1602': '1602' in src[R69P],
            't3_present': bool(src[T3P])}
    out['pins'] = pins
    need(all(pins.values()), 'pins %s' % [k for k, v in pins.items() if not v])
    if not (src[T3P] and src[F6P]):
        return bail(out, 'sources missing')
    t3 = load(T3P, 'fndsa_t3')
    f6 = load(F6P, 'f6_freeze')
    need(f6.ALPHA == ALPHA and f6.C_F == C_F and f6.C_FE == C_FE and f6.ANCHOR == ANCHOR and F(f6.MARGIN) == MARGIN,
         'F6 constants drift')
    need(f6.fe_price(C_F) == C_FE, 'F6 FE-1 rule no longer gives 1641')
    t2 = t3.load(t3.T2P, 'fndsa_t2')
    t1 = t2.load_t1()
    alg = t2.pick_alg()
    out['alg'] = alg
    if not need(alg is not None, 'no Falcon mechanism in liboqs'):
        return bail(out, 'no falcon')
    avail = sorted(os.sched_getaffinity(0))
    pairs = {}
    for c in avail:
        s = t1.topo(c)['siblings'] or {c}
        if len(s) >= 2 and s <= set(avail):
            pairs.setdefault(min(s), sorted(s))
    if not need(len(pairs) >= K_CORES, 'fewer than %d full SMT pairs' % K_CORES):
        return bail(out, 'harness')
    chosen = sorted(pairs.values(), key=lambda s: s[0])[-K_CORES:]
    prim = {s[0] for s in chosen}
    sibs = [x for s in chosen for x in s[1:]]
    need(len({frozenset(s) for s in chosen}) == K_CORES and not (prim & set(sibs)), 'primaries share a physical core')
    out['cores'] = {'pairs': chosen, 'primary': sorted(prim), 'siblings': sibs}
    tmp = Path(tempfile.mkdtemp(prefix='fndsa_s2_'))
    fexe, kexe, binfo = build(tmp, alg, sibs[0])
    out['native'] = binfo
    log('avail %d | pairs %d | alg %s | native falcon %s | native keccak %s' % (
        len(avail), len(pairs), alg, bool(fexe), bool(kexe)))
    plan = PLAN if fexe else [a for a in PLAN if a != 'N']
    runs, vals = [], {}
    for i, arm in enumerate(plan):
        if arm in ('A', 'D'):
            row, b = t3.run_arm(i, arm, t1, t2, alg, sibs, prim, tmp)
        elif arm == 'N':
            jobs = []
            for s in sibs:
                p = tmp / ('N_%d_%d' % (i, s))
                jobs.append((p, [str(fexe), str(s), alg, str(p), str(NKEYS)]))
            row, b = run_loaded(i, arm, t1, jobs, prim)
            row['impl'] = 'liboqs OQS_SIG_verify (C), %d keys' % NKEYS
        else:
            jobs = []
            for s in sibs:
                p = tmp / ('K_%d_%d' % (i, s))
                jobs.append((p, [str(kexe), str(s), str(p)] if kexe else [sys.executable, '-c', KPY, str(s), str(p)]))
            row, b = run_loaded(i, arm, t1, jobs, prim)
            row['impl'] = 'liboqs OQS_SHA3_shake256 (C)' if kexe else 'hashlib.shake_256 (Python loop)'
        runs.append(row)
        if b is not None:
            vals.setdefault(arm, []).append(F(repr(float(b))))
        log('run %d arm %s rc %s %.1fs | binding %s%% | load %s ops/s/sib' % (
            i, arm, row['rc'], row['runtime_s'] or 0, ('%.5f' % (100 * float(b))) if b is not None else '-',
            row.get('load_verifies_per_s_per_sibling', '-')))
    FAILS.extend(t3.FAILS)
    out['h3_runs'] = runs
    if not need(all(vals.get(a) for a in set(plan)), 'missing arm measurements'):
        return bail(out, 'unmeasured')

    arch = [x for v in f6.ARCH.values() for x in v] + [x for v in T3_LIVE.values() for x in v]
    live = [x for v in vals.values() for x in v]
    d_max = max(arch + live)
    d_rob = MARGIN * d_max
    n_f = BLOCK // C_F
    fe_w = ANCHOR * ALPHA + F(3, 2) * d_rob
    ceiling = G / MARGIN
    r = {'R1_falcon_mixed': d_rob <= G,
         'R2_falcon_floor': n_f * (1 + d_rob) <= LIM,
         'R3_fe1_measured': fe_w <= C_FE * ALPHA,
         'R4_fe1_rule': f6.fe_work(C_F) <= C_FE * ALPHA}
    sched = {}
    for k, ratio in SCHED.items():
        m = max(ratio, F(1)) * (1 + d_rob)
        sched[str(k)] = {'ratio': float(ratio), 'mult': float(m), 'falcon_only_work': float(n_f * m),
                         'permitted': m <= 1 + G}
    r['R5_schedules_1_and_8_permitted'] = sched['1']['permitted'] and sched['8']['permitted']
    c_req = f6.falcon_price(d_max)
    fe_req = ANCHOR + ceil(F(3, 2) * d_rob / ALPHA)

    try:
        z = {'Z1_mixed_falcon1471_fe1641_filler': z_mixed(1 + d_rob, fe_w),
             'Z2_falcon_only_1470': z_single(1470, 1 + d_rob),
             'Z3_falcon_only_1471': z_single(C_F, 1 + d_rob),
             'Z4_fe1_only_1641': z_single(C_FE, fe_w),
             'Z5_falcon_1471_9blk': z_single(C_F, SCHED[9] * (1 + d_rob))}
    except Exception as e:
        z = {'error': repr(e)[:200]}
    exp = {'Z1_mixed_falcon1471_fe1641_filler': 'sat' if (1 + d_rob > C_F * ALPHA or fe_w > C_FE * ALPHA) else 'unsat',
           'Z2_falcon_only_1470': ex_single(1470, 1 + d_rob),
           'Z3_falcon_only_1471': ex_single(C_F, 1 + d_rob),
           'Z4_fe1_only_1641': ex_single(C_FE, fe_w),
           'Z5_falcon_1471_9blk': ex_single(C_F, SCHED[9] * (1 + d_rob))}
    need(z == exp, 'Z3 disagrees with exact arithmetic %s vs %s' % (z, exp))

    A, N, K, D = vals.get('A', []), vals.get('N', []), vals.get('K', []), vals.get('D', [])
    rate = lambda a: [x.get('load_verifies_per_s_per_sibling') for x in runs if x['arm'] == a]
    stats = {'idle_max_pct': pct(max(A)) if A else None,
             'native_falcon_max_pct': pct(max(N)) if N else None,
             'keccak_max_pct': pct(max(K)) if K else None,
             'python_96key_max_pct': pct(max(D)) if D else None,
             'native_minus_python_pp': pct(max(N) - max(D)) if (N and D) else None,
             'rates_ops_per_s_per_sibling': {a: rate(a) for a in ('N', 'K', 'D')},
             'archived_max_pct': pct(max(arch)), 'live_max_pct': pct(max(live)),
             'd_max_pct': pct(d_max), 'd_rob_pct': pct(d_rob),
             'ceiling_pct': pct(ceiling), 'headroom_pp': pct(ceiling - d_max),
             'fe1_ceiling_pct': pct((C_FE - ANCHOR) * ALPHA / (F(3, 2) * MARGIN)),
             'falcon_floor_ceiling_pct': pct((LIM / n_f - 1) / MARGIN)}
    findings = []
    if not fexe:
        verdict = 'FNDSA_S2_HOLD_NATIVE_FALCON_LOAD_UNAVAILABLE'
        findings.append({'id': 'FNDSA-S2-F4', 'blocking': True,
                         'text': 'Native C Falcon sibling load could not be built or self-tested (%s); veto stays until it runs.' % binfo.get('falcon_build')})
    elif all(r.values()):
        verdict = 'FNDSA_S2_RELEASED_FALCON_1471_FE1_1641'
    else:
        verdict = 'FNDSA_S2_F6_BROKEN_FALCON_%d_FE1_%d' % (c_req, max(fe_req, f6.fe_price(c_req)))
    findings.append({'id': 'FNDSA-S2-F1', 'blocking': not all(r.values()),
                     'text': 'd_max %.5f%% (x1.05 = %.5f%%) vs ceiling %.5f%%: rules %s. Falcon requires %d WU and FE-1 requires %d WU when priced on the measured delta.' % (
                         pct(d_max), pct(d_rob), pct(ceiling), {k: v for k, v in r.items()}, c_req, fe_req)})
    if N and D:
        findings.append({'id': 'FNDSA-S2-F2', 'blocking': False,
                         'text': 'Native C sibling verifier vs Python loop: %.5f%% vs %.5f%% (%+.5f pp); rates %s vs %s ops/s/sib.' % (
                             pct(max(N)), pct(max(D)), pct(max(N) - max(D)), rate('N'), rate('D'))})
    if K:
        findings.append({'id': 'FNDSA-S2-F3', 'blocking': False,
                         'text': 'All-Keccak sibling (upper bound for verifying ground signatures, %s): %.5f%% vs ceiling %.5f%%.' % (
                             'native liboqs' if kexe else 'hashlib fallback', pct(max(K)), pct(ceiling))})
    out.update({'stats': stats, 'rules': r, 'schedules': sched, 'z3': z, 'z3_expected': exp,
                'pricing': {'falcon_c_req': c_req, 'fe1_req_measured': fe_req, 'fe1_rule_1471': f6.fe_price(C_F)},
                'findings': findings, 'verdict': verdict, 'fails': FAILS,
                'scope': ['x86-64 RunPod host; other agents uncontrolled in every arm',
                          'H3 run unchanged; T3/T2 verdict strings hardcode 1468 and are informational',
                          'K arm bounds ground-signature sibling load by pure Keccak; real ground signatures not generated',
                          'consumer SMT microarchitectures remain with T-061/T-118', '0 consensus bytes'],
                'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(out, indent=1, default=str))
    print('%s: FN-DSA-S2 | %s | idle %s N %s K %s D %s | d_max %.5f%% ceiling %.5f%% headroom %.5f pp | Falcon req %d FE-1 req %d | z3 %s | blocking %s | %.1f s' % (
        'PASS' if not FAILS else 'FAIL', verdict, stats['idle_max_pct'], stats['native_falcon_max_pct'],
        stats['keccak_max_pct'], stats['python_96key_max_pct'], pct(d_max), pct(ceiling), pct(ceiling - d_max),
        c_req, fe_req, z, [f['id'] for f in findings if f['blocking']], out['runtime_s']))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())

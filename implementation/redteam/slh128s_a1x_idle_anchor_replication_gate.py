#!/usr/bin/env python3
'''Red-Team SLH-A1X: independent replication of the R6.5.A1 idle-anchor breach for SLH-DSA-128s.

R6.5 charges a PQ check C_a weight units so that C_a * alpha >= W_a * f(k_a), with W_a in Falcon
verifications and f(k) = 1 + 1.05 (k - 1). The record W_a comes from Turn 33 (H = 2306/1024/496,
so W_ML = 2.252 and W_SLH = 4.649). Turn 2116 (A1) re-measured W on the pod: ML 0.461, SLH 12.41.
A1 reported this as a finding and changed no charge; SLH-DSA-128s stays at 7,976 WU.

This gate does not trust A1's harness. It
  A. builds its own C timer: algorithm order shuffled every round, 16/16/8 fresh fixtures,
     tamper and wrong-message controls, warm-cache and 64 MiB cache-evicted regimes, on 4
     physical cores offset from A1's selection;
  B. times the same schemes through liboqs-python to test whether the Turn 33 record is a
     Python-call artefact;
  C. reruns A1 unchanged once and compares its SLH ratio with ours;
  D. prices SLH and ML from the conservative (max over regimes) bootstrap 97.5% bound at the
     archived k and at the MLM5 99% prediction k, and checks the block-work cap in Z3:
     demanded charge unsat, demanded-1 sat, frozen 7,976 evaluated as a finding.
Exit 0 iff build, controls, timing, Python arm and Z3/integer agreement pass. The verdict
(RTA1X_SLH_REPRICE_DEMAND_<C> or RTA1X_ANCHORS_HOLD) is the finding. 0 consensus bytes.
'''
import hashlib
import importlib.util
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr
from math import ceil
from pathlib import Path

import numpy as np
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
A1P = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_a1_idle_anchor_audit.py'
M2P = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_m2_smt_loaded_mldsa_slh_ratio.py'
NL = chr(10)
BLOCK, HONEST = 4000000, 2306
ALPHA = Fr(3459, 5000000)
LIM = Fr(6, 5) * HONEST
SPREAD = Fr(105, 100)
D_MAX = Fr(163978, 10000000)
W_FA = 1 + SPREAD * D_MAX
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3834, 'SLH': 7976}
H_REC = {'FA': 2306, 'ML': 1024, 'SLH': 496}
K = {'archive': {'ML': Fr('1.169245'), 'SLH': Fr('1.177911')},
     'p99_mlm5': {'ML': Fr('1.1899785'), 'SLH': Fr('1.1859709')}}
BASIS = 'p99_mlm5'
NAMES = {'FA': ['Falcon-padded-512', 'Falcon-512'], 'ML': ['ML-DSA-44'],
         'SLH': ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'], 'SLH2': ['SPHINCS+-SHA2-128s-simple']}
NFX = {'FA': 16, 'ML': 16, 'SLH': 8, 'SLH2': 8}
BATCH = {'FA': 96, 'ML': 192, 'SLH': 8, 'SLH2': 8}
ROUNDS, NCORES, EVICT_MB = 40, 4, 64
checks = {}

C_SRC = '''#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { OQS_SIG *s; int n; uint8_t *pk; uint8_t *sg; size_t *sl; uint8_t *m; } fx_t;
#define PK(f, i) ((f)->pk + (size_t)(i) * (f)->s->length_public_key)
#define SG(f, i) ((f)->sg + (size_t)(i) * (f)->s->length_signature)

static double now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}
static uint64_t rs = 0x9e3779b97f4a7c15ULL;
static uint64_t xr(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static volatile uint8_t *evb = NULL;
static size_t evn = 0;
static void evict(void) { for (size_t i = 0; i < evn; i += 64) evb[i] = (uint8_t)(evb[i] + 1); }

static int fx_new(fx_t *f, const char *nm, int n) {
    f->s = OQS_SIG_new(nm);
    if (!f->s || n < 1) return 0;
    f->n = n;
    f->pk = malloc((size_t)n * f->s->length_public_key);
    f->sg = malloc((size_t)n * f->s->length_signature);
    f->sl = calloc((size_t)n, sizeof(size_t));
    f->m = calloc((size_t)n, 32);
    return f->pk && f->sg && f->sl && f->m;
}

static int fx_ok(fx_t *f) {
    for (int i = 0; i < f->n; i++) {
        uint8_t *m = f->m + 32 * i;
        if (OQS_SIG_verify(f->s, m, 32, SG(f, i), f->sl[i], PK(f, i)) != OQS_SUCCESS) return 0;
        SG(f, i)[f->sl[i] / 3] ^= 4;
        int bad = OQS_SIG_verify(f->s, m, 32, SG(f, i), f->sl[i], PK(f, i)) == OQS_SUCCESS;
        SG(f, i)[f->sl[i] / 3] ^= 4;
        m[5] ^= 1;
        int bad2 = OQS_SIG_verify(f->s, m, 32, SG(f, i), f->sl[i], PK(f, i)) == OQS_SUCCESS;
        m[5] ^= 1;
        if (bad || bad2) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    OQS_init();
    if (!strcmp(argv[1], "list")) {
        for (int i = 2; i < argc; i++) printf("A %s %d%c", argv[i], OQS_SIG_alg_is_enabled(argv[i]), 10);
        return 0;
    }
    if (!strcmp(argv[1], "gen") && argc >= 5 && (argc - 3) % 2 == 0) {
        FILE *o = fopen(argv[2], "wb");
        if (!o) return 3;
        for (int a = 3; a + 1 < argc; a += 2) {
            fx_t f;
            int n = atoi(argv[a + 1]);
            if (!fx_new(&f, argv[a], n)) return 4;
            uint8_t *sk = malloc(f.s->length_secret_key);
            for (int i = 0; i < n; i++) {
                uint8_t *m = f.m + 32 * i;
                for (int j = 0; j < 32; j++) m[j] = (uint8_t)(xr() & 255);
                if (OQS_SIG_keypair(f.s, PK(&f, i), sk) != OQS_SUCCESS) return 5;
                if (OQS_SIG_sign(f.s, SG(&f, i), &f.sl[i], m, 32, sk) != OQS_SUCCESS) return 5;
            }
            free(sk);
            if (!fx_ok(&f)) return 6;
            for (int i = 0; i < n; i++) {
                uint64_t L = f.sl[i];
                fwrite(&L, 8, 1, o);
                fwrite(PK(&f, i), 1, f.s->length_public_key, o);
                fwrite(SG(&f, i), 1, L, o);
                fwrite(f.m + 32 * i, 1, 32, o);
            }
            printf("S %s %zu %zu %zu%c", argv[a], f.s->length_public_key, f.s->length_signature, f.sl[0], 10);
        }
        fclose(o);
        return 0;
    }
    if (!strcmp(argv[1], "time") && argc >= 9 && (argc - 6) % 3 == 0) {
        cpu_set_t cs;
        CPU_ZERO(&cs);
        CPU_SET(atoi(argv[2]), &cs);
        if (sched_setaffinity(0, sizeof cs, &cs) != 0) return 7;
        FILE *in = fopen(argv[3], "rb");
        if (!in) return 3;
        int rounds = atoi(argv[4]);
        int ev = atoi(argv[5]);
        int k = (argc - 6) / 3;
        fx_t *f = calloc(k, sizeof(fx_t));
        int *bt = calloc(k, sizeof(int));
        int *perm = calloc(k, sizeof(int));
        double *t = calloc(k, sizeof(double));
        for (int a = 0; a < k; a++) {
            int n = atoi(argv[7 + 3 * a]);
            if (!fx_new(&f[a], argv[6 + 3 * a], n)) return 4;
            bt[a] = atoi(argv[8 + 3 * a]);
            for (int i = 0; i < n; i++) {
                uint64_t L;
                if (fread(&L, 8, 1, in) != 1 || L > f[a].s->length_signature) return 4;
                f[a].sl[i] = (size_t)L;
                if (fread(PK(&f[a], i), 1, f[a].s->length_public_key, in) != f[a].s->length_public_key) return 4;
                if (fread(SG(&f[a], i), 1, L, in) != L) return 4;
                if (fread(f[a].m + 32 * i, 1, 32, in) != 32) return 4;
            }
            if (!fx_ok(&f[a])) return 6;
        }
        fclose(in);
        if (ev) {
            evn = (size_t)ev << 20;
            evb = malloc(evn);
            if (!evb) return 8;
            memset((void *)evb, 1, evn);
        }
        rs ^= ((uint64_t)atoi(argv[2]) + 1) * 0x2545F4914F6CDD1DULL;
        long fails = 0;
        for (int r = -2; r < rounds; r++) {
            for (int a = 0; a < k; a++) perm[a] = a;
            for (int a = k - 1; a > 0; a--) {
                int j = (int)(xr() % (uint64_t)(a + 1));
                int tmp = perm[a]; perm[a] = perm[j]; perm[j] = tmp;
            }
            for (int q = 0; q < k; q++) {
                int a = perm[q];
                fx_t *x = &f[a];
                if (ev) evict();
                double t0 = now_ns();
                for (int i = 0; i < bt[a]; i++) {
                    int j = (i + (r + 2) * 7) % x->n;
                    if (OQS_SIG_verify(x->s, x->m + 32 * j, 32, SG(x, j), x->sl[j], PK(x, j)) != OQS_SUCCESS) fails++;
                }
                t[a] = (now_ns() - t0) / bt[a];
            }
            if (r >= 0) {
                printf("R %d", r);
                for (int a = 0; a < k; a++) printf(" %.2f", t[a]);
                putchar(10);
            }
        }
        fflush(stdout);
        return fails ? 5 : 0;
    }
    return 2;
}
'''


def log(msg):
    sys.stderr.write('[rt-a1x %7.2fs] %s%s' % (time.time() - T0, msg, NL))
    sys.stderr.flush()


def need(name, cond):
    checks[name] = bool(cond)
    return bool(cond)


def load(name, p):
    spec = importlib.util.spec_from_file_location(name, str(p))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def finish(rc, verdict):
    fails = [k for k, v in checks.items() if not v]
    rc['checks'] = checks
    rc['fails'] = fails
    if fails:
        verdict = 'RTA1X_FAIL'
    rc['verdict'] = verdict
    rc['runtime_s'] = round(time.time() - T0, 1)
    print(json.dumps(rc, indent=1, default=str))
    print(('PASS' if not fails else 'FAIL') + ': SLH-A1X | ' + verdict + ' | '
          + json.dumps(rc.get('headline', {}), default=str) + ' | failed ' + str(fails)
          + ' | ' + str(rc['runtime_s']) + ' s')
    return 1 if fails else 0


def csz(n):
    return 1 if n < 253 else (3 if n <= 0xffff else 5)


def w_ref(sig):
    return 164 + 71 + csz(sig) + sig


def up6(x):
    return Fr(int(ceil(Fr(x) * 1000000)), 1000000)


def f_of(k):
    k = Fr(k)
    return 1 + SPREAD * (k - 1) if k > 1 else Fr(1)


def cpu_list(txt):
    out = []
    for part in txt.strip().split(','):
        if not part:
            continue
        if '-' in part:
            lo, hi = part.split('-')
            out.extend(range(int(lo), int(hi) + 1))
        else:
            out.append(int(part))
    return out


def phys_cores(n):
    avail = sorted(os.sched_getaffinity(0))
    seen, firsts = set(), []
    for c in avail:
        if c in seen:
            continue
        try:
            with open('/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list' % c) as fh:
                sib = cpu_list(fh.read())
        except OSError:
            sib = [c]
        seen.update(sib)
        firsts.append(c)
    pool = [c for c in firsts if c != 0] or firsts
    step = max(1, len(pool) // n)
    out = pool[step // 2::step][:n]
    return out if len(out) >= min(n, len(pool)) else pool[:n]


def build(tmp):
    cc = shutil.which('gcc') or shutil.which('cc')
    if not cc:
        return None, {'error': 'no C compiler'}
    src = tmp / 'a1x.c'
    src.write_text(C_SRC)
    exe = tmp / 'a1x'
    tails = [['-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs', '-pthread'],
             ['-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs', '-lcrypto', '-pthread'],
             ['-loqs', '-pthread'], ['-loqs', '-lcrypto', '-pthread']]
    err = ''
    for opt in (['-O3', '-march=native'], ['-O2']):
        for tail in tails:
            cp = subprocess.run([cc] + opt + ['-o', str(exe), str(src), '-I/usr/local/include'] + tail,
                                capture_output=True, text=True, timeout=180)
            if cp.returncode == 0:
                return exe, {'flags': ' '.join(opt + tail)}
            err = (cp.stderr or '')[-400:]
    return None, {'error': err}


def run(cmd, timeout):
    return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)


def boot_hi(x, rng, n=4000):
    x = np.asarray(x, dtype=float)
    idx = rng.integers(0, len(x), (n, len(x)))
    return float(np.percentile(np.median(x[idx], axis=1), 97.5))


def host_info():
    out = {}
    try:
        with open('/proc/cpuinfo') as fh:
            for ln in fh:
                if ln.startswith('model name') and 'model' not in out:
                    out['model'] = ln.split(':', 1)[1].strip()
                if ln.startswith('flags'):
                    fl = set(ln.split(':', 1)[1].split())
                    out['flags'] = {k: (k in fl) for k in ('avx2', 'avx512f', 'sha_ni', 'aes', 'bmi2')}
                    break
    except OSError:
        pass
    try:
        cfg = Path('/usr/local/include/oqs/oqsconfig.h').read_text()
        keys = ('DIST_BUILD', 'OPT_TARGET', 'USE_SHA2_OPENSSL', 'USE_SHA3_OPENSSL', 'USE_OPENSSL',
                'falcon_padded_512_avx2', 'ml_dsa_44_avx2', 'slh_dsa_pure_sha2_128s', 'sphincs_sha2_128s_simple_avx2')
        out['oqsconfig'] = [ln.strip() for ln in cfg.splitlines()
                            if ln.startswith('#define OQS_') and any(k in ln for k in keys)][:30]
    except OSError:
        out['oqsconfig'] = 'absent'
    return out


def python_arm(core, chosen):
    import warnings
    warnings.filterwarnings('ignore')
    import oqs
    saved = os.sched_getaffinity(0)
    try:
        os.sched_setaffinity(0, {core})
        rng = random.Random(2120)
        fx, ok = {}, True
        for t, n in (('FA', 8), ('ML', 8), ('SLH', 4)):
            rows = []
            for _ in range(n):
                s = oqs.Signature(chosen[t])
                pk = s.generate_keypair()
                m = bytes(rng.getrandbits(8) for _ in range(32))
                rows.append((m, s.sign(m), pk))
            v = oqs.Signature(chosen[t])
            good = all(v.verify(m, sg, pk) for m, sg, pk in rows)
            bad = v.verify(bytes(32), rows[0][1], rows[0][2])
            ok = ok and bool(good) and not bad
            fx[t] = (v, rows)
        batch = {'FA': 64, 'ML': 128, 'SLH': 4}
        per = {t: [] for t in fx}
        order = list(fx)
        for r in range(-2, 24):
            rng.shuffle(order)
            cur = {}
            for t in order:
                v, rows = fx[t]
                n = len(rows)
                t0 = time.perf_counter_ns()
                for i in range(batch[t]):
                    m, sg, pk = rows[i % n]
                    v.verify(m, sg, pk)
                cur[t] = (time.perf_counter_ns() - t0) / batch[t]
            if r >= 0:
                for t in cur:
                    per[t].append(cur[t])
        fa = np.asarray(per['FA'])
        out = {'ok': ok, 'cpu': core, 'rounds': len(per['FA']),
               't_med_ns': {t: round(float(np.median(per[t])), 1) for t in per}}
        out['r_med'] = {t: round(float(np.median(np.asarray(per[t]) / fa)), 4) for t in ('ML', 'SLH')}
        out['record_W'] = {'ML': round(2306 / 1024, 4), 'SLH': round(2306 / 496, 4)}
        out['python_reproduces_record_within_10pct'] = {
            t: abs(out['r_med'][t] / out['record_W'][t] - 1) <= 0.10 for t in ('ML', 'SLH')}
        return out
    finally:
        os.sched_setaffinity(0, saved)


def a1_cross():
    try:
        cp = run([sys.executable, str(A1P)], 900)
    except Exception as e:
        return {'ran': False, 'parsed': False, 'err': repr(e)[:200]}
    lines = (cp.stdout or '').strip().splitlines()
    tail = lines[-1] if lines else ''
    try:
        d = json.loads(NL.join(lines[:-1]))
    except Exception:
        return {'ran': True, 'rc': cp.returncode, 'parsed': False, 'tail': tail[:300]}
    m = d.get('measured', {})
    au = d.get('audit', {})
    return {'ran': True, 'rc': cp.returncode, 'parsed': True, 'verdict': d.get('verdict'),
            'r_med': {t: m.get(t, {}).get('r_med') for t in ('ML', 'SLH')},
            'r_hi95': {t: m.get(t, {}).get('r_hi95') for t in ('ML', 'SLH')},
            'C_req': {a: au.get(a, {}).get('C_req_loaded_hi95') for a in ('FA', 'ML', 'SLH')}}


def zq(charges, works):
    s = z3.Solver()
    wo = z3.Real('wo')
    s.add(wo >= 0)
    ns = {a: z3.Int('n_' + a) for a in charges}
    for a in ns:
        s.add(ns[a] >= 0)
    s.add(z3.Sum([z3.ToReal(ns[a]) * z3.RealVal(str(Fr(charges[a]))) for a in ns]) + wo <= BLOCK)
    s.add(z3.Sum([z3.ToReal(ns[a]) * z3.RealVal(str(Fr(works[a]))) for a in ns])
          + wo * z3.RealVal(str(ALPHA)) > z3.RealVal(str(LIM)))
    return str(s.check())


def blockx(C, raw, w):
    out = {}
    for nm, paid in (('charge_only', C), ('with_input_weight', max(C, raw))):
        n = BLOCK // paid
        x = (n * w + (BLOCK - n * paid) * ALPHA) / HONEST
        out[nm] = {'n': n, 'x_honest': round(float(x), 5)}
    return out


def main():
    rc = {'gate': 'Red-Team SLH-A1X: independent idle-anchor replication for SLH-DSA-128s and ML-DSA-44 under R6.5',
          'frozen': FROZEN, 'record_W': {a: round(float(Fr(H_REC['FA'], H_REC[a])), 6) for a in H_REC},
          'rule': 'C_req(a) = ceil(r_hi(a) * f(k_a) / alpha); r = t_a / t_falcon idle; cap: block work <= 1.2 * 2306 Falcon units'}
    if not need('C0_sources_present', A1P.exists() and M2P.exists()):
        return finish(rc, 'RTA1X_FAIL')
    rc['sources_sha256'] = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (A1P, M2P)}
    try:
        m2 = load('rt_a1x_m2', M2P)
        same = (m2.ALPHA == ALPHA and dict(m2.H) == H_REC and m2.W_FA == W_FA and m2.LIM == BLOCK * ALPHA)
    except Exception as e:
        same = False
        rc['m2_err'] = repr(e)[:300]
    need('C1_m2_constants_match', same)
    rc['host'] = host_info()

    tmp = Path(tempfile.mkdtemp(prefix='rta1x_'))
    exe, binfo = build(tmp)
    rc['build'] = binfo
    if not need('C2_build', exe is not None):
        return finish(rc, 'RTA1X_FAIL')
    alln = [n for ns in NAMES.values() for n in ns]
    cp = run([str(exe), 'list'] + alln, 60)
    en = {}
    for ln in cp.stdout.splitlines():
        p = ln.split()
        if len(p) == 3 and p[0] == 'A':
            en[p[1]] = p[2] == '1'
    chosen = {}
    for t, ns in NAMES.items():
        for n in ns:
            if en.get(n) and n not in chosen.values():
                chosen[t] = n
                break
    rc['algorithms'] = chosen
    if not need('C3_core_algs_enabled', all(t in chosen for t in ('FA', 'ML', 'SLH'))):
        return finish(rc, 'RTA1X_FAIL')
    tags = [t for t in NAMES if t in chosen]

    fx = tmp / 'fx.bin'
    gargs = []
    for t in tags:
        gargs += [chosen[t], str(NFX[t])]
    cp = run([str(exe), 'gen', str(fx)] + gargs, 1800)
    sizes = {}
    for ln in cp.stdout.splitlines():
        p = ln.split()
        if len(p) == 5 and p[0] == 'S':
            sizes[p[1]] = (int(p[2]), int(p[3]), int(p[4]))
    sz = {t: sizes.get(chosen[t]) for t in tags}
    rc['sizes'] = sz
    if not need('C4_gen_tamper_wrongmsg_controls', cp.returncode == 0 and all(sz[t] for t in tags)):
        rc['gen_err'] = {'rc': cp.returncode, 'stderr': (cp.stderr or '')[-300:]}
        return finish(rc, 'RTA1X_FAIL')
    need('C5_sizes', sz['ML'][:2] == (1312, 2420) and sz['FA'][0] == 897 and sz['SLH'][:2] == (32, 7856)
         and (chosen['FA'] != 'Falcon-padded-512' or sz['FA'][1] == 666))
    log('algs %s | sizes %s' % (chosen, sz))

    cores = phys_cores(NCORES)
    rc['cores'] = cores
    targ = []
    for t in tags:
        targ += [chosen[t], str(NFX[t]), str(BATCH[t])]
    regimes = {'warm': 0, 'evict64': EVICT_MB}
    rows = {g: [] for g in regimes}
    runs = []
    for c in cores:
        for g, ev in regimes.items():
            t1 = time.time()
            cp = run([str(exe), 'time', str(c), str(fx), str(ROUNDS), str(ev)] + targ, 900)
            rr = []
            for ln in cp.stdout.splitlines():
                p = ln.split()
                if p and p[0] == 'R' and len(p) == 2 + len(tags):
                    rr.append([float(x) for x in p[2:]])
            ok = cp.returncode == 0 and len(rr) == ROUNDS
            runs.append({'cpu': c, 'regime': g, 'rc': cp.returncode, 'rounds': len(rr), 's': round(time.time() - t1, 1)})
            if ok:
                arr = np.asarray(rr)
                rows[g].append(arr)
                log('core %d %s | median ns %s' % (c, g, {t: round(float(np.median(arr[:, i])), 1) for i, t in enumerate(tags)}))
            else:
                log('core %d %s FAILED rc %s rounds %d' % (c, g, cp.returncode, len(rr)))
    rc['runs'] = runs
    if not need('C6_two_clean_cores_per_regime', all(len(rows[g]) >= 2 for g in regimes)):
        return finish(rc, 'RTA1X_FAIL')
    ix = {t: i for i, t in enumerate(tags)}
    rng = np.random.default_rng(20261206 + 2120)
    meas = {}
    for g in regimes:
        A = np.vstack(rows[g])
        meas[g] = {}
        for t in tags:
            if t == 'FA':
                continue
            r = A[:, ix[t]] / A[:, ix['FA']]
            meas[g][t] = {'t_med_ns': round(float(np.median(A[:, ix[t]])), 1),
                          'fa_med_ns': round(float(np.median(A[:, ix['FA']])), 1),
                          'r_med': round(float(np.median(r)), 6), 'r_hi95': round(boot_hi(r, rng), 6),
                          'per_core_r_med': [round(float(np.median(R[:, ix[t]] / R[:, ix['FA']])), 4) for R in rows[g]]}
    rc['measured'] = meas
    r_hi = {t: up6(max(meas[g][t]['r_hi95'] for g in regimes)) for t in ('ML', 'SLH')}
    log('measured %s | conservative r_hi %s' % ({g: {t: meas[g][t]['r_med'] for t in meas[g]} for g in meas},
                                               {t: float(r_hi[t]) for t in r_hi}))

    try:
        py = python_arm(cores[0], chosen)
    except Exception as e:
        py = {'ok': False, 'err': repr(e)[:300]}
    rc['python_arm'] = py
    need('C7_python_arm_controls', py.get('ok') is True)
    log('python arm %s' % {k: py.get(k) for k in ('ok', 'r_med', 'python_reproduces_record_within_10pct')})

    a1 = a1_cross()
    rc['a1_cross'] = a1
    info = {}
    if a1.get('parsed') and a1['r_med'].get('SLH'):
        ours = min(meas[g]['SLH']['r_med'] for g in regimes)
        info['a1_slh_r_med'] = a1['r_med']['SLH']
        info['ours_slh_r_med_min_regime'] = ours
        info['a1_slh_rel_diff'] = round(abs(ours / a1['r_med']['SLH'] - 1), 5)
        info['a1_agrees_within_5pct'] = info['a1_slh_rel_diff'] <= 0.05
    rc['independence'] = info
    log('A1 cross %s | %s' % ({k: a1.get(k) for k in ('rc', 'verdict', 'r_med')}, info))

    f = {kn: {a: f_of(K[kn][a]) for a in ('ML', 'SLH')} for kn in K}
    work = {kn: {'FA': W_FA, 'ML': r_hi['ML'] * f[kn]['ML'], 'SLH': r_hi['SLH'] * f[kn]['SLH']} for kn in K}
    creqs = {kn: {a: int(ceil(work[kn][a] / ALPHA)) for a in ('FA', 'ML', 'SLH')} for kn in K}
    dem = creqs[BASIS]
    rc['pricing'] = {'k': {kn: {a: str(K[kn][a]) for a in K[kn]} for kn in K}, 'C_req': creqs, 'basis': BASIS,
                     'work_falcon_units': {kn: {a: round(float(work[kn][a]), 6) for a in work[kn]} for kn in work}}
    slh_raw = w_ref(sz['SLH'][1])
    ml_raw = w_ref(sz['ML'][1])
    blk = {'SLH_frozen_7976_p99k': blockx(FROZEN['SLH'], slh_raw, work[BASIS]['SLH']),
           'SLH_frozen_7976_archive_k': blockx(FROZEN['SLH'], slh_raw, work['archive']['SLH']),
           'SLH_demanded': blockx(dem['SLH'], slh_raw, work[BASIS]['SLH']),
           'ML_frozen_3834': blockx(FROZEN['ML'], ml_raw, work[BASIS]['ML'])}
    rc['block_work'] = blk
    rc['fee_effect'] = {'slh_min_input_wu': slh_raw, 'slh_charged_frozen': max(FROZEN['SLH'], slh_raw),
                        'slh_charged_demanded': max(dem['SLH'], slh_raw),
                        'slh_multiplier': round(max(dem['SLH'], slh_raw) / max(FROZEN['SLH'], slh_raw), 4),
                        'ml_ref_input_wu': ml_raw}

    zres, zagree = {}, True
    single = [('Q1_slh_frozen', 'SLH', FROZEN['SLH']), ('Q2_slh_demanded', 'SLH', dem['SLH']),
              ('Q3_slh_demanded_minus_1', 'SLH', dem['SLH'] - 1), ('Q4_ml_frozen', 'ML', FROZEN['ML']),
              ('Q5_ml_native_demanded', 'ML', dem['ML']), ('Q6_ml_native_minus_1', 'ML', dem['ML'] - 1),
              ('Q7_fa_frozen', 'FA', FROZEN['FA'])]
    for nm, a, C in single:
        w = work[BASIS][a]
        z = zq({a: C}, {a: w})
        zres[nm] = z
        zagree = zagree and ((z == 'sat') == (w > C * ALPHA))
    zres['Q8_table_slh_demanded'] = zq({'FA': FROZEN['FA'], 'ML': FROZEN['ML'], 'SLH': dem['SLH']}, work[BASIS])
    zres['Q9_frozen_table'] = zq({'FA': FROZEN['FA'], 'ML': FROZEN['ML'], 'SLH': FROZEN['SLH']}, work[BASIS])
    rc['z3'] = zres
    need('C8_z3_agrees_with_integer_test', zagree)
    need('C9_slh_demanded_exact', zres['Q2_slh_demanded'] == 'unsat' and zres['Q3_slh_demanded_minus_1'] == 'sat')
    log('C_req %s | z3 %s' % (creqs, zres))

    blocking, findings = [], []
    if dem['SLH'] > FROZEN['SLH']:
        blocking.append('SLHA1X-F1 SLH-DSA-128s costs %.4f Falcon verifies (hi95, worst regime; record %.4f); at k=%s the frozen '
                        '7,976 WU admits %.3fx honest work (cap 1.2); demanded %d WU'
                        % (float(r_hi['SLH']), float(Fr(2306, 496)), K[BASIS]['SLH'],
                           blk['SLH_frozen_7976_p99k']['charge_only']['x_honest'], dem['SLH']))
    if dem['ML'] > FROZEN['ML']:
        blocking.append('SLHA1X-F3 native ML-DSA-44 prices at %d WU > frozen 3,834' % dem['ML'])
    if FROZEN['SLH'] < slh_raw:
        findings.append('SLHA1X-F2 frozen SLH charge 7,976 WU is below the minimum SLH input weight %d WU; the R6.5 floor never binds for SLH' % slh_raw)
    if dem['ML'] < FROZEN['ML']:
        findings.append('SLHA1X-N1 non-blocking: native ML-DSA-44 prices at %d WU vs frozen 3,834 (%.2fx overcharge on this host); '
                        'lowering it needs the cross-CPU anchors (T-A1-ANCHOR-01) because portable non-AVX2 ML-DSA may cost more'
                        % (dem['ML'], FROZEN['ML'] / dem['ML']))
    if py.get('ok') and not all(py.get('python_reproduces_record_within_10pct', {}).values()):
        findings.append('SLHA1X-N2 liboqs-python ratios %s do not reproduce the Turn 33 record %s; the record is stale on this build'
                        % (py.get('r_med'), py.get('record_W')))
    rc['blocking'] = blocking
    rc['findings'] = findings
    rc['scope'] = ['x86-64 RunPod host; other agents and sibling hyperthreads uncontrolled',
                   'idle ratios measured here; contention via archived M4 k and the MLM5 99% prediction k',
                   'pricing uses the adopted SLH_DSA_PURE_SHA2_128S; SPHINCS+ simple reported only',
                   'FE-1 (1,641 WU) not re-measured; Falcon is the unit',
                   'cross-CPU anchors remain with V2 bounty T-A1-ANCHOR-01', '0 consensus bytes']
    rc['headline'] = {'r_hi_conservative': {t: float(r_hi[t]) for t in r_hi},
                      'record_W': {'ML': 2.252, 'SLH': 4.649},
                      'C_req_p99': dem, 'C_req_archive_k': creqs['archive'],
                      'x_honest_frozen_slh': blk['SLH_frozen_7976_p99k']['charge_only']['x_honest'],
                      'a1_slh_r_med': info.get('a1_slh_r_med'), 'python_r_med': py.get('r_med'),
                      'z3': {k: zres[k] for k in ('Q1_slh_frozen', 'Q2_slh_demanded', 'Q3_slh_demanded_minus_1', 'Q8_table_slh_demanded')},
                      'blocking': len(blocking)}
    verdict = ('RTA1X_SLH_REPRICE_DEMAND_%d' % dem['SLH']) if dem['SLH'] > FROZEN['SLH'] else (
        'RTA1X_ML_REPRICE_DEMAND_%d' % dem['ML'] if blocking else 'RTA1X_ANCHORS_HOLD')
    return finish(rc, verdict)


if __name__ == '__main__':
    sys.exit(main())

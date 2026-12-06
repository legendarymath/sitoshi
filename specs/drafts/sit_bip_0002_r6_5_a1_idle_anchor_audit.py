#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5.A1: idle anchor audit of the frozen R6.5 charge table, plus MAYO sweep pricing.

R6.5 prices a PQ check so that C_a * alpha >= W_a * f_a, where W_a = 2306/H_a is the cost of one check in
Falcon verifications (H from Turn 33) and f_a = 1 + 1.05*(k_a - 1) covers sibling-thread contention.
M2-M6 re-measured only k, the loaded/idle change in t_a/t_falcon. None of them re-measured the idle ratio
W_a on the current liboqs build. Turn 2098's idle arm (core 58) gave FA/ML/SLH = 34,246 / 15,905 / 429,530 ns,
i.e. ML = 0.464 and SLH = 12.54 Falcon verifies against record values of 2.252 and 4.649.

A1 re-measures that ratio in one compiled C process per physical core, verifying every algorithm
round-robin on the same pinned core:
  A. r_a = t_a / t_falcon per round (idle), pooled over cores; median and bootstrap 97.5% upper bound.
  B. Scheme a breaches the frozen table iff ceil(r_hi95 * f_a / alpha) > C_a. Z3 (M2's z3_joint, with a
     free filler at alpha per WU) must agree with that integer test for each scheme and for the joint table.
  C. The same rule prices MAYO-1 and MAYO-2 for a shared-key sweep (SIT-BIP-0002 section 6 references), on
     the native Falcon anchor and on a conservative cross-anchor (max over the Falcon, ML and SLH records).
     Charged weight per input = max(raw input weight, C_a), which reproduces Turn 2104's 3,973 / 2,658 WU.
The verdict (R65A1_ANCHORS_HOLD or R65A1_ANCHOR_BREACH_<schemes>) is a finding, not a pass condition.
Exit 0 iff the build, signature controls, framing, core runs and Z3/integer agreement all pass.
0 witness bytes; this file changes no charge.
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
from fractions import Fraction as Fr
from math import ceil
from pathlib import Path

import numpy as np

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
M2P = HERE / 'sit_bip_0002_r6_5_m2_smt_loaded_mldsa_slh_ratio.py'
M6P = HERE / 'sit_bip_0002_r6_5_m6_charge_table_freeze.py'
NL = chr(10)
CANDS = [('FA', ['Falcon-padded-512', 'Falcon-512']), ('ML', ['ML-DSA-44']),
         ('SLH', ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s']), ('SLH2', ['SPHINCS+-SHA2-128s-simple']),
         ('MY1', ['MAYO-1']), ('MY2', ['MAYO-2'])]
BATCH = {'FA': 128, 'ML': 256, 'SLH': 8, 'SLH2': 8, 'MY1': 128, 'MY2': 128}
NFX, ROUNDS, NCORES = 8, 40, 4
BLOCK, HONEST = 4000000, 2306
K_WORST = {'ML': Fr('1.169245'), 'SLH': Fr('1.177911')}
EXPECT_TABLE = {'FA': 1471, 'FE': 1641, 'ML': 3834, 'SLH': 7976}
SWEEP_N = [1, 2, 3, 4, 8, 16, 64, 256]
checks = {}

C_SRC = '''#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { OQS_SIG *s; int n; uint8_t **pk; uint8_t **sig; size_t *sl; uint8_t *msg; } fx_t;

static double now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static int pin(int c) {
    cpu_set_t cs;
    CPU_ZERO(&cs);
    CPU_SET(c, &cs);
    return sched_setaffinity(0, sizeof cs, &cs);
}

static int fx_new(fx_t *f, const char *nm, int n) {
    f->s = OQS_SIG_new(nm);
    if (!f->s || n < 1) return 0;
    f->n = n;
    f->pk = calloc(n, sizeof(uint8_t *));
    f->sig = calloc(n, sizeof(uint8_t *));
    f->sl = calloc(n, sizeof(size_t));
    f->msg = calloc(n, 32);
    for (int i = 0; i < n; i++) {
        f->pk[i] = malloc(f->s->length_public_key);
        f->sig[i] = malloc(f->s->length_signature);
    }
    return 1;
}

static int fx_ok(fx_t *f) {
    for (int i = 0; i < f->n; i++) {
        uint8_t *m = f->msg + 32 * i;
        if (OQS_SIG_verify(f->s, m, 32, f->sig[i], f->sl[i], f->pk[i]) != OQS_SUCCESS) return 0;
        f->sig[i][f->sl[i] / 2] ^= 1;
        int bad = OQS_SIG_verify(f->s, m, 32, f->sig[i], f->sl[i], f->pk[i]) == OQS_SUCCESS;
        f->sig[i][f->sl[i] / 2] ^= 1;
        if (bad) return 0;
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
    if (!strcmp(argv[1], "gen") && argc >= 5) {
        FILE *o = fopen(argv[2], "wb");
        if (!o) return 3;
        int n = atoi(argv[3]);
        for (int a = 4; a < argc; a++) {
            fx_t f;
            if (!fx_new(&f, argv[a], n)) return 4;
            uint8_t *sk = malloc(f.s->length_secret_key);
            for (int i = 0; i < n; i++) {
                uint8_t *m = f.msg + 32 * i;
                for (int j = 0; j < 32; j++) m[j] = (uint8_t)(a * 31 + i * 7 + j * 13);
                if (OQS_SIG_keypair(f.s, f.pk[i], sk) != OQS_SUCCESS) return 5;
                if (OQS_SIG_sign(f.s, f.sig[i], &f.sl[i], m, 32, sk) != OQS_SUCCESS) return 5;
            }
            free(sk);
            if (!fx_ok(&f)) return 6;
            for (int i = 0; i < n; i++) {
                uint64_t L = f.sl[i];
                fwrite(&L, 8, 1, o);
                fwrite(f.pk[i], 1, f.s->length_public_key, o);
                fwrite(f.sig[i], 1, L, o);
                fwrite(f.msg + 32 * i, 1, 32, o);
            }
            printf("S %s %zu %zu %zu%c", argv[a], f.s->length_public_key, f.s->length_signature, f.sl[0], 10);
        }
        fclose(o);
        return 0;
    }
    if (!strcmp(argv[1], "time") && argc >= 8 && (argc - 6) % 2 == 0) {
        if (pin(atoi(argv[2])) != 0) return 7;
        FILE *in = fopen(argv[3], "rb");
        if (!in) return 3;
        int rounds = atoi(argv[4]);
        int n = atoi(argv[5]);
        int k = (argc - 6) / 2;
        fx_t *f = calloc(k, sizeof(fx_t));
        int *bt = calloc(k, sizeof(int));
        double *t = calloc(k, sizeof(double));
        for (int a = 0; a < k; a++) {
            if (!fx_new(&f[a], argv[6 + 2 * a], n)) return 4;
            bt[a] = atoi(argv[7 + 2 * a]);
            for (int i = 0; i < n; i++) {
                uint64_t L;
                if (fread(&L, 8, 1, in) != 1 || L > f[a].s->length_signature) return 4;
                f[a].sl[i] = L;
                if (fread(f[a].pk[i], 1, f[a].s->length_public_key, in) != f[a].s->length_public_key) return 4;
                if (fread(f[a].sig[i], 1, L, in) != L) return 4;
                if (fread(f[a].msg + 32 * i, 1, 32, in) != 32) return 4;
            }
            if (!fx_ok(&f[a])) return 6;
        }
        fclose(in);
        long fails = 0;
        for (int r = -3; r < rounds; r++) {
            for (int q = 0; q < k; q++) {
                int a = ((r + 3) + q) % k;
                fx_t *x = &f[a];
                double t0 = now_ns();
                for (int i = 0; i < bt[a]; i++) {
                    int j = i % x->n;
                    if (OQS_SIG_verify(x->s, x->msg + 32 * j, 32, x->sig[j], x->sl[j], x->pk[j]) != OQS_SUCCESS) fails++;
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
    sys.stderr.write('[0002-a1 %7.2fs] %s%s' % (time.time() - T0, msg, NL))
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
        verdict = 'R65A1_FAIL'
    rc['verdict'] = verdict
    rc['runtime_s'] = round(time.time() - T0, 1)
    print(json.dumps(rc, indent=1, default=str))
    print(('PASS' if not fails else 'FAIL') + ': R6.5.A1 | ' + verdict + ' | '
          + json.dumps(rc.get('headline', {}), default=str) + ' | failed ' + str(fails)
          + ' | ' + str(rc['runtime_s']) + ' s')
    return 1 if fails else 0


def csz(n):
    return 1 if n < 253 else (3 if n <= 0xffff else 5)


def w_ref(sig):
    return 164 + 71 + csz(sig) + sig


def w_disc(pk, sig):
    return w_ref(sig) + csz(pk) + pk


def total(pk, sig, c, n):
    return max(w_disc(pk, sig), c) + (n - 1) * max(w_ref(sig), c)


def up6(x):
    return Fr(int(ceil(x * 1000000)), 1000000)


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
    return pool[::step][:n]


def build(tmp):
    cc = shutil.which('gcc') or shutil.which('cc')
    if not cc:
        return None, {'error': 'no C compiler'}
    src = tmp / 'a1.c'
    src.write_text(C_SRC)
    exe = tmp / 'a1'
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


def main():
    rc = {'spec': 'SIT-BIP-0002 R6.5.A1: idle anchor audit of the frozen v1.2 charge table; MAYO sweep pricing; 0 witness bytes',
          'rule': 'breach(a) iff ceil(r_hi95(a) * f(a) / alpha) > C(a); r = t_a / t_falcon idle, same C process, same pinned core'}
    if not need('C0_sources_present', M2P.exists() and M6P.exists()):
        return finish(rc, 'R65A1_FAIL')
    rc['sources_sha256'] = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (M2P, M6P)}
    m2 = load('r65m2_a1', M2P)
    m6 = load('r65m6_a1', M6P)
    need('C0b_m6_table_is_v12', m6.FROZEN == EXPECT_TABLE)
    alpha = m2.ALPHA

    tmp = Path(tempfile.mkdtemp(prefix='a1_'))
    exe, binfo = build(tmp)
    rc['build'] = binfo
    if not need('C1_build', exe is not None):
        return finish(rc, 'R65A1_FAIL')

    allnames = [n for _, ns in CANDS for n in ns]
    cp = run([str(exe), 'list'] + allnames, 60)
    en = {}
    for ln in cp.stdout.splitlines():
        p = ln.split()
        if len(p) == 3 and p[0] == 'A':
            en[p[1]] = p[2] == '1'
    chosen = {}
    for tag, ns in CANDS:
        for n in ns:
            if en.get(n) and n not in chosen.values():
                chosen[tag] = n
                break
    rc['algorithms'] = chosen
    if not need('C2_core_algs_enabled', all(t in chosen for t in ('FA', 'ML', 'SLH'))):
        return finish(rc, 'R65A1_FAIL')
    tags = [t for t, _ in CANDS if t in chosen]

    fx = tmp / 'fx.bin'
    cp = run([str(exe), 'gen', str(fx), str(NFX)] + [chosen[t] for t in tags], 1200)
    sizes = {}
    for ln in cp.stdout.splitlines():
        p = ln.split()
        if len(p) == 5 and p[0] == 'S':
            sizes[p[1]] = {'pk': int(p[2]), 'sig_max': int(p[3]), 'sig0': int(p[4])}
    sz = {t: sizes.get(chosen[t]) for t in tags}
    rc['sizes'] = sz
    if not need('C3_gen_and_tamper_controls_pass', cp.returncode == 0 and all(sz[t] for t in tags)):
        rc['gen_err'] = {'rc': cp.returncode, 'stderr': (cp.stderr or '')[-400:]}
        return finish(rc, 'R65A1_FAIL')
    need('C3b_ml_falcon_sizes', (sz['ML']['pk'], sz['ML']['sig_max']) == (1312, 2420) and sz['FA']['pk'] == 897
         and (chosen['FA'] != 'Falcon-padded-512' or sz['FA']['sig_max'] == 666))
    need('C4_framing_reproduces_t2104_2658_3973', w_ref(2420) == 2658 and w_disc(1312, 2420) == 3973)
    log('algs %s | sizes %s' % (chosen, {t: (sz[t]['pk'], sz[t]['sig_max']) for t in tags}))

    cores = phys_cores(NCORES)
    targ = []
    for t in tags:
        targ += [chosen[t], str(BATCH[t])]
    rows, runs = [], []
    for c in cores:
        t1 = time.time()
        cp = run([str(exe), 'time', str(c), str(fx), str(ROUNDS), str(NFX)] + targ, 900)
        rr = []
        for ln in cp.stdout.splitlines():
            p = ln.split()
            if p and p[0] == 'R' and len(p) == 2 + len(tags):
                rr.append([float(x) for x in p[2:]])
        ok = cp.returncode == 0 and len(rr) == ROUNDS
        runs.append({'cpu': c, 'rc': cp.returncode, 'rounds': len(rr), 'seconds': round(time.time() - t1, 1), 'ok': ok})
        if ok:
            arr = np.asarray(rr)
            rows.append(arr)
            log('core %d ok | median ns %s' % (c, {t: round(float(np.median(arr[:, i])), 1) for i, t in enumerate(tags)}))
        else:
            log('core %d FAILED rc %s rounds %d' % (c, cp.returncode, len(rr)))
    rc['core_runs'] = runs
    if not need('C5_two_or_more_clean_cores', len(rows) >= 2):
        return finish(rc, 'R65A1_FAIL')

    ix = {t: i for i, t in enumerate(tags)}
    rng = np.random.default_rng(20261206)
    allr = np.vstack(rows)
    meas = {}
    for t in tags:
        r = allr[:, ix[t]] / allr[:, ix['FA']]
        meas[t] = {'variant': chosen[t], 't_med_ns': round(float(np.median(allr[:, ix[t]])), 1),
                   'r_med': float(np.median(r)), 'r_hi95': 1.0 if t == 'FA' else boot_hi(r, rng),
                   'per_core_r_med': [round(float(np.median(R[:, ix[t]] / R[:, ix['FA']])), 4) for R in rows]}
    rc['measured'] = meas

    W_rec = {'FA': Fr(1), 'ML': Fr(m2.H['FA'], m2.H['ML']), 'SLH': Fr(m2.H['FA'], m2.H['SLH'])}
    f = {'FA': m2.W_FA, 'ML': m2.factor(K_WORST['ML']), 'SLH': m2.factor(K_WORST['SLH'])}
    f_my = m2.factor(max(K_WORST.values()))
    slh_tag = min([t for t in ('SLH', 'SLH2') if t in meas], key=lambda t: meas[t]['r_hi95'])
    src = {'FA': 'FA', 'ML': 'ML', 'SLH': slh_tag}
    audit, breach, over, work = {}, [], [], {}
    zok = True
    for a in ('FA', 'ML', 'SLH'):
        m = meas[src[a]]
        rhi = Fr(1) if a == 'FA' else up6(m['r_hi95'])
        rmed = Fr(1) if a == 'FA' else up6(m['r_med'])
        w = rhi * f[a]
        work[a] = w
        creq = ceil(w / alpha)
        creq_idle = ceil(rmed / alpha)
        C = EXPECT_TABLE[a]
        nblk = BLOCK // C
        z = m2.z3_joint({a: C}, {a: w})
        arith = w > C * alpha
        zok = zok and ((z == 'sat') == arith)
        audit[a] = {'variant': chosen[src[a]], 'W_record': round(float(W_rec[a]), 6), 'r_med': float(rmed),
                    'r_hi95': float(rhi), 'drift_med_over_record': round(float(rmed / W_rec[a]), 4), 'f': round(float(f[a]), 6),
                    'C_record': C, 'C_req_idle_med': creq_idle, 'C_req_loaded_hi95': creq, 'checks_per_block_at_record': nblk,
                    'x_honest_pure_block_loaded_hi95': round(float(nblk * w / HONEST), 5), 'z3_breach_query': z}
        if creq > C:
            breach.append(a)
        elif creq < C:
            over.append({'scheme': a, 'record_minus_native_wu': C - creq})
    need('C6_z3_agrees_with_integer_test', zok)
    zj = m2.z3_joint({'FA': EXPECT_TABLE['FA'], 'ML': EXPECT_TABLE['ML'], 'SLH': EXPECT_TABLE['SLH']}, work)
    need('C6b_joint_z3_agrees', (zj == 'sat') == bool(breach))
    rc['audit'] = audit
    rc['joint_table_z3_at_measured_work'] = zj
    log('audit %s | joint z3 %s' % ({a: (audit[a]['r_med'], audit[a]['C_req_loaded_hi95'], audit[a]['C_record']) for a in audit}, zj))

    mayo = {}
    for t in ('MY1', 'MY2'):
        if t not in meas:
            continue
        rhi = up6(meas[t]['r_hi95'])
        cross = {}
        for b in ('FA', 'ML', 'SLH'):
            rb = allr[:, ix[t]] / allr[:, ix[src[b]]]
            cross[b] = ceil(up6(boot_hi(rb, rng)) * W_rec[b] * f_my / alpha)
        s = sz[t]
        mayo[t] = {'variant': chosen[t], 'pk': s['pk'], 'sig': s['sig_max'], 't_med_ns': meas[t]['t_med_ns'],
                   'r_med': round(meas[t]['r_med'], 6), 'r_hi95': float(rhi), 'f': round(float(f_my), 6),
                   'C_native': ceil(rhi * f_my / alpha), 'C_cross_anchor': cross, 'C_conservative': max(cross.values()),
                   'w_ref': w_ref(s['sig_max']), 'w_disc': w_disc(s['pk'], s['sig_max'])}
    rc['mayo'] = mayo

    regimes = {'record': {'FA': EXPECT_TABLE['FA'], 'ML': EXPECT_TABLE['ML']},
               'native': {'FA': audit['FA']['C_req_loaded_hi95'], 'ML': audit['ML']['C_req_loaded_hi95']}}
    for t in mayo:
        regimes['record'][t] = mayo[t]['C_conservative']
        regimes['native'][t] = mayo[t]['C_native']
    sweep = {}
    for reg, Cs in regimes.items():
        tab = {t: [total(sz[t]['pk'], sz[t]['sig_max'], Cs[t], n) for n in SWEEP_N] for t in Cs}
        first = {}
        for t in mayo:
            first[t] = next((n for n in range(1, 1025)
                             if total(sz[t]['pk'], sz[t]['sig_max'], Cs[t], n) < total(sz['FA']['pk'], sz['FA']['sig_max'], Cs['FA'], n)), None)
        sweep[reg] = {'charges': Cs, 'n': SWEEP_N, 'total_charged_wu_by_n': tab, 'first_n_mayo_beats_falcon': first}
    rc['sweep'] = sweep

    rc['scope'] = ['x86-64 pod, one liboqs build; idle ratios only (contention via archived M4 k, MAYO via max council k)',
                   'SLH breach test uses the faster available SLH variant; a faster SLH implementation could close a breach instead of a reprice',
                   'Falcon is the unit (r=1); honest work = 2,306 Falcon checks; FE-1 not re-measured here',
                   'cross-CPU anchors (ARM64, Apple Silicon, RISC-V) are dispatched to the V2 federation']
    rc['headline'] = {'r_med': {a: audit[a]['r_med'] for a in audit}, 'W_record': {a: audit[a]['W_record'] for a in audit},
                      'C_req_loaded_hi95': {a: audit[a]['C_req_loaded_hi95'] for a in audit},
                      'x_honest_at_record': {a: audit[a]['x_honest_pure_block_loaded_hi95'] for a in audit},
                      'breach': breach, 'overcharge': over,
                      'mayo_C_native_conservative': {t: [mayo[t]['C_native'], mayo[t]['C_conservative']] for t in mayo},
                      'mayo2_beats_falcon_at_n': {reg: sweep[reg]['first_n_mayo_beats_falcon'].get('MY2') for reg in sweep}}
    verdict = ('R65A1_ANCHOR_BREACH_' + '_'.join(breach)) if breach else 'R65A1_ANCHORS_HOLD'
    return finish(rc, verdict)


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
'''Red-Team ML-DSA-M3: native self-load gate for ML-DSA-44's 3,256 WU charge (0.0243% headroom).

R6.5.M2 (T2087) showed exactly that 3,256 WU covers ML-DSA-44's work of 2306/1024 Falcon-verify units with only
0.0243% headroom, and Z3 breaks the 1.2x limit at 3,255 WU. Its live panel leaves three gaps:
  G1  No self-load arm. A block of ML-DSA inputs puts ML-DSA verifies on both hyperthreads of every script-check
      core. M2's loaded arms were Falcon verifies (V) and a Python SHA3-256 loop (S).
  G2  Python timing. M2 times every verify through liboqs-python; the shared per-call overhead pulls the
      measured ratio change k toward 1. Bitcoin Core calls the C verifier directly.
  G3  Threshold. M2 labels a cell COVERED when k <= 1 + s, but its own rule (2306/H)(1 + 1.05(k-1)) <= C*alpha
      requires k <= 1 + s/1.05 (1.0002316, not 1.0002432).
M3 times Falcon-512, ML-DSA-44 and SLH-DSA-128s in one compiled C process per physical core (liboqs
OQS_SIG_verify, identical fixtures in every arm, algorithm order rotated each round). The sibling hyperthread is
idle (A), verifies Falcon from 96 keys (V), verifies ML-DSA-44 from 96 keys (M, self-load), or runs a portable C
SHAKE128 loop with 840-byte squeezes (K, the ExpandA access shape). Plan A V M K A K M V A on 8 physical cores.
Per core, ratios t_alg/t_falcon are normalized to that core's idle median and pooled; k = loaded/idle median with a
2,000-sample bootstrap 95% CI. Pricing: the charge must cover the worst loaded arm's pooled hi95 under the 1.05
spread, C_req = ceil(W*(1+1.05(k_hi95-1))/alpha). Per-core point maxima and an idle-vs-idle null are reported but
not priced (a max over 24 noisy cells is biased upward).
Exit 0 iff the harness is well posed. MLM3_RELEASED_ML3256_SLH7859_NATIVE_SELFLOAD releases the ML-DSA headroom
item; MLM3_REPRICE_ML_<C>_SLH_<C> is a blocking reprice demand. 0 consensus bytes.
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
import warnings
from fractions import Fraction as F
from math import isfinite
from pathlib import Path

import numpy as np

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
M2P = 'specs/drafts/sit_bip_0002_r6_5_m2_smt_loaded_mldsa_slh_ratio.py'
S3P = 'implementation/redteam/fn_dsa_512_s3_native_keccak_record_closure.py'
ALPHA = F(3459, 5000000)
SPREAD = F(105, 100)
C_ML, C_SLH = 3256, 7859
PLAN = ['A', 'V', 'M', 'K', 'A', 'K', 'M', 'V', 'A']
LOADED = ('V', 'M', 'K')
ROUNDS = 300
BATCH = {'FA': 96, 'ML': 48, 'SLH': 6}
NFX = {'FA': 8, 'ML': 8, 'SLH': 2}
K_CORES = 8
IDX = {'FA': 0, 'ML': 1, 'SLH': 2}
FAILS = []

C_SRC = r'''
#define _GNU_SOURCE
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <oqs/oqs.h>

static const uint64_t RC[24] = {
  0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
  0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
  0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
  0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
  0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
  0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL};
static const int ROT[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
static const int PI[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};

static inline uint64_t rol(uint64_t x, int s) { return (x << s) | (x >> (64 - s)); }

static void keccakf(uint64_t st[25]) {
    uint64_t bc[5], t;
    for (int r = 0; r < 24; r++) {
        for (int i = 0; i < 5; i++) bc[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
        for (int i = 0; i < 5; i++) {
            t = bc[(i + 4) % 5] ^ rol(bc[(i + 1) % 5], 1);
            for (int j = 0; j < 25; j += 5) st[j + i] ^= t;
        }
        t = st[1];
        for (int i = 0; i < 24; i++) {
            int j = PI[i];
            bc[0] = st[j];
            st[j] = rol(t, ROT[i]);
            t = bc[0];
        }
        for (int j = 0; j < 25; j += 5) {
            for (int i = 0; i < 5; i++) bc[i] = st[j + i];
            for (int i = 0; i < 5; i++) st[j + i] ^= (~bc[(i + 1) % 5]) & bc[(i + 2) % 5];
        }
        st[0] ^= RC[r];
    }
}

static void shake(uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen, size_t R) {
    uint64_t st[25];
    uint8_t *b = (uint8_t *)st;
    memset(st, 0, sizeof st);
    while (inlen >= R) {
        for (size_t i = 0; i < R; i++) b[i] ^= in[i];
        keccakf(st);
        in += R;
        inlen -= R;
    }
    for (size_t i = 0; i < inlen; i++) b[i] ^= in[i];
    b[inlen] ^= 0x1F;
    b[R - 1] ^= 0x80;
    keccakf(st);
    for (;;) {
        size_t n = outlen < R ? outlen : R;
        memcpy(out, b, n);
        out += n;
        outlen -= n;
        if (!outlen) break;
        keccakf(st);
    }
}

static int pin(int cpu) {
    cpu_set_t cs;
    CPU_ZERO(&cs);
    CPU_SET(cpu, &cs);
    return sched_setaffinity(0, sizeof cs, &cs);
}

static double now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

typedef struct { OQS_SIG *s; int n; uint8_t **pk; uint8_t **sig; size_t *slen; uint8_t *msg; } fx_t;

static int fx_alloc(fx_t *f, const char *name, int n) {
    f->s = OQS_SIG_new(name);
    if (!f->s || n < 1) return 0;
    f->n = n;
    f->pk = calloc(n, sizeof(uint8_t *));
    f->sig = calloc(n, sizeof(uint8_t *));
    f->slen = calloc(n, sizeof(size_t));
    f->msg = calloc(n, 32);
    for (int i = 0; i < n; i++) {
        f->pk[i] = malloc(f->s->length_public_key);
        f->sig[i] = malloc(f->s->length_signature);
    }
    return 1;
}

static int fx_make(fx_t *f, const char *name, int n, int tag) {
    if (!fx_alloc(f, name, n)) return 0;
    uint8_t *sk = malloc(f->s->length_secret_key);
    for (int i = 0; i < n; i++) {
        uint8_t *m = f->msg + 32 * i;
        for (int j = 0; j < 32; j++) m[j] = (uint8_t)(tag * 31 + i * 7 + j * 13);
        if (OQS_SIG_keypair(f->s, f->pk[i], sk) != OQS_SUCCESS) return 0;
        if (OQS_SIG_sign(f->s, f->sig[i], &f->slen[i], m, 32, sk) != OQS_SUCCESS) return 0;
    }
    free(sk);
    return 1;
}

static int fx_check(fx_t *f) {
    for (int i = 0; i < f->n; i++) {
        uint8_t *m = f->msg + 32 * i;
        if (OQS_SIG_verify(f->s, m, 32, f->sig[i], f->slen[i], f->pk[i]) != OQS_SUCCESS) return 0;
        f->sig[i][f->slen[i] / 2] ^= 1;
        int bad = OQS_SIG_verify(f->s, m, 32, f->sig[i], f->slen[i], f->pk[i]) == OQS_SUCCESS;
        f->sig[i][f->slen[i] / 2] ^= 1;
        if (bad) return 0;
    }
    return 1;
}

static void fx_write(FILE *o, fx_t *f) {
    uint32_t n = (uint32_t)f->n;
    fwrite(&n, 4, 1, o);
    for (int i = 0; i < f->n; i++) {
        uint64_t L = f->slen[i];
        fwrite(&L, 8, 1, o);
        fwrite(f->pk[i], 1, f->s->length_public_key, o);
        fwrite(f->sig[i], 1, L, o);
        fwrite(f->msg + 32 * i, 1, 32, o);
    }
}

static int fx_read(FILE *in, fx_t *f, const char *name) {
    uint32_t n;
    if (fread(&n, 4, 1, in) != 1) return 0;
    if (!fx_alloc(f, name, (int)n)) return 0;
    for (int i = 0; i < f->n; i++) {
        uint64_t L;
        if (fread(&L, 8, 1, in) != 1 || L > f->s->length_signature) return 0;
        f->slen[i] = L;
        if (fread(f->pk[i], 1, f->s->length_public_key, in) != f->s->length_public_key) return 0;
        if (fread(f->sig[i], 1, L, in) != L) return 0;
        if (fread(f->msg + 32 * i, 1, 32, in) != 32) return 0;
    }
    return 1;
}

static void put(const char *p, long n, long fails) {
    char t[4096];
    snprintf(t, sizeof t, "%s.t", p);
    FILE *f = fopen(t, "w");
    if (!f) return;
    fprintf(f, "%ld %ld", n, fails);
    fclose(f);
    rename(t, p);
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    OQS_init();
    if (!strcmp(argv[1], "selftest")) {
        uint8_t a[34], o[840];
        for (int i = 0; i < 34; i++) a[i] = (uint8_t)(i * 5 + 3);
        shake(o, sizeof o, a, sizeof a, 168);
        for (size_t i = 0; i < sizeof o; i++) printf("%02x", o[i]);
        putchar(10);
        return 0;
    }
    if (!strcmp(argv[1], "gen") && argc == 9) {
        const char *nm[3] = {argv[3], argv[4], argv[5]};
        FILE *o = fopen(argv[2], "wb");
        if (!o) return 3;
        for (int a = 0; a < 3; a++) {
            fx_t f;
            if (!fx_make(&f, nm[a], atoi(argv[6 + a]), a + 1)) return 4;
            if (!fx_check(&f)) return 5;
            fx_write(o, &f);
            printf("%s pk=%zu sig=%zu max=%zu", nm[a], f.s->length_public_key, f.slen[0], f.s->length_signature);
            putchar(10);
        }
        fclose(o);
        return 0;
    }
    if (!strcmp(argv[1], "time") && argc == 11) {
        if (pin(atoi(argv[2])) != 0) return 7;
        const char *nm[3] = {argv[4], argv[5], argv[6]};
        int rounds = atoi(argv[7]);
        int bt[3] = {atoi(argv[8]), atoi(argv[9]), atoi(argv[10])};
        FILE *in = fopen(argv[3], "rb");
        if (!in) return 3;
        fx_t f[3];
        for (int a = 0; a < 3; a++)
            if (!fx_read(in, &f[a], nm[a]) || !fx_check(&f[a])) return 4;
        fclose(in);
        long fails = 0;
        double t[3] = {0, 0, 0};
        for (int r = -3; r < rounds; r++) {
            for (int q = 0; q < 3; q++) {
                int a = ((r + 3) + q) % 3;
                fx_t *x = &f[a];
                double t0 = now_ns();
                for (int i = 0; i < bt[a]; i++) {
                    int j = i % x->n;
                    if (OQS_SIG_verify(x->s, x->msg + 32 * j, 32, x->sig[j], x->slen[j], x->pk[j]) != OQS_SUCCESS) fails++;
                }
                t[a] = (now_ns() - t0) / bt[a];
            }
            if (r >= 0) {
                printf("%d %.2f %.2f %.2f", r, t[0], t[1], t[2]);
                putchar(10);
            }
        }
        fflush(stdout);
        return fails ? 5 : 0;
    }
    if (!strcmp(argv[1], "load") && argc == 6) {
        if (pin(atoi(argv[2])) != 0) return 7;
        long n = 0, fails = 0;
        if (!strcmp(argv[3], "K")) {
            uint8_t x[34] = {0}, out[840];
            put(argv[5], 0, 0);
            for (;;) {
                for (int j = 0; j < 2048; j++) {
                    shake(out, sizeof out, x, sizeof x, 168);
                    memcpy(x, out, 34);
                    n++;
                }
                put(argv[5], n, 0);
            }
        }
        fx_t f;
        if (!fx_make(&f, argv[4], 96, 9) || !fx_check(&f)) {
            put(argv[5], 0, 1);
            return 4;
        }
        put(argv[5], 0, 0);
        for (;;) {
            for (int j = 0; j < f.n; j++)
                if (OQS_SIG_verify(f.s, f.msg + 32 * j, 32, f.sig[j], f.slen[j], f.pk[j]) != OQS_SUCCESS) fails++;
            n += f.n;
            put(argv[5], n, fails);
        }
    }
    return 2;
}
'''


def log(*a):
    print('[rt-mlm3 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


def need(ok, msg):
    if not ok:
        FAILS.append(msg)
    return ok


def load(p, name):
    spec = importlib.util.spec_from_file_location(name, str(ROOT / p))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def pct(x):
    return round(100 * float(x), 5)


def bail(out, why):
    out['fails'] = FAILS
    print(json.dumps(out, indent=1, default=str))
    print('FAIL: ML-DSA-M3 | %s | %s' % (why, FAILS))
    return 1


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


def smt_pairs():
    avail = sorted(os.sched_getaffinity(0))
    aset = set(avail)
    seen = set()
    pairs = []
    for c in avail:
        if c in seen:
            continue
        try:
            with open('/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list' % c) as fh:
                sib = cpu_list(fh.read())
        except OSError:
            continue
        if len(sib) == 2 and set(sib) <= aset and not (set(sib) & seen):
            pairs.append(sorted(sib))
            seen.update(sib)
    return pairs, len(avail)


def build(tmp):
    cc = shutil.which('gcc') or shutil.which('cc')
    if not cc:
        return None, {'error': 'no C compiler'}
    src = tmp / 'm3.c'
    src.write_text(C_SRC)
    exe = tmp / 'm3'
    tails = [['-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs'],
             ['-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs', '-lcrypto', '-lpthread'],
             ['-loqs'], ['-loqs', '-lcrypto', '-lpthread']]
    err = ''
    for opt in (['-O3', '-march=native'], ['-O2']):
        for tail in tails:
            cp = subprocess.run([cc] + opt + ['-o', str(exe), str(src), '-I/usr/local/include'] + tail,
                                capture_output=True, text=True, timeout=180)
            if cp.returncode == 0:
                return exe, {'flags': ' '.join(opt + tail)}
            err = (cp.stderr or '')[-400:]
    return None, {'error': err}


def status(p):
    try:
        a = p.read_text().split()
        return int(a[0]), int(a[1])
    except Exception:
        return None


def run_arm(i, arm, exe, names, fxp, chosen, tmp):
    row = {'i': i, 'arm': arm, 'rc': {}, 'rounds': {}}
    loaders = []
    data = {}
    c0 = []
    try:
        if arm != 'A':
            for prim, sib in chosen:
                st = tmp / ('st_%d_%d' % (i, sib))
                kind = 'K' if arm == 'K' else 'V'
                nm = '-' if arm == 'K' else names['FA' if arm == 'V' else 'ML']
                p = subprocess.Popen([str(exe), 'load', str(sib), kind, nm, str(st)],
                                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                loaders.append((p, st))
            dl = time.time() + 120
            while time.time() < dl:
                ss = [status(st) for _, st in loaders]
                if all(s is not None and s[0] > 0 for s in ss) or any(p.poll() is not None for p, _ in loaders):
                    break
                time.sleep(0.05)
            time.sleep(0.2)
            c0 = [status(st) for _, st in loaders]
        t0 = time.time()
        procs = [(prim, subprocess.Popen([str(exe), 'time', str(prim), str(fxp), names['FA'], names['ML'], names['SLH'],
                                          str(ROUNDS), str(BATCH['FA']), str(BATCH['ML']), str(BATCH['SLH'])],
                                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True))
                 for prim, _ in chosen]
        for prim, p in procs:
            o, _e = p.communicate(timeout=900)
            row['rc'][prim] = p.returncode
            rows = []
            for ln in o.splitlines():
                fs = ln.split()
                if len(fs) == 4 and fs[0].isdigit():
                    rows.append([float(x) for x in fs[1:]])
            data[prim] = rows
            row['rounds'][prim] = len(rows)
        dt = time.time() - t0
        row['runtime_s'] = round(dt, 2)
        if loaders:
            c1 = [status(st) for _, st in loaders]
            alive = all(p.poll() is None for p, _ in loaders)
            okc = all(a is not None and b is not None and b[0] > a[0] for a, b in zip(c0, c1))
            row['loader_alive'] = alive
            row['loader_rate_per_s'] = [round((b[0] - a[0]) / dt, 1) if (a and b) else None for a, b in zip(c0, c1)]
            row['loader_fails'] = sum(b[1] for b in c1 if b)
            row['loader_ok'] = bool(alive and okc and row['loader_fails'] == 0)
    finally:
        for p, _ in loaders:
            if p.poll() is None:
                p.kill()
            p.wait()
    return row, data


def main():
    out = {'audit': 'Red-Team ML-DSA-M3: native self-load gate for ML-DSA-44 3,256 WU and SLH-DSA-128s 7,859 WU'}
    for p in (M2P, S3P):
        if not need((ROOT / p).exists(), 'missing ' + p):
            return bail(out, 'sources missing')
    out['file_sha256'] = {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in (M2P, S3P)}
    m2 = load(M2P, 'r65m2')
    s_ml = m2.SL['ML_3256']
    pins = {'m2_charges': (m2.C_FA, m2.C_FE, m2.C_ML, m2.C_SLH) == (1471, 1641, C_ML, C_SLH),
            'm2_alpha': m2.ALPHA == ALPHA,
            'm2_units': (m2.H['FA'], m2.H['ML'], m2.H['SLH']) == (2306, 1024, 496),
            'm2_static_checks': all(m2.checks.values()),
            'ml_slack_exact': s_ml == F(C_ML) * ALPHA / F(2306, 1024) - 1,
            'm2_spread': m2.SPREAD == SPREAD}
    out['pins'] = pins
    need(all(pins.values()), 'pins %s' % [k for k, v in pins.items() if not v])
    thr_rule = 1 + s_ml / SPREAD
    thr_m2 = 1 + s_ml
    out['thresholds'] = {'ml_slack_pct': pct(s_ml), 'k_max_rule': float(thr_rule), 'k_max_m2_label': float(thr_m2),
                         'slh_slack_7859_pct': pct(m2.SL['SLH_7859'])}
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        import oqs
    enabled = set(oqs.get_enabled_sig_mechanisms())
    names = {'FA': m2.pick(enabled, m2.FA_NAMES), 'ML': m2.pick(enabled, m2.ML_NAMES),
             'SLH': m2.pick(enabled, m2.SLH_NAMES)}
    out['algorithms'] = names
    if not need(all(names.values()), 'algorithm missing %s' % names):
        return bail(out, 'algorithms')
    pairs, navail = smt_pairs()
    out['logical_cpus'] = navail
    out['full_smt_pairs'] = len(pairs)
    if not need(len(pairs) >= K_CORES, 'fewer than %d full SMT pairs' % K_CORES):
        return bail(out, 'harness')
    chosen = [(x[0], x[1]) for x in sorted(pairs, key=lambda x: x[0])[-K_CORES:]]
    out['cores'] = chosen
    tmp = Path(tempfile.mkdtemp(prefix='mlm3_'))
    exe, binfo = build(tmp)
    out['build'] = binfo
    if not need(exe is not None, 'native harness build failed'):
        return bail(out, 'build')
    cp = subprocess.run([str(exe), 'selftest'], capture_output=True, text=True, timeout=60)
    ref = hashlib.shake_128(bytes((i * 5 + 3) & 255 for i in range(34))).hexdigest(840)
    kself = cp.returncode == 0 and cp.stdout.split()[:1] == [ref]
    out['keccak_selftest_shake128_840B'] = kself
    if not need(kself, 'portable SHAKE128 selftest mismatch'):
        return bail(out, 'keccak')
    fxp = tmp / 'fx.bin'
    cp = subprocess.run([str(exe), 'gen', str(fxp), names['FA'], names['ML'], names['SLH'],
                         str(NFX['FA']), str(NFX['ML']), str(NFX['SLH'])], capture_output=True, text=True, timeout=600)
    out['fixtures'] = {'rc': cp.returncode, 'lines': cp.stdout.splitlines()[:3], 'tampered_rejected': cp.returncode == 0}
    if not need(cp.returncode == 0, 'fixture generation/verification failed rc %s' % cp.returncode):
        return bail(out, 'fixtures')
    log('cores %s | build %s | keccak %s | fixtures %s' % (chosen, binfo.get('flags'), kself, out['fixtures']['lines']))

    runs, arms = [], []
    for i, arm in enumerate(PLAN):
        row, data = run_arm(i, arm, exe, names, fxp, chosen, tmp)
        runs.append(row)
        arms.append((arm, data))
        ok = (len(row['rc']) == K_CORES and all(v == 0 for v in row['rc'].values())
              and all(n == ROUNDS for n in row['rounds'].values()))
        need(ok, 'arm %d %s rc %s rounds %s' % (i, arm, row['rc'], row['rounds']))
        if arm != 'A':
            need(row.get('loader_ok'), 'arm %d %s loader inactive or failing' % (i, arm))
        c = chosen[0][0]
        med = [round(float(np.median([r[j] for r in data.get(c, [[1, 1, 1]])])), 1) for j in range(3)]
        log('run %d arm %s rc %s %.1fs | core %d median ns FA/ML/SLH %s | load %s/s' % (
            i, arm, sorted(set(row['rc'].values())), row.get('runtime_s', 0), c, med, row.get('loader_rate_per_s', '-')))
    out['runs'] = runs
    if FAILS:
        return bail(out, 'harness')

    prims = [c for c, _ in chosen]
    a_idx = [j for j, (arm, _) in enumerate(arms) if arm == 'A']

    def cat(c, which, only=None):
        rows = []
        for j, (arm, d) in enumerate(arms):
            if arm == which and (only is None or j in only):
                rows.extend(d[c])
        return rows

    def rat(rows, a):
        return [r[IDX[a]] / r[0] for r in rows]

    rng = np.random.default_rng(20911)
    per = {}
    for c in prims:
        idle = cat(c, 'A')
        rec = {'FA_idle_ns': round(float(np.median([r[0] for r in idle])), 1),
               'ML_idle_ns': round(float(np.median([r[1] for r in idle])), 1),
               'SLH_idle_ns': round(float(np.median([r[2] for r in idle])), 1)}
        for alg in ('ML', 'SLH'):
            base = rat(idle, alg)
            rec[alg + '_idle_ratio_to_falcon'] = round(float(np.median(base)), 6)
            first = rat(arms[a_idx[0]][1][c], alg)
            last = rat(arms[a_idx[-1]][1][c], alg)
            rec[alg + '_idle_drift_k'] = round(float(np.median(last) / np.median(first)), 6)
            for arm in LOADED:
                k, lo, hi = m2.boot_k(base, rat(cat(c, arm), alg), rng)
                rec[alg + '_k_' + arm] = [round(k, 6), round(lo, 6), round(hi, 6)]
        for arm in LOADED:
            rec['FA_abs_slowdown_' + arm] = round(float(np.median([r[0] for r in cat(c, arm)])) / rec['FA_idle_ns'], 6)
        per[c] = rec
    out['per_core'] = per
    flat = []
    for rec in per.values():
        for v in rec.values():
            flat.extend(v if isinstance(v, list) else [v])
    need(all(isfinite(x) and x > 0 for x in flat), 'non-finite or non-positive statistic')

    def pooled(alg, which, base_only=None, test_only=None):
        b_all, t_all = [], []
        for c in prims:
            b = np.asarray(rat(cat(c, 'A', base_only), alg))
            t = np.asarray(rat(cat(c, which, test_only), alg))
            mb = float(np.median(b))
            b_all.extend(b / mb)
            t_all.extend(t / mb)
        return m2.boot_k(b_all, t_all, rng)

    pool = {}
    for alg in ('ML', 'SLH'):
        pool[alg] = {arm: [round(x, 7) for x in pooled(alg, arm)] for arm in LOADED}
        pool[alg]['null_idle_last_vs_first2'] = [round(x, 7) for x in pooled(
            alg, 'A', base_only=set(a_idx[:-1]), test_only={a_idx[-1]})]
    out['pooled_k'] = pool

    W = {'ML': m2.W_ML, 'SLH': m2.W_SLH}
    C = {'ML': C_ML, 'SLH': C_SLH}
    price, worst = {}, {}
    for alg in ('ML', 'SLH'):
        arm_hi = max(LOADED, key=lambda a: pool[alg][a][2])
        arm_pt = max(LOADED, key=lambda a: pool[alg][a][0])
        k_hi = pool[alg][arm_hi][2]
        k_pt = pool[alg][arm_pt][0]
        k_lo = max(pool[alg][a][1] for a in LOADED)
        cells = [(per[c][alg + '_k_' + arm][0], c, arm) for c in prims for arm in LOADED]
        cmax = max(cells)
        worst[alg] = {'pooled_hi95_max': k_hi, 'pooled_hi95_arm': arm_hi, 'pooled_point_max': k_pt,
                      'pooled_point_arm': arm_pt, 'pooled_lo95_max': k_lo,
                      'per_core_point_max_unpriced': [cmax[0], cmax[1], cmax[2]]}
        price[alg] = {'record': C[alg], 'c_req_hi95': m2.creq(k_hi, W[alg]), 'c_req_point': m2.creq(k_pt, W[alg]),
                      'c_req_lo95': m2.creq(k_lo, W[alg]),
                      'c_req_per_core_point_max_unpriced': m2.creq(cmax[0], W[alg])}
    out['worst'] = worst
    out['pricing'] = price
    mislabel = sum(1 for c in prims for arm in LOADED
                   if float(thr_rule) < per[c]['ML_k_' + arm][2] <= float(thr_m2))

    wk = dict(m2.WK, ML=m2.W_ML * m2.factor(worst['ML']['pooled_hi95_max']),
              SLH=m2.W_SLH * m2.factor(worst['SLH']['pooled_hi95_max']))
    z_rec = m2.z3_joint(m2.CH, wk)
    exp_rec = 'sat' if any(wk[a] > m2.CH[a] * ALPHA for a in m2.CH) else 'unsat'
    fix = dict(m2.CH, ML=max(C_ML, price['ML']['c_req_hi95']), SLH=max(C_SLH, price['SLH']['c_req_hi95']))
    z_fix = m2.z3_joint(fix, wk)
    out['z3'] = {'Z1_record_at_hi95': z_rec, 'Z1_expected': exp_rec, 'Z2_at_required_charges': z_fix,
                 'required_charges': {'ml_dsa_44': fix['ML'], 'slh_dsa_128s': fix['SLH']}}
    need(z_rec == exp_rec, 'Z3 record solve %s disagrees with exact arithmetic %s' % (z_rec, exp_rec))
    need(z_fix == 'unsat', 'Z3 still finds a >1.2x block at the required charges')

    ml_ok = price['ML']['c_req_hi95'] <= C_ML
    slh_ok = price['SLH']['c_req_hi95'] <= C_SLH
    breach = price['ML']['c_req_lo95'] > C_ML
    if ml_ok and slh_ok:
        verdict = 'MLM3_RELEASED_ML3256_SLH7859_NATIVE_SELFLOAD'
    else:
        verdict = 'MLM3_REPRICE_ML_%d_SLH_%d' % (fix['ML'], fix['SLH'])
    pm, ps = pool['ML'], pool['SLH']
    findings = [
        {'id': 'MLM3-F1', 'blocking': not ml_ok,
         'text': 'ML-DSA-44 pooled k (8 cores, native C): V %s M %s K %s; worst hi95 %.7f (%s) vs rule limit %.7f. C_req hi95 %d, point %d vs record %d. Significant breach (lo95 priced above record): %s.' % (
             pm['V'], pm['M'], pm['K'], worst['ML']['pooled_hi95_max'], worst['ML']['pooled_hi95_arm'],
             float(thr_rule), price['ML']['c_req_hi95'], price['ML']['c_req_point'], C_ML, breach)},
        {'id': 'MLM3-F2', 'blocking': not slh_ok,
         'text': 'SLH-DSA-128s pooled k: V %s M %s K %s; C_req hi95 %d vs record %d (slack %.3f%%).' % (
             ps['V'], ps['M'], ps['K'], price['SLH']['c_req_hi95'], C_SLH, pct(m2.SL['SLH_7859']))},
        {'id': 'MLM3-F3', 'blocking': False,
         'text': 'Self-load gap G1: ML-DSA k under ML-DSA sibling %.7f vs Falcon sibling %.7f (M2 had no M arm).' % (
             pm['M'][0], pm['V'][0])},
        {'id': 'MLM3-F4', 'blocking': False,
         'text': 'Threshold gap G3: M2 labels COVERED up to k %.7f; its rule allows k %.7f. Per-core cells in that band here: %d.' % (
             float(thr_m2), float(thr_rule), mislabel)},
        {'id': 'MLM3-F5', 'blocking': False,
         'text': 'Noise floor: idle-vs-idle pooled k %s (ML). Per-core point max %s would price %d WU; reported, not priced (max over 24 noisy cells).' % (
             pm['null_idle_last_vs_first2'], worst['ML']['per_core_point_max_unpriced'],
             price['ML']['c_req_per_core_point_max_unpriced'])}]
    out.update({'findings': findings, 'verdict': verdict, 'fails': FAILS,
                'scope': ['x86-64 RunPod host; other agents uncontrolled in every arm',
                          'unit is a plain Falcon verify under the same load; Falcon grinding stays priced by F6/S3 (1,471 WU)',
                          'K arm is SHAKE128 with 840-byte squeezes (ExpandA shape), not a full ML-DSA verify',
                          'consumer SMT microarchitectures remain with T-118M', '0 consensus bytes'],
                'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(out, indent=1, default=str))
    print('%s: ML-DSA-M3 | %s | ML k V %s M %s K %s null %s | rule k<=%.7f | ML C_req hi95 %d pt %d | SLH C_req hi95 %d | mislabel %d | z3 %s/%s | blocking %s | %.1f s' % (
        'PASS' if not FAILS else 'FAIL', verdict, pm['V'], pm['M'], pm['K'], pm['null_idle_last_vs_first2'],
        float(thr_rule), price['ML']['c_req_hi95'], price['ML']['c_req_point'], price['SLH']['c_req_hi95'],
        mislabel, z_rec, z_fix, [f['id'] for f in findings if f['blocking']], out['runtime_s']))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())

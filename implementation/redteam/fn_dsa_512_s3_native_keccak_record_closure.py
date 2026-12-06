#!/usr/bin/env python3
'''Red-Team FN-DSA-S3: native-Keccak closure of the S2 release, T-005 recheck at the frozen record.

S2 (T2082) printed FNDSA_S2_RELEASED_FALCON_1471_FE1_1641, but its log reads "native keccak False": the liboqs
OQS_SHA3_shake256 loop did not build or self-test, so the K arm ran the hashlib fallback (Python loop, ~373k
calls/s/sibling). S2's summary described K as a compiled liboqs SHAKE256 loop. That claim is unverified.
S3 closes it and two loose ends:
  P1  K arm = self-contained portable C Keccak-f[1600] SHAKE256 (no library symbol), compiled -O3 -march=native,
      checked byte-for-byte against hashlib on 1,088-byte squeezes (8 blocks, the 8-block HashToPoint read) for
      32-byte and 200-byte inputs. Plan A/N/K/K/N/A, H3 unchanged, S2's 8-physical-core layout and S2's native
      96-key Falcon N arm. Prices recomputed on d_max over every archived delta (F6 ARCH, T3, S2 including its
      hashlib K arm) plus every live delta; rules R1-R5 exactly as S2.
  P2  FE1-C2 follow-up: the release lane's T-005 check still charges Falcon 1,468 / FE-1 1,625. S3 reruns the same
      five-report classifier with the record classes (Falcon 1,471, FE-1 1,641, work = max(F6 rule, measured
      d_rob)) and with the old classes, and requires identical dispositions. Every funded class costs at most
      DENSITY = 1.2/4e6 work per WU in both sets, so the outcome cannot move while both stay funded.
  P3  Stale-literal ledger: 1468/1636/1625/1631 charge constants still in implementation/redteam and
      implementation/formal/release_*.py. Informational; none is a charge of record after T2072/T2077.
Exit 0 iff the harness is well posed: H3 rc 0 on every run, every load worker active with 0 failures, native
Falcon and portable Keccak self-tests pass, Z3 agrees with exact arithmetic, and no T-005 solve returns unknown.
Verdict FNDSA_S3_RELEASED_FALCON_1471_FE1_1641_NATIVE_KECCAK closes Red-Team's Falcon/FE-1 performance veto.
0 consensus bytes.
'''
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from math import ceil
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
SELF = Path(__file__).name
S2P = 'implementation/redteam/fn_dsa_512_s2_f6_native_sibling_release_gate.py'
F6P = 'specs/drafts/sit_bip_0002_fn_dsa_f6_contended_schedule_freeze.py'
BLOCK = 4_000_000
ALPHA = F(3459, 5000000)
LIM = ALPHA * BLOCK
MARGIN = F(21, 20)
ANCHOR = 1602
C_F, C_FE = 1471, 1641
G = C_F * ALPHA - 1
G_OLD = 1468 * ALPHA - 1
S2_LIVE = {'T2082_A': [F('0.0132709'), F('0.0132477')],
           'T2082_N': [F('0.0162982'), F('0.0162926')],
           'T2082_K_hashlib': [F('0.0163165'), F('0.0163498')],
           'T2082_D': [F('0.0161409')]}
S2_K_HASHLIB_MAX = F('0.0163498')
PLAN = ['A', 'N', 'K', 'K', 'N', 'A']
NKEYS = 96
K_CORES = 8
FAILS = []

# T-005 digest rows and the release-lane classifier constants (release_t005_five_reports_at_g3_z3.py).
REPORTS = ((354, 3200000, '1100.8310750959613'),
           (443, 2560000, '82.83063649898558'),
           (414, 1280000, '51507796.33698228'),
           (524, 40145, '4181.492353233337'),
           (396, 750000, '62.5'))
DENSITY = F(6, 5) / BLOCK
RESERVE = 2560000
CARRIER = 2563861
RECEIVER_WORK = F(768, 1000)
FU = F(1, 2306)
ML = ('ml_dsa', 3256, F(1, 1024))
SLH = ('slh_dsa', 6721, F(1, 496))

KECCAK_C = r'''
#define _GNU_SOURCE
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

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

/* SHAKE256, rate 136 bytes, little-endian lanes (x86-64); self-test against hashlib catches any mismatch. */
static void shake256(uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen) {
    uint64_t st[25];
    uint8_t *b = (uint8_t *)st;
    const size_t R = 136;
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
    if (argc >= 2 && strcmp(argv[1], "selftest") == 0) {
        uint8_t a[32], b[200], o[1088];
        for (int i = 0; i < 32; i++) a[i] = (uint8_t)i;
        for (int i = 0; i < 200; i++) b[i] = (uint8_t)(i * 7 + 1);
        shake256(o, sizeof o, a, sizeof a);
        for (size_t i = 0; i < sizeof o; i++) printf("%02x", o[i]);
        printf("\n");
        shake256(o, sizeof o, b, sizeof b);
        for (size_t i = 0; i < sizeof o; i++) printf("%02x", o[i]);
        printf("\n");
        return 0;
    }
    if (argc < 3) return 2;
    cpu_set_t cs;
    CPU_ZERO(&cs);
    CPU_SET(atoi(argv[1]), &cs);
    if (sched_setaffinity(0, sizeof cs, &cs) != 0) return 7;
    uint8_t x[32] = {0}, out[1088];
    long n = 0;
    put(argv[2], 0);
    for (;;) {
        for (int j = 0; j < 65536; j++) {
            shake256(out, sizeof out, x, sizeof x);
            memcpy(x, out, 32);
            n++;
        }
        put(argv[2], n);
    }
}
'''

PATS = (re.compile(r'\b(C_FALCON|C_F|C_FE|C_FE1|FALCON|FE|sig_wu|C_NEW_T2041)\s*=\s*(1468|1636|1625|1631)\b'),
        re.compile(r"\('(falcon|fe1)',\s*(1468|1636|1625|1631)\b"))


def log(*a):
    print('[rt-fndsa-s3 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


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


def rat(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def bail(out, why):
    out['fails'] = FAILS
    print(json.dumps(out, indent=1, default=str))
    print('FAIL: FN-DSA-S3 | %s | %s' % (why, FAILS))
    return 1


def build_keccak(tmp):
    cc = shutil.which('gcc') or shutil.which('cc')
    info = {}
    if not cc:
        info['error'] = 'no C compiler'
        return None, info
    src = tmp / 's3_keccak.c'
    src.write_text(KECCAK_C)
    exe = tmp / 's3_keccak'
    for flags in (['-O3', '-march=native'], ['-O3'], ['-O2']):
        cp = subprocess.run([cc] + flags + ['-o', str(exe), str(src)], capture_output=True, text=True, timeout=120)
        if cp.returncode == 0:
            info['flags'] = ' '.join(flags)
            break
        info['err'] = (cp.stderr or '')[-300:]
    else:
        return None, info
    cp = subprocess.run([str(exe), 'selftest'], capture_output=True, text=True, timeout=60)
    lines = cp.stdout.split()
    ref1 = hashlib.shake_256(bytes(range(32))).hexdigest(1088)
    ref2 = hashlib.shake_256(bytes((i * 7 + 1) & 255 for i in range(200))).hexdigest(1088)
    m1 = len(lines) > 0 and lines[0] == ref1
    m2 = len(lines) > 1 and lines[1] == ref2
    info['selftest'] = {'rc': cp.returncode, 'match_32B_in_1088B_out': m1, 'match_200B_in_1088B_out': m2}
    return (exe if (cp.returncode == 0 and m1 and m2) else None), info


def t005(classes, tag):
    funded = all(0 < w <= c * DENSITY for _, c, w in classes)
    res = {'tag': tag, 'funded': funded, 'classes': [(n, c, str(w)) for n, c, w in classes],
           'rows': [], 'unexpected': []}
    if not funded:
        return res
    counts = [z3.Int('%s_%s' % (tag, n)) for n, _, _ in classes]
    charge = sum(n * c for n, (_, c, _) in zip(counts, classes))
    work = sum(n * rat(w) for n, (_, _, w) in zip(counts, classes))
    for shard, wu, claim in REPORTS:
        cap = DENSITY * wu
        row = {'shard': shard, 'wu': wu, 'claim': claim, 'cap': str(cap), 'receivers': [], 'checks': {}}
        for r in (0, 1):
            s = z3.Solver()
            s.set(timeout=20000)
            s.add(*[n >= 0 for n in counts])
            s.add(r * CARRIER <= wu, r * RESERVE + charge <= wu)
            if r * CARRIER > wu:
                tests = [('carrier', z3.BoolVal(True), 'unsat')]
            else:
                tot = work + r * rat(RECEIVER_WORK)
                tests = [('nonempty', z3.And(*[n >= 1 for n in counts]), 'sat'),
                         ('cap', tot > rat(cap), 'unsat'),
                         ('claim', tot >= rat(F(claim)), 'unsat')]
                row['receivers'].append(r)
            for name, cond, exp in tests:
                s.push()
                s.add(cond)
                got = str(s.check())
                s.pop()
                key = 'r%d_%s' % (r, name)
                row['checks'][key] = got
                need(got in ('sat', 'unsat'), 'T-005 %s shard %d %s returned %s' % (tag, shard, key, got))
                if got != exp:
                    res['unexpected'].append('%d:%s=%s' % (shard, key, got))
        res['rows'].append(row)
    return res


def signature(res):
    return [(r['shard'], tuple(r['receivers']), tuple(sorted(r['checks'].items()))) for r in res['rows']]


def stale_scan():
    hits = {'redteam': {}, 'release': {}}
    groups = (('redteam', sorted((ROOT / 'implementation/redteam').glob('*.py'))),
              ('release', sorted((ROOT / 'implementation/formal').glob('release_*.py'))))
    for lane, files in groups:
        for f in files:
            if f.name == SELF:
                continue
            txt = f.read_text(errors='replace')
            found = sorted({m.group(0) for p in PATS for m in p.finditer(txt)})
            if found:
                hits[lane][f.name] = found[:6]
    return hits


def main():
    out = {'audit': 'Red-Team FN-DSA-S3: native Keccak sibling closure, T-005 at the frozen record, stale-literal ledger',
           'g_mix_1471_pct': pct(G), 'ceiling_pct': pct(G / MARGIN)}
    for p in (S2P, F6P):
        if not need((ROOT / p).exists(), 'missing ' + p):
            return bail(out, 'sources missing')
    out['file_sha256'] = {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in (S2P, F6P)}
    s2 = load(S2P, 'fndsa_s2')
    f6 = load(F6P, 'f6_freeze')
    pins = {'s2_record': (s2.C_F, s2.C_FE) == (C_F, C_FE) and s2.ALPHA == ALPHA and s2.MARGIN == MARGIN,
            'f6_record': (f6.C_F, f6.C_FE, f6.ANCHOR) == (C_F, C_FE, ANCHOR) and f6.ALPHA == ALPHA,
            'f6_rule_1641': f6.fe_price(C_F) == C_FE,
            'density_unit': FU * ALPHA == DENSITY and RECEIVER_WORK == RESERVE * DENSITY}
    out['pins'] = pins
    need(all(pins.values()), 'pins %s' % [k for k, v in pins.items() if not v])
    t3 = s2.load(s2.T3P, 'fndsa_t3')
    t2 = t3.load(t3.T2P, 'fndsa_t2')
    t1 = t2.load_t1()
    alg = t2.pick_alg()
    out['alg'] = alg
    if not need(alg is not None, 'no Falcon mechanism in liboqs'):
        return bail(out, 'no falcon')
    avail = sorted(os.sched_getaffinity(0))
    pairs = {}
    for c in avail:
        sset = t1.topo(c)['siblings'] or {c}
        if len(sset) >= 2 and sset <= set(avail):
            pairs.setdefault(min(sset), sorted(sset))
    if not need(len(pairs) >= K_CORES, 'fewer than %d full SMT pairs' % K_CORES):
        return bail(out, 'harness')
    chosen = sorted(pairs.values(), key=lambda x: x[0])[-K_CORES:]
    prim = {x[0] for x in chosen}
    sibs = [y for x in chosen for y in x[1:]]
    need(len({frozenset(x) for x in chosen}) == K_CORES and not (prim & set(sibs)), 'primaries share a physical core')
    out['cores'] = {'pairs': chosen, 'primary': sorted(prim), 'siblings': sibs}
    tmp = Path(tempfile.mkdtemp(prefix='fndsa_s3_'))
    fexe, _unused, binfo = s2.build(tmp, alg, sibs[0])
    kexe, kinfo = build_keccak(tmp)
    out['native'] = {'falcon_build': binfo.get('falcon_build'), 'falcon_selftest': binfo.get('falcon_selftest'),
                     'liboqs_shake_symbol_usable': binfo.get('keccak_native'), 'portable_keccak': kinfo}
    log('avail %d | pairs %d | alg %s | native falcon %s | portable keccak %s | liboqs shake %s' % (
        len(avail), len(pairs), alg, bool(fexe), bool(kexe), binfo.get('keccak_native')))
    if not need(fexe is not None, 'native Falcon sibling load unavailable') or \
            not need(kexe is not None, 'portable Keccak build or selftest failed %s' % kinfo):
        return bail(out, 'native loads')

    runs, vals = [], {}
    for i, arm in enumerate(PLAN):
        if arm == 'A':
            row, b = t3.run_arm(i, arm, t1, t2, alg, sibs, prim, tmp)
        elif arm == 'N':
            jobs = []
            for s in sibs:
                p = tmp / ('N_%d_%d' % (i, s))
                jobs.append((p, [str(fexe), str(s), alg, str(p), str(NKEYS)]))
            row, b = s2.run_loaded(i, arm, t1, jobs, prim)
            row['impl'] = 'liboqs OQS_SIG_verify (C), %d keys' % NKEYS
        else:
            jobs = []
            for s in sibs:
                p = tmp / ('K_%d_%d' % (i, s))
                jobs.append((p, [str(kexe), str(s), str(p)]))
            row, b = s2.run_loaded(i, arm, t1, jobs, prim)
            row['impl'] = 'portable C Keccak-f[1600] SHAKE256, 1088 B squeeze (%s)' % kinfo.get('flags')
        runs.append(row)
        if b is not None:
            vals.setdefault(arm, []).append(F(repr(float(b))))
        log('run %d arm %s rc %s %.1fs | binding %s%% | load %s ops/s/sib' % (
            i, arm, row.get('rc'), row.get('runtime_s') or 0, ('%.5f' % (100 * float(b))) if b is not None else '-',
            row.get('load_verifies_per_s_per_sibling', '-')))
    FAILS.extend(s2.FAILS)
    FAILS.extend(t3.FAILS)
    out['h3_runs'] = runs
    if not need(all(vals.get(a) for a in set(PLAN)), 'missing arm measurements'):
        return bail(out, 'unmeasured')

    arch = ([x for v in f6.ARCH.values() for x in v] + [x for v in s2.T3_LIVE.values() for x in v]
            + [x for v in S2_LIVE.values() for x in v])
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
    for k, ratio in s2.SCHED.items():
        m = max(ratio, F(1)) * (1 + d_rob)
        sched[str(k)] = {'mult': float(m), 'falcon_only_work': float(n_f * m), 'permitted': m <= 1 + G}
    r['R5_schedules_1_and_8_permitted'] = sched['1']['permitted'] and sched['8']['permitted']
    c_req = f6.falcon_price(d_max)
    fe_req = ANCHOR + ceil(F(3, 2) * d_rob / ALPHA)
    try:
        z = {'Z1_mixed_falcon1471_fe1641_filler': s2.z_mixed(1 + d_rob, fe_w),
             'Z2_falcon_only_1470': s2.z_single(1470, 1 + d_rob),
             'Z3_falcon_only_1471': s2.z_single(C_F, 1 + d_rob),
             'Z4_fe1_only_1641': s2.z_single(C_FE, fe_w),
             'Z5_falcon_1471_9blk': s2.z_single(C_F, s2.SCHED[9] * (1 + d_rob))}
    except Exception as e:
        z = {'error': repr(e)[:200]}
    exp = {'Z1_mixed_falcon1471_fe1641_filler': 'sat' if (1 + d_rob > C_F * ALPHA or fe_w > C_FE * ALPHA) else 'unsat',
           'Z2_falcon_only_1470': s2.ex_single(1470, 1 + d_rob),
           'Z3_falcon_only_1471': s2.ex_single(C_F, 1 + d_rob),
           'Z4_fe1_only_1641': s2.ex_single(C_FE, fe_w),
           'Z5_falcon_1471_9blk': s2.ex_single(C_F, s2.SCHED[9] * (1 + d_rob))}
    need(z == exp, 'Z3 disagrees with exact arithmetic %s vs %s' % (z, exp))

    old = [('falcon', 1468, (1 + G_OLD) * FU), ('fe1', 1625, (ANCHOR * ALPHA + G_OLD) * FU), ML, SLH]
    rec = [('falcon', C_F, max(1 + G, 1 + d_rob) * FU), ('fe1', C_FE, max(F(f6.fe_work(C_F)), fe_w) * FU), ML, SLH]
    t_old = t005(old, 'old')
    t_rec = t005(rec, 'rec')
    t005_same = (t_old['funded'] and t_rec['funded'] and not t_old['unexpected'] and not t_rec['unexpected']
                 and signature(t_old) == signature(t_rec))
    carriers = [row['shard'] for row in t_rec['rows'] if 1 in row['receivers']]
    excluded = sum(1 for row in t_rec['rows'] if all(v == 'unsat' for k, v in row['checks'].items() if k.endswith('_claim')))
    stale = stale_scan()

    A, N, K = vals.get('A', []), vals.get('N', []), vals.get('K', [])
    rate = lambda a: [x.get('load_verifies_per_s_per_sibling') for x in runs if x['arm'] == a]
    stats = {'idle_max_pct': pct(max(A)), 'native_falcon_max_pct': pct(max(N)), 'native_keccak_max_pct': pct(max(K)),
             's2_hashlib_keccak_max_pct': pct(S2_K_HASHLIB_MAX),
             'native_minus_hashlib_keccak_pp': pct(max(K) - S2_K_HASHLIB_MAX),
             'rates_ops_per_s_per_sibling': {a: rate(a) for a in ('N', 'K')},
             'archived_max_pct': pct(max(arch)), 'live_max_pct': pct(max(live)),
             'd_max_pct': pct(d_max), 'd_rob_pct': pct(d_rob), 'ceiling_pct': pct(ceiling),
             'headroom_pp': pct(ceiling - d_max)}
    if not all(r.values()):
        verdict = 'FNDSA_S3_F6_BROKEN_FALCON_%d_FE1_%d' % (c_req, max(fe_req, f6.fe_price(c_req)))
    elif not t005_same:
        verdict = 'FNDSA_S3_T005_RECORD_DIVERGES'
    else:
        verdict = 'FNDSA_S3_RELEASED_FALCON_1471_FE1_1641_NATIVE_KECCAK'
    findings = [
        {'id': 'FNDSA-S3-F1', 'blocking': not all(r.values()),
         'text': 'd_max %.5f%% (x1.05 = %.5f%%) vs ceiling %.5f%%, headroom %.5f pp: rules %s. Priced on the measured delta, Falcon needs %d WU and FE-1 needs %d WU.' % (
             pct(d_max), pct(d_rob), pct(ceiling), pct(ceiling - d_max), r, c_req, fe_req)},
        {'id': 'FNDSA-S3-F2', 'blocking': False,
         'text': 'Native C Keccak sibling %.5f%% vs S2 hashlib fallback %.5f%% (%+.5f pp); native rates %s calls/s/sib vs ~373.6k for hashlib.' % (
             pct(max(K)), pct(S2_K_HASHLIB_MAX), pct(max(K) - S2_K_HASHLIB_MAX), rate('K'))},
        {'id': 'FNDSA-S3-F3', 'blocking': not t005_same,
         'text': 'T-005 five reports: record classes (1471/1641) vs release-lane classes (1468/1625) identical=%s; claims excluded %d/5; carrier-eligible shards %s. FE1-C2 closed iff identical.' % (
             t005_same, excluded, carriers)},
        {'id': 'FNDSA-S3-F4', 'blocking': False,
         'text': 'Stale charge literals: redteam %d files, release %d files. Historical audit constants; the record is Falcon 1471 / FE-1 1641 (T2072, T2077).' % (
             len(stale['redteam']), len(stale['release']))},
        {'id': 'FNDSA-S3-F5', 'blocking': False,
         'text': 'Correction: S2 (T2082) K arm ran hashlib.shake_256 (native keccak False), not compiled liboqs SHAKE; liboqs symbol usable here = %s.' % binfo.get('keccak_native')}]
    out.update({'stats': stats, 'rules': r, 'schedules': sched, 'z3': z, 'z3_expected': exp,
                'pricing': {'falcon_c_req': c_req, 'fe1_req_measured': fe_req, 'fe1_rule_1471': f6.fe_price(C_F)},
                't005': {'record': t_rec, 'old': t_old, 'identical': t005_same, 'excluded': excluded, 'carriers': carriers},
                'stale_literals': stale, 'findings': findings, 'verdict': verdict, 'fails': FAILS,
                'scope': ['x86-64 RunPod host; other agents uncontrolled in every arm',
                          'H3 run unchanged; K arm is pure Keccak (upper bound for ground-signature HashToPoint load)',
                          'T-005 rows checked under the release-lane classifier assumptions; report provenance remains open',
                          'consumer SMT microarchitectures remain with T-061/T-118', '0 consensus bytes'],
                'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(out, indent=1, default=str))
    print('%s: FN-DSA-S3 | %s | idle %s N %s Knative %s (S2 hashlib %s) | d_max %.5f%% ceiling %.5f%% headroom %.5f pp | Falcon req %d FE-1 req %d | t005 identical %s excluded %d/5 | stale rt %d rel %d | z3 %s | blocking %s | %.1f s' % (
        'PASS' if not FAILS else 'FAIL', verdict, stats['idle_max_pct'], stats['native_falcon_max_pct'],
        stats['native_keccak_max_pct'], stats['s2_hashlib_keccak_max_pct'], pct(d_max), pct(ceiling),
        pct(ceiling - d_max), c_req, fe_req, t005_same, excluded, len(stale['redteam']), len(stale['release']), z,
        [f['id'] for f in findings if f['blocking']], out['runtime_s']))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())

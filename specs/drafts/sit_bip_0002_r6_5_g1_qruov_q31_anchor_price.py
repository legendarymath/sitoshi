#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-G1: reference prices for QRUOV-1q31L3-aes and QRUOV-1q31L3-shake.

Why G1 exists. F5 (T2337, table sha 74cce98b...) froze 10 reference prices. Under its rule, any
unpriced algorithm makes the script fail, and that includes both q31 sets. The 256-payment relay blocks of T2331/T2335
carry 148 q31-AES payments each, so F5 rejects those payments. G1 adds two rows and leaves F5's
10 rows untouched.

Method. One C binary linked to liboqs generates 32 distinct keys per algorithm. For each one it checks
that the signature verifies and that a one-bit flip is rejected. It then times 15 paired rounds on one
pinned core, once quiet and once while two 256 MiB memcpy loops run on cores that share that core's L3
cache. In each round the tightest anchor is the one with the fewest WU per ns, min_a C_a / t_a, and q31
is priced at that rate. need(q) = the worst round across both phases; price(q) = ceil(1.05 * need(q)).
Anchors: MAYO-1 1997, MAYO-2 1041, MAYO-3 4629, QRUOV-1q127L3-aes 3424 (F5 literals) and ML-DSA-44 3907 (v1.2).
First spend: max(cs(sig)+sig+cs(pk)+pk, price), the same as F5's byte formula.

Checks: F5 sha reproduced; anchors equal F5; q31 absent from F5; C build; fixtures verified; both
phases timed for every round; stress load alive throughout; F5 rows unchanged in G1; price >= signature
witness bytes; Z3 unsat for the 22-row mix at worst work, with a 0.99*need control sat.
Token G1_Q31_PRICED iff every check passes. Price-only; 0 consensus bytes; one host.
'''
import ast, hashlib, json, math, os, subprocess, sys, tempfile, time, shutil
from fractions import Fraction as Fr
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
F5P = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_f5_merged_covering_literals.py'
F5_SHA = '74cce98b2572762fd7cb3eef807fd1055a6e7daba4fa6e1bb6a2a2120283b93d'
B = 4000000
MARGIN = Fr(105, 100)
Q31 = ('QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake')
ANCHORS = {'MAYO-1': 1997, 'MAYO-2': 1041, 'MAYO-3': 4629, 'QRUOV-1q127L3-aes': 3424, 'ML-DSA-44': 3907}
N_KEYS, ROUNDS, BATCH = 32, 15, 200
CHECKS, FAILS = [], []

C_SRC = r'''
#define _GNU_SOURCE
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
    if (!strcmp(argv[1], "stress") && argc == 4) {
        if (pin(atoi(argv[2])) != 0) return 7;
        double end = now_ns() + atof(argv[3]) * 1e9;
        size_t L = (size_t)256 << 20;
        uint8_t *a = malloc(L), *b = malloc(L);
        if (!a || !b) return 8;
        memset(a, 1, L);
        memset(b, 2, L);
        unsigned long it = 0;
        while (now_ns() < end) { memcpy(b, a, L); a[(it * 4099) % L] ^= b[(it * 7) % L]; it++; }
        printf("T %lu%c", it, 10);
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


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def literal(path, name):
    try:
        tree = ast.parse(Path(path).read_text(encoding='utf-8'))
    except Exception:
        return None
    for node in tree.body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name) and node.targets[0].id == name):
            try:
                return ast.literal_eval(node.value)
            except Exception:
                return None
    return None


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def run(cmd, t):
    try:
        return subprocess.run(cmd, capture_output=True, text=True, timeout=t)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(cmd, -9, '', 'timeout %ds' % t)


def cpus(txt):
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


def sysl(c, leaf):
    try:
        return cpus(Path('/sys/devices/system/cpu/cpu%d/%s' % (c, leaf)).read_text())
    except (OSError, ValueError):
        return [c]


def pick_cores():
    av = sorted(os.sched_getaffinity(0))
    c0 = av[min(2, len(av) - 1)]
    used = set(sysl(c0, 'topology/thread_siblings_list'))
    grp = [c for c in sysl(c0, 'cache/index3/shared_cpu_list') if c in av and c not in used]
    out = []
    for c in grp + [c for c in av if c not in grp]:
        if c in used:
            continue
        out.append(c)
        used.update(sysl(c, 'topology/thread_siblings_list'))
        if len(out) == 2:
            break
    return c0, out, len(grp) >= 2


def build(td):
    cc = shutil.which('gcc') or shutil.which('cc')
    if not cc:
        return None, {'error': 'no C compiler'}
    src, exe = td / 'g1.c', td / 'g1'
    src.write_text(C_SRC)
    err = ''
    for tail in (['-L/usr/local/lib', '-L/usr/local/lib64', '-Wl,-rpath,/usr/local/lib', '-Wl,-rpath,/usr/local/lib64', '-loqs', '-lcrypto', '-pthread'],
                 ['-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs', '-pthread'], ['-loqs', '-lcrypto', '-pthread']):
        cp = run([cc, '-O2', '-o', str(exe), str(src), '-I/usr/local/include'] + tail, 180)
        if cp.returncode == 0:
            return exe, {'flags': ' '.join(['-O2'] + tail)}
        err = (cp.stderr or '')[-300:]
    return None, {'error': err}


def mix(its):
    import z3
    sv = z3.Solver()
    ns = [z3.Int('n%d' % k) for k in range(len(its))]
    for n in ns:
        sv.add(n >= 0)
    sv.add(z3.Sum([n * c for n, (c, _) in zip(ns, its)]) <= B)
    sv.add(z3.Sum([z3.ToReal(n) * z3.RealVal('%d/%d' % (Fr(w).numerator, Fr(w).denominator))
                   for n, (_, w) in zip(ns, its)]) > B)
    return str(sv.check())


def finish(rep, T0):
    rep['token'] = 'G1_Q31_PRICED' if not FAILS else 'G1_NOT_PRICED'
    rep.update({'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS), 'failures': FAILS,
                'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    pr = rep.get('G1_Q31_REF', {})
    print('%s: SIT-BIP-0002 R6.5-G1 | %s | %d/%d checks | q31 ref %s | first %s | tight %s | z3 %s | %.1fs' % (
        'PASS' if not FAILS else 'FAIL', rep['token'], len(CHECKS) - len(FAILS), len(CHECKS), pr,
        rep.get('G1_Q31_FIRST', {}), rep.get('tightest_anchor_rounds', {}), rep.get('z3', {}), rep['runtime_s']))
    return 0 if not FAILS else 1


def main():
    T0 = time.time()
    rep = {'gate': 'SIT-BIP-0002 R6.5-G1 (QRUOV-q31 prices from 5 frozen anchors, quiet + shared-L3 stress)',
           'rule': 'price(q) = ceil(1.05 * max over phases and rounds of t_q * min_a(C_a / t_a)); first = max(cs+sig+cs+pk, price)',
           'anchors_wu': ANCHORS}
    f5_ref, f5_first = literal(F5P, 'FROZEN_REF'), literal(F5P, 'FROZEN_FIRST')
    if not ck('f5_literals_present', isinstance(f5_ref, dict) and isinstance(f5_first, dict)):
        return finish(rep, T0)
    got = hashlib.sha256(json.dumps({'ref': f5_ref, 'first': f5_first}, sort_keys=True,
                                    separators=(',', ':')).encode()).hexdigest()
    ck('f5_table_sha_reproduced', got == F5_SHA, got)
    ck('anchors_equal_f5', sum(a in f5_ref for a in ANCHORS) == 4 and all(f5_ref[a] == c for a, c in ANCHORS.items() if a in f5_ref))
    ck('q31_absent_from_f5', not any(q in f5_ref for q in Q31))
    algs = list(ANCHORS) + list(Q31)
    names, nA = list(ANCHORS), len(ANCHORS)
    with tempfile.TemporaryDirectory() as tds:
        td = Path(tds)
        exe, binfo = build(td)
        rep['build'] = binfo
        if not ck('c_built', exe is not None, binfo):
            return finish(rep, T0)
        r = run([str(exe), 'list'] + algs, 30)
        en = {ln.split()[1]: ln.split()[2] == '1' for ln in r.stdout.splitlines() if ln.startswith('A ')}
        if not ck('all_algorithms_enabled', all(en.get(a) for a in algs), en):
            return finish(rep, T0)
        fx = td / 'fx.bin'
        r = run([str(exe), 'gen', str(fx), str(N_KEYS)] + algs, 900)
        if not ck('fixtures_generated_and_verified', r.returncode == 0, (r.returncode, r.stderr[-200:])):
            return finish(rep, T0)
        sizes = {}
        for ln in r.stdout.splitlines():
            p = ln.split()
            if p and p[0] == 'S':
                sizes[p[1]] = (int(p[3]), int(p[2]))
        rep['sizes_sig_pk'] = sizes
        c0, stress, shared = pick_cores()
        rep['cores'] = {'timed': c0, 'stress': stress, 'shared_l3_from_sysfs': shared}
        targs = []
        for a in algs:
            targs += [a, str(BATCH)]
        phases = {}
        for ph in ('quiet', 'stress'):
            procs = []
            if ph == 'stress':
                procs = [subprocess.Popen([str(exe), 'stress', str(c), '240'], stdout=subprocess.DEVNULL,
                                          stderr=subprocess.DEVNULL) for c in stress]
                time.sleep(1.0)
            r = run([str(exe), 'time', str(c0), str(fx), str(ROUNDS), str(N_KEYS)] + targs, 300)
            alive = all(p.poll() is None for p in procs)
            for p in procs:
                p.kill()
                p.wait()
            rows = [[float(x) for x in ln.split()[2:]] for ln in r.stdout.splitlines() if ln.startswith('R ')]
            ck(ph + '_timed_all_rounds', r.returncode == 0 and len(rows) == ROUNDS and all(len(x) == len(algs) for x in rows),
               (r.returncode, len(rows), (r.stderr or '')[-200:]))
            if ph == 'stress':
                ck('stress_load_alive_during_timing', len(procs) == 2 and alive, len(procs))
            phases[ph] = rows
    if FAILS:
        return finish(rep, T0)
    need = {q: Fr(0) for q in Q31}
    tight, per_phase, med = {}, {}, {}
    for ph, rows in phases.items():
        pp = {q: Fr(0) for q in Q31}
        for row in rows:
            wpn = [Fr(ANCHORS[a]) / Fr(row[i]) for i, a in enumerate(names)]
            k = min(range(nA), key=lambda i: wpn[i])
            tight[names[k]] = tight.get(names[k], 0) + 1
            for j, q in enumerate(Q31):
                pp[q] = max(pp[q], Fr(row[nA + j]) * wpn[k])
        per_phase[ph] = {q: round(float(v), 1) for q, v in pp.items()}
        med[ph] = {a: sorted(r[i] for r in rows)[len(rows) // 2] for i, a in enumerate(algs)}
        for q in Q31:
            need[q] = max(need[q], pp[q])
    price = {q: int(math.ceil(MARGIN * need[q])) for q in Q31}
    first = {q: max(cs(sizes[q][0]) + sizes[q][0] + cs(sizes[q][1]) + sizes[q][1], price[q]) for q in Q31}
    g1_ref = dict(f5_ref, **price)
    g1_first = dict(f5_first, **first)
    ck('f5_rows_unchanged', len(g1_ref) == 12 and all(g1_ref[a] == f5_ref[a] and g1_first[a] == f5_first[a] for a in f5_ref))
    ck('price_covers_signature_bytes', all(price[q] >= cs(sizes[q][0]) + sizes[q][0] for q in Q31),
       {q: (price[q], sizes[q][0]) for q in Q31})
    items = [(f5_ref[a], f5_ref[a]) for a in f5_ref] + [(f5_first[a], f5_first[a]) for a in f5_ref]
    items += [(price[q], need[q]) for q in Q31] + [(first[q], need[q]) for q in Q31]
    z_main = mix(items)
    ctl = int(math.floor(Fr(99, 100) * need[Q31[0]]))
    z_ctl = mix([(ctl, need[Q31[0]])])
    ck('z3_22_row_mix_unsat', z_main == 'unsat', z_main)
    ck('z3_099_need_control_sat', z_ctl == 'sat', z_ctl)
    std = {q: cs(sizes[q][0]) + sizes[q][0] + cs(sizes[q][1]) + sizes[q][1] + 379 <= 400000 for q in Q31}
    tab_sha = hashlib.sha256(json.dumps({'ref': g1_ref, 'first': g1_first}, sort_keys=True,
                                        separators=(',', ':')).encode()).hexdigest()
    rep.update({'need_wu_by_phase': per_phase, 'need_wu': {q: round(float(v), 2) for q, v in need.items()},
                'median_ns': med, 'tightest_anchor_rounds': tight,
                'G1_Q31_REF': price, 'G1_Q31_FIRST': first, 'first_spend_standard': std,
                'G1_REF': g1_ref, 'G1_FIRST': g1_first, 'g1_table_sha256': tab_sha,
                'z3': {'mix22': z_main, 'ctrl_099': z_ctl},
                'red_team_handoff': 'Forward-test G1_Q31_REF under RT-Q3D.5/RT-Q3D.7 load; F5 rows unchanged.',
                'scope': 'One host, 1 quiet + 1 shared-L3 memcpy-stress phase, worst paired round x 1.05 against the tightest of 5 frozen anchors. Price-only; 0 consensus bytes.'})
    return finish(rep, T0)


if __name__ == '__main__':
    sys.exit(main())

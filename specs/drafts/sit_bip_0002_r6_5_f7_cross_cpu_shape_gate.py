#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-F7: pin the F6 table as literals and measure its per-row cost shape against
the QRUOV-q127 anchor on any host (portable cross-CPU instrument for T-Q3D7-LLC-XCPU).

F7 changes no price. F6 (T2352) recovered OV-Is = (1203, 412262) from RT-Q3D.8's printed hash and
merged G1's q31 rows (T2349, G1_Q31_PRICED 14/14). F6 computed its table at run time; F7 writes it
as literals and checks that they reproduce F6's printed sha f4dc8811...

Method (C harness reused verbatim from G1, which ran in 9.7 s): one liboqs binary generates 32 distinct
keys per algorithm for the 12 F6 rows plus ML-DSA-44, checks that every signature verifies and that a one-bit
flip is rejected, then times 15 paired rounds on one pinned core in three phases: quiet, then two
separate runs with two 256 MiB memcpy loops on cores that share its L3 cache.
Per round, w = 3424 / t_q127 (WU per ns of the anchor). need_a = max over rounds and phases of t_a * w.
cov_a = C_a / (1.05 * need_a). Shape s_a = median(t_a / t_q127) per phase, so other CPUs can compare.
The spread between the two stress runs, max/min of the per-run need, is reported per row.

Hard checks (exit 1 on failure): literal sha; first = max(cs(sig)+sig+cs(pk)+pk, ref) against liboqs
sizes; build; algorithms enabled; fixtures verified; all phases timed; stress load alive.
The timing result goes in the token only: F7_SHAPE_CONSISTENT if every non-anchor row has cov >= 1,
else F7_SHAPE_DRIFT, listing the rows and their anchor-relative prices. Red-Team's absolute RT-Q3D gate
still decides sealing. 0 consensus bytes.
'''
import hashlib, json, math, os, shutil, subprocess, sys, tempfile, time
from fractions import Fraction as Fr
from pathlib import Path

F7_REF = {'OV-Ip': 1146, 'OV-Is': 1203, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436,
          'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424,
          'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 3605, 'QRUOV-1q31L3-shake': 28139}
F7_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
            'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460,
            'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 28139}
F6_SHA = 'f4dc88111a1dd5387478be698b11bc71360952cc202cf8d76807381eb1e0f2c1'
ANCHOR = 'QRUOV-1q127L3-aes'
CTRL, CTRL_WU = 'ML-DSA-44', 3907
ALGS = list(F7_REF) + [CTRL]
WU = dict(F7_REF, **{CTRL: CTRL_WU})
B = 4000000
MARGIN = Fr(105, 100)
N_KEYS, ROUNDS = 32, 15
BATCH = {a: (40 if a == 'QRUOV-1q31L3-shake' else 200) for a in ALGS}
PHASES = ('quiet', 'stress_a', 'stress_b')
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
    src, exe = td / 'f7.c', td / 'f7'
    src.write_text(C_SRC)
    pre = os.environ.get('LIBOQS_PREFIX', '/usr/local')
    inc = ['-I%s/include' % pre, '-I/usr/local/include']
    err = ''
    for tail in (['-L%s/lib' % pre, '-L%s/lib64' % pre, '-Wl,-rpath,%s/lib' % pre, '-Wl,-rpath,%s/lib64' % pre,
                  '-loqs', '-lcrypto', '-pthread'],
                 ['-L%s/lib' % pre, '-Wl,-rpath,%s/lib' % pre, '-loqs', '-pthread'],
                 ['-loqs', '-lcrypto', '-pthread']):
        cp = run([cc, '-O2', '-o', str(exe), str(src)] + inc + tail, 180)
        if cp.returncode == 0:
            return exe, {'flags': ' '.join(['-O2'] + tail)}
        err = (cp.stderr or '')[-300:]
    return None, {'error': err}


def z3_mix(items):
    try:
        import z3
    except Exception:
        return 'z3_unavailable'
    sv = z3.Solver()
    ns = [z3.Int('n%d' % k) for k in range(len(items))]
    for n in ns:
        sv.add(n >= 0)
    sv.add(z3.Sum([n * c for n, (c, _) in zip(ns, items)]) <= B)
    sv.add(z3.Sum([z3.ToReal(n) * z3.RealVal('%d/%d' % (w.numerator, w.denominator))
                   for n, (_, w) in zip(ns, items)]) > B)
    return str(sv.check())


def median(xs):
    s = sorted(xs)
    return s[len(s) // 2]


def finish(rep, T0):
    if FAILS:
        rep['token'] = 'F7_HARNESS_FAILED'
    rep.update({'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS), 'failures': FAILS,
                'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-F7 | %s | drift=%s | min_cov=%s | max_stress_spread=%s | %d/%d checks | %.1fs' % (
        'PASS' if not FAILS else 'FAIL', rep.get('token'), rep.get('drift_rows'), rep.get('min_cov'),
        rep.get('max_stress_spread'), len(CHECKS) - len(FAILS), len(CHECKS), rep['runtime_s']))
    return 0 if not FAILS else 1


def main():
    T0 = time.time()
    rep = {'gate': 'SIT-BIP-0002 R6.5-F7 (F6 literals; per-row cost shape vs QRUOV-q127 anchor; quiet + 2 shared-L3 stress runs)',
           'rule': 'need_a = max_rounds,phases t_a * 3424/t_q127; cov_a = C_a/(1.05*need_a); prices unchanged',
           'anchor': ANCHOR, 'control': CTRL}
    sha = hashlib.sha256(json.dumps({'ref': F7_REF, 'first': F7_FIRST}, sort_keys=True,
                                    separators=(',', ':')).encode()).hexdigest()
    rep['f7_table_sha256'] = sha
    ck('f6_literal_sha_reproduced', sha == F6_SHA, sha)
    ck('twelve_rows_ref_le_first', len(F7_REF) == 12 and set(F7_REF) == set(F7_FIRST)
       and all(F7_FIRST[a] >= F7_REF[a] for a in F7_REF))
    with tempfile.TemporaryDirectory() as tds:
        td = Path(tds)
        exe, binfo = build(td)
        rep['build'] = binfo
        if not ck('c_built', exe is not None, binfo):
            return finish(rep, T0)
        r = run([str(exe), 'list'] + ALGS, 30)
        en = {ln.split()[1]: ln.split()[2] == '1' for ln in r.stdout.splitlines() if ln.startswith('A ')}
        if not ck('all_algorithms_enabled', all(en.get(a) for a in ALGS), en):
            return finish(rep, T0)
        fx = td / 'fx.bin'
        r = run([str(exe), 'gen', str(fx), str(N_KEYS)] + ALGS, 1200)
        if not ck('fixtures_generated_and_verified', r.returncode == 0, (r.returncode, (r.stderr or '')[-200:])):
            return finish(rep, T0)
        sizes = {}
        for ln in r.stdout.splitlines():
            p = ln.split()
            if p and p[0] == 'S':
                sizes[p[1]] = (int(p[3]), int(p[2]))
        rep['sizes_sig_pk'] = sizes
        formula = {a: max(cs(sizes[a][0]) + sizes[a][0] + cs(sizes[a][1]) + sizes[a][1], F7_REF[a]) for a in F7_REF}
        ck('first_spend_formula_matches_liboqs', all(formula[a] == F7_FIRST[a] for a in F7_REF),
           {a: (formula[a], F7_FIRST[a]) for a in F7_REF if formula[a] != F7_FIRST[a]})
        c0, stress, shared = pick_cores()
        rep['cores'] = {'timed': c0, 'stress': stress, 'shared_l3_from_sysfs': shared, 'nproc': os.cpu_count()}
        targs = []
        for a in ALGS:
            targs += [a, str(BATCH[a])]
        phases = {}
        for ph in PHASES:
            procs = []
            if ph != 'quiet':
                procs = [subprocess.Popen([str(exe), 'stress', str(c), '240'], stdout=subprocess.DEVNULL,
                                          stderr=subprocess.DEVNULL) for c in stress]
                time.sleep(1.0)
            r = run([str(exe), 'time', str(c0), str(fx), str(ROUNDS), str(N_KEYS)] + targs, 400)
            alive = all(p.poll() is None for p in procs)
            for p in procs:
                p.kill()
                p.wait()
            rows = [[float(x) for x in ln.split()[2:]] for ln in r.stdout.splitlines() if ln.startswith('R ')]
            ck(ph + '_timed_all_rounds', r.returncode == 0 and len(rows) == ROUNDS and all(len(x) == len(ALGS) for x in rows),
               (r.returncode, len(rows), (r.stderr or '')[-200:]))
            if ph != 'quiet':
                ck(ph + '_stress_alive', len(procs) == 2 and alive, len(procs))
            phases[ph] = rows
    if FAILS:
        return finish(rep, T0)
    ia = ALGS.index(ANCHOR)
    need = {a: Fr(0) for a in ALGS}
    per_phase, shape, med = {}, {}, {}
    for ph, rows in phases.items():
        pp = {a: Fr(0) for a in ALGS}
        for row in rows:
            w = Fr(WU[ANCHOR]) / Fr(row[ia])
            for i, a in enumerate(ALGS):
                pp[a] = max(pp[a], Fr(row[i]) * w)
        per_phase[ph] = pp
        shape[ph] = {a: round(median([row[i] / row[ia] for row in rows]), 4) for i, a in enumerate(ALGS)}
        med[ph] = {a: round(median([row[i] for row in rows]), 2) for i, a in enumerate(ALGS)}
        for a in ALGS:
            need[a] = max(need[a], pp[a])
    rows_chk = [a for a in ALGS if a != ANCHOR]
    cov = {a: Fr(WU[a]) / (MARGIN * need[a]) for a in rows_chk}
    spread = {a: float(max(per_phase['stress_a'][a], per_phase['stress_b'][a]) /
                       min(per_phase['stress_a'][a], per_phase['stress_b'][a])) for a in ALGS}
    drift = [a for a in rows_chk if a != CTRL and cov[a] < 1]
    rel_price = {a: int(math.ceil(MARGIN * need[a])) for a in rows_chk}
    z = z3_mix([(WU[a], MARGIN * need[a]) for a in rows_chk if a != CTRL])
    rep.update({
        'median_ns': med,
        'shape_t_over_t_q127': shape,
        'anchor_relative_need_wu_by_phase': {ph: {a: round(float(v), 1) for a, v in pp.items()} for ph, pp in per_phase.items()},
        'anchor_relative_need_wu': {a: round(float(v), 1) for a, v in need.items()},
        'cov_vs_f6_price': {a: round(float(v), 4) for a, v in cov.items()},
        'min_cov': round(float(min(cov[a] for a in rows_chk if a != CTRL)), 4),
        'stress_run_spread': {a: round(v, 4) for a, v in spread.items()},
        'max_stress_spread': round(max(spread.values()), 4),
        'drift_rows': drift,
        'anchor_relative_price_for_drift_rows': {a: rel_price[a] for a in drift},
        'z3_block_mix_at_1p05_anchor_relative_work': z,
        'F7_REF': F7_REF, 'F7_FIRST': F7_FIRST,
        'token': 'F7_SHAPE_CONSISTENT' if not drift else 'F7_SHAPE_DRIFT',
        'red_team_handoff': 'Retime F6/F7 table (sha f4dc8811...) once with RT-Q3D.8 harness incl. q31 rows; seal on 2/2 closed. Cross-CPU via shape_t_over_t_q127 bounty reports.',
        'scope': 'One host per run; anchor-relative (QRUOV-q127 = 3424 WU, RT-Q3D.9 cov 1.0884) shape only; absolute sealing stays with RT-Q3D. No price changed; 0 consensus bytes.'})
    return finish(rep, T0)


if __name__ == '__main__':
    sys.exit(main())

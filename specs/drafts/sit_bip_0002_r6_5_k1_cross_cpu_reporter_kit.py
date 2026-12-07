#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-K1: cross-CPU reporter kit for the 7 enabled rows (the last open veto item).

Z3 (T2427) froze the R6.5 veto gate and the report schema. Red-Team's remaining item is real
arm64 / apple_m / riscv64 reports. No shared tool turned local timings into a Z3.2 report, so
reports from different submitters would not have been comparable. K1 is that tool. It changes no price.

  K1.1 Anchor: the frozen Falcon-padded-512 charge (1,471 WU) and the E2 block shapes.
       Honest block = 2,719 Falcon-padded-512 inputs (spread over 1,024 keys, or dense on 1 key).
  K1.2 Shapes at the F10 charges: spread = floor(4e6 / F10_first) inputs under distinct keys
       (at most 2,048 keys, cycled); dense = 1 + floor((4e6 - F10_first) / F10_ref) references to
       one key. Native OQS_SIG_verify, one pinned core where the OS allows, paired with the Falcon
       block of the same shape, order alternated, 5 rounds; r = max over rounds of the per-check ratio.
  K1.3 Report values (WU): ref = ceil(1471 * r_dense * phi); first = max(ref, ceil(1471 * r_spread * phi));
       phi = tau_Q5 * (1 + 1.05 * (k_E1 - 1)) with the frozen x86 factors (1 where none is frozen).
       A reporter cannot lower phi.
  K1.4 Output is exactly a Z3.2 report {cpu_class, submitter, ref, first}. The kit runs Z3's own
       validate() and score_epoch() on it before printing.
  K1.5 Self-test (no arguments): 3 measurement sets on this host, as a labelled control. A single
       CPU class can never clear the veto, and the kit checks that.
  K1.6 The local envelope (COVERED / SAFE_NO_RAISE / ABOVE_1_2X against F10) is printed but is not
       evidence. Only quorum intake through Z3 counts.
Usage for external reporters:  python3 <this file> --report --submitter <id> --out report.json
0 consensus bytes. No F10 price, cap or rule changes.
'''
import argparse, ctypes as ct, importlib.util, json, os, platform, random, secrets, subprocess, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
Z3_PATH = HERE / 'sit_bip_0002_r6_5_z3_z1d_equivalence_report_schema_freeze.py'
Z3_FREEZE_SHA16 = '775a4bf35c3daacf'
BLOCK = 4000000
FA_ALG, FA_W = 'Falcon-padded-512', 1471
FA_N = BLOCK // FA_W
FA_SPREAD_KEYS, DENSE_SIGS, SPREAD_CAP, ROUNDS = 1024, 256, 2048, 5
F10_REF = {'OV-Ip': 1146, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216}
F10_FIRST = {'OV-Ip': 321441, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802}
ENABLED = ['OV-Ip', 'MAYO-2', 'MAYO-1', 'OV-Ip-pkc', 'QRUOV-1q127L3-aes', 'MAYO-3', 'QRUOV-1q31L3-aes']
CORE_ROWS = ['OV-Ip', 'MAYO-2', 'MAYO-1', 'OV-Ip-pkc', 'MAYO-3']
TAU_Q5 = {'MAYO-1': '1.0015', 'MAYO-2': '1.0019', 'MAYO-3': '1.0014', 'OV-Ip': '1.0255', 'OV-Ip-pkc': '1.0085', 'QRUOV-1q127L3-aes': '1.0022'}
K_E1 = {'OV-Ip': '1.0', 'MAYO-2': '1.2073', 'MAYO-1': '1.1254', 'OV-Ip-pkc': '1.1402', 'QRUOV-1q127L3-aes': '1.0', 'MAYO-3': '1.2005'}
LOAD_COEF = Fr(105, 100)
RANK = {'COVERED': 0, 'SAFE_NO_RAISE': 1, 'ABOVE_1_2X': 2}
CHECKS = []

NATIVE = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    OQS_SIG *s;
    size_t nk, ns, pkl, sgl;
    uint8_t *pk, *sig, *msg;
    size_t *slen;
} corpus;

static void fill(uint8_t *p, size_t len, uint64_t x) {
    for (size_t i = 0; i < len; i++) {
        x = x * 6364136223846793005ULL + 1442695040888963407ULL;
        p[i] = (uint8_t)(x >> 56);
    }
}

static int64_t ns_of(struct timespec a, struct timespec b) {
    return (int64_t)(b.tv_sec - a.tv_sec) * 1000000000LL + (int64_t)(b.tv_nsec - a.tv_nsec);
}

void corpus_free(void *v) {
    corpus *c = (corpus *)v;
    if (!c) return;
    if (c->s) OQS_SIG_free(c->s);
    free(c->pk); free(c->sig); free(c->msg); free(c->slen); free(c);
}

void *corpus_new(const char *alg, size_t nk, size_t ns, unsigned seed) {
    corpus *c = (corpus *)calloc(1, sizeof *c);
    if (!c) return NULL;
    c->s = OQS_SIG_new(alg);
    if (!c->s || nk == 0 || ns < nk) { corpus_free(c); return NULL; }
    c->nk = nk; c->ns = ns;
    c->pkl = c->s->length_public_key;
    c->sgl = c->s->length_signature;
    size_t skl = c->s->length_secret_key;
    c->pk = (uint8_t *)malloc(nk * c->pkl);
    c->sig = (uint8_t *)malloc(ns * c->sgl);
    c->msg = (uint8_t *)malloc(ns * 32);
    c->slen = (size_t *)malloc(ns * sizeof(size_t));
    uint8_t *sk = (uint8_t *)malloc(skl);
    if (!c->pk || !c->sig || !c->msg || !c->slen || !sk) { free(sk); corpus_free(c); return NULL; }
    for (size_t k = 0; k < nk; k++) {
        if (OQS_SIG_keypair(c->s, c->pk + k * c->pkl, sk) != OQS_SUCCESS) {
            OQS_MEM_secure_free(sk, skl); corpus_free(c); return NULL;
        }
        for (size_t i = k; i < ns; i += nk) {
            fill(c->msg + 32 * i, 32, ((uint64_t)seed << 32) ^ (uint64_t)i);
            if (OQS_SIG_sign(c->s, c->sig + i * c->sgl, &c->slen[i], c->msg + 32 * i, 32, sk) != OQS_SUCCESS) {
                OQS_MEM_secure_free(sk, skl); corpus_free(c); return NULL;
            }
        }
    }
    OQS_MEM_secure_free(sk, skl);
    return c;
}

static int ver(corpus *c, size_t i, const uint8_t *m, size_t k) {
    return OQS_SIG_verify(c->s, m, 32, c->sig + i * c->sgl, c->slen[i], c->pk + k * c->pkl) == OQS_SUCCESS;
}

int controls(void *v) {
    corpus *c = (corpus *)v;
    int valid = 1, wm = 1, wk = 1, fixed = 1;
    uint8_t m[32];
    for (size_t i = 0; i < c->ns; i++) {
        size_t k = i % c->nk;
        if (c->slen[i] != c->sgl) fixed = 0;
        if (!ver(c, i, c->msg + 32 * i, k)) valid = 0;
        memcpy(m, c->msg + 32 * i, 32);
        m[31] ^= 0x80;
        if (ver(c, i, m, k)) wm = 0;
        if (c->nk > 1 && ver(c, i, c->msg + 32 * i, (k + 1) % c->nk)) wk = 0;
    }
    return valid | (wm << 1) | (wk << 2) | (fixed << 3);
}

int measure_jobs(void **cs, const int *ci, const size_t *si, size_t n, int64_t *out) {
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    for (size_t j = 0; j < n; j++) {
        corpus *c = (corpus *)cs[ci[j]];
        size_t i = si[j];
        if (!ver(c, i, c->msg + 32 * i, i % c->nk)) return -1;
    }
    clock_gettime(CLOCK_MONOTONIC, &b);
    out[0] = ns_of(a, b);
    return 0;
}
'''


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def failed():
    return any(not c['ok'] for c in CHECKS)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def load_gate():
    Z = load(Z3_PATH, 'z3_for_k1')
    X1 = load(Z.X1_PATH, 'x1_k1')
    A2 = load(Z.A2_PATH, 'a2_k1')
    XD = load(Z.X1P_PATH, 'x1d_k1')
    XD.X1 = X1
    XD.STD_CHARGE_MAX = Z.S_D
    XD.L_REF = {r: XD.life(XD.F10_REF[r]) for r in XD.A1_ENABLED}
    XD.L_FIRST = {r: XD.life(XD.F10_FIRST[r]) for r in XD.A1_ENABLED}
    G = load(Z.Z2_PATH, 'z2_k1')
    G.X1, G.A2, G.X1P = X1, A2, XD
    Z.X1, Z.A2, Z.XD, Z.G = X1, A2, XD, G
    return Z, G, XD


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def phi(row):
    return Fr(TAU_Q5.get(row, '1')) * (1 + LOAD_COEF * (Fr(K_E1.get(row, '1')) - 1))


def norm(s):
    return ''.join(c for c in s.lower() if c.isalnum())


def find_mech(row, mechs):
    n = norm(row)
    for m in mechs:
        if norm(m) == n:
            return m
    if row.startswith('QRUOV'):
        q = 'q31' if 'q31' in row else 'q127'
        prf = 'aes' if row.endswith('aes') else 'shake'
        for m in mechs:
            k = norm(m)
            if 'qruov' in k and q in k and 'l3' in k and prf in k and 'l10' not in k:
                return m
    return None


def detect_class():
    m, s = platform.machine().lower(), platform.system().lower()
    if m in ('x86_64', 'amd64'):
        return 'x86_64'
    if m in ('arm64', 'aarch64'):
        return 'apple_m' if s == 'darwin' else 'arm64'
    if m.startswith('riscv64'):
        return 'riscv64'
    return None


def build(tmp):
    src, so = Path(tmp) / 'k1.c', Path(tmp) / 'k1.so'
    src.write_text(NATIVE, encoding='utf-8')
    flags = []
    for p in [x for x in (os.environ.get('OQS_PREFIX'), '/usr/local', '/opt/homebrew', '/usr') if x]:
        flags += ['-I' + p + '/include', '-L' + p + '/lib', '-L' + p + '/lib64', '-Wl,-rpath,' + p + '/lib', '-Wl,-rpath,' + p + '/lib64']
    base = ['cc', '-std=gnu11', '-O2', '-fPIC', '-shared', str(src)] + flags
    err = ''
    built = False
    for libs in (['-loqs', '-lcrypto', '-pthread'], ['-loqs', '-pthread']):
        p = subprocess.run(base + libs + ['-o', str(so)], capture_output=True, text=True, timeout=180)
        if p.returncode == 0:
            built = True
            break
        err = p.stderr[-300:]
    if not built:
        raise RuntimeError(err)
    lib = ct.CDLL(str(so))
    P, S = ct.c_void_p, ct.c_size_t
    lib.corpus_new.argtypes, lib.corpus_new.restype = [ct.c_char_p, S, S, ct.c_uint], P
    lib.corpus_free.argtypes, lib.corpus_free.restype = [P], None
    lib.controls.argtypes, lib.controls.restype = [P], ct.c_int
    lib.measure_jobs.argtypes = [ct.POINTER(P), ct.POINTER(ct.c_int), ct.POINTER(S), S, ct.POINTER(ct.c_int64)]
    lib.measure_jobs.restype = ct.c_int
    return lib


class Bench:
    def __init__(self, lib):
        self.lib, self.h, self.arr = lib, [], None

    def corp(self, alg, nk, ns, seed):
        h = self.lib.corpus_new(alg.encode(), nk, ns, seed)
        if not h:
            return None, 0
        fl = self.lib.controls(h)
        self.h.append(h)
        return len(self.h) - 1, fl

    def freeze(self):
        self.arr = (ct.c_void_p * len(self.h))(*self.h)

    def jobs(self, pairs):
        n = len(pairs)
        return ((ct.c_int * n)(*[p[0] for p in pairs]), (ct.c_size_t * n)(*[p[1] for p in pairs]), n)

    def run(self, jb):
        out = (ct.c_int64 * 1)()
        rc = self.lib.measure_jobs(self.arr, jb[0], jb[1], jb[2], out)
        return max(1, int(out[0])), rc == 0

    def free(self):
        for h in self.h:
            self.lib.corpus_free(h)
        self.h = []


def paired(B, jc, jf):
    _, o1 = B.run(jc)
    _, o2 = B.run(jf)
    ok = o1 and o2
    tcl, tfl = [], []
    for rd in range(ROUNDS):
        if rd % 2 == 0:
            tf, a = B.run(jf)
            tc, b = B.run(jc)
        else:
            tc, b = B.run(jc)
            tf, a = B.run(jf)
        ok = ok and a and b
        tcl.append(tc)
        tfl.append(tf)
    r = sorted(Fr(tc, jc[2]) / Fr(tf, jf[2]) for tc, tf in zip(tcl, tfl))
    return {'r_max': r[-1], 'r_med': r[len(r) // 2], 'ok': ok}


def to_report(cls, sub, ratios):
    ref, first = {}, {}
    for row, (rd, rs) in ratios.items():
        f = phi(row)
        wr = max(1, min(BLOCK, ceil_fr(FA_W * rd * f)))
        wf = max(1, min(BLOCK, max(wr, ceil_fr(FA_W * rs * f))))
        ref[row], first[row] = int(wr), int(wf)
    return {'cpu_class': cls, 'submitter': sub, 'ref': ref, 'first': first}


def envelope(reports):
    env = {}
    for field, base in (('ref', F10_REF), ('first', F10_FIRST)):
        for row in base:
            vals = [r[field][row] for r in reports if row in r[field]]
            if not vals:
                continue
            w, p = max(vals), base[row]
            v = 'COVERED' if w <= p else ('SAFE_NO_RAISE' if 5 * w <= 6 * p else 'ABOVE_1_2X')
            env[row + '/' + field] = {'max_reported_wu': w, 'f10_wu': p, 'verdict': v}
    worst = max((e['verdict'] for e in env.values()), key=lambda v: RANK[v]) if env else None
    return env, worst


def finish(out, extra):
    fails = [c for c in CHECKS if not c['ok']]
    out['checks_passed'] = len(CHECKS) - len(fails)
    out['checks_total'] = len(CHECKS)
    out['failures'] = [{'name': c['name'], 'detail': str(c['detail'])[:300]} for c in fails]
    out['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, default=str))
    token = 'K1_XCPU_REPORTER_KIT_READY' if not fails else 'K1_FAIL'
    print(('FAIL: ' if fails else 'PASS: ') + 'SIT-BIP-0002 R6.5-K1 | %s | %s | %d/%d checks' % (token, extra, out['checks_passed'], out['checks_total']))
    sys.exit(1 if fails else 0)


def main():
    ap = argparse.ArgumentParser(description='SIT-BIP-0002 R6.5-K1 cross-CPU reporter kit')
    ap.add_argument('--report', action='store_true', help='produce one submittable report instead of the 3-set self-test')
    ap.add_argument('--cpu-class', default=None, help='override detected class (arm64, apple_m, riscv64, x86_64)')
    ap.add_argument('--submitter', default=None, help='1..64 chars; default is a random anonymous id')
    ap.add_argument('--out', default=None, help='write the Z3.2 report JSON here')
    a = ap.parse_args()
    nsets = 1 if a.report else 3
    out = {'spec': 'SIT-BIP-0002 R6.5-K1 cross-CPU reporter kit', 'mode': 'report' if a.report else 'self_test',
           'z3_freeze_sha16': Z3_FREEZE_SHA16, 'rules': 'K1.1-K1.6 (see docstring)'}
    core = None
    try:
        allowed = sorted(os.sched_getaffinity(0))
        core = allowed[len(allowed) // 2]
        os.sched_setaffinity(0, {core})
    except Exception:
        core = None
    cls = a.cpu_class or detect_class()
    out['host'] = {'machine': platform.machine(), 'system': platform.system(), 'pinned_core': core, 'cpu_class': cls}
    try:
        Z, G, XD = load_gate()
        ok = check('z3_gate_loaded', all(hasattr(Z, n) for n in ('validate', 'score_epoch')) and hasattr(G, 'z2_gate') and hasattr(G, 'init_state'))
    except Exception as ex:
        ok = check('z3_gate_loaded', False, repr(ex))
    if not ok:
        finish(out, 'gate not loaded')
    check('literals_match_z3_gate', sorted(G.ENABLED) == sorted(ENABLED)
          and all(G.F10_REF[r] == F10_REF[r] and G.F10_FIRST[r] == F10_FIRST[r] for r in ENABLED)
          and XD.L_FIRST['OV-Ip'] == Z.S_D == 395453, {'s_d': Z.S_D})
    check('cpu_class_allowed', cls in tuple(G.ALLOWED), [cls, list(G.ALLOWED)])
    sub0 = a.submitter or ('anon-' + secrets.token_hex(6))
    check('submitter_length_1_64', 1 <= len(sub0) <= 64, len(sub0))
    if failed():
        finish(out, 'preconditions')
    try:
        import oqs
        en = list(oqs.get_enabled_sig_mechanisms())
        try:
            out['host']['liboqs'] = oqs.oqs_version()
        except Exception:
            pass
    except Exception as ex:
        en = []
        check('oqs_import', False, repr(ex))
    mech = {r: find_mech(r, en) for r in ENABLED}
    out['mechanisms'] = mech
    check('falcon_anchor_enabled', FA_ALG in en)
    check('ov_mayo_rows_enabled', all(mech[r] for r in CORE_ROWS), [r for r in CORE_ROWS if not mech[r]])
    if failed():
        finish(out, 'liboqs rows missing')
    tmp = tempfile.mkdtemp(prefix='k1_')
    try:
        lib = build(tmp)
        check('native_build', True)
    except Exception as ex:
        check('native_build', False, str(ex)[:300])
        finish(out, 'native build')
    B = Bench(lib)
    rng = random.Random(2428)

    def shuffled(slot, nsig, n):
        js = [(slot, j % nsig) for j in range(n)]
        rng.shuffle(js)
        return js

    fsp, f1 = B.corp(FA_ALG, FA_SPREAD_KEYS, FA_SPREAD_KEYS, 11)
    fdn, f2 = B.corp(FA_ALG, 1, DENSE_SIGS, 12)
    check('falcon_corpora_controls', fsp is not None and fdn is not None and f1 == 15 and f2 == 15, [f1, f2])
    spec = {}
    for i, r in enumerate([x for x in ENABLED if mech[x]]):
        n_sp = BLOCK // F10_FIRST[r]
        n_dn = 1 + (BLOCK - F10_FIRST[r]) // F10_REF[r]
        k_sp, s_dn = min(n_sp, SPREAD_CAP), min(DENSE_SIGS, n_dn)
        sp, h1 = B.corp(mech[r], k_sp, k_sp, 500 + i)
        dn, h2 = B.corp(mech[r], 1, s_dn, 700 + i)
        if check('controls:' + r, sp is not None and dn is not None and h1 == 15 and h2 == 15, [h1, h2]):
            spec[r] = {'n_spread': n_sp, 'n_dense': n_dn, 'spread_keys': k_sp, 'dense_sigs': s_dn, 'sp': sp, 'dn': dn}
    if failed():
        B.free()
        finish(out, 'corpus controls')
    B.freeze()
    j_fs = B.jobs(shuffled(fsp, FA_SPREAD_KEYS, FA_N))
    j_fd = B.jobs(shuffled(fdn, DENSE_SIGS, FA_N))
    for r, s in spec.items():
        s['js'] = B.jobs(shuffled(s['sp'], s['spread_keys'], s['n_spread']))
        s['jd'] = B.jobs(shuffled(s['dn'], s['dense_sigs'], s['n_dense']))
    ctrl = paired(B, j_fs, j_fs)
    check('falcon_self_ratio_control', ctrl['ok'] and Fr(85, 100) <= ctrl['r_med'] <= Fr(115, 100), float(ctrl['r_med']))
    sets = []
    for k in range(nsets):
        rs = {}
        for r, s in spec.items():
            d = paired(B, s['jd'], j_fd)
            p = paired(B, s['js'], j_fs)
            check('timed_verifies_ok:%s:set%d' % (r, k), d['ok'] and p['ok'])
            rs[r] = (d['r_max'], p['r_max'])
        sets.append(rs)
    B.free()
    out['falcon_self_ratio_med'] = round(float(ctrl['r_med']), 4)
    out['shapes'] = {r: {x: s[x] for x in ('n_spread', 'n_dense', 'spread_keys', 'dense_sigs')} for r, s in spec.items()}
    out['phi'] = {r: round(float(phi(r)), 6) for r in spec}
    out['ratios'] = [{r: {'r_dense_max': round(float(v[0]), 4), 'r_spread_max': round(float(v[1]), 4)} for r, v in rs.items()} for rs in sets]
    subs = [sub0] if a.report else ['k1-selftest-%s-%d' % (cls, k) for k in range(nsets)]
    reports = [to_report(cls, subs[k], sets[k]) for k in range(nsets)]
    for i, rep in enumerate(reports):
        e = Z.validate(rep)
        check('z3_validate_accepts_report_%d' % i, e is None, e)
    bad = json.loads(json.dumps(reports[0]))
    bad['first'][sorted(bad['first'])[0]] = 0
    check('z3_validate_rejects_zero_value_control', Z.validate(bad) == 'bad_value', Z.validate(bad))
    gate, rej = Z.score_epoch(G.init_state(), reports)
    check('score_epoch_rejects_none', rej == [], rej)
    check('single_class_cannot_clear_veto', gate['veto_clears'] is False, gate['veto_clears'])
    worst_cls = gate['classes'].get(cls, {}).get('worst')
    raised = {f + '/' + r: [b[r], gate[f][r]] for f, b in (('ref', F10_REF), ('first', F10_FIRST)) for r in b if gate[f].get(r) != b[r]}
    env, env_worst = envelope(reports)
    out['reports'] = reports
    out['missing_rows'] = [r for r in ENABLED if r not in spec]
    out['local_envelope_not_evidence'] = env
    out['local_envelope_worst'] = env_worst
    out['selftest_gate'] = {'veto_clears': gate['veto_clears'], 'class_worst': worst_cls, 'would_raise_in_scratch_state': raised,
                            'note': 'scratch state discarded; same-host reports are a control, not intake evidence'}
    out['scope'] = ('Idle pinned core where the OS allows; native OQS_SIG_verify only; E2 block shapes at F10 charges; '
                    'frozen x86 phi applied; no transaction parsing; 0 consensus bytes; no price changed.')
    if a.out:
        Path(a.out).write_text(json.dumps(reports[0], sort_keys=True), encoding='utf-8')
        out['written'] = a.out
    finish(out, 'class=%s sets=%d rows=%d/7 envelope_worst=%s gate_worst=%s' % (cls, nsets, len(spec), env_worst, worst_cls))


if __name__ == '__main__':
    main()

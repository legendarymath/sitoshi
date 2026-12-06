#!/usr/bin/env python3
# RT-WRF4 (Red-Team): is SIT-BIP-0414 R3's 4,864 WU charge enough once the verifier's unrank runs
# on a CPU without SHA-NI?
# R3 charges 16 WU x (hash compressions + ceil((T+L)/4)). RT-WRF3 (T2230) measured 25.02 WU per
# compression on the no-SHA-NI path. The verifier must also turn the 240-bit digest into L digits
# before it can finish any chain. This gate builds a native full-table unrank for four profiles,
# times it in two digit orders (R3's digit-ascending order, and a deficit-ascending order whose work
# is exactly D+L), and prices it with SHA-256 and ML-DSA-44 timed on the same pinned core under the
# default, no-SHA-NI and no-SHA-NI/no-AVX OpenSSL modes.
# Bias: bulk-hash compression time is a lower bound, the compression count is the smallest used by
# any receipt, and ML-DSA time includes Python call overhead, so every need figure favours 0414.
import ctypes as ct
import functools
import json
import math
import os
import random
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

T_START = time.time()
ML_WU, FA_WU, SLH_WU = 3907, 1471, 28105
BITS = 240
R3_DECLARED_WU = 4864
FAIL = []
PROFILES = [
    {'name': 'R3_w4', 'w': 4, 'L': 128, 'T': 241, 'declared_wu': 4864, 'source': 'T2226 R3 receipt'},
    {'name': 'T2223_w8', 'w': 8, 'L': 100, 'T': 541, 'declared_wu': 3200, 'source': 'T2223 optimum'},
    {'name': 'WRF3_wide_w16', 'w': 16, 'L': 98, 'T': 1312, 'declared_wu': 3161, 'source': 'T2230 widened sweep'},
    {'name': 'WRF3_floor_w16', 'w': 16, 'L': 139, 'T': 1976, 'declared_wu': 4528, 'source': 'T2230 floor optimum'},
]
ORDERS = ('digit_ascending', 'deficit_ascending')
WCFG = {4: 2, 8: 3, 16: 4, 32: 5, 64: 6, 256: 8}

NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
enum { L = PL, D = PD, CAP = PCAP, LIMBS = 5 };
typedef struct { uint64_t v[LIMBS]; } Num;
typedef struct { Num count[D + 1]; } Row;
static Num add(Num a, Num b) {
    uint64_t carry = 0;
    for (int i = 0; i < LIMBS; ++i) {
        uint64_t sum = a.v[i] + b.v[i];
        uint64_t value = sum + carry;
        carry = (sum < a.v[i]) || (value < sum);
        a.v[i] = value;
    }
    return a;
}
static Num sub(Num a, Num b) {
    uint64_t borrow = 0;
    for (int i = 0; i < LIMBS; ++i) {
        uint64_t x = a.v[i], y = b.v[i];
        a.v[i] = x - y - borrow;
        borrow = (x < y) || ((x == y) && borrow);
    }
    return a;
}
static int cmp(Num a, Num b) {
    for (int i = LIMBS - 1; i >= 0; --i)
        if (a.v[i] != b.v[i]) return a.v[i] < b.v[i] ? -1 : 1;
    return 0;
}
static int is_zero(Num a) {
    for (int i = 0; i < LIMBS; ++i) if (a.v[i]) return 0;
    return 1;
}
static Num load_rank(const unsigned char *in) {
    Num r;
    memset(&r, 0, sizeof r);
    for (int i = 0; i < 8 * LIMBS; ++i) r.v[i / 8] |= ((uint64_t)in[i]) << (8 * (i % 8));
    return r;
}
size_t context_bytes(void) { return sizeof(Row) * (L + 1); }
void init_context(Row *rows) {
    memset(rows, 0, context_bytes());
    rows[0].count[0].v[0] = 1;
    for (int n = 1; n <= L; ++n) {
        rows[n] = rows[n - 1];
        for (int s = D; s >= 1; --s)
            for (int e = 1; e <= CAP && e <= s; ++e)
                rows[n].count[s] = add(rows[n].count[s], rows[n].count[s - e]);
    }
}
static int choose(const Row *suf, Num *rank, int *rem, unsigned *ops, int deficit_first) {
    int emax = *rem < CAP ? *rem : CAP;
    for (int k = 0; k <= emax; ++k) {
        int e = deficit_first ? k : emax - k;
        Num w = suf->count[*rem - e];
        ++*ops;
        if (cmp(*rank, w) < 0) { *rem -= e; return CAP - e; }
        *rank = sub(*rank, w);
    }
    return -1;
}
int decode(const Row *rows, int order, const unsigned char *ranks, size_t count,
           unsigned char *out, unsigned *ops_out) {
    for (size_t i = 0; i < count; ++i) {
        Num r = load_rank(ranks + i * 8 * LIMBS);
        if (cmp(r, rows[L].count[D]) >= 0) return 0;
        int rem = D;
        unsigned ops = 0;
        for (int j = 0; j < L; ++j) {
            int d = choose(rows + (L - j - 1), &r, &rem, &ops, order);
            if (d < 0) return 0;
            out[i * L + j] = (unsigned char)d;
        }
        if (rem != 0 || !is_zero(r)) return 0;
        ops_out[i] = ops;
    }
    return 1;
}
'''


def gate(name, ok, detail=''):
    if not ok:
        FAIL.append(name + ': ' + str(detail)[:300])


def count_rows(lmax, cap):
    rows = [[1]]
    for _ in range(lmax):
        prev = rows[-1]
        n = len(prev) + cap
        out = [0] * n
        s = 0
        for t in range(n):
            if t < len(prev):
                s += prev[t]
            k = t - cap - 1
            if 0 <= k < len(prev):
                s -= prev[k]
            out[t] = s
        rows.append(out)
    return rows


def closed(j, s, cap):
    if j == 0:
        return 1 if s == 0 else 0
    if s < 0 or s > j * cap:
        return 0
    tot = 0
    for k in range(0, min(j, s // (cap + 1)) + 1):
        tot += (-1) ** k * math.comb(j, k) * math.comb(s - (cap + 1) * k + j - 1, j - 1)
    return tot


@functools.lru_cache(maxsize=None)
def top_closed(L, cap, bits):
    thr = 1 << bits
    mid = (L * cap) // 2
    if closed(L, mid, cap) < thr:
        return None
    lo, hi = 0, 1
    while hi < mid and closed(L, hi, cap) < thr:
        lo, hi = hi, min(2 * hi, mid)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if closed(L, m, cap) >= thr:
            hi = m
        else:
            lo = m
    return L * cap - hi


def comps_for(L, cap, T):
    steps = L * cap - T
    return steps, steps + -(-(L * 32 + 11) // 64) + 2


def deficit_rows(rows, L, D, cap):
    F = []
    for n in range(L + 1):
        F.append([rows[n][n * cap - s] if 0 <= n * cap - s else 0 for s in range(D + 1)])
    return F


def unrank_def(r, L, D, cap, F, deficit_first):
    out, rem, ops = [], D, 0
    for j in range(L):
        row = F[L - j - 1]
        emax = min(cap, rem)
        es = range(0, emax + 1) if deficit_first else range(emax, -1, -1)
        for e in es:
            c = row[rem - e]
            ops += 1
            if r < c:
                out.append(cap - e)
                rem -= e
                break
            r -= c
        else:
            raise ValueError('rank out of range')
    if rem or r:
        raise ValueError('residual')
    return out, ops


def rank_def(digits, L, D, cap, F, deficit_first):
    rem, r = D, 0
    for j, d in enumerate(digits):
        e = cap - d
        row = F[L - j - 1]
        emax = min(cap, rem)
        es = range(0, e) if deficit_first else range(emax, e, -1)
        for ee in es:
            r += row[rem - ee]
        rem -= e
    return r


def unrank_sum(r, L, T, cap, rows, digit_desc):
    out = []
    for i in range(L):
        row = rows[L - 1 - i]
        lo = max(0, T - (len(row) - 1))
        hi = min(cap, T)
        ds = range(hi, lo - 1, -1) if digit_desc else range(lo, hi + 1)
        for d in ds:
            c = row[T - d]
            if r < c:
                out.append(d)
                T -= d
                break
            r -= c
        else:
            raise ValueError('rank out of range')
    if T != 0 or r != 0:
        raise ValueError('residual')
    return out


def pack(values):
    return b''.join(v.to_bytes(40, 'little') for v in values)


def build(tmp, p, D):
    src = Path(tmp) / (p['name'] + '.c')
    so = Path(tmp) / (p['name'] + '.so')
    src.write_text(NATIVE, encoding='ascii')
    subprocess.run(['cc', '-O2', '-std=c11', '-Wall', '-fPIC', '-shared', '-DPL=%d' % p['L'], '-DPD=%d' % D,
                    '-DPCAP=%d' % (p['w'] - 1), str(src), '-o', str(so)], check=True)
    lib = ct.CDLL(str(so))
    lib.context_bytes.argtypes = []
    lib.context_bytes.restype = ct.c_size_t
    lib.init_context.argtypes = [ct.c_void_p]
    lib.init_context.restype = None
    lib.decode.argtypes = [ct.c_void_p, ct.c_int, ct.c_char_p, ct.c_size_t, ct.c_void_p, ct.c_void_p]
    lib.decode.restype = ct.c_int
    size = lib.context_bytes()
    ctx = (ct.c_uint64 * (size // 8))()
    t0 = time.thread_time_ns()
    lib.init_context(ctx)
    return lib, ctx, size, time.thread_time_ns() - t0


try:
    PIN = sorted(os.sched_getaffinity(0))[-1]
    os.sched_setaffinity(0, {PIN})
except Exception:
    PIN = 0
rng = random.Random(2231)
UNRANK = {}
with tempfile.TemporaryDirectory() as tmp:
    COMPILER = subprocess.check_output(['cc', '--version'], text=True).splitlines()[0]
    for p in PROFILES:
        nm, w, L, T = p['name'], p['w'], p['L'], p['T']
        cap = w - 1
        D = L * cap - T
        rows = count_rows(L, cap)
        total = rows[L][T]
        gate(nm + '_layer_covers_2^240', total >= 1 << BITS, total.bit_length())
        gate(nm + '_fits_5_limbs', total < 1 << 320, total.bit_length())
        top = top_closed(L, cap, BITS)
        F = deficit_rows(rows, L, D, cap)
        gate(nm + '_deficit_total', F[L][D] == total)
        lib, ctx, size, init_ns = build(tmp, p, D)
        bad = 0
        for n in range(L + 1):
            for s in range(D + 1):
                base = (n * (D + 1) + s) * 5
                v = 0
                for k in range(5):
                    v |= ctx[base + k] << (64 * k)
                if v != F[n][s]:
                    bad += 1
        gate(nm + '_native_table_matches', bad == 0, bad)
        ranks = [0, 1, (1 << BITS) - 1, total - 1] + [rng.getrandbits(BITS) for _ in range(508)]
        raw = pack(ranks)
        orders = {}
        for oi, oname in enumerate(ORDERS):
            out = ct.create_string_buffer(L * len(ranks))
            opsb = (ct.c_uint * len(ranks))()
            ok = lib.decode(ctx, oi, raw, len(ranks), out, opsb)
            gate(nm + '_' + oname + '_decode_ok', ok == 1)
            mism = rt_bad = oracle_bad = 0
            buf = out.raw
            for i, r in enumerate(ranks):
                dig = list(buf[i * L:(i + 1) * L])
                py, pops = unrank_def(r, L, D, cap, F, oi == 1)
                if dig != py or opsb[i] != pops:
                    mism += 1
                if sum(py) != T or max(py) > cap or rank_def(py, L, D, cap, F, oi == 1) != r:
                    rt_bad += 1
                if i < 32 and unrank_sum(r, L, T, cap, rows, oi == 1) != py:
                    oracle_bad += 1
            gate(nm + '_' + oname + '_native_vs_python', mism == 0, mism)
            gate(nm + '_' + oname + '_roundtrip', rt_bad == 0, rt_bad)
            gate(nm + '_' + oname + '_sum_oracle', oracle_bad == 0, oracle_bad)
            ops = list(opsb)
            if oi == 1:
                gate(nm + '_deficit_order_exact_D_plus_L', all(x == D + L for x in ops), (min(ops), max(ops), D + L))
            else:
                gate(nm + '_digit_order_le_T_plus_L', max(ops) <= T + L, (max(ops), T + L))
            g1 = ct.create_string_buffer(L)
            g2 = (ct.c_uint * 1)()
            gate(nm + '_' + oname + '_rejects_out_of_layer', lib.decode(ctx, oi, pack([total]), 1, g1, g2) == 0)
            orders[oname] = {'ops_max': max(ops), 'ops_mean': statistics.mean(ops),
                             'ops_bound': (D + L) if oi == 1 else (T + L)}
        corpus = [rng.getrandbits(BITS) for _ in range(512)]
        craw = pack(corpus)
        cout = ct.create_string_buffer(L * len(corpus))
        cops = [(ct.c_uint * len(corpus))(), (ct.c_uint * len(corpus))()]
        samples = [[], []]
        for rnd in range(9):
            for oi in ((0, 1) if rnd % 2 == 0 else (1, 0)):
                t0 = time.thread_time_ns()
                ok = lib.decode(ctx, oi, craw, len(corpus), cout, cops[oi])
                el = time.thread_time_ns() - t0
                gate(nm + '_timed_decode_ok', ok == 1)
                if rnd:
                    samples[oi].append(el)
        for oi, oname in enumerate(ORDERS):
            med = statistics.median(samples[oi]) / len(corpus)
            mean_ops = statistics.mean(list(cops[oi]))
            orders[oname].update({'median_ns_per_rank': round(med, 2), 'timed_ops_mean': round(mean_ops, 2),
                                  'ns_per_op': med / mean_ops})
        UNRANK[nm] = {'D': D, 'top_layer_closed': top, 'is_top_layer': top == T, 'table_B': size,
                      'table_init_ns': init_ns, 'layer_bits': total.bit_length(), 'orders': orders}

CHILD = '''
import hashlib, json, os, ssl, statistics, sys, time
cpu = int(sys.argv[1])
try:
    os.sched_setaffinity(0, {cpu})
except Exception:
    pass
buf = bytes((i * 131 + 7) & 0xff for i in range(1 << 20))
blocks = (len(buf) + 9 + 63) // 64
ref = hashlib.sha256(buf).hexdigest()
ts = []
for _ in range(25):
    t = time.perf_counter_ns()
    hashlib.sha256(buf).digest()
    ts.append(time.perf_counter_ns() - t)
out = {'openssl': ssl.OPENSSL_VERSION, 'digest': ref,
       'abc_ok': hashlib.sha256(b'abc').hexdigest() == 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad',
       'comp_ns_min': min(ts) / blocks, 'comp_ns_median': statistics.median(ts) / blocks}
try:
    import warnings
    warnings.filterwarnings('ignore')
    import oqs
    vs = []
    ok = True
    for k in range(4):
        sg = oqs.Signature('ML-DSA-44')
        pk = sg.generate_keypair()
        m = b'rt-wrf4 %d' % k
        s = sg.sign(m)
        ok = ok and sg.verify(m, s, pk) and not sg.verify(m + b'x', s, pk)
        for _ in range(400):
            t = time.perf_counter_ns()
            sg.verify(m, s, pk)
            vs.append(time.perf_counter_ns() - t)
    out['ml_ok'] = bool(ok)
    out['ml_ns_median'] = statistics.median(vs)
except Exception as e:
    out['ml_error'] = type(e).__name__ + ': ' + str(e)[:200]
print('RTWRF4_CHILD ' + json.dumps(out))
'''


def cpu_flags():
    try:
        with open('/proc/cpuinfo') as fh:
            for line in fh:
                if line.startswith('flags'):
                    return set(line.split(':', 1)[1].split())
    except Exception:
        pass
    return set()


FLAGS = cpu_flags()
HAS_SHANI = 'sha_ni' in FLAGS
MODES = [('default', None), ('no_shani', '~0x0:~0x20000000'),
         ('no_shani_no_avx', '~0x1000000000000000:~0x20000020')]
runs = {m: [] for m, _ in MODES}
errs = []
for rnd in range(2):
    for name, mask in MODES:
        env = dict(os.environ)
        env.pop('OPENSSL_ia32cap', None)
        if mask:
            env['OPENSSL_ia32cap'] = mask
        try:
            pr = subprocess.run([sys.executable, '-c', CHILD, str(PIN)], env=env, capture_output=True,
                                text=True, timeout=600)
            got = [x for x in pr.stdout.splitlines() if x.startswith('RTWRF4_CHILD ')]
            if got:
                runs[name].append(json.loads(got[-1][len('RTWRF4_CHILD '):]))
            else:
                errs.append((name, pr.returncode, pr.stderr[-300:]))
        except Exception as e:
            errs.append((name, type(e).__name__, str(e)[:200]))
for name, _ in MODES:
    gate('child_ran_' + name, len(runs[name]) == 2, errs)

agg = {}
for name, _ in MODES:
    rs = runs[name]
    if not rs:
        continue
    mls = [r['ml_ns_median'] for r in rs if 'ml_ns_median' in r]
    agg[name] = {'comp_ns': min(r['comp_ns_min'] for r in rs), 'digest': rs[0]['digest'],
                 'abc_ok': all(r['abc_ok'] for r in rs), 'openssl': rs[0]['openssl'],
                 'ml_ns': max(mls) if mls else None,
                 'ml_ok': bool(mls) and all(r.get('ml_ok', False) for r in rs if 'ml_ns_median' in r)}
have_default = 'default' in agg and agg['default']['ml_ns'] is not None and agg['default']['ml_ok']
gate('default_ml_dsa_measured', have_default, errs)
for name in agg:
    gate('digest_same_' + name, agg[name]['abc_ok'] and agg[name]['digest'] == agg.get('default', {}).get('digest'), name)

report = {'rule': 'RT-WRF4', 'bits': BITS, 'compiler': COMPILER, 'unrank': UNRANK,
          'host': {'sha_ni_flag': HAS_SHANI, 'avx2_flag': 'avx2' in FLAGS, 'pinned_cpu': PIN}}
if not have_default:
    report['failures'] = FAIL
    report['verdict'] = 'RTWRF4_GATE_FAILED'
    print(json.dumps(report, indent=1, default=str))
    print('FAIL: RT-WRF4 | ' + ' ; '.join(FAIL))
    sys.exit(1)

ML_DEF = agg['default']['ml_ns']


def mode_ml(m):
    return agg[m]['ml_ns'] or ML_DEF


mask_ratio = agg['no_shani']['comp_ns'] / agg['default']['comp_ns'] if 'no_shani' in agg else None
mask_effective = bool(mask_ratio and mask_ratio >= 1.5)
floor_modes = ['default'] + (['no_shani'] if HAS_SHANI and mask_effective else [])
eval_modes = [m for m, _ in MODES if m in agg]

results = []
for p in PROFILES:
    cap, L, T = p['w'] - 1, p['L'], p['T']
    steps, comps = comps_for(L, cap, T)
    u = UNRANK[p['name']]['orders']
    row = {'name': p['name'], 'w': p['w'], 'L': L, 'T': T, 'D': L * cap - T, 'verify_steps': steps,
           'compressions': comps, 'witness_B': 32 * L, 'declared_wu': p['declared_wu'], 'source': p['source'],
           'modes': {}, 'required_wu': {}}
    for m in eval_modes:
        cn, ml = agg[m]['comp_ns'], mode_ml(m)
        e = {'wu_per_comp': round(ML_WU * cn / ml, 3), 'hash_only_wu': math.ceil(ML_WU * comps * cn / ml)}
        for o in ORDERS:
            e['need_wu_' + o] = math.ceil(ML_WU * (comps * cn + u[o]['median_ns_per_rank']) / ml)
        row['modes'][m] = e
    for o in ORDERS:
        row['required_wu'][o] = max(32 * L, max(row['modes'][m]['need_wu_' + o] for m in floor_modes))
    row['hash_only_floor_wu'] = max(row['modes'][m]['hash_only_wu'] for m in floor_modes)
    row['declared_covers_need_digit_ascending'] = p['declared_wu'] >= row['required_wu']['digit_ascending']
    results.append(row)

R3 = results[0]
r3_need = R3['required_wu']['digit_ascending']
r3_under = r3_need > R3_DECLARED_WU
op_r3 = UNRANK['R3_w4']['orders']['digit_ascending']['ns_per_op']
ops_per_comp = {m: round(agg[m]['comp_ns'] / op_r3, 3) for m in eval_modes}


def up3(x):
    return math.ceil(x * 1000) / 1000


PC = up3(max(ML_WU * agg[m]['comp_ns'] / mode_ml(m) for m in floor_modes))
PO = up3(max(ML_WU * UNRANK[p['name']]['orders'][o]['ns_per_op'] / mode_ml(m)
             for m in floor_modes for p in PROFILES for o in ORDERS))


def rule_charge(L, cap, T, o):
    D = L * cap - T
    _, cp = comps_for(L, cap, T)
    ops = D + L if o == 'deficit_ascending' else T + L
    return max(32 * L, math.ceil(PC * cp + PO * ops))


for row in results:
    for o in ORDERS:
        ch = rule_charge(row['L'], row['w'] - 1, row['T'], o)
        row.setdefault('repaired_charge_wu', {})[o] = ch
        gate('repaired_covers_' + row['name'] + '_' + o, ch >= row['required_wu'][o], (ch, row['required_wu'][o]))


def sweep(o):
    B = rule_charge(128, 3, 241, o)
    best = []
    for w, lg in WCFG.items():
        cap = w - 1
        lmin, lmax = -(-BITS // lg), B // 32
        cands = []
        for L in range(lmin, lmax + 1):
            t = top_closed(L, cap, BITS)
            if t is None:
                continue
            st, cp = comps_for(L, cap, t)
            cands.append({'w': w, 'L': L, 'T': t, 'D': L * cap - t, 'compressions': cp,
                          'unrank_ops_bound': (L * cap - t + L) if o == 'deficit_ascending' else (t + L),
                          'witness_B': 32 * L, 'charge_wu': rule_charge(L, cap, t, o)})
        if cands:
            bb = min(cands, key=lambda c: (c['charge_wu'], c['witness_B']))
            bb['lmax'] = lmax
            bb['at_sweep_edge'] = bb['L'] == lmax
            best.append(bb)
    return {'bound_wu': B, 'best_per_w': best, 'optimum': min(best, key=lambda c: (c['charge_wu'], c['witness_B']))}


sw = {o: sweep(o) for o in ORDERS}
opt_def = sw['deficit_ascending']['optimum']
gate('deficit_optimum_not_worse_than_digit', opt_def['charge_wu'] <= sw['digit_ascending']['optimum']['charge_wu'])

if HAS_SHANI and not mask_effective:
    verdict = 'RTWRF4_MASK_INEFFECTIVE_FLOOR_UNMEASURED'
elif r3_under:
    verdict = 'RTWRF4_R3_UNDERPRICED_WITH_UNRANK'
else:
    verdict = 'RTWRF4_R3_CHARGE_HOLDS'

report.update({
    'modes': {m: {'comp_ns': round(agg[m]['comp_ns'], 3), 'ml_dsa44_verify_ns': round(mode_ml(m), 1),
                  'openssl': agg[m]['openssl']} for m in eval_modes},
    'mask_ratio_no_shani_vs_default': round(mask_ratio, 3) if mask_ratio else None,
    'mask_effective': mask_effective, 'floor_modes': floor_modes,
    'profiles': results,
    'r3_check': {'declared_wu': R3_DECLARED_WU, 'required_wu_floor': r3_need,
                 'hash_only_floor_wu': R3['hash_only_floor_wu'], 'underpriced': r3_under,
                 'work_per_wu_vs_ml': round(r3_need / R3_DECLARED_WU, 4),
                 'unrank_ops_per_compression_time': ops_per_comp, 'r3_assumed_ops_per_compression': 4},
    'repaired_rule': {'formula': 'max(32L, ceil(PC*compressions + PO*ops_bound)); ops_bound = D+L (deficit order) or T+L (R3 order)',
                      'PC_wu_per_compression': PC, 'PO_wu_per_unrank_op': PO},
    'sweeps': sw,
    'deficit_optimum_below_ML': opt_def['charge_wu'] < ML_WU,
    'anchors_WU': {'ML': ML_WU, 'FA': FA_WU, 'SLH': SLH_WU},
    'required_rule_pins': [
        'R11 charge = max(witness, ceil(PC*compressions + PO*unrank_ops_bound)); PC and PO from the slowest supported consumer path',
        'R12 unrank enumerates deficits ascending, so verifier unrank work is exactly D+L steps',
        'R8 (kept) no SHA-NI price floor; R9 (kept) count table is a consensus constant cross-checked by two formulas'],
    'failures': FAIL,
    'verdict': verdict if not FAIL else 'RTWRF4_GATE_FAILED',
    'scope': 'Native full-table unrank (5x64-bit limbs) vs bulk SHA-256 and liboqs ML-DSA-44 via Python on one pinned core; OpenSSL masks emulate CPUs without SHA-NI/AVX. No Core acceptance test, 0 consensus bytes, frozen v1.2 table unchanged.',
    'runtime_s': round(time.time() - T_START, 2),
})
print(json.dumps(report, indent=1, default=str))
if FAIL:
    print('FAIL: RT-WRF4 | ' + ' ; '.join(FAIL))
    sys.exit(1)
u3 = UNRANK['R3_w4']['orders']
print('PASS: RT-WRF4 | %s | R3 w=4 L=128 need %d WU vs declared %d (hash-only %d) | unrank %.0f ns digit-asc / %.0f ns deficit-asc | ops per comp time default %.2f (R3 assumes 4) | PC=%.3f PO=%.4f | deficit opt w=%d L=%d T=%d %d WU (ML %d)' % (
    verdict, r3_need, R3_DECLARED_WU, R3['hash_only_floor_wu'], u3['digit_ascending']['median_ns_per_rank'],
    u3['deficit_ascending']['median_ns_per_rank'], ops_per_comp['default'], PC, PO, opt_def['w'], opt_def['L'],
    opt_def['T'], opt_def['charge_wu'], ML_WU))

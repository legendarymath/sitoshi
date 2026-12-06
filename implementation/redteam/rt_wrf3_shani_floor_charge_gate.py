#!/usr/bin/env python3
# RT-WRF3 (Red-Team): does SIT-BIP-0414's RT-WRF2 profile (w=8, L=100, T=541, b=240, 3,200 WU)
# stay at or below ML-DSA-44's frozen 3,907 WU work rate on CPUs without SHA-NI?
# Modes (one pinned core, OpenSSL capability mask): default; no_shani (AVX2 SHA-256 path, the
# Intel Skylake..Comet Lake desktop class); no_shani_no_avx (information only).
# Also: exact stale-restore forgery sets at the pinned profile, unrank work and limb width,
# and a closed-form cross-check of the count table that unrank depends on.
# Sweep: T2223's optimum is reproduced with T2223's own L bounds, then re-searched with a proven
# bound (charge >= 32*L bytes, so L > B/32 cannot beat the pinned charge B).
# Bias: compression time is a bulk-hash lower bound and ML-DSA time includes Python call
# overhead, so every price here favours SIT-BIP-0414.
import itertools, json, math, os, random, statistics, subprocess, sys, time

T_START = time.time()
ML_WU, FA_WU, SLH_WU = 3907, 1471, 28105
CHARGE_T2223 = 3200
PRICE_T2223 = 3907 * 60.93 / 15818.2
W, LP, BP = 8, 100, 240
CAP = W - 1
FAIL = []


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


def top_layer(row, bits):
    thr = 1 << bits
    for t in range(len(row) - 1, -1, -1):
        if row[t] >= thr:
            return t
    return None


def unrank_counted(r, L, T, cap, rows):
    out, it, mb = [], 0, 0
    for i in range(L):
        row = rows[L - 1 - i]
        lo = max(0, T - (len(row) - 1))
        hi = min(cap, T)
        for d in range(lo, hi + 1):
            c = row[T - d]
            it += 1
            if c.bit_length() > mb:
                mb = c.bit_length()
            if r < c:
                out.append(d)
                T -= d
                break
            r -= c
        else:
            raise ValueError('rank out of range')
    if T != 0 or r != 0:
        raise ValueError('residual')
    return out, it, mb


def rank(digits, cap, rows):
    L = len(digits)
    T = sum(digits)
    r = 0
    for i, d in enumerate(digits):
        row = rows[L - 1 - i]
        lo = max(0, T - (len(row) - 1))
        for dd in range(lo, d):
            r += row[T - dd]
        T -= d
    return r


def comps_for(L, cap, T):
    steps = L * cap - T
    return steps, steps + -(-(L * 32 + 11) // 64) + 2


# 1. Pinned profile (recomputed, not trusted)
ROWS = {8: count_rows(2 * 86, CAP)}
rows = ROWS[8]
TP = top_layer(rows[LP], BP)
STEPS, COMPS = comps_for(LP, CAP, TP)
C_TOTAL = rows[LP][TP]
gate('profile_T541', TP == 541, TP)
gate('profile_comps212', COMPS == 212 and STEPS == 159, (STEPS, COMPS))
gate('codewords_cover_2^240', C_TOTAL >= 1 << BP, C_TOTAL.bit_length())


# 2. Count table vs closed form (consensus-split guard for unrank)
def closed(j, s, cap):
    if j == 0:
        return 1 if s == 0 else 0
    if s < 0 or s > j * cap:
        return 0
    tot = 0
    for k in range(0, min(j, s // (cap + 1)) + 1):
        tot += (-1) ** k * math.comb(j, k) * math.comb(s - (cap + 1) * k + j - 1, j - 1)
    return tot


cf_checked = cf_bad = 0
for j in range(LP + 1):
    lo = max(0, TP - CAP * (LP - j))
    hi = min(TP, CAP * j)
    for s in range(lo, hi + 1):
        cf_checked += 1
        if closed(j, s, CAP) != rows[j][s]:
            cf_bad += 1
gate('closed_form_table', cf_bad == 0 and cf_checked > 10000, (cf_checked, cf_bad))

# 3. Unrank work and limb width
rng = random.Random(2224)
ranks = [0, (1 << BP) - 1] + [rng.getrandbits(BP) for _ in range(2048)]
its = []
mbits = 0
rt_ok = 0
for r in ranks:
    d, it, mb = unrank_counted(r, LP, TP, CAP, rows)
    its.append(it)
    mbits = max(mbits, mb)
    if sum(d) == TP and max(d) <= CAP and rank(d, CAP, rows) == r:
        rt_ok += 1
gate('unrank_roundtrip', rt_ok == len(ranks), (rt_ok, len(ranks)))
gate('unrank_iter_bound', max(its) <= LP * W, max(its))
gate('limb_width_256', mbits <= 256 and mbits <= C_TOTAL.bit_length(), mbits)
unrank_info = {'ranks': len(ranks), 'iterations_max': max(its), 'iterations_median': statistics.median(its),
               'iteration_bound_L_times_w': LP * W, 'max_table_entry_bits': mbits,
               'codeword_count_bits': C_TOTAL.bit_length(), 'closed_form_entries_checked': cf_checked,
               'closed_form_mismatches': cf_bad}


# 4. Stale-restore forgery sets at the pinned profile
def count_dominating(m, T, cap):
    dp = [1] + [0] * T
    for lo in m:
        pre = [0] * (T + 2)
        for t in range(T + 1):
            pre[t + 1] = pre[t] + dp[t]
        new = [0] * (T + 1)
        for t in range(T + 1):
            b = t - lo
            if b < 0:
                continue
            a = max(t - cap, 0)
            new[t] = pre[b + 1] - pre[a]
        dp = new
    return dp[T]


toyL, toyT = 6, 21
toy_cws = [c for c in itertools.product(range(CAP + 1), repeat=toyL) if sum(c) == toyT]
toy_bad = 0
for _ in range(24):
    a = rng.choice(toy_cws)
    b = rng.choice(toy_cws)
    m = [min(x, y) for x, y in zip(a, b)]
    brute = sum(1 for c in toy_cws if all(ci >= mi for ci, mi in zip(c, m)))
    if brute != count_dominating(m, toyT, CAP):
        toy_bad += 1
gate('dominating_dp_vs_brute', toy_bad == 0, toy_bad)


def cw():
    return unrank_counted(rng.getrandbits(BP), LP, TP, CAP, rows)[0]


single = [count_dominating(cw(), TP, CAP) for _ in range(16)]
gate('single_signature_only_itself', all(x == 1 for x in single), single)
LOG2C = math.log2(C_TOTAL)
forg = {}
for k in (2, 3):
    lbs, heur, fbits = [], [], []
    for _ in range(16):
        cs = [cw() for _ in range(k)]
        if len(set(map(tuple, cs))) < k:
            continue
        m = [min(col) for col in zip(*cs)]
        f = count_dominating(m, TP, CAP) - k
        lf = math.log2(f) if f > 0 else 0.0
        fbits.append(round(lf, 2))
        lbs.append(BP - lf)
        heur.append(LOG2C - lf)
    forg[str(k)] = {'samples': len(fbits), 'forgery_set_log2_median': statistics.median(fbits),
                    'forgery_set_log2_min': min(fbits),
                    'classical_bits_lower_bound_median': round(statistics.median(lbs), 2),
                    'classical_bits_uniform_rank_median': round(statistics.median(heur), 2),
                    'quantum_bits_uniform_rank_median': round(statistics.median(heur) / 2, 2)}
    gate('forgery_nonzero_k%d' % k, len(fbits) >= 12 and min(fbits) > 0, fbits)

# 5. Hardware modes: SHA-256 compression and ML-DSA-44 verify on one pinned core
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
out = {'sha_impl': getattr(hashlib.sha256, '__name__', '?'), 'openssl': ssl.OPENSSL_VERSION, 'digest': ref,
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
        m = b'rt-wrf3 %d' % k
        s = sg.sign(m)
        ok = ok and sg.verify(m, s, pk) and not sg.verify(m + b'x', s, pk)
        for _ in range(400):
            t = time.perf_counter_ns()
            sg.verify(m, s, pk)
            vs.append(time.perf_counter_ns() - t)
    out['ml_ok'] = bool(ok)
    out['ml_ns_median'] = statistics.median(vs)
    out['ml_ns_min'] = min(vs)
except Exception as e:
    out['ml_error'] = type(e).__name__ + ': ' + str(e)[:200]
print('RTWRF3_CHILD ' + json.dumps(out))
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
try:
    PIN = sorted(os.sched_getaffinity(0))[-1]
except Exception:
    PIN = 0
runs = {m: [] for m, _ in MODES}
errs = []
for rnd in range(2):
    for name, mask in MODES:
        env = dict(os.environ)
        env.pop('OPENSSL_ia32cap', None)
        if mask:
            env['OPENSSL_ia32cap'] = mask
        try:
            p = subprocess.run([sys.executable, '-c', CHILD, str(PIN)], env=env, capture_output=True,
                               text=True, timeout=600)
            got = [x for x in p.stdout.splitlines() if x.startswith('RTWRF3_CHILD ')]
            if got:
                runs[name].append(json.loads(got[-1][len('RTWRF3_CHILD '):]))
            else:
                errs.append((name, p.returncode, p.stderr[-300:]))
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
    agg[name] = {'comp_ns': min(r['comp_ns_min'] for r in rs),
                 'comp_ns_median': statistics.median([r['comp_ns_median'] for r in rs]),
                 'digest': rs[0]['digest'], 'abc_ok': all(r['abc_ok'] for r in rs),
                 'sha_impl': rs[0]['sha_impl'], 'openssl': rs[0]['openssl'],
                 'ml_ns': max(mls) if mls else None,
                 'ml_ok': bool(mls) and all(r.get('ml_ok', False) for r in rs if 'ml_ns_median' in r)}
have_default = 'default' in agg and agg['default']['ml_ns'] is not None and agg['default']['ml_ok']
gate('default_ml_dsa_measured', have_default, errs)
for name in agg:
    gate('digest_same_' + name, agg[name]['abc_ok'] and agg[name]['digest'] == agg.get('default', {}).get('digest'),
         name)

report = {'rule': 'RT-WRF3', 'profile': {'w': W, 'L': LP, 'T': TP, 'b': BP, 'verify_steps': STEPS,
                                         'compressions': COMPS, 'witness_B': 32 * LP,
                                         'charge_T2223_WU': CHARGE_T2223,
                                         'price_T2223_WU_per_comp': round(PRICE_T2223, 4)},
          'unrank': unrank_info, 'stale_restore_forgery': forg,
          'host': {'sha_ni_flag': HAS_SHANI, 'avx2_flag': 'avx2' in FLAGS, 'pinned_cpu': PIN}}

if not have_default:
    report['failures'] = FAIL
    report['verdict'] = 'RTWRF3_GATE_FAILED'
    print(json.dumps(report, indent=1, default=str))
    print('FAIL: RT-WRF3 | ' + ' ; '.join(FAIL))
    sys.exit(1)

ML_NS_DEF = agg['default']['ml_ns']
price = {}
raw_p = {}
for name, a in agg.items():
    ml = a['ml_ns'] if a['ml_ns'] else ML_NS_DEF
    p = ML_WU * a['comp_ns'] / ml
    raw_p[name] = p
    cpu_wu = math.ceil(COMPS * p)
    n0414 = 4000000 // CHARGE_T2223
    nml = 4000000 // ML_WU
    price[name] = {'comp_ns_lower_bound': round(a['comp_ns'], 2), 'comp_ns_median': round(a['comp_ns_median'], 2),
                   'ml_dsa44_verify_ns': round(ml, 1), 'wu_per_compression': round(p, 3),
                   'cpu_wu_at_parity': cpu_wu, 'required_charge_wu': max(32 * LP, cpu_wu),
                   'work_per_wu_vs_ml_at_3200': round(COMPS * p / CHARGE_T2223, 4),
                   'full_block_ms_0414': round(n0414 * COMPS * a['comp_ns'] / 1e6, 3),
                   'full_block_ms_ml': round(nml * ml / 1e6, 3),
                   'block_ratio_vs_ml': round((n0414 * COMPS * a['comp_ns']) / (nml * ml), 4),
                   'sha_impl': a['sha_impl'], 'openssl': a['openssl']}

mask_ratio = None
mask_effective = False
if 'no_shani' in agg:
    mask_ratio = agg['no_shani']['comp_ns'] / agg['default']['comp_ns']
    mask_effective = mask_ratio >= 1.5
if HAS_SHANI and mask_effective:
    floor_mode = 'no_shani'
else:
    floor_mode = 'default'

# 6. Parameter sweeps
WCFG = {4: 2, 8: 3, 16: 4, 32: 5, 64: 6, 256: 8, 4096: 12}
# T2223's exact L bounds: ceil(256/logw) + extra (rt_wrf2_unrank_keybound_closure_gate.py WCFG)
T2223_EXTRA = {4: 24, 8: 14, 16: 10, 32: 8, 64: 6, 256: 4, 4096: 4}
T2223_LMAX = {w: -(-256 // lg) + T2223_EXTRA[w] for w, lg in WCFG.items()}


def top_closed(L, cap, bits):
    # Highest layer with >= 2^bits codewords. Layer counts are symmetric (row[t] == row[L*cap-t])
    # and increase on [0, L*cap/2], so top = L*cap - (smallest t with count >= 2^bits).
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


# closed-form top layer must equal the table top layer (guards the sweep shortcut)
ROWS[16] = count_rows(80, 15)
tl_checked = tl_bad = 0
for w_, rw in ((8, ROWS[8]), (16, ROWS[16])):
    for L in range(-(-BP // WCFG[w_]), len(rw)):
        tl_checked += 1
        if top_closed(L, w_ - 1, BP) != top_layer(rw[L], BP):
            tl_bad += 1
gate('closed_form_top_layer_vs_table', tl_bad == 0 and tl_checked > 100, (tl_checked, tl_bad))


def sweep(pr, lmax_of):
    best = []
    for w, logw in WCFG.items():
        cap = w - 1
        lmin = -(-BP // logw)
        lmax = lmax_of(w)
        cands = []
        for L in range(lmin, lmax + 1):
            t = top_closed(L, cap, BP)
            if t is None:
                continue
            st, cp = comps_for(L, cap, t)
            cands.append({'w': w, 'L': L, 'T': t, 'verify_steps': st, 'compressions': cp, 'witness_B': 32 * L,
                          'charge_wu': max(32 * L, math.ceil(cp * pr))})
        if cands:
            bb = min(cands, key=lambda c: (c['charge_wu'], c['witness_B']))
            bb['lmax'] = lmax
            bb['at_sweep_edge'] = bb['L'] == lmax
            best.append(bb)
    return best


def proven_lmax(pr):
    # The pinned profile (w=8, L=100) is a feasible candidate with charge B, and every candidate
    # costs >= 32*L, so no L > B // 32 can beat it under (charge, witness) ordering.
    B = max(32 * LP, math.ceil(COMPS * pr))
    return lambda w: B // 32


def pick(sw):
    return min(sw, key=lambda c: (c['charge_wu'], c['witness_B']))


sw_repro = sweep(PRICE_T2223, lambda w: T2223_LMAX[w])
opt_repro = pick(sw_repro)
gate('reproduces_T2223_optimum', opt_repro['w'] == 8 and opt_repro['L'] == LP and
     opt_repro['charge_wu'] == CHARGE_T2223, opt_repro)
gate('T2223_opt_at_its_sweep_edge', opt_repro['L'] == T2223_LMAX[opt_repro['w']], opt_repro)
sw_wide = sweep(PRICE_T2223, proven_lmax(PRICE_T2223))
opt_wide = pick(sw_wide)
gate('widened_not_worse_than_pinned', opt_wide['charge_wu'] <= CHARGE_T2223, opt_wide)
edge_artifact = opt_wide['charge_wu'] < opt_repro['charge_wu']

sw_floor = sweep(raw_p[floor_mode], proven_lmax(raw_p[floor_mode]))
opt_floor = pick(sw_floor)
sw_def = sweep(raw_p['default'], proven_lmax(raw_p['default']))
opt_def = pick(sw_def)

pf = price[floor_mode]
if HAS_SHANI and not mask_effective:
    verdict = 'RTWRF3_MASK_INEFFECTIVE_FLOOR_UNMEASURED'
elif pf['work_per_wu_vs_ml_at_3200'] > 1.0:
    verdict = 'RTWRF3_0414_UNDERPRICED_WITHOUT_SHANI'
else:
    verdict = 'RTWRF3_0414_CHARGE_HOLDS_WITHOUT_SHANI'

report.update({
    'modes': price,
    'mask_ratio_no_shani_vs_default': round(mask_ratio, 3) if mask_ratio else None,
    'mask_effective': mask_effective,
    'floor_mode': floor_mode,
    'T2223_reproduction': {'lmax': T2223_LMAX, 'optimum': opt_repro},
    'widened_sweep_T2223_price': {'lmax_rule': 'L <= max(3200, ceil(212*price)) // 32 (charge >= 32L)',
                                  'best_per_w': sw_wide, 'optimum': opt_wide,
                                  'T2223_optimum_was_sweep_edge_artifact': edge_artifact},
    'sweep_default_price': {'best_per_w': sw_def, 'optimum': opt_def},
    'sweep_floor_price': sw_floor,
    'optimum_floor_price': opt_floor,
    'floor_optimum_below_ML': opt_floor['charge_wu'] < ML_WU,
    'top_layer_crosscheck': {'checked': tl_checked, 'mismatches': tl_bad},
    'anchors_WU': {'ML': ML_WU, 'FA': FA_WU, 'SLH': SLH_WU},
    'required_rule_pins': [
        'R8 the per-compression price is set from the slowest supported consumer SHA-256 path (no SHA-NI), not the SHA-NI host',
        'R9 the unrank count table is a consensus constant; two independent formulas must agree on every reachable entry',
        'R10 unrank uses 256-bit integer arithmetic; at most L*w compare-subtract steps per signature',
        'R6 (restated) 0414 leaves ship only beside a stateless sibling leaf; a restored wallet must not sign a 0414 leaf'],
    'failures': FAIL,
    'verdict': verdict if not FAIL else 'RTWRF3_GATE_FAILED',
    'scope': 'Bulk-hash compression lower bound vs liboqs ML-DSA-44 verify through Python on one pinned core; OpenSSL capability masks emulate CPUs without SHA-NI or AVX. Exact big-integer forgery counts; uniform-rank heuristic for bits. No Core acceptance test, 0 consensus bytes, frozen v1.2 table unchanged.',
    'runtime_s': round(time.time() - T_START, 2),
})
print(json.dumps(report, indent=1, default=str))
if FAIL:
    print('FAIL: RT-WRF3 | ' + ' ; '.join(FAIL))
    sys.exit(1)
print('PASS: RT-WRF3 | %s | floor=%s %.2f WU/comp, pinned work/WU vs ML %.3f | T2223 repro w=%d L=%d %d WU, widened w=%d L=%d %d WU (edge artifact %s) | floor opt w=%d L=%d %d WU (ML %d)' % (
    verdict, floor_mode, raw_p[floor_mode], pf['work_per_wu_vs_ml_at_3200'], opt_repro['w'], opt_repro['L'],
    opt_repro['charge_wu'], opt_wide['w'], opt_wide['L'], opt_wide['charge_wu'], edge_artifact,
    opt_floor['w'], opt_floor['L'], opt_floor['charge_wu'], ML_WU))

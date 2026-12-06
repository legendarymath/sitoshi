#!/usr/bin/env python3
'''Red-Team 0304-R655-F1: does C_FE = 1,602 WU (R6.5.5) survive when every FE-1 operand in the block is distinct?

All FE-1 decode timings so far (Turns 1929, 1954, 1958, 1961) call fe1_run, which decodes ONE operand `reps` times in a
row. The decoder's unary loop has a data-dependent exit branch (`if (b) break;`). Repeating identical content lets the
branch predictor memorize it, so the measured uplift of random encodings over the even encoding can be far below the
cost an attacker obtains by filling a block with ~2,400 DIFFERENT operands, each decoded once.

Design (one pinned core, same compiled decoder, Turn 1929 C99 source plus a stream driver):
  pools of P equal-length operands, decoded back to back, `passes` times:
    even      P copies of the Turn 1929 even operand (the C_STAR_BAND_PUB reference)
    dist:fam  P DISTINCT attacker operands of family fam (fresh run lengths + headers per operand)
    rep:fam   P copies of dist:fam operand #0 (same buffer footprint, predictor can memorize)
  Same buffer size in every pool, so cache behaviour matches; only predictability differs.
  uplift_dist = dist - even (attack cost), memo = dist - rep (harness artifact).
  Far lengths 1,484 / 3,585 B: distinct geometric/bimodal pools vs even(685) give the distinct-stream per-byte slope.

Verdicts use R6.5.5's own rules (R6.5.5-c/d) with the distinct-stream uplift in place of the repeated-operand one:
  safe1x  U <= U_max(1602);  G2a U <= U_max/2;  G2b every round <= U_max;  G1 alpha_dist <= 10377/5000000.
Smallest C (1x, 2x, per-round) by exact bisection over R6.5.5 u_max(); integer Z3 at C* (unsat) and C*-1 (sat).
FE-1 is not in v1.0; release_blocking = False.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import os
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
R655P = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_5_5_band_top_content_reprice.py'
RT654P = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_r654_f1_band_top_reprice_audit.py'

L0 = 685
FAR = (1484, 3585)
P0, PF = 256, 128
PASS0, PASSF = 4, 2
ROUNDS = 41
SEED = 0x655F1
FAMS = ['geometric', 'bimodal', 'multinomial', 'shuffled12']
FAR_FAMS = ['geometric', 'bimodal']
C_NEW = 1602
T1958_UMAX_NS = 260.88
T1961_REPEAT_MED_NS = 154.664
STOCK_REPS = 400
SCHEME = 'Falcon-padded-512'

STREAM_SRC = '''
long long fe1_stream(const uint8_t *buf, size_t len, int count, int bound, int q, int n, int passes) {
    long long s = 0;
    for (int p = 0; p < passes; p++) {
        for (int i = 0; i < count; i++) {
            const uint8_t * volatile opv = buf + (size_t)i * len;
            s += fe1_decode(opv, len, bound, q, n);
        }
    }
    return s;
}
'''


def log(m):
    print('[rt-r655-f1 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(name, path):
    require(Path(path).exists(), 'missing %s' % path)
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def cpu_model():
    try:
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            if line.startswith('model name'):
                return line.split(':', 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or platform.machine()


def gen_k(fam, L, n, kcap, g):
    u = (L - 1) * 8 - 9 * n
    require(0 < u <= kcap * n, 'unary budget at L=%d' % L)
    if fam == 'geometric':
        p = 1.0 / (1.0 + u / n)
        k = np.minimum(g.geometric(p, size=n) - 1, kcap).astype(np.int64)
        d = u - int(k.sum())
        if d > 0:
            pool = np.repeat(np.arange(n), kcap - k)
            pick = g.choice(pool.size, size=d, replace=False)
            k = k + np.bincount(pool[pick], minlength=n)
        elif d < 0:
            pool = np.repeat(np.arange(n), k)
            pick = g.choice(pool.size, size=-d, replace=False)
            k = k - np.bincount(pool[pick], minlength=n)
    elif fam == 'bimodal':
        m, r = divmod(u, kcap)
        require(m + (1 if r else 0) <= n, 'bimodal fit at %d' % L)
        pos = g.permutation(n)
        k = np.zeros(n, dtype=np.int64)
        k[pos[:m]] = kcap
        if r:
            k[pos[m]] = r
    elif fam == 'multinomial':
        slots = g.choice(n * kcap, size=u, replace=False)
        k = np.bincount(slots // kcap, minlength=n).astype(np.int64)
    elif fam == 'shuffled12':
        k = np.array([u // n + (1 if i < u % n else 0) for i in range(n)], dtype=np.int64)
        g.shuffle(k)
    else:
        raise ValueError(fam)
    k = [int(x) for x in k]
    require(len(k) == n and sum(k) == u and min(k) >= 0 and max(k) <= kcap, 'runs invalid %s/%d' % (fam, L))
    return k


def with_headers(k, kcap, rng):
    vals = []
    for ki in k:
        low = 0 if ki == kcap else rng.randrange(128)
        mag = 128 * ki + low
        neg = mag != 0 and rng.random() < 0.5
        vals.append(-mag if neg else mag)
    return vals


def main():
    r655 = load('r655_rt655f1', R655P)
    M = r655.M
    require((r655.C_FE_NEW, r655.HEAD) == (C_NEW, 2), 'R6.5.5 constants moved')
    fe = M.load('fe1_rt655f1', M.FE1P)
    x86 = M.load('x86_rt655f1', M.X86P)
    bound, q, n = fe.S1_BOUND, fe.Q, fe.N
    kcap = bound // 128
    require(kcap == 48 and n == 512, 'FE-1 constants moved')
    u_new, bind_new = r655.u_max(C_NEW)
    ANCH0 = r655.ANCHOR
    require(abs(float(u_new * ANCH0) - T1958_UMAX_NS) < 0.5, 'U_max(1602) %.3f ns != Turn 1958 260.88' % float(u_new * ANCH0))
    alpha_gate = r655.ALPHA_G
    require(alpha_gate == F(10377, 5000000), 'alpha gate moved')

    # ---- build pools
    ops = {}
    even = {L: x86.build(fe, L, kcap)[0] for L in (L0,) + FAR}
    for L, op in even.items():
        require(len(op) == L, 'even length %d' % L)
    samples = {}
    for fi, fam in enumerate(FAMS):
        lst = []
        for i in range(P0):
            g = np.random.default_rng([SEED, fi, L0, i])
            rng = random.Random(SEED * 1000003 + fi * 10007 + i)
            v = with_headers(gen_k(fam, L0, n, kcap, g), kcap, rng)
            op = bytes([fe.OP_TAG]) + fe.encode_signed(v)
            require(len(op) == L0, 'length %d (%s)' % (len(op), fam))
            if i < 2:
                vals, nb = fe.unpack_signed(op[1:], bound)
                require(nb == L0 - 1 and list(vals) == list(v), 'python decode mismatch %s' % fam)
            lst.append(op)
        require(len(set(lst)) == P0, '%s pool not distinct' % fam)
        ops[(L0, fam)] = lst
        k0 = [abs(x) // 128 for x in fe.unpack_signed(lst[0][1:], bound)[0]]
        samples[fam] = round(sum(1 for j in range(1, n) if k0[j] != k0[j - 1]) / (n - 1), 4)
    for L in FAR:
        for fi, fam in enumerate(FAR_FAMS):
            lst = []
            for i in range(PF):
                g = np.random.default_rng([SEED, 100 + fi, L, i])
                rng = random.Random(SEED * 7919 + fi * 101 + L * 13 + i)
                v = with_headers(gen_k(fam, L, n, kcap, g), kcap, rng)
                op = bytes([fe.OP_TAG]) + fe.encode_signed(v)
                require(len(op) == L, 'length %d != %d (%s)' % (len(op), L, fam))
                lst.append(op)
            require(len(set(lst)) == PF, '%s/%d pool not distinct' % (fam, L))
            ops[(L, fam)] = lst
    log('built pools: %d x %d distinct at 685 B, %d x %d x %d far; run-change rate %s' % (
        len(FAMS), P0, len(FAR), len(FAR_FAMS), PF, samples))

    bufs = {}
    bufs[('even', L0)] = (even[L0] * P0, L0, P0, PASS0)
    for fam in FAMS:
        bufs[('dist', fam, L0)] = (b''.join(ops[(L0, fam)]), L0, P0, PASS0)
        bufs[('rep', fam, L0)] = (ops[(L0, fam)][0] * P0, L0, P0, PASS0)
    for L in FAR:
        bufs[('even', L)] = (even[L] * PF, L, PF, PASSF)
        for fam in FAR_FAMS:
            bufs[('dist', fam, L)] = (b''.join(ops[(L, fam)]), L, PF, PASSF)
    for key, (buf, L, cnt, _) in bufs.items():
        require(len(buf) == L * cnt, 'buffer size %s' % (key,))

    core = max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    import oqs
    res = {key: [] for key in bufs}
    stock = []
    with tempfile.TemporaryDirectory() as tmp:
        src, so = Path(tmp) / 'fe1s.c', Path(tmp) / 'fe1s.so'
        src.write_text(x86.C_SRC + STREAM_SRC)
        subprocess.run(['gcc', '-O2', '-std=c99', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
        lib = ct.CDLL(str(so))
        lib.fe1_decode.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int]
        lib.fe1_decode.restype = ct.c_int
        lib.fe1_stream.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int, ct.c_int, ct.c_int]
        lib.fe1_stream.restype = ct.c_longlong
        for (Lk, fam), lst in ops.items():
            for op in lst:
                require(lib.fe1_decode(op, Lk, bound, q, n) == Lk - 1, 'C decode %s/%d' % (fam, Lk))
        for L, op in even.items():
            require(lib.fe1_decode(op, L, bound, q, n) == L - 1, 'C decode even/%d' % L)

        def tpool(key):
            buf, L, cnt, passes = bufs[key]
            t = time.thread_time_ns()
            s = lib.fe1_stream(buf, L, cnt, bound, q, n, passes)
            el = time.thread_time_ns() - t
            require(s == passes * cnt * (L - 1) and el > 0, 'stream %s' % (key,))
            return el / (passes * cnt)

        keys = list(bufs)
        rng = random.Random(SEED)
        with oqs.Signature(SCHEME) as signer, oqs.Signature(SCHEME) as ver:
            pk = signer.generate_keypair()
            msg = hashlib.sha256(b'Red-Team 0304-R655-F1 distinct operand stream').digest()
            sig = signer.sign(msg)
            require(ver.verify(msg, sig, pk), 'stock verify')
            require(not ver.verify(hashlib.sha256(msg).digest(), sig, pk), 'stock accepts wrong digest')
            for key in keys:
                tpool(key)  # warm-up, discarded
            for r in range(ROUNDS):
                if r % 10 == 0:
                    t = time.thread_time_ns()
                    for _ in range(STOCK_REPS):
                        ver.verify(msg, sig, pk)
                    stock.append((time.thread_time_ns() - t) / STOCK_REPS)
                order = keys[:]
                rng.shuffle(order)
                for key in order:
                    res[key].append(tpool(key))
                if r % 10 == 0:
                    log('round %d/%d | even685 %.0f | dist %s | rep %s' % (
                        r + 1, ROUNDS, res[('even', L0)][-1],
                        ' '.join('%s=%.0f' % (f, res[('dist', f, L0)][-1]) for f in FAMS),
                        ' '.join('%s=%.0f' % (f, res[('rep', f, L0)][-1]) for f in FAMS)))

    stock_med = statistics.median(stock)
    anchor = min(F(round(stock_med)), ANCH0)
    ev = res[('even', L0)]
    ev_med = statistics.median(ev)
    require(2000 < ev_med < 8000, 'even 685 B per-operand %.1f ns outside sanity band' % ev_med)

    up_dist, up_rep, up_round_max = {}, {}, {}
    for fam in FAMS:
        d = [res[('dist', fam, L0)][r] - ev[r] for r in range(ROUNDS)]
        p = [res[('rep', fam, L0)][r] - ev[r] for r in range(ROUNDS)]
        up_dist[fam] = statistics.median(d)
        up_rep[fam] = statistics.median(p)
        up_round_max[fam] = max(d)
    memo = {f: up_dist[f] - up_rep[f] for f in FAMS}
    worst = max(FAMS, key=lambda f: up_dist[f])
    U_ns = max(up_dist[worst], 0.0)
    Umax_round_ns = max(up_round_max[worst], 0.0)
    U_fu = F(str(round(U_ns, 3))) / anchor
    Ur_fu = F(str(round(Umax_round_ns, 3))) / anchor

    far_cost = {}
    alpha_dist = F(0)
    alpha_arg = None
    for L in FAR:
        for tag in ['even'] + FAR_FAMS:
            key = ('even', L) if tag == 'even' else ('dist', tag, L)
            c = statistics.median([res[key][r] - ev[r] for r in range(ROUNDS)])
            far_cost['%s@%d' % (tag, L)] = round(c, 2)
            a = (F(str(round(c, 3))) - F(str(round(U_ns, 3)))) / (L - L0) / anchor
            if a > alpha_dist:
                alpha_dist, alpha_arg = a, '%s@%d' % (tag, L)
    g1 = alpha_dist <= alpha_gate

    def cmin(u):
        lo, hi = 1500, C_NEW
        require(r655.u_max(lo)[0] < u, 'C=1500 already covers u')
        while r655.u_max(hi)[0] < u:
            hi *= 2
            require(hi < 100000, 'no C covers u')
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if r655.u_max(mid)[0] < u:
                lo = mid
            else:
                hi = mid
        return hi

    c1 = cmin(U_fu)
    c2 = cmin(2 * U_fu)
    cr = cmin(Ur_fu)
    c_req = max(c2, cr)
    z = {'c1': r655.z3_over(c1, U_fu), 'c1_minus_1': r655.z3_over(c1 - 1, U_fu),
         'c1602_at_U': r655.z3_over(C_NEW, U_fu)}
    require(z['c1'] == 'unsat', 'z3 overrun at C*=%d' % c1)
    require(z['c1_minus_1'] == 'sat', 'z3 no overrun at C*-1=%d' % (c1 - 1))
    safe1x = U_fu <= u_new
    require((z['c1602_at_U'] == 'unsat') == safe1x, 'z3 disagrees with u_max at 1602')
    g2a = U_fu <= u_new / 2
    g2b = Ur_fu <= u_new

    if not g1:
        verdict = 'REJECT_K3_ON_DISTINCT_STREAMS'
    elif not safe1x:
        verdict = 'R655_UNSAFE_1x_REPRICE_C_FE_TO_%d' % c_req
    elif not (g2a and g2b):
        verdict = 'R655_HEADROOM_FAIL_REPRICE_C_FE_TO_%d' % c_req
    else:
        verdict = 'R655_HOLDS_ON_DISTINCT_STREAMS'

    runtime = time.monotonic() - T0
    require(runtime < 220, 'runtime %.1f s' % runtime)
    report = {
        'audit': 'Red-Team 0304-R655-F1: FE-1 band-top uplift on distinct-operand streams vs R6.5.5 C_FE = 1,602 WU',
        'source_sha256': sha(__file__), 'r6_5_5_sha256': sha(R655P), 'x86_profile_sha256': sha(M.X86P),
        'fe1_sha256': sha(M.FE1P), 'rt_r654_f1_sha256': sha(RT654P) if RT654P.exists() else None,
        'host': {'cpu': cpu_model(), 'machine': platform.machine(), 'core': core},
        'design': {'pool_685': P0, 'pool_far': PF, 'rounds': ROUNDS, 'passes_685': PASS0, 'passes_far': PASSF,
                   'families': FAMS, 'far_families': FAR_FAMS, 'far_lengths': list(FAR)},
        'run_change_rate_685_instance0': samples,
        'stock_ns': {'same_run_median': round(stock_med, 1), 't1165_anchor': float(ANCH0), 'anchor_used': float(anchor)},
        'even_685_ns_per_operand': round(ev_med, 2),
        'uplift_685_ns': {'distinct_median': {f: round(v, 2) for f, v in up_dist.items()},
                          'repeated_median': {f: round(v, 2) for f, v in up_rep.items()},
                          'memorization_artifact': {f: round(v, 2) for f, v in memo.items()},
                          'distinct_round_max': {f: round(v, 2) for f, v in up_round_max.items()},
                          'turn1961_repeated_window_median_bimodal': T1961_REPEAT_MED_NS},
        'worst_family': worst, 'U_dist_ns': round(U_ns, 3), 'U_dist_fu': float(U_fu),
        'U_round_max_ns': round(Umax_round_ns, 3),
        'r655_budget': {'u_max_1602_fu': float(u_new), 'u_max_1602_ns_t1165': float(u_new * ANCH0),
                        'u_max_1602_ns_anchor_used': float(u_new * anchor), 'binding_n': bind_new},
        'far_cost_over_even685_ns': far_cost,
        'alpha_dist': float(alpha_dist), 'alpha_dist_argmax': alpha_arg, 'alpha_gate': float(alpha_gate),
        'gates': {'G1_alpha': bool(g1), 'safe_1x': bool(safe1x), 'G2a_median_le_half': bool(g2a),
                  'G2b_rounds_le_budget': bool(g2b)},
        'reprice': {'c_min_1x': c1, 'c_min_2x': c2, 'c_min_round_max': cr, 'c_required_by_r655_rule': c_req,
                    'charge_wu_at_c_required': {str(L): c_req + 2 * (L - L0) for L in (685, 874, 1484, 3585)},
                    'z3': z, 'z3_version': z3.get_version_string()},
        'verdict': verdict,
        'demand': ('FE-1 timing gates (R6.5.3-g, R6.5.4-c, R6.5.5-d) must time streams of distinct operands, not one operand '
                   'repeated; C_FE must be set from the distinct-stream uplift under the R6.5.5-c 2x rule.'),
        'release_blocking': False,
        'scope': ('One x86 host, one pinned core, Turn 1929 C99 decoder (length-dependent decode only), four attacker families; '
                  'operands ignore the norm bound. ARM64 (T-304A) not covered. FE-1 is not in v1.0.'),
        'status': 'PASS', 'runtime_s': round(runtime, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: 0304-R655-F1 | even685 %.0f ns | distinct uplift %s %+.2f ns (repeated %+.2f, memo %+.2f; round max %+.2f) '
          'vs U_max(1602) %.2f ns | alpha_dist %.6f (gate %.6f) | C* 1x %d 2x %d rule %d | z3 %s/%s/%s | %s | %.1f s' % (
              ev_med, worst, up_dist[worst], up_rep[worst], memo[worst], up_round_max[worst], float(u_new * anchor),
              float(alpha_dist), float(alpha_gate), c1, c2, c_req, z['c1'], z['c1_minus_1'], z['c1602_at_U'],
              verdict, runtime))


if __name__ == '__main__':
    main()

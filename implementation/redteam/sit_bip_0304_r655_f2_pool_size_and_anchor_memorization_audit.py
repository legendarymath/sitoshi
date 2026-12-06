#!/usr/bin/env python3
'''Red-Team 0304-R655-F2: does Turn 1965's distinct-stream FE-1 reprice (C_FE 1,990 WU) survive two objections?

Objection A (pool size): Turn 1965 timed pools of 256 distinct 685 B operands. A block attacker sends about 2,400.
  If the predictor still learns part of a 256-operand pool, a larger pool costs more. We time 256 and 2,048 distinct
  operands, each against an even pool with the same buffer footprint, so cache effects cancel.
Objection B (denominator): every Falcon-verify unit (FU) so far came from ONE stock signature verified repeatedly.
  Stock Falcon verify also decodes a compressed signature with a data-dependent unary loop and hashes the digest with
  rejection sampling, so the honest anchor is memorized too. We time 256 distinct (digest, signature, key) triples
  against 256 copies of one triple, in the same loop with the same Python overhead, and add the median difference to
  the native Turn 1165 anchor. ML-DSA-44 is timed the same way to see whether the ML-DSA/Falcon ratio shifts.

Output: the smallest C_FE under R6.5.5's 2x rule (and the per-round rule) with the native anchor (binding now) and
with the distinct anchor (sensitivity only: base even-operand work is held fixed in FU, which overstates C).
Integer Z3 at C* (unsat) and C*-1 (sat). FE-1 is not adopted.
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
F1P = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_r655_f1_distinct_operand_stream_audit.py'
R655P = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_5_5_band_top_content_reprice.py'

L0 = 685
POOLS = (256, 2048)
PASSES = {256: 8, 2048: 1}
FAMS = ['geometric', 'multinomial']
ROUNDS = 31
SEED = 0x655F2
C_NEW = 1602
T1965_UPLIFT = {'geometric': 4720.22, 'multinomial': 4270.15}
T1965_C_RULE = 1990
NF, NM = 256, 64
FAL, MLD = 'Falcon-padded-512', 'ML-DSA-44'


def log(m):
    print('[rt-r655-f2 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def load_f1():
    if not F1P.exists():
        print('FAIL: missing ' + str(F1P))
        sys.exit(1)
    spec = importlib.util.spec_from_file_location('rt655f1_for_f2', str(F1P))
    mod = importlib.util.module_from_spec(spec)
    sys.modules['rt655f1_for_f2'] = mod
    spec.loader.exec_module(mod)
    return mod


def main():
    f1 = load_f1()
    require = f1.require
    r655 = f1.load('r655_rt655f2', R655P)
    M = r655.M
    require((r655.C_FE_NEW, r655.HEAD) == (C_NEW, 2), 'R6.5.5 constants moved')
    fe = M.load('fe1_rt655f2', M.FE1P)
    x86 = M.load('x86_rt655f2', M.X86P)
    bound, q, n = fe.S1_BOUND, fe.Q, fe.N
    kcap = bound // 128
    require(kcap == 48 and n == 512, 'FE-1 constants moved')
    ANCH0 = F(r655.ANCHOR)
    u_new = r655.u_max(C_NEW)[0]

    # ---- FE-1 operand pools
    even_op = x86.build(fe, L0, kcap)[0]
    require(len(even_op) == L0, 'even length')
    ops = {}
    for fi, fam in enumerate(FAMS):
        for P in POOLS:
            lst = []
            for i in range(P):
                g = np.random.default_rng([SEED, fi, P, i])
                rng = random.Random(SEED * 1000003 + fi * 10007 + P * 31 + i)
                v = f1.with_headers(f1.gen_k(fam, L0, n, kcap, g), kcap, rng)
                op = bytes([fe.OP_TAG]) + fe.encode_signed(v)
                require(len(op) == L0, 'length %d (%s/%d)' % (len(op), fam, P))
                if i < 2:
                    vals, nb = fe.unpack_signed(op[1:], bound)
                    require(nb == L0 - 1 and list(vals) == list(v), 'python decode %s/%d' % (fam, P))
                lst.append(op)
            require(len(set(lst)) == P, '%s/%d pool not distinct' % (fam, P))
            ops[(fam, P)] = lst
    log('built %d distinct FE-1 operands' % sum(len(x) for x in ops.values()))

    # ---- stock signatures: distinct keys, digests, signatures
    import oqs
    fal, mld = [], []
    for i in range(NF):
        with oqs.Signature(FAL) as s:
            pk = s.generate_keypair()
            msg = hashlib.sha256(b'R655-F2 falcon %d' % i).digest()
            sig = s.sign(msg)
        require(len(sig) == 666, 'padded Falcon length %d' % len(sig))
        fal.append((msg, sig, pk))
    for i in range(NM):
        with oqs.Signature(MLD) as s:
            pk = s.generate_keypair()
            msg = hashlib.sha256(b'R655-F2 mldsa %d' % i).digest()
            sig = s.sign(msg)
        require(len(sig) == 2420, 'ML-DSA-44 length %d' % len(sig))
        mld.append((msg, sig, pk))
    require(len(set(x[1] for x in fal)) == NF and len(set(x[2] for x in fal)) == NF, 'Falcon triples not distinct')
    require(len(set(x[1] for x in mld)) == NM, 'ML-DSA triples not distinct')
    log('signed %d Falcon and %d ML-DSA-44 payments with fresh keys' % (NF, NM))

    core = max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    res = {}
    with tempfile.TemporaryDirectory() as tmp:
        src, so = Path(tmp) / 'fe1s.c', Path(tmp) / 'fe1s.so'
        src.write_text(x86.C_SRC + f1.STREAM_SRC)
        subprocess.run(['gcc', '-O2', '-std=c99', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
        lib = ct.CDLL(str(so))
        lib.fe1_decode.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int]
        lib.fe1_decode.restype = ct.c_int
        lib.fe1_stream.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int, ct.c_int, ct.c_int]
        lib.fe1_stream.restype = ct.c_longlong
        for lst in ops.values():
            for op in lst:
                require(lib.fe1_decode(op, L0, bound, q, n) == L0 - 1, 'C decode')
        require(lib.fe1_decode(even_op, L0, bound, q, n) == L0 - 1, 'C decode even')

        bufs = {}
        for P in POOLS:
            bufs[('even', P)] = (even_op * P, P, PASSES[P])
            for fam in FAMS:
                bufs[(fam, P)] = (b''.join(ops[(fam, P)]), P, PASSES[P])
        for key, (buf, cnt, _) in bufs.items():
            require(len(buf) == L0 * cnt, 'buffer size %s' % (key,))

        def tpool(key):
            buf, cnt, passes = bufs[key]
            t = time.thread_time_ns()
            s = lib.fe1_stream(buf, L0, cnt, bound, q, n, passes)
            el = time.thread_time_ns() - t
            require(s == passes * cnt * (L0 - 1) and el > 0, 'stream %s' % (key,))
            return el / (passes * cnt)

        with oqs.Signature(FAL) as vf, oqs.Signature(MLD) as vm:
            for m, s, p in fal:
                require(vf.verify(m, s, p), 'Falcon verify')
            for m, s, p in mld:
                require(vm.verify(m, s, p), 'ML-DSA verify')
            require(not vf.verify(fal[1][0], fal[0][1], fal[0][2]), 'Falcon accepts wrong digest')
            require(not vm.verify(mld[1][0], mld[0][1], mld[0][2]), 'ML-DSA accepts wrong digest')
            lists = {'fal_dist': (vf, fal), 'fal_rep': (vf, [fal[0]] * NF),
                     'mld_dist': (vm, mld), 'mld_rep': (vm, [mld[0]] * NM)}

            def tlist(key):
                ver, items = lists[key]
                bad = 0
                t = time.thread_time_ns()
                for m, s, p in items:
                    if not ver.verify(m, s, p):
                        bad += 1
                el = time.thread_time_ns() - t
                require(bad == 0, 'verify failed in %s' % key)
                return el / len(items)

            def run(k):
                return tpool(k) if k in bufs else tlist(k)

            keys = list(bufs) + list(lists)
            res = {k: [] for k in keys}
            for k in keys:
                run(k)  # warm-up, discarded
            rng = random.Random(SEED)
            for r in range(ROUNDS):
                order = keys[:]
                rng.shuffle(order)
                for k in order:
                    res[k].append(run(k))
                if r % 10 == 0:
                    log('round %d/%d | even256 %.0f even2048 %.0f | geo256 %.0f geo2048 %.0f | fal dist %.0f rep %.0f | mld dist %.0f rep %.0f' % (
                        r + 1, ROUNDS, res[('even', 256)][-1], res[('even', 2048)][-1],
                        res[('geometric', 256)][-1], res[('geometric', 2048)][-1],
                        res['fal_dist'][-1], res['fal_rep'][-1], res['mld_dist'][-1], res['mld_rep'][-1]))

    def diffs(a, b):
        return [res[a][r] - res[b][r] for r in range(ROUNDS)]

    ev256 = statistics.median(res[('even', 256)])
    require(2000 < ev256 < 8000, 'even 685 B per-operand %.1f ns outside sanity band' % ev256)
    up, upmax = {}, {}
    for P in POOLS:
        for fam in FAMS:
            d = diffs((fam, P), ('even', P))
            up['%s@%d' % (fam, P)] = statistics.median(d)
            upmax['%s@%d' % (fam, P)] = max(d)
    worst = max(up, key=up.get)
    U_ns = max(up[worst], 0.0)
    Ur_ns = max(upmax[worst], 0.0)
    growth = {fam: (round(up['%s@2048' % fam] / up['%s@256' % fam], 4) if up['%s@256' % fam] > 0 else None) for fam in FAMS}
    geo256 = up['geometric@256']
    reproduced = geo256 >= 1000.0

    fal_rep = statistics.median(res['fal_rep'])
    fal_dist = statistics.median(res['fal_dist'])
    dF = statistics.median(diffs('fal_dist', 'fal_rep'))
    mld_rep = statistics.median(res['mld_rep'])
    mld_dist = statistics.median(res['mld_dist'])
    dM = statistics.median(diffs('mld_dist', 'mld_rep'))
    ratio_rep = mld_rep / fal_rep
    ratio_dist = mld_dist / fal_dist
    ratio_shift = ratio_dist / ratio_rep - 1.0
    anchor_native = ANCH0
    anchor_dist = ANCH0 + F(str(round(max(dF, 0.0), 3)))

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

    reprice = {}
    if reproduced:
        for tag, a in (('native_anchor', anchor_native), ('distinct_anchor', anchor_dist)):
            U = F(str(round(U_ns, 3))) / a
            Ur = F(str(round(Ur_ns, 3))) / a
            c1, c2, cr = cmin(U), cmin(2 * U), cmin(Ur)
            creq = max(c2, cr)
            z = {'c1': r655.z3_over(c1, U), 'c1_minus_1': r655.z3_over(c1 - 1, U), 'c1602': r655.z3_over(C_NEW, U)}
            require(z['c1'] == 'unsat', 'z3 overrun at C*=%d (%s)' % (c1, tag))
            require(z['c1_minus_1'] == 'sat', 'z3 no overrun at C*-1=%d (%s)' % (c1 - 1, tag))
            require(z['c1602'] == ('unsat' if U <= u_new else 'sat'), 'z3 disagrees with u_max at 1602 (%s)' % tag)
            reprice[tag] = {'anchor_ns': float(a), 'U_fu': float(U), 'U_round_fu': float(Ur), 'c_min_1x': c1,
                            'c_min_2x': c2, 'c_min_round_max': cr, 'c_required': creq,
                            'charge_wu_at_c_required': {str(L): creq + 2 * (L - L0) for L in (685, 874, 1484, 3585)},
                            'safe_1x_at_1602': bool(U <= u_new), 'z3': z}
        cn = reprice['native_anchor']['c_required']
        cd = reprice['distinct_anchor']['c_required']
        verdict = 'C_FE_REQUIRED_%d_NATIVE_ANCHOR_%d_DISTINCT_ANCHOR' % (cn, cd)
    else:
        cn = cd = None
        verdict = 'R655_F1_NOT_REPRODUCED'

    runtime = time.monotonic() - T0
    require(runtime < 220, 'runtime %.1f s' % runtime)
    report = {
        'audit': 'Red-Team 0304-R655-F2: FE-1 distinct-stream reprice vs pool size and a distinct-signature Falcon anchor',
        'source_sha256': f1.sha(__file__), 'rt_r655_f1_sha256': f1.sha(F1P), 'r6_5_5_sha256': f1.sha(R655P),
        'x86_profile_sha256': f1.sha(M.X86P), 'fe1_sha256': f1.sha(M.FE1P),
        'host': {'cpu': f1.cpu_model(), 'machine': platform.machine(), 'core': core},
        'design': {'pools': list(POOLS), 'passes': {str(k): v for k, v in PASSES.items()}, 'families': FAMS,
                   'rounds': ROUNDS, 'falcon_triples': NF, 'mldsa_triples': NM},
        'even_685_ns_per_operand': {str(P): round(statistics.median(res[('even', P)]), 2) for P in POOLS},
        'uplift_685_ns_median': {k: round(v, 2) for k, v in up.items()},
        'uplift_685_ns_round_max': {k: round(v, 2) for k, v in upmax.items()},
        'pool_growth_2048_over_256': growth,
        'turn1965_uplift_ns': T1965_UPLIFT, 'geo256_over_turn1965': round(geo256 / T1965_UPLIFT['geometric'], 4),
        'worst_cell': worst, 'U_ns': round(U_ns, 3), 'U_round_max_ns': round(Ur_ns, 3),
        'stock_ns': {'falcon_repeated': round(fal_rep, 1), 'falcon_distinct': round(fal_dist, 1),
                     'falcon_memorization_delta': round(dF, 2), 'mldsa_repeated': round(mld_rep, 1),
                     'mldsa_distinct': round(mld_dist, 1), 'mldsa_memorization_delta': round(dM, 2),
                     't1165_native_anchor': float(ANCH0)},
        'mldsa_over_falcon_ratio': {'repeated': round(ratio_rep, 5), 'distinct': round(ratio_dist, 5),
                                    'relative_shift': round(ratio_shift, 5), 'w33_flag_over_2pct': bool(ratio_shift > 0.02)},
        'u_max_1602_fu': float(u_new),
        'reprice': reprice, 'turn1965_c_required': T1965_C_RULE,
        'verdict': verdict,
        'demand': ('C_FE must be set from distinct-operand streams under the native anchor until the whole W3.3 table '
                   'is re-anchored on distinct signatures; v1.1 text citing 1,602 WU as cleared on x86 needs an erratum.'),
        'scope': ('One x86 host, one pinned core, Turn 1929 C99 decoder, two attacker families, operands ignore the norm '
                  'bound. Stock timings go through liboqs-python, so only same-loop differences are used. ARM64 not covered.'),
        'z3_version': z3.get_version_string(),
        'status': 'PASS', 'runtime_s': round(runtime, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: 0304-R655-F2 | uplift geo256 %+.1f geo2048 %+.1f multi256 %+.1f multi2048 %+.1f ns | growth %s | '
          'Falcon memo %+.1f ns, ML-DSA memo %+.1f ns, ratio shift %+.3f%% | C_req native %s distinct %s (T1965 %d) | %s | %.1f s' % (
              up['geometric@256'], up['geometric@2048'], up['multinomial@256'], up['multinomial@2048'], growth,
              dF, dM, 100 * ratio_shift, cn, cd, T1965_C_RULE, verdict, runtime))


if __name__ == '__main__':
    main()

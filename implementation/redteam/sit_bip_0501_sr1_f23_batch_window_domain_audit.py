#!/usr/bin/env python3
'''Red-Team SR1-F23: shared-position SR-1 batching at the frozen R7.8 geometry.

Turn 1310 (implementation/consensus/sr1_shared_batch_fri_wire.rs) measured SR-1 batch
transport at q=121, |L0|=2^19, 7 radix-4 layers. This audit:
 (a) fits shared and per-statement bytes from the five published panels,
 (b) derives the measured n_min for 30,720 B per recovery,
 (c) bounds n from above by the 400,000 WU standard-transaction weight limit,
 (d) checks the Rust domain: rows are evaluated at g^i with no coset offset, so 1/16 of
     query positions land on the 2^15-row trace subgroup H, where every Z_H*r mask
     vanishes and the opened value equals the unmasked trace row.
Scope: transport bytes only (no masks, quotient, DEEP, OOD, so n_min is a lower bound);
weight uses a stated P2TR script-path framing model.
'''
import json, math, os, random, sys
import z3

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
RUST = os.path.join(ROOT, 'implementation', 'consensus', 'sr1_shared_batch_fri_wire.rs')
P = 2013265921
N = 1 << 19
BLOWUP = 16
TRACE = N // BLOWUP
Q = 121
ROW = 64
BUDGET = 30720
MARGINAL = Q * ROW
STD_WEIGHT = 400000
BLOCK_WEIGHT = 4000000
COINBASE_RESERVE = 4000
# Turn 1310 RunPod output: total wire bytes per batch size (n=2 from 122,068.0 B/statement).
T1310 = {2: 244136, 3: 252808, 4: 259928, 8: 290112, 16: 352208}
FAIL = []


def need(cond, msg):
    if not cond:
        FAIL.append(msg)


def n_min(shared):
    return -(-shared // (BUDGET - MARGINAL))


# Weight model: version 4 + in-count 1 + 41 B per input (empty scriptSig) + out-count 1
# + one 43 B P2TR output + locktime 4; marker/flag 2 WU; per-input witness framing 70 B
# (item count, control block 1+33, leaf script 1+34) + 3 B compact size for its 7,744 B
# of rows; the shared proof (5 B compact size) rides in the first input.
def weight(n, shared):
    stripped = 4 + 1 + 41 * n + 1 + 43 + 4
    witness = shared + 5 + n * (MARGINAL + 3 + 70)
    return 4 * stripped + 2 + witness


def n_max_standard(shared):
    n = 0
    while weight(n + 1, shared) <= STD_WEIGHT:
        n += 1
    return n


def lcomb(a, b):
    return math.lgamma(a + 1) - math.lgamma(b + 1) - math.lgamma(a - b + 1)


def horner(coeffs, x):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % P
    return acc


def toy_mask_leak(seed=1323):
    rng = random.Random(seed)
    dom, tl, h = 256, 16, 8
    g = pow(31, (P - 1) // dom, P)
    need(pow(g, dom, P) == 1 and pow(g, dom // 2, P) != 1, 'toy generator order')
    f = [rng.randrange(P) for _ in range(tl)]
    h_pts = [pow(g, i, P) for i in range(0, dom, dom // tl)]
    shifted = [31 * x % P for x in h_pts]
    need(all(pow(x, tl, P) == 1 for x in h_pts), 'H points are not on H')
    need(all(pow(x, tl, P) != 1 for x in shifted), 'shifted coset meets H')
    trace_vals = tuple(horner(f, x) for x in h_pts)
    on_h, off_h = set(), set()
    for _ in range(32):
        r = [rng.randrange(P) for _ in range(h)]
        on_h.add(tuple((horner(f, x) + (pow(x, tl, P) - 1) * horner(r, x)) % P for x in h_pts))
        off_h.add(tuple((horner(f, x) + (pow(x, tl, P) - 1) * horner(r, x)) % P for x in shifted))
    leak_equal = len(on_h) == 1 and next(iter(on_h)) == trace_vals
    need(leak_equal, 'toy: masked values on H should equal the trace for every mask')
    need(len(off_h) == 32, 'toy: offset-coset values should vary with the mask')
    return dict(domain=dom, trace_len=tl, mask_degree=h, masks_tried=32,
                distinct_vectors_on_H=len(on_h), opened_equals_unmasked_trace=leak_equal,
                distinct_vectors_on_offset_coset=len(off_h))


def rust_domain_check():
    with open(RUST) as fh:
        code = fh.read()
    low = code.lower()
    checks = {
        'N_2_19': 'const N: usize = 1 << 19;' in code,
        'Q_121': 'const Q: usize = 121;' in code,
        'lde_starts_at_x_1': 'let (mut x, mut xd) = (1,1);' in code,
        'opened_rows_at_g_pow_i': 'row(&columns,pow(g,i as u64),pow(gd,i as u64),&mut buf)' in code,
        'positions_cover_full_domain': 'out.insert(v & (N-1));' in code,
        'no_offset_identifier': 'offset' not in low and 'shift' not in low,
    }
    for k, v in checks.items():
        need(v, 'rust check failed: ' + k)
    return checks


def main():
    shared = {n: b - MARGINAL * n for n, b in T1310.items()}
    s_min, s_max = min(shared.values()), max(shared.values())
    need(228000 <= s_min and s_max <= 231000, 'shared bytes outside expected band')
    ns = sorted(T1310)
    mx = sum(ns) / len(ns)
    my = sum(T1310[n] for n in ns) / len(ns)
    slope = sum((n - mx) * (T1310[n] - my) for n in ns) / sum((n - mx) ** 2 for n in ns)
    need(abs(slope - MARGINAL) < 100, 'fitted marginal far from 121*64')
    nmin_lo, nmin_hi = n_min(s_min), n_min(s_max)
    need(nmin_lo == 10 and nmin_hi == 10, 'measured n_min not 10')
    headroom = BUDGET * 10 - (s_max + MARGINAL * 10)
    nmax_worst, nmax_best = n_max_standard(s_max), n_max_standard(s_min)
    need(nmax_worst == 21 and nmax_best == 21, 'standard n_max not 21')
    cap = {}
    for n in (nmin_hi, nmax_worst):
        w = weight(n, s_max)
        k = (BLOCK_WEIGHT - COINBASE_RESERVE) // w
        cap[str(n)] = dict(tx_weight=w, batches_per_block=k, recoveries_per_block=k * n,
                           proof_bytes_per_recovery=round((s_max + MARGINAL * n) / n, 1))
    rust = rust_domain_check()
    log_none = lcomb(N - TRACE, Q) - lcomb(N, Q)
    p_hit = 1 - math.exp(log_none)
    rng = random.Random(1311)
    trials_hit, counts = 0, []
    for _ in range(4000):
        pos = set()
        while len(pos) < Q:
            pos.add(rng.getrandbits(32) & (N - 1))
        c = sum(1 for i in pos if i % BLOWUP == 0)
        counts.append(c)
        trials_hit += 1 if c > 0 else 0
    need(p_hit > 0.999, 'analytic H-hit probability too low')
    need(trials_hit / 4000 > 0.995, 'MC H-hit rate too low')
    toy = toy_mask_leak()
    z = {}

    def chk(name, want, *cs):
        s = z3.Solver()
        s.add(*cs)
        r = s.check()
        z[name] = str(r)
        need(r == want, 'z3 ' + name)

    n = z3.Int('n')

    def zw(nn, S):
        return 4 * (53 + 41 * nn) + 2 + S + 5 + nn * (MARGINAL + 73)

    chk('n10_fits_worst_panel', z3.sat, n == 10, s_max + MARGINAL * n <= BUDGET * n)
    chk('any_n_le_9_fits_best_panel', z3.unsat, n >= 1, n <= 9, s_min + MARGINAL * n <= BUDGET * n)
    chk('n21_standard_worst_panel', z3.sat, n == 21, zw(n, s_max) <= STD_WEIGHT)
    chk('any_n_ge_22_standard_best_panel', z3.unsat, n >= 22, zw(n, s_min) <= STD_WEIGHT)
    chk('window_nonempty_worst_panel', z3.sat, n >= 1, s_max + MARGINAL * n <= BUDGET * n,
        zw(n, s_max) <= STD_WEIGHT)
    out = dict(
        finding='SR1-F23',
        target='SR1-F22 shared-position batching route at R7.8 q=121; Turn 1310 batch wire',
        scope='Transport bytes from Turn 1310 (no masks/quotient/DEEP/OOD: n_min is a lower bound); stated P2TR weight model',
        turn1310_total_bytes=T1310, shared_bytes_by_n=shared, shared_min=s_min, shared_max=s_max,
        fitted_marginal_bytes=round(slope, 1), exact_marginal_bytes=MARGINAL,
        n_min_measured=nmin_hi, headroom_bytes_at_n10_worst_panel=headroom,
        shared_bytes_per_extra_n_min_step=BUDGET - MARGINAL,
        n_max_standard=nmax_worst, standard_window=[nmin_hi, nmax_worst],
        tx_weight_n22_best_panel=weight(22, s_min), block_capacity=cap,
        f22_reference=dict(unique_g32_n_min=10, johnson_m3_g32_n_min=3,
                           note='F22 n_min values use optimized profiles, not the frozen q=121 profile'),
        rust_domain=rust,
        h_hits=dict(trace_subgroup_rows=TRACE, queries=Q, expected_hits=Q * TRACE / N,
                    p_at_least_one=round(p_hit, 6), mc_trials=4000, mc_trials_with_hit=trials_hit,
                    mc_mean_hits=round(sum(counts) / len(counts), 3), mc_max_hits=max(counts)),
        toy_mask_vanishing=toy, z3=z, z3_version=z3.get_version_string(),
        fix=['bind a fixed LDE offset not in H (e.g. GEN=31, as R7.10 toys use) in the normative batch wire and the F20 strict descriptor; verifier computes x = GEN*g^i',
             'state single-recovery SR-1 budget separately: owners with 1-9 accounts have no <=30,720 B route at R7.8',
             'recount n_min after masks, quotient and DEEP enter the wire; each extra 22,976 shared bytes raises n_min by 1',
             'n>21 per tx is non-standard: either split batches or specify a consensus-only path with explicit miner-policy text'],
        open=dict(sr1_f18='OPEN', sr1_f19='OPEN (R7.12 inherits unpatched R7.11 gate)', sr1_f20='OPEN'),
        failures=FAIL, status='PASS' if not FAIL else 'FAIL')
    print(json.dumps(out, indent=1, sort_keys=True))
    if FAIL:
        print('FAIL: ' + '; '.join(FAIL))
        sys.exit(1)
    print('PASS: SR1-F23 Turn 1310 shared %d-%d B + %d B/recovery; n_min=10 (headroom %d B); standard n_max=21; window 10-21; Rust LDE has no coset offset: P(>=1 H row)=%.5f, MC %d/4000; toy masked H values equal trace for 32/32 masks'
          % (s_min, s_max, MARGINAL, headroom, p_hit, trials_hit))


if __name__ == '__main__':
    main()

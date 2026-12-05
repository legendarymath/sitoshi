#!/usr/bin/env python3
'''Red-Team SR1-F16: multi-row transitions multiply the trace points SR-1 opens.

Target: SIT-BIP-0501 R7.9c (Turn 1270). R7.9 sets the trace-mask requirement to
h >= |X| = 4q = 484 and its conformance check accepts trace_masks = 484.

Attack. R7.9's relation is pointwise Booleanity, so each query opens T' only at the
4 points of one radix-4 layer-0 coset. Any AIR with row transitions evaluates
C(T'(x), T'(g x), ..., T'(g^s x)). With blowup 16 the trace generator is g = w^16
on the 2^19-point domain, so g^s x lies in a different layer-0 coset for every s in
1..8191. The verifier receives T' at all of those points as raw leaf openings,
before any fold. The E-valued mask M of R7.9a hides fold values and terminal
coefficients only; it cannot hide raw trace openings. The requirement is therefore
h >= |X_S|, where |X_S| <= 4 q |S| and S is the AIR's row-offset set.

Checks
 1. Exact rank on a scaled BabyBear instance: leak = rank([f | Z R]) - rank(Z R) over
    the opened points equals min(|X|, n+h) - min(|X|, h). It is 0 for S={0} at
    h=|X| and positive for S={0,1} at the same h. Trace openings are a subset of the
    verifier view, so this leak is a lower bound on the full transcript leak.
 2. Production geometry (N=32768, blowup 16, 2^19 points, q=121): exact |X_S| on four
    fixtures plus Monte Carlo over random query sets.
 3. Z3 capacity facts from R7.9's own D=49,152 condition N + 2h - 1 <= D.
Scope: field openings of the trace oracle only. The shift sets are layout
hypotheses for an HMAC-SHA512 AIR. R7.9 fixes no normative S, and that omission is
the blocker.
'''
import hashlib
import json
import random
import sys
import time

import z3

P = 2013265921
GEN = 31
ARITY = 4
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def rank_mod(rows):
    A = [[v % P for v in r] for r in rows]
    if not A:
        return 0
    nr, nc = len(A), len(A[0])
    r = 0
    for c in range(nc):
        piv = next((i for i in range(r, nr) if A[i][c]), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], P - 2, P)
        A[r] = [v * inv % P for v in A[r]]
        for i in range(r + 1, nr):
            f = A[i][c]
            if f:
                A[i] = [(a - f * b) % P for a, b in zip(A[i], A[r])]
        r += 1
        if r == nr:
            break
    return r


def opened(q_pos, shifts, n0, row_step):
    cos = n0 // ARITY
    pts = set()
    for j in q_pos:
        for s in shifts:
            b = (j + s * row_step) % cos
            for k in range(ARITY):
                pts.add(b + k * cos)
    return pts


def toy_case(label, n, h, blow, q_pos, shifts, want):
    n0 = n * blow
    w = pow(GEN, (P - 1) // n0, P)
    need(pow(w, n0, P) == 1 and pow(w, n0 // 2, P) != 1, 'toy root order')
    g = pow(w, blow, P)
    need(pow(g, n, P) == 1 and pow(g, n // 2, P) != 1, 'trace generator order')
    x0 = GEN * pow(w, q_pos[0], P) % P
    need(x0 * g % P == GEN * pow(w, q_pos[0] + blow, P) % P, 'g x equals index shift by blowup')
    idx = sorted(opened(q_pos, shifts, n0, blow))
    rows = []
    for i in idx:
        x = GEN * pow(w, i, P) % P
        z = (pow(x, n, P) - 1) % P
        need(z != 0, 'Z vanishes on evaluation coset')
        pw = [pow(x, e, P) for e in range(max(n, h))]
        rows.append(pw[:n] + [z * pw[e] % P for e in range(h)])
    full = rank_mod(rows)
    rm = rank_mod([r[n:] for r in rows])
    leak = full - rm
    X = len(idx)
    expect = min(X, n + h) - min(X, h)
    need(leak == expect, '%s: leak %d != formula %d' % (label, leak, expect))
    need(leak == want, '%s: leak %d != expected %d' % (label, leak, want))
    return dict(n=n, h=h, blowup=blow, queries=list(q_pos), shifts=list(shifts), opened=X, leak=leak)


def toy():
    cases = [
        ('booleanity_h_eq_X', 16, 8, 16, [5, 37], [0], 0),
        ('two_row_same_h', 16, 8, 16, [5, 37], [0, 1], 8),
        ('two_row_h_doubled', 16, 16, 16, [5, 37], [0, 1], 0),
        ('two_row_shared_coset', 16, 8, 16, [5, 21], [0, 1], 4),
        ('three_row_full_trace', 16, 8, 16, [5, 40], [0, 1, 2], 16),
    ]
    return {c[0]: toy_case(*c) for c in cases}


def production():
    N, BLOW, Q, HMAX = 32768, 16, 121, 8192
    N0 = N * BLOW
    COS = N0 // ARITY
    need(all((BLOW * s) % COS != 0 for s in range(1, 8192)), 'shifted point re-enters its own coset')
    need((BLOW * 8192) % COS == 0, 'coset period')
    shift_sets = {
        'R79_booleanity': [0],
        'two_row_transition': [0, 1],
        'sha512_schedule_round_per_row': [0, 1, 2, 7, 15, 16],
        'contiguous_16': list(range(16)),
        'contiguous_17_sha512_window': list(range(17)),
    }
    fixtures = {}
    for seed in range(1, 5):
        pos = [int.from_bytes(hashlib.sha256(b'SR1-F16 fixture' + seed.to_bytes(4, 'little') + i.to_bytes(4, 'little')).digest()[:8], 'little') % COS for i in range(Q)]
        row = {}
        for name, S in shift_sets.items():
            X = len(opened(pos, S, N0, BLOW))
            need(X <= ARITY * Q * len(S), 'opened bound %s' % name)
            row[name] = dict(opened=X, leak_at_h8192=min(X, N + HMAX) - min(X, HMAX), leak_at_h484=min(X, N + 484) - min(X, 484))
        need(row['R79_booleanity']['leak_at_h484'] == 0, 'single-row relation leaks at h=484')
        need(row['two_row_transition']['leak_at_h484'] > 0, 'two-row relation hidden at h=484')
        fixtures['seed%d' % seed] = row
    rng = random.Random(0xF16)
    TRIALS = 2000
    mc = {}
    for name in ('sha512_schedule_round_per_row', 'contiguous_16', 'contiguous_17_sha512_window'):
        S = shift_sets[name]
        steps = [s * BLOW for s in S]
        over, worst, total, leak_sum = 0, 0, 0, 0
        for _ in range(TRIALS):
            cs = set()
            for _q in range(Q):
                j = rng.randrange(COS)
                for st in steps:
                    cs.add((j + st) % COS)
            X = ARITY * len(cs)
            total += X
            worst = max(worst, X)
            if X > HMAX:
                over += 1
                leak_sum += X - HMAX
        mc[name] = dict(trials=TRIALS, worst_case_bound=ARITY * Q * len(S), worst_opened=worst,
                        mean_opened=round(total / TRIALS, 1), fraction_over_8192=over / TRIALS,
                        mean_leak_dims_when_over=round(leak_sum / over, 2) if over else 0)
    need(mc['contiguous_16']['fraction_over_8192'] == 0, 'contiguous_16 exceeded capacity')
    need(mc['contiguous_17_sha512_window']['fraction_over_8192'] > 0, 'contiguous_17 never exceeded capacity')
    need(mc['contiguous_17_sha512_window']['worst_opened'] <= 8228, 'contiguous_17 above worst bound')
    need(mc['sha512_schedule_round_per_row']['worst_opened'] <= 2904, 'schedule set above worst bound')
    return dict(N=N, blowup=BLOW, layer0=N0, cosets=COS, queries=Q, h_max_at_D49152=HMAX,
                shift_sets=shift_sets, fixtures=fixtures, monte_carlo=mc)


def z3_facts():
    N, D, Q = 32768, 49152, 121
    out = {}

    def zc(label, expected, *conds):
        s = z3.Solver()
        s.add(*conds)
        r = s.check()
        need(r == expected, '%s: %s' % (label, r))
        out[label] = str(r)

    h, S, X = z3.Ints('h S X')
    zc('h8192_fits_D49152', z3.sat, h == 8192, N + 2 * h - 1 <= D)
    zc('h8193_fits_D49152', z3.unsat, h == 8193, N + 2 * h - 1 <= D)
    zc('S16_worst_fits_8192', z3.sat, S == 16, 4 * Q * S <= 8192)
    zc('S17_worst_fits_8192', z3.unsat, S == 17, 4 * Q * S <= 8192)
    zc('S17_worst_fits_D49152', z3.unsat, h == 4 * Q * 17, N + 2 * h - 1 <= D)
    zc('two_row_worst_hidden_by_484', z3.unsat, h == 484, X == 4 * Q * 2, X <= h)
    zc('fallback_D65536_q138_S17', z3.sat, h == 4 * 138 * 17, h <= 16384)
    return out


def main():
    t0 = time.time()
    res = dict(finding='SR1-F16', target='SIT-BIP-0501 R7.9c trace-mask bound 4q = 484 (Turn 1270)',
               toy=toy(), production=production(), z3=z3_facts(), z3_version=z3.get_version_string(),
               required_rule='h >= 4 q |S| with S the normative AIR row-offset set; |S| <= 16 at D=49152, q=121',
               scope=('Raw trace-oracle openings only, a lower bound on transcript leakage. Shift sets are '
                      'HMAC-SHA512 layout hypotheses. Merkle salts and Fiat-Shamir conditioning not modeled.'))
    res['elapsed_s'] = round(time.time() - t0, 2)
    res['status'] = 'FAIL' if FAILS else 'PASS'
    res['failures'] = FAILS
    print(json.dumps(res, indent=1, sort_keys=True))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    mc = res['production']['monte_carlo']['contiguous_17_sha512_window']
    print('PASS: SR1-F16 toy leaks match min(|X|,n+h)-min(|X|,h) on 5 cases; R7.9 h=484 leaks under any '
          'two-row AIR; 17-offset window worst %d > 8192, observed max %d, %.3f of %d query sets exceed; '
          '|S|<=16 fits D=49152' % (mc['worst_case_bound'], mc['worst_opened'], mc['fraction_over_8192'], mc['trials']))


if __name__ == '__main__':
    main()

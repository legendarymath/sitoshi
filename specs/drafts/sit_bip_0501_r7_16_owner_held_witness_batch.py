#!/usr/bin/env python3
'''SIT-BIP-0501 R7.16: owner-held witnesses for SR-1 batches.

Finding. R7.14b (kept by the frozen R7.15) builds ONE joint trace tree whose leaf i is the n
owners' masked rows T'_j(x_i). Whoever builds that tree holds every LDE row of every owner.
The row count, 16*|H|, exceeds deg T'_j = |H| + h, so the builder can interpolate T'_j.
Reducing modulo Z_H then gives T_j on H, that is, owner j's seed bits.
The R7.15 window [n_min, N_STD] = [12, 15] is therefore reachable only by a party that
already holds all n seeds. For several owners, that party is a custodian, which the
constitution forbids. A seed also unlocks coins that are not exposed to quantum attack.

R7.16a (normative, wallet rule) Witness custody. No party other than owner j may receive
       T_j, any LDE row of T'_j, the unmasked quotient Q_j, or seed material. The R7.14b
       joint-row layout is a SINGLE-HOLDER layout. It conforms only when the prover already
       holds every witness, for example one owner restoring several of its own wallets.
       Consensus cannot distinguish the layouts, so this rule binds wallet software. An
       aggregator that requests rows from other owners is non-conforming.
R7.16b (proposed consensus layout, pending Red-Team) Owner-held layout. Each joint leaf
       is H(h_1 || ... || h_n), where h_j = H(row_j(x_i) || M_j(x_i)) and M_j is owner j's
       secret low-degree FRI mask column (one E value). Each owner has its own quotient
       Q_j in a joint Q tree built from sub-leaf hashes, plus its own OOD value Q_j(z). The
       DEEP polynomial is sum_j (alpha_j D_j + M_j).
R7.16c (informative) Four-round protocol. The aggregator only relays and sums.
       Round 1: each owner sends trace sub-leaf hashes; the challenge beta is drawn.
       Round 2: each owner sends Q sub-leaf hashes; the challenges z and alpha are drawn.
       Round 3: each owner sends OOD values and the codeword alpha_j D_j + M_j, which is
                uniform because M_j is hidden. The aggregator sums the codewords and runs FRI.
       Round 4: each owner opens the query positions.
       Any owner can drop out and the batch is rebuilt without it. N = 1 stays valid (R6.3).
R7.16d (informative) Owner-held ledger. Per statement it adds a mask column, quotient
       values and Q_j(z). Under the R7.15 profile this script tests whether a 30,720 B
       window survives, and it searches blowup factors for an owner-held profile (model).
'''
import hashlib
import hmac
import importlib.util
import json
import math
import os
import random
import sys
import time

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R715 = load('sit_r715_for_r716', os.path.join(HERE, 'sit_bip_0501_r7_15_max_ledger_standard_cap_freeze.py'))
need(not R715.FAILS, 'R7.15 internal checks: %s' % R715.FAILS)
R714 = R715.R714

# ---------------- toy field geometry (BabyBear, scaled-down SR-1 shape) ----------------
P = 2013265921
GEN = 31
NH = 512            # |H| = 512 seed bits
BLOW = 16           # same blowup as R7.14
NL = NH * BLOW      # LDE size 8192
HM = 64             # mask degree h (R7.2 uses 2048 at |H| = 2^15)
DEG = NH + HM       # deg T' < 576
SHIFT = 31          # R7.14a coset shift
WL = pow(GEN, (P - 1) // NL, P)
WH = pow(GEN, (P - 1) // NH, P)
QUERIES = R714.Q    # 121
OWNERS = 3


def ntt(a, root):
    n = len(a)
    a = list(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j |= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    length = 2
    while length <= n:
        wl = pow(root, n // length, P)
        half = length // 2
        for i in range(0, n, length):
            w = 1
            for k in range(half):
                u = a[i + k]
                v = a[i + k + half] * w % P
                a[i + k] = (u + v) % P
                a[i + k + half] = (u - v) % P
                w = w * wl % P
        length <<= 1
    return a


def intt(vals, root):
    n = len(vals)
    c = ntt(vals, pow(root, P - 2, P))
    ninv = pow(n, P - 2, P)
    return [x * ninv % P for x in c]


def coset_eval(coeffs):
    c = list(coeffs) + [0] * (NL - len(coeffs))
    s = 1
    for k in range(NL):
        c[k] = c[k] * s % P
        s = s * SHIFT % P
    return ntt(c, WL)


def coset_interp(vals):
    c = intt(vals, WL)
    sinv = pow(SHIFT, P - 2, P)
    s = 1
    for k in range(NL):
        c[k] = c[k] * s % P
        s = s * sinv % P
    return c


def peval(c, x):
    acc = 0
    for v in reversed(c):
        acc = (acc * x + v) % P
    return acc


def seed_bits(seed):
    return [(seed[i // 8] >> (7 - i % 8)) & 1 for i in range(8 * len(seed))]


def bits_seed(bits):
    out = bytearray(len(bits) // 8)
    for i, b in enumerate(bits):
        out[i // 8] |= (b & 1) << (7 - i % 8)
    return bytes(out)


def master(seed):
    return hmac.new(b'Bitcoin seed', seed, hashlib.sha512).digest()


def masked_trace(bits, rng):
    t = intt(bits, WH) + [0] * HM
    r = [rng.randrange(P) for _ in range(HM)]
    for k in range(HM):
        t[k] = (t[k] - r[k]) % P
        t[NH + k] = (t[NH + k] + r[k]) % P
    return t


def on_h(coeffs):
    red = [0] * NH
    for k, v in enumerate(coeffs):
        red[k % NH] = (red[k % NH] + v) % P
    return ntt(red, WH)


def high_zero(coeffs, bound):
    return all(v == 0 for v in coeffs[bound:])


# ---------------- part 1: the joint-row tree builder learns every seed ----------------
def custody_leak(rng):
    owners = []
    for j in range(OWNERS):
        seed = bytes(rng.getrandbits(8) for _ in range(64))
        bits = seed_bits(seed)
        tc = masked_trace(bits, rng)
        lde = coset_eval(tc)
        need(all(pow(SHIFT * pow(WL, k, P) % P, NH, P) != 1 for k in range(0, NL, 97)), 'coset meets H')
        owners.append(dict(seed=seed, bits=bits, tc=tc, lde=lde))
    rows = []
    for o in owners:
        c = coset_interp(o['lde'])          # what the R7.14b joint-tree builder can do
        vals = on_h(c)
        rec_bits = [v if v in (0, 1) else 2 for v in vals]
        ok_bits = all(v in (0, 1) for v in vals)
        rec_seed = bits_seed([v & 1 for v in rec_bits]) if ok_bits else b''
        ok = ok_bits and rec_seed == o['seed'] and master(rec_seed) == master(o['seed'])
        need(high_zero(c, DEG), 'interpolated T\' degree >= %d' % DEG)
        need(ok, 'custody leak did not recover a seed')
        rows.append(dict(seed_recovered=ok, master_hmac_match=ok, lde_rows=NL, deg_bound=DEG))
    return owners, rows


# ---------------- part 2: owner-held 4-round protocol (toy, base-field challenges) ----------------
def divide_linear(c, z):
    d = len(c) - 1
    q = [0] * d
    q[d - 1] = c[d]
    for k in range(d - 1, 0, -1):
        q[k - 1] = (c[k] + z * q[k]) % P
    r = (c[0] + z * q[0]) % P
    return q, r


def owner_held(owners, rng):
    xs = [SHIFT * pow(WL, k, P) % P for k in range(NL)]
    while True:
        z = rng.randrange(2, P)
        if pow(z, NL, P) != pow(SHIFT, NL, P) and pow(z, NH, P) != 1:
            break
    alphas = [rng.randrange(1, P) for _ in owners]
    contrib, parts = [], []
    for o, a in zip(owners, alphas):
        d, tz = divide_linear(o['tc'], z)
        need(tz == peval(o['tc'], z), 'synthetic division remainder')
        m = [rng.randrange(P) for _ in range(DEG)]
        cpoly = [(a * (d[k] if k < len(d) else 0) + m[k]) % P for k in range(DEG)]
        cvals = coset_eval(cpoly)
        mvals = coset_eval(m)
        contrib.append(cvals)
        parts.append(dict(tz=tz, mvals=mvals, d=d))
    agg = [sum(c[k] for c in contrib) % P for k in range(NL)]
    deg_ok = high_zero(coset_interp(agg), DEG)
    need(deg_ok, 'honest owner-held sum fails degree test')
    bad = list(contrib[1])
    bad[rng.randrange(NL)] = (bad[0] + 1) % P
    agg_bad = [(agg[k] - contrib[1][k] + bad[k]) % P for k in range(NL)]
    cheat_rejected = not high_zero(coset_interp(agg_bad), DEG)
    need(cheat_rejected, 'cheating owner contribution passed degree test')
    qs = rng.sample(range(NL), QUERIES)
    spot = 0
    for k in qs:
        inv = pow((xs[k] - z) % P, P - 2, P)
        s = 0
        for o, a, pt in zip(owners, alphas, parts):
            s = (s + a * (o['lde'][k] - pt['tz']) % P * inv + pt['mvals'][k]) % P
        spot += s == agg[k]
    need(spot == QUERIES, 'verifier recomputation %d/%d' % (spot, QUERIES))
    # privacy: aggregator holds alpha_j, z, T'_j(z) and the full contribution codeword
    priv = []
    for o, a, pt, cvals in zip(owners, alphas, parts, contrib):
        c = coset_interp(cvals)
        ainv = pow(a, P - 2, P)
        g = [0] * (len(c) + 1)
        for k, v in enumerate(c):
            v = v * ainv % P
            g[k + 1] = (g[k + 1] + v) % P
            g[k] = (g[k] - z * v) % P
        g[0] = (g[0] + pt['tz']) % P
        vals = on_h(g)
        binary = sum(v in (0, 1) for v in vals)
        match = sum(v == b for v, b in zip(vals, o['bits']))
        # control: same attack on an unmasked contribution (M_j = 0) recovers the seed
        u = coset_eval([a * v % P for v in pt['d']])
        cu = coset_interp(u)
        gu = [0] * (len(cu) + 1)
        for k, v in enumerate(cu):
            v = v * ainv % P
            gu[k + 1] = (gu[k + 1] + v) % P
            gu[k] = (gu[k] - z * v) % P
        gu[0] = (gu[0] + pt['tz']) % P
        uvals = on_h(gu)
        ctrl = all(v in (0, 1) for v in uvals) and bits_seed(uvals) == o['seed']
        need(binary <= NH // 100, 'masked contribution leaks binary values (%d/%d)' % (binary, NH))
        need(ctrl, 'unmasked control did not recover the seed')
        priv.append(dict(binary_values_on_H=binary, bit_matches=match, of=NH, unmasked_control_recovers=ctrl))
    return dict(owners=len(owners), degree_test_pass=deg_ok, cheating_owner_rejected=cheat_rejected,
                query_recompute=spot, queries=QUERIES, privacy=priv)


# ---------------- part 3: ledger ----------------
def ledger():
    C = R715.COMP
    Qn, EV, HS = R714.Q, R714.EVAL, R714.HASH
    marg = R714.F23.MARGINAL
    row_b = R714.F23.ROW
    transport, mask, qmax = C['transport'], C['mask_column'], C['quotient_mc_max']
    save, per = C['t1314_saving_min'], C['per_statement']
    ood = per - marg
    need(transport + mask + int(math.ceil(qmax)) - save == R715.SHARED, 'R7.15 shared decomposition')
    need(per == R715.PER, 'R7.15 per-statement')
    need(mask == Qn * EV, 'mask column = Q*EVAL')
    shared_a = R715.SHARED - mask - Qn * EV - EV
    per_a = per + mask + Qn * EV + EV
    shared_b = transport - save
    per_b = per + marg + mask
    lay = dict(r715_single_holder=(R715.SHARED, per),
               owner_held_A_quotient_and_mask=(shared_a, per_a),
               owner_held_A_salted=(shared_a, per_a + 2 * 16 * Qn),
               owner_held_B_virtual_quotient=(shared_b, per_b),
               owner_held_B_salted=(shared_b, per_b + 16 * Qn))
    rows = {k: R714.window(s, p) for k, (s, p) in lay.items()}
    ref = rows['r715_single_holder']
    need((ref['n_min'], ref['n_max_standard']) == (R715.NORM['n_min'], R715.N_STD),
         'single-holder window does not reproduce R7.15')
    trees = 2 + len(R714.R713.FRI_SIZES)
    sweep = []
    for L in (4, 5, 6, 7):
        qL = -(-Qn * 4 // L)
        sh = int(round(shared_a * qL / Qn)) + qL * HS * (L - 4) * trees
        pr = qL * (row_b + 2 * EV) + ood + EV
        w = R714.window(sh, pr)
        sweep.append(dict(log2_blowup=L, queries=qL, owner_lde_points=1 << (15 + L), shared=sh, per_owner=pr,
                          n_min=w['n_min'], n_max_standard=w['n_max_standard'], nonempty=w['nonempty']))
    need(sweep[0]['per_owner'] == per_a, 'sweep L=4 per-owner != layout A')
    return lay, rows, sweep


def z3_windows(lay, rows):
    out = {}
    n = z3.Int('n')
    for k, (s, p) in sorted(lay.items()):
        sol = z3.Solver()
        sol.add(n >= 1, s + p * n <= R714.BUDGET * n, 219 + s + n * (p + 237) <= R714.STD)
        r = sol.check()
        want = z3.sat if rows[k]['nonempty'] else z3.unsat
        need(r == want, 'z3 %s: %s vs window %s' % (k, r, rows[k]['nonempty']))
        out[k + '_window'] = str(r)
    return out


def main():
    t0 = time.time()
    rng = random.Random(0x0501716)
    owners, leak = custody_leak(rng)
    proto = owner_held(owners, rng)
    lay, rows, sweep = ledger()
    z = z3_windows(lay, rows)
    first = next((r for r in sweep if r['nonempty']), None)
    out = dict(
        spec='SIT-BIP-0501 R7.16: owner-held witnesses for SR-1 batches',
        finding='R7.14b/R7.15 joint-row tree builder holds every owner LDE row and recovers every seed',
        toy=dict(field='BabyBear', H=NH, lde=NL, mask_deg=HM, shift=SHIFT, owners=OWNERS),
        custody_leak=leak, owner_held_protocol=proto,
        ledger={k: dict(shared=s, per_statement=p, **{kk: rows[k][kk] for kk in ('n_min', 'n_max_standard', 'nonempty')})
                for k, (s, p) in lay.items()},
        blowup_sweep_owner_held_A=sweep,
        first_owner_held_profile=first,
        z3=z,
        rules={'R7.16a': 'wallet: no party but owner j receives T_j, LDE rows, Q_j or seed; joint-row layout = single-holder only',
               'R7.16b': 'proposed: per-owner sub-leaves, per-owner mask M_j and quotient Q_j; DEEP = sum_j(alpha_j D_j + M_j)',
               'R7.16c': '4 rounds; aggregator relays and sums; drop-out rebuilds; N=1 always valid',
               'R7.16d': 'owner-held 30,720 B window from this ledger; blowup sweep is a model pending measurement'},
        scope=('Toy uses |H|=512 with base-field z and alpha; SR-1 uses |H|=2^15 with E-valued challenges. '
               'The leak argument is degree counting and holds at any size. Ledger terms are frozen R7.15 values. '
               'The blowup sweep scales transport linearly in q and adds one hash per query per extra blowup bit '
               'for each of %d trees; it is a model, not a measured wire.' % (2 + len(R714.R713.FRI_SIZES))),
        z3_version=z3.get_version_string())
    out['elapsed_s'] = round(time.time() - t0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    a = out['ledger']['owner_held_A_quotient_and_mask']
    b = out['ledger']['owner_held_B_virtual_quotient']
    print('PASS: joint-row builder recovered %d/%d seeds (HMAC match); owner-held sum ok, cheat rejected, %d/%d query '
          'checks, binary leak %s/%d; single-holder window %d-%d; owner-held A shared %d per %d window %s-%s; '
          'B shared %d per %d window %s-%s; first owner-held profile %s; Z3 %s'
          % (sum(r['seed_recovered'] for r in leak), OWNERS, proto['query_recompute'], QUERIES,
             [p['binary_values_on_H'] for p in proto['privacy']], NH,
             R715.NORM['n_min'], R715.N_STD, a['shared'], a['per_statement'], a['n_min'], a['n_max_standard'],
             b['shared'], b['per_statement'], b['n_min'], b['n_max_standard'],
             ('log2 blowup %d, q %d, window %s-%s' % (first['log2_blowup'], first['queries'], first['n_min'],
                                                      first['n_max_standard'])) if first else 'none in 4..7', z))


if __name__ == '__main__':
    main()

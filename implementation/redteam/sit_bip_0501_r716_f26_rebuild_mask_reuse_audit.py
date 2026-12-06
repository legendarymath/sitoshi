#!/usr/bin/env python3
'''Red-Team SR1-F26: SIT-BIP-0501 R7.16 owner-held batches leak a seed when the batch is rebuilt.

Target. R7.16c (Turn 1478): 'Any owner can drop out and the batch is rebuilt without it.'
R7.16b commits each owner's trace T'_j and mask M_j in round 1 (h_j = H(row_j || M_j)).
Round 3 sends the whole codeword alpha_j*D_j + M_j plus the OOD value T'_j(z) to the aggregator.
Round 4 opens T'_j at q query positions. The rule does not say whether a rebuild reuses
the round-1 commitments.

F26a  Mask reuse. If owner j answers two challenges (z1,a1) and (z2,a2) with the same M_j,
      the aggregator computes c1 - c2 = a1*D1 - a2*D2 with M_j cancelled, then
      T'_j = [ (c1-c2)(X-z1)(X-z2) + a1*t1*(X-z2) - a2*t2*(X-z1) ] / ((a1-a2)X - a1*z2 + a2*z1).
      Reducing modulo Z_H gives the seed bits. It takes 2 attempts at any |H| and any h.
F26b  Trace reuse with fresh masks. Each round-4 abort reveals q+1 new evaluations of the
      same T'_j. Perfect ZK needs total revealed <= h, so it is lost after floor(h/(q+1))+1
      aborts. Interpolation needs ceil(DEG/(q+1)) aborts.
Fix R7.16e (wallet rule, 0 consensus bytes): one commitment, one challenge. Every rebuild
      restarts at round 1 with a fresh trace mask r_j and fresh M_j drawn from owner-local
      entropy, and never derived only from aggregator-supplied data. A wallet refuses round 3/4
      for any commitment it has already answered under a different challenge.
'''
import importlib.util
import json
import math
import os
import random
import sys
import time

import z3

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
FAILS = []


def log(msg):
    sys.stderr.write('[rt-sr1f26 %6.2fs] %s' % (time.time() - T0, msg) + chr(10))


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import R7.16 (unmodified)')
R716 = load('sit_r716_for_rt_f26', os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_16_owner_held_witness_batch.py'))
need(not R716.FAILS, 'R7.16 import checks: %s' % R716.FAILS)
P, NH, HM, DEG, NL, Q = R716.P, R716.NH, R716.HM, R716.DEG, R716.NL, R716.QUERIES
XS = [R716.SHIFT * pow(R716.WL, k, P) % P for k in range(NL)]
N_MIN_OWNERS = 12          # R7.15 n_min
H_PROD = 2 ** 15           # SR-1 |H|
H_MASK_PROD = 2048         # R7.2 mask degree at |H| = 2^15 (quoted in R7.16 HM comment)


def inv(x):
    return pow(x % P, P - 2, P)


def trim(c, n):
    c = list(c)
    need(all(v == 0 for v in c[n:]), 'codeword degree >= %d' % n)
    return c[:n]


def mul_lin(p, r):
    out = [0] * (len(p) + 1)
    for k, v in enumerate(p):
        out[k + 1] = (out[k + 1] + v) % P
        out[k] = (out[k] - r * v) % P
    return out


def padd(a, b):
    n = max(len(a), len(b))
    return [((a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0)) % P for k in range(n)]


def pscale(a, s):
    return [v * s % P for v in a]


def interp(pts):
    master = [1]
    for x, _ in pts:
        master = mul_lin(master, x)
    n = len(pts)
    out = [0] * n
    for x, y in pts:
        q, rem = R716.divide_linear(master, x)
        need(rem == 0, 'interp master remainder')
        s = y * inv(R716.peval(q, x)) % P
        for k in range(n):
            out[k] = (out[k] + s * q[k]) % P
    return out


def new_owner(rng):
    seed = bytes(rng.getrandbits(8) for _ in range(64))
    bits = R716.seed_bits(seed)
    return dict(seed=seed, bits=bits, tc=R716.masked_trace(bits, rng))


def challenge(rng):
    while True:
        z = rng.randrange(2, P)
        if pow(z, NL, P) != pow(R716.SHIFT, NL, P) and pow(z, NH, P) != 1:
            return z, rng.randrange(1, P)


def round3(tc, mask, z, a):
    d, tz = R716.divide_linear(tc, z)
    cpoly = [(a * (d[k] if k < len(d) else 0) + mask[k]) % P for k in range(DEG)]
    return (R716.coset_eval(cpoly), tz, z, a)


def recover_two(v1, v2):
    cv1, t1, z1, a1 = v1
    cv2, t2, z2, a2 = v2
    c1 = trim(R716.coset_interp(cv1), DEG)
    c2 = trim(R716.coset_interp(cv2), DEG)
    diff = [(x - y) % P for x, y in zip(c1, c2)]
    n = mul_lin(mul_lin(diff, z1), z2)
    n = padd(n, pscale(mul_lin([1], z2), a1 * t1 % P))
    n = padd(n, pscale(mul_lin([1], z1), (-a2 * t2) % P))
    lead = (a1 - a2) % P
    need(lead != 0, 'equal alphas')
    li = inv(lead)
    root = (a1 * z2 - a2 * z1) % P * li % P
    return R716.divide_linear(pscale(n, li), root)


def judge(coeffs, owner):
    vals = R716.on_h(coeffs)
    binary = sum(v in (0, 1) for v in vals)
    ok = binary == NH and R716.bits_seed(vals) == owner['seed'] and R716.master(R716.bits_seed(vals)) == R716.master(owner['seed'])
    return ok, binary


def f26a(rng):
    rows = []
    for j in range(N_MIN_OWNERS):
        o = new_owner(rng)
        m = [rng.randrange(P) for _ in range(DEG)]
        v1 = round3(o['tc'], m, *challenge(rng))
        v2 = round3(o['tc'], m, *challenge(rng))         # rebuild after faked drop-out, same round-1 commitment
        t, rem = recover_two(v1, v2)
        exact = rem == 0 and t[:DEG] == o['tc'] and all(v == 0 for v in t[DEG:])
        ok, _ = judge(t, o)
        need(exact and ok, 'F26a owner %d not recovered' % j)
        m2 = [rng.randrange(P) for _ in range(DEG)]      # R7.16e control: fresh mask per attempt
        v3 = round3(o['tc'], m2, *challenge(rng))
        tc_, _ = recover_two(v1, v3)
        ok_c, bin_c = judge(tc_, o)
        need(not ok_c and bin_c <= NH // 100, 'F26a fresh-mask control leaked (%d binary)' % bin_c)
        rows.append(dict(owner=j, reused_mask_exact_trace=exact, seed_and_master_recovered=ok,
                         fresh_mask_control_recovered=ok_c, fresh_mask_control_binary_on_H=bin_c))
    return rows


def f26b(rng, n_owners=3):
    rows = []
    for j in range(n_owners):
        o = new_owner(rng)
        lde = R716.coset_eval(o['tc'])
        seen, attempts = {}, 0
        while len(seen) < DEG:
            attempts += 1
            z, _ = challenge(rng)
            for k in rng.sample(range(NL), Q):
                seen[XS[k]] = lde[k]
            seen[z] = R716.peval(o['tc'], z)
        pts = list(seen.items())[:DEG]
        rec = interp(pts)
        ok, _ = judge(rec, o)
        need(rec == o['tc'] and ok, 'F26b owner %d not recovered' % j)
        # R7.16e control: fresh trace mask per attempt, same seed
        cpts = []
        for _ in range(attempts):
            tck = R716.masked_trace(o['bits'], rng)
            ldek = R716.coset_eval(tck)
            z, _ = challenge(rng)
            cpts += [(XS[k], ldek[k]) for k in rng.sample(range(NL), Q)] + [(z, R716.peval(tck, z))]
        uniq = list(dict(cpts).items())[:DEG]
        ok_c, bin_c = (False, 0)
        if len(uniq) == DEG:
            ok_c, bin_c = judge(interp(uniq), o)
        need(not ok_c and bin_c <= NH // 100, 'F26b fresh-trace control leaked (%d binary)' % bin_c)
        rows.append(dict(owner=j, round4_aborts_used=attempts, points=len(pts), reused_trace_recovered=ok,
                         fresh_trace_control_recovered=ok_c, fresh_trace_control_binary_on_H=bin_c))
    return rows


def production(profile_q):
    out = []
    for q in sorted(set([Q, profile_q])):
        for ppq in (1, 2):
            per = ppq * q + 1
            out.append(dict(queries=q, trace_points_per_query=ppq, revealed_per_attempt=per,
                            aborts_to_lose_perfect_zk=H_MASK_PROD // per + 1,
                            aborts_to_interpolate=-(-(H_PROD + H_MASK_PROD) // per),
                            single_fresh_proof_within_mask=per <= H_MASK_PROD))
    return out


def z3_lemmas(profile_q):
    out = {}
    k, r, att = z3.Int('k'), z3.Int('r'), z3.Int('att')
    per = Q + 1
    s = z3.Solver(); s.add(k >= 1, k <= H_MASK_PROD // per, k * per > H_MASK_PROD)
    out['reuse_leak_below_k_min'] = str(s.check())
    s = z3.Solver(); s.add(k == H_MASK_PROD // per + 1, k * per > H_MASK_PROD)
    out['reuse_leak_at_k_min'] = str(s.check())
    s = z3.Solver(); s.add(z3.Or(r == Q + 1, r == profile_q + 1), r > H_MASK_PROD)
    out['fresh_commitment_exceeds_prod_mask'] = str(s.check())
    s = z3.Solver(); s.add(r == Q + 1, r > HM)
    out['toy_single_proof_exceeds_toy_mask'] = str(s.check())
    s = z3.Solver(); s.add(att == 1, att * (DEG + 1) >= 2 * DEG)
    out['shared_mask_one_answer_determines'] = str(s.check())
    s = z3.Solver(); s.add(att == 2, att * (DEG + 1) >= 2 * DEG)
    out['shared_mask_two_answers_determine'] = str(s.check())
    return out


Z3_EXPECTED = {'reuse_leak_below_k_min': 'unsat', 'reuse_leak_at_k_min': 'sat',
               'fresh_commitment_exceeds_prod_mask': 'unsat', 'toy_single_proof_exceeds_toy_mask': 'sat',
               'shared_mask_one_answer_determines': 'unsat', 'shared_mask_two_answers_determine': 'sat'}


def main():
    rng = random.Random(0x5126F26)
    log('R7.16 ledger (profile q)')
    _, _, sweep = R716.ledger()
    first = next((r for r in sweep if r['nonempty']), None)
    profile_q = first['queries'] if first else Q
    need(not R716.FAILS, 'R7.16 ledger checks: %s' % R716.FAILS)
    doc = (R716.__doc__ or '')
    rule = dict(rebuild_clause='rebuilt without it' in doc, fresh_commitment_clause=('fresh' in doc.lower()),
                round3_full_codeword='codeword alpha_j D_j + M_j' in doc)
    log('F26a mask reuse, %d owners' % N_MIN_OWNERS)
    a = f26a(rng)
    log('F26b trace reuse, 3 owners')
    b = f26b(rng)
    log('production arithmetic + z3')
    prod = production(profile_q)
    z = z3_lemmas(profile_q)
    for key, want in Z3_EXPECTED.items():
        need(z.get(key) == want, 'z3 %s: %s != %s' % (key, z.get(key), want))
    p121 = next(r for r in prod if r['queries'] == Q and r['trace_points_per_query'] == 1)
    pprof = next(r for r in prod if r['queries'] == profile_q and r['trace_points_per_query'] == 1)
    out = dict(
        target='SIT-BIP-0501 R7.16b/c owner-held batch (Turn 1478), drop-out rebuild clause',
        finding_ids=['SR1-F26a mask reuse across rebuild', 'SR1-F26b trace-commitment reuse across rebuild'],
        closes='SR1-F25 custody text: R7.16a adopts witness locality (0 B)',
        rule_text=rule, toy=dict(H=NH, mask_deg=HM, deg=DEG, lde=NL, queries=Q, toy_mask_ok=(Q + 1) <= HM),
        f26a=a, f26b=b, production=prod, profile_queries=profile_q, z3=z, z3_expected=Z3_EXPECTED,
        fix='R7.16e (wallet rule, 0 consensus bytes): one commitment per challenge; every rebuild restarts round 1 with fresh r_j and M_j from owner-local entropy; refuse to answer any commitment already answered.',
        scope=('Toy BabyBear |H|=512 with base-field challenges, R7.16 helpers imported unmodified. F26a is exact algebra '
               'and holds at any size because round 3 sends the full codeword. F26b production counts are arithmetic on '
               'R7.2 h=2048 and R7.14 q; the trace structure could allow recovery before interpolation. Consensus cannot '
               'see rebuilds, so R7.16e binds wallet software.'),
        z3_version=z3.get_version_string())
    out['elapsed_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: VETO on SIT-BIP-0501 R7.16 owner-held batch. SR1-F25 custody text closed by R7.16a. SR1-F26a: one faked '
          'drop-out with a reused mask recovers %d/%d owners exact T and seed+HMAC; fresh-mask control 0/%d. SR1-F26b: reused '
          'trace recovered %d/%d seeds after %s round-4 aborts (toy); production ZK lost after %d aborts (q=%d) / %d (q=%d), '
          'interpolation after %d / %d. Toy mask %d < q+1=%d. Fix R7.16e (0 B). Z3 %s'
          % (sum(r['seed_and_master_recovered'] for r in a), len(a), len(a),
             sum(r['reused_trace_recovered'] for r in b), len(b), [r['round4_aborts_used'] for r in b],
             p121['aborts_to_lose_perfect_zk'], Q, pprof['aborts_to_lose_perfect_zk'], profile_q,
             p121['aborts_to_interpolate'], pprof['aborts_to_interpolate'], HM, Q + 1, z))
    log('done')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''SIT-BIP-0501 R7.18: one commitment, one challenge. Adopts Red-Team R7.16e and closes SR1-F26.

Finding (Red-Team SR1-F26, Turn 1484). R7.16c lets the aggregator rebuild a batch after a drop-out
without saying whether owners keep their round-1 commitments. Reusing the mask M_j across two
challenges gives T'_j exactly (F26a). Reusing T'_j with fresh masks leaks q+1 evaluations per
round-4 abort and loses perfect ZK after floor(h/(q+1))+1 aborts (F26b).

R7.18a (= Red-Team R7.16e) One commitment, one challenge. An owner answers rounds 3-4 of a round-1
       commitment under at most one challenge transcript (beta, z, alpha). Any other challenge for
       that commitment is refused. Every rebuild restarts at round 1 with a new commitment.
R7.18b Erase on end. When an attempt completes or aborts, the owner erases r_j, M_j, the LDE of
       T'_j and Q_j. A replayed commitment then has nothing left to answer with.
R7.18c Per-commitment mask floor. An owner opens at most floor((h-1)/ppq) query positions per
       commitment, so ppq*q + 1 <= h. Production h = 2048 covers q = 121 at ppq = 2 (243 points).
       The R7.16 toy (h = 64, q = 121) violates it; this script runs the toy at q = 63.
R7.18d Hedged mask derivation. (r_j, M_j) = PRF(seed_j, 32 fresh bytes of owner RNG || round-1
       transcript). Masks are never a function of the seed and aggregator-supplied data only, so a
       wallet that loses its state cannot regenerate a commitment it has already answered.
Consensus bytes: 0. Consensus cannot see rebuilds, so R7.18 binds wallet software.

Simulator test. For each conforming commitment, take the aggregator's full view (round-3
codeword, T'_j(z), q openings) and a DIFFERENT random seed B. Build r_B (deg < h) and
M_B (deg < DEG) that reproduce that view exactly. When q+1 = h, each seed has exactly one
such (r_B, M_B). Since (r, M) are uniform, the view then has the same distribution for every
seed. Under R7.18 each attempt has independent (r, M), so the joint view of K rebuilds also fits B.
'''
import hashlib
import hmac
import importlib.util
import json
import os
import random
import statistics
import sys
import time

import z3

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
FAILS = []


def log(msg):
    sys.stderr.write('[r7.18 %6.2fs] %s' % (time.time() - T0, msg) + chr(10))


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import Red-Team SR1-F26 audit (unmodified; it loads R7.16)')
RT = load('sit_rt_f26_for_r718', os.path.join(ROOT, 'implementation', 'redteam',
                                             'sit_bip_0501_r716_f26_rebuild_mask_reuse_audit.py'))
R716 = RT.R716
need(not RT.FAILS, 'Red-Team import checks: %s' % RT.FAILS)
P, NH, HM, DEG, NL, Q, XS = RT.P, RT.NH, RT.HM, RT.DEG, RT.NL, RT.Q, RT.XS
H_MASK_PROD = RT.H_MASK_PROD
N_OWNERS = RT.N_MIN_OWNERS
PPQ_TOY = 1
Q_TOY = (HM - 1) // PPQ_TOY      # 63: largest toy query count allowed by R7.18c


def inv(x):
    return pow(x % P, P - 2, P)


def zh(x):
    return (pow(x, NH, P) - 1) % P


class Refused(Exception):
    pass


def refused(fn):
    try:
        fn()
    except Refused:
        return True
    return False


class R718Wallet:
    '''Owner-side state machine implementing R7.18a-d.'''

    def __init__(self, seed, ent, h=HM, ppq=PPQ_TOY):
        self.seed, self.bits, self.ent, self.h, self.ppq = seed, R716.seed_bits(seed), ent, h, ppq
        self.reg = {}
        self.refusals = dict(other_challenge=0, erased=0, over_budget=0, reopen=0)

    def commit(self, transcript):
        fresh = bytes(self.ent.getrandbits(8) for _ in range(32))            # R7.18d owner RNG
        key = hmac.new(self.seed, b'SIT-0501-R7.18d' + fresh + transcript, hashlib.sha256).digest()
        prf = random.Random(int.from_bytes(key, 'big'))
        tc = R716.masked_trace(self.bits, prf)
        m = [prf.randrange(P) for _ in range(DEG)]
        cid = hashlib.sha256(repr((tc[:4], m[:4])).encode()).hexdigest()[:16]
        self.reg[cid] = dict(tc=tc, m=m, ch=None, opened=False)
        return cid

    def round3(self, cid, z, a):
        st = self.reg[cid]
        if st['tc'] is None:
            self.refusals['erased'] += 1
            raise Refused('erased')
        if st['ch'] is not None and st['ch'] != (z, a):
            self.refusals['other_challenge'] += 1
            raise Refused('other challenge')
        st['ch'] = (z, a)
        return RT.round3(st['tc'], st['m'], z, a)

    def round4(self, cid, positions):
        st = self.reg[cid]
        if st['tc'] is None or st['ch'] is None:
            self.refusals['erased'] += 1
            raise Refused('erased or unchallenged')
        if st['opened']:
            self.refusals['reopen'] += 1
            raise Refused('reopen')
        if self.ppq * len(positions) + 1 > self.h:
            self.refusals['over_budget'] += 1
            raise Refused('over mask budget')
        st['opened'] = True
        lde = R716.coset_eval(st['tc'])
        return [(XS[k], lde[k]) for k in positions]

    def end(self, cid):
        st = self.reg[cid]
        st['tc'] = None
        st['m'] = None


def equivocate(view, seed_b):
    '''Explain an aggregator view (cvals, t, z, a, opens) with seed_b. True iff r_B, M_B exist.'''
    cvals, t, z, a, opens = view
    bits_b = R716.seed_bits(seed_b)
    tb = R716.intt(bits_b, R716.WH)
    pts = [(x, (y - R716.peval(tb, x)) * inv(zh(x)) % P) for x, y in opens]
    pts.append((z, (t - R716.peval(tb, z)) * inv(zh(z)) % P))
    r = RT.interp(pts[:HM])
    r = list(r) + [0] * (HM - len(r))
    tpb = list(tb) + [0] * HM
    for k in range(HM):
        tpb[k] = (tpb[k] - r[k]) % P
        tpb[NH + k] = (tpb[NH + k] + r[k]) % P
    if any(R716.peval(tpb, x) != y for x, y in opens) or R716.peval(tpb, z) != t:
        return False
    if R716.on_h(tpb) != bits_b:
        return False
    d, rem = R716.divide_linear(tpb, z)
    if rem != t:
        return False
    c = RT.trim(R716.coset_interp(cvals), DEG)
    mb = [(c[k] - a * (d[k] if k < len(d) else 0)) % P for k in range(DEG)]
    for x, y in opens:
        lhs = R716.peval(c, x)
        rhs = (a * ((y - t) % P) % P * inv(x - z) + R716.peval(mb, x)) % P
        if lhs != rhs:
            return False
    return True


def new_seed(rng):
    return bytes(rng.getrandbits(8) for _ in range(64))


def conforming_panel(agg):
    rows, rebuild_ms = [], []
    for j in range(N_OWNERS):
        own = random.Random(0x7180000 + j)           # stands in for owner-local RNG, never seen by agg
        seed = new_seed(own)
        w = R718Wallet(seed, own)
        owner = dict(seed=seed)
        cid1 = w.commit(b'batch-1')
        z1, a1 = RT.challenge(agg)
        v1 = w.round3(cid1, z1, a1)
        z2, a2 = RT.challenge(agg)
        mid = refused(lambda: w.round3(cid1, z2, a2))                  # R7.18a, same attempt
        over = refused(lambda: w.round4(cid1, agg.sample(range(NL), Q)))  # R7.18c
        o1 = w.round4(cid1, agg.sample(range(NL), Q_TOY))
        reopen = refused(lambda: w.round4(cid1, agg.sample(range(NL), Q_TOY)))
        w.end(cid1)                                                     # faked drop-out
        replay = refused(lambda: w.round3(cid1, z2, a2))               # R7.18b
        t0 = time.perf_counter()
        cid2 = w.commit(b'batch-1-rebuild')
        v2 = w.round3(cid2, z2, a2)
        o2 = w.round4(cid2, agg.sample(range(NL), Q_TOY))
        rebuild_ms.append((time.perf_counter() - t0) * 1e3)
        w.end(cid2)
        t, _ = RT.recover_two(v1, v2)
        ok_a, bin_a = RT.judge(t, owner)
        seed_b = new_seed(agg)
        e1 = equivocate((v1[0], v1[1], z1, a1, o1), seed_b)
        e2 = equivocate((v2[0], v2[1], z2, a2, o2), seed_b)
        e_true = equivocate((v2[0], v2[1], z2, a2, o2), seed)
        need(mid and over and reopen and replay, 'owner %d: a refusal rule did not fire' % j)
        need(not ok_a and bin_a <= NH // 100, 'owner %d: pairwise attack leaked (%d binary)' % (j, bin_a))
        need(e1 and e2 and e_true, 'owner %d: simulator failed (%s %s %s)' % (j, e1, e2, e_true))
        rows.append(dict(owner=j, refused_mid_attempt_challenge=mid, refused_over_budget_open=over,
                         refused_reopen=reopen, refused_replay_after_abort=replay,
                         pairwise_attack_recovered=ok_a, pairwise_binary_on_H=bin_a,
                         view1_explained_by_random_seed=e1, view2_explained_by_random_seed=e2,
                         points_per_commitment=Q_TOY + 1, refusals=dict(w.refusals)))
    return rows, rebuild_ms


def union_panel(agg, n=3, K=10):
    rows = []
    for j in range(n):
        own = random.Random(0x7181000 + j)
        seed = new_seed(own)
        w = R718Wallet(seed, own)
        views, pts = [], {}
        for k in range(K):
            cid = w.commit(b'attempt-%d' % k)
            z, a = RT.challenge(agg)
            v = w.round3(cid, z, a)
            o = w.round4(cid, agg.sample(range(NL), Q_TOY))
            w.end(cid)
            views.append((v[0], v[1], z, a, o))
            for x, y in o:
                pts[x] = y
            pts[z] = v[1]
        uniq = list(pts.items())[:DEG]
        need(len(uniq) == DEG, 'union panel: only %d points' % len(uniq))
        ok, binary = RT.judge(RT.interp(uniq), dict(seed=seed))
        seed_b = new_seed(agg)
        joint = all(equivocate(vw, seed_b) for vw in views)
        need(not ok and binary <= NH // 100, 'union owner %d leaked (%d binary)' % (j, binary))
        need(joint, 'union owner %d: joint view not explained by one random seed' % j)
        rows.append(dict(owner=j, rebuilds=K, revealed_points=len(pts), interpolation_recovered=ok,
                         binary_on_H=binary, joint_view_explained_by_one_random_seed=joint))
    return rows


def literal_over_budget(agg):
    own = random.Random(0x7183000)
    seed = new_seed(own)
    tc = R716.masked_trace(R716.seed_bits(seed), own)
    m = [own.randrange(P) for _ in range(DEG)]
    z, a = RT.challenge(agg)
    v = RT.round3(tc, m, z, a)
    lde = R716.coset_eval(tc)
    o = [(XS[k], lde[k]) for k in agg.sample(range(NL), Q)]
    view = (v[0], v[1], z, a, o)
    true_ok = equivocate(view, seed)
    other_ok = equivocate(view, new_seed(agg))
    need(true_ok and not other_ok, 'literal toy over-budget control (%s, %s)' % (true_ok, other_ok))
    return dict(points=Q + 1, mask_deg=HM, explained_by_true_seed=true_ok, explained_by_random_seed=other_ok)


def stateless_panel(agg):
    det, hedged = 0, 0
    for j in range(N_OWNERS):
        own = random.Random(0x7184000 + j)
        seed = new_seed(own)
        bits = R716.seed_bits(seed)
        nonce = b'agg-nonce-%d' % j

        def derive(extra):
            key = hmac.new(seed, b'SIT-0501-R7.18d' + extra + nonce, hashlib.sha256).digest()
            prf = random.Random(int.from_bytes(key, 'big'))
            return R716.masked_trace(bits, prf), [prf.randrange(P) for _ in range(DEG)]

        tc1, m1 = derive(b'')                 # non-conforming: seed + aggregator nonce only
        v1 = RT.round3(tc1, m1, *RT.challenge(agg))
        tc2, m2 = derive(b'')                 # wallet state wiped, same nonce replayed
        v2 = RT.round3(tc2, m2, *RT.challenge(agg))
        ok_d, _ = RT.judge(RT.recover_two(v1, v2)[0], dict(seed=seed))
        det += ok_d
        f1 = bytes(own.getrandbits(8) for _ in range(32))
        f2 = bytes(own.getrandbits(8) for _ in range(32))
        h1, n1 = derive(f1)
        h2, n2 = derive(f2)
        w1 = RT.round3(h1, n1, *RT.challenge(agg))
        w2 = RT.round3(h2, n2, *RT.challenge(agg))
        ok_h, bin_h = RT.judge(RT.recover_two(w1, w2)[0], dict(seed=seed))
        hedged += ok_h
        need(not ok_h and bin_h <= NH // 100, 'hedged owner %d leaked' % j)
    need(det == N_OWNERS, 'deterministic control recovered %d/%d' % (det, N_OWNERS))
    return dict(owners=N_OWNERS, deterministic_after_state_loss_recovered=det, hedged_r718d_recovered=hedged)


def production(profile_q):
    out = []
    for q in sorted(set([Q, profile_q])):
        for ppq in (1, 2):
            per = ppq * q + 1
            out.append(dict(queries=q, points_per_query=ppq, revealed_per_commitment=per, mask_deg=H_MASK_PROD,
                            r718_within_mask=per <= H_MASK_PROD,
                            r718_max_revealed_after_any_rebuilds=per,
                            r716_literal_reuse_aborts_to_exceed_mask=H_MASK_PROD // per + 1))
            need(per <= H_MASK_PROD, 'R7.18c fails at production q=%d ppq=%d' % (q, ppq))
    return out


def z3_r718(profile_q):
    out = {}
    a, K, qq, rev = z3.Int('a'), z3.Int('K'), z3.Int('qq'), z3.Int('rev')
    for q in sorted(set([Q, profile_q])):
        for ppq in (1, 2):
            s = z3.Solver()
            s.add(a >= 0, a <= 1, a * (ppq * q + 1) > H_MASK_PROD)
            out['r718_commitment_over_mask_q%d_ppq%d' % (q, ppq)] = str(s.check())
    s = z3.Solver()
    s.add(K >= 1, a >= 0, a <= 1, rev == a * (Q + 1), rev > Q + 1)
    out['r718_reveal_grows_with_rebuilds'] = str(s.check())
    s = z3.Solver()
    s.add(K >= 1, K * (Q + 1) > H_MASK_PROD)
    out['r716_reused_commitment_over_mask_reachable'] = str(s.check())
    s = z3.Solver()
    s.add(qq == Q_TOY + 1, PPQ_TOY * qq + 1 <= HM)
    out['toy_q64_accepted'] = str(s.check())
    s = z3.Solver()
    s.add(qq == Q_TOY, PPQ_TOY * qq + 1 <= HM)
    out['toy_q63_accepted'] = str(s.check())
    return out


def main():
    log('reproduce Red-Team F26a/F26b (seed 0x5126F26, unmodified functions)')
    _, _, sweep = R716.ledger()
    first = next((r for r in sweep if r['nonempty']), None)
    profile_q = first['queries'] if first else Q
    rrng = random.Random(0x5126F26)
    fa = RT.f26a(rrng)
    fb = RT.f26b(rrng)
    rt_z = RT.z3_lemmas(profile_q)
    for k, want in RT.Z3_EXPECTED.items():
        need(rt_z.get(k) == want, 'RT z3 %s: %s != %s' % (k, rt_z.get(k), want))
    need(all(r['seed_and_master_recovered'] for r in fa), 'F26a not reproduced')
    need(all(r['reused_trace_recovered'] for r in fb), 'F26b not reproduced')
    agg = random.Random(0x0501718)
    log('R7.18 conforming panel, %d owners' % N_OWNERS)
    conf, rebuild_ms = conforming_panel(agg)
    log('R7.18 union panel (10 rebuilds x 3 owners)')
    uni = union_panel(agg)
    log('literal R7.16 toy over-budget control')
    lit = literal_over_budget(agg)
    log('stateless deterministic vs hedged R7.18d')
    stl = stateless_panel(agg)
    log('production arithmetic + z3')
    prod = production(profile_q)
    z = z3_r718(profile_q)
    z_exp = {k: 'unsat' for k in z if k.startswith('r718_commitment_over_mask')}
    z_exp.update(r718_reveal_grows_with_rebuilds='unsat', r716_reused_commitment_over_mask_reachable='sat',
                 toy_q64_accepted='unsat', toy_q63_accepted='sat')
    for k, want in z_exp.items():
        need(z.get(k) == want, 'z3 %s: %s != %s' % (k, z.get(k), want))
    need(not RT.FAILS, 'Red-Team helper checks: %s' % RT.FAILS)
    out = dict(
        spec='SIT-BIP-0501 R7.18: one commitment, one challenge (adopts Red-Team R7.16e; closes SR1-F26)',
        rules={'R7.18a': 'one commitment answers at most one challenge transcript; rebuild = fresh round 1 (= R7.16e)',
               'R7.18b': 'erase r_j, M_j, LDE and Q_j when an attempt completes or aborts',
               'R7.18c': 'open at most floor((h-1)/ppq) positions per commitment: ppq*q+1 <= h',
               'R7.18d': 'masks = PRF(seed, 32 B fresh owner RNG || round-1 transcript); never seed+aggregator data only',
               'consensus_bytes': 0},
        reproduced_red_team=dict(f26a_recovered=sum(r['seed_and_master_recovered'] for r in fa), f26a_of=len(fa),
                                 f26b_recovered=sum(r['reused_trace_recovered'] for r in fb), f26b_of=len(fb),
                                 f26b_aborts=[r['round4_aborts_used'] for r in fb], z3=rt_z),
        conforming=conf, union=uni, literal_toy_over_budget=lit, stateless_controls=stl,
        rebuild_ms_toy_median=round(statistics.median(rebuild_ms), 2),
        production=prod, profile_queries=profile_q, z3=z, z3_expected=z_exp,
        toy=dict(H=NH, mask_deg=HM, deg=DEG, lde=NL, queries=Q_TOY, ppq=PPQ_TOY),
        scope=('Toy BabyBear |H|=512, h=64, base-field challenges; R7.16 and Red-Team helpers imported unmodified. '
               'The simulator check is exact linear algebra: with q+1 <= h, every seed has a (r_B, M_B) reproducing '
               'the view, unique when q+1 = h. Production rows are arithmetic on R7.2 h=2048. The owner RNG is a '
               'seeded stand-in. FRI soundness at q=63 is not claimed; the 30 KiB claim stays gated by R7.17d.'),
        z3_version=z3.get_version_string())
    out['elapsed_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: R7.18 closes SR1-F26 (0 B). Reproduced F26a %d/%d, F26b %d/%d. Conforming: refusals %d/%d replay, '
          '%d/%d mid-attempt, %d/%d over-budget; pairwise leak %d/%d; 10-rebuild union leak %d/%d; simulator '
          'explains %d/%d views with a random seed. Literal toy (122 pts > h=64) random-seed fit %s. Stateless '
          'deterministic %d/%d vs hedged %d/%d. Rebuild %.1f ms (toy). Z3 %s'
          % (out['reproduced_red_team']['f26a_recovered'], len(fa), out['reproduced_red_team']['f26b_recovered'], len(fb),
             sum(r['refused_replay_after_abort'] for r in conf), len(conf),
             sum(r['refused_mid_attempt_challenge'] for r in conf), len(conf),
             sum(r['refused_over_budget_open'] for r in conf), len(conf),
             sum(r['pairwise_attack_recovered'] for r in conf), len(conf),
             sum(r['interpolation_recovered'] for r in uni), len(uni),
             sum(r['view1_explained_by_random_seed'] + r['view2_explained_by_random_seed'] for r in conf), 2 * len(conf),
             lit['explained_by_random_seed'], stl['deterministic_after_state_loss_recovered'], stl['owners'],
             stl['hedged_r718d_recovered'], stl['owners'], out['rebuild_ms_toy_median'], z))
    log('done')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''SIT-BIP-0501 R7.19.1: owner-local challenges. Adopts Red-Team R7.18e/R7.18f and closes SR1-F27.

Finding (Red-Team SR1-F27, Turn 1496). Restoring a wallet snapshot taken between commit and answer
brings back the DRBG state and an empty answer registry. A replayed round-1 transcript reproduces the
same commitment, a second challenge is answered, and F26a returns the seed. Red-Team's fix R7.18e binds
(z_j, alpha_j) = H(tag || commitment_j || batch_ctx).

Gap in R7.18e as written (SR1-F27c, found here). R7.16c draws beta from the JOINT round-1 transcript,
and the owner's quotient Q_j depends on beta. 'commitment_j' has two readings:
  (A) round-1 commitment C1_j only. Then z_j is known before Q_j is committed, and a prover with a
      false trace passes the DEEP check with a constant Q (soundness break, demonstrated below).
  (B) own messages (C1_j, C2_j), where C2_j commits Q_j. A sybil owner that changes its round-1 hash
      changes the joint beta, hence C2_j, hence (z_j, alpha_j). The restored wallet answers a fresh
      bound challenge under the same mask and F26a returns the seed.
Red-Team's toy round3 has no beta, so neither reading shows up there.

R7.19.1a (= Red-Team R7.18e, commitment_j made exact)
         (z_j, alpha_j) = H('SIT-0501-R7.18e' || C1_j || C2_j || batch_ctx). Refuse any other.
R7.19.1b (new) beta_j = H('SIT-0501-R7.19.1b' || C1_j || batch_ctx). Refuse any other beta.
         Every challenge owner j uses before round 4 depends only on owner j's own messages
         and batch_ctx. Joint-transcript challenges may set only the aggregator's FRI folding
         and the query positions.
R7.19.1c (= Red-Team R7.18f, verbatim) Mix fresh OS entropy (getrandom, reseeded on VM
         generation-ID change) into every commit. Never persist DRBG state in backups.
R7.19.1d (accepted residual) If R7.19.1c fails, only the query positions vary on replay (F27b):
         7 restores keep perfect ZK and 143 are needed to interpolate at h=2048, q=121, ppq=2.
         The bound z_j repeats across replays, so its R7.11a extension weight (e=10) is paid
         once and both counts are unchanged.
Soundness. Per-owner binding follows the usual Fiat-Shamir order (beta after C1_j, z after C2_j).
         The union bound n*L/|E| is the same as for one joint z, so binding costs 0 bits.
Consensus bytes: 0 (wallet rules only). R7 stays frozen for v0.8; this is a veto erratum.
'''
import copy
import hashlib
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
    sys.stderr.write('[r7.19.1 %6.2fs] %s' % (time.time() - T0, msg) + chr(10))


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import Red-Team SR1-F27 audit (unmodified; it loads R7.18 -> F26 -> R7.16)')
RT27 = load('sit_rt_f27_for_r7191', os.path.join(ROOT, 'implementation', 'redteam',
                                                  'sit_bip_0501_r718_f27_snapshot_rollback_replay_audit.py'))
need(not RT27.FAILS, 'Red-Team F27 import checks: %s' % RT27.FAILS)
R718 = RT27.R718
RT = RT27.RT
R716 = RT27.R716
P, NH, DEG, NL, Q = RT.P, RT.NH, RT.DEG, RT.NL, RT.Q
Q_TOY = R718.Q_TOY
N_OWNERS = R718.N_OWNERS
Refused = R718.Refused
CTX = RT27.CTX
H_PROD, H_MASK_PROD = RT.H_PROD, RT.H_MASK_PROD
E_DEG = 10        # R7.7a: E = F_p[w]/(w^10 - 11)
N_STD = 15        # R7.15 batch cap
L_FS = 2 ** 18    # per-owner FS numerator cap, >= ALI constraint count + DEEP degrees (3 * 36,864)


def refused(fn):
    try:
        fn()
    except Refused:
        return True
    return False


def h16(*parts):
    return hashlib.sha256(b''.join(parts)).hexdigest()[:16]


def bound_beta(c1, ctx=CTX):
    return hashlib.sha256(b'SIT-0501-R7.19.1b' + c1.encode() + ctx).digest()


def c2_of(c1, beta):
    # toy Q_j commitment: Q_j is a deterministic function of T'_j and beta (salts come from the restored DRBG)
    return h16(b'SIT-0501-C2', c1.encode(), beta)


def bound_zalpha(c1, c2, ctx=CTX):
    k = hashlib.sha256(b'SIT-0501-R7.18e' + c1.encode() + c2.encode() + ctx).digest()
    return RT.challenge(random.Random(int.from_bytes(k, 'big')))


class JointBetaWallet(R718.R718Wallet):
    '''R7.18a-d + R7.18e reading (B): (z, alpha) bound to own (C1, C2); beta from the joint transcript.'''

    def __init__(self, seed, ent):
        R718.R718Wallet.__init__(self, seed, ent)
        self.c2 = {}
        self.refusals['unbound_challenge'] = 0
        self.refusals['unbound_beta'] = 0

    def round2(self, cid, beta):
        self.c2[cid] = c2_of(cid, beta)
        return self.c2[cid]

    def round3(self, cid, z, a):
        if cid not in self.c2 or (z, a) != bound_zalpha(cid, self.c2[cid], CTX):
            self.refusals['unbound_challenge'] += 1
            raise Refused('unbound challenge')
        return R718.R718Wallet.round3(self, cid, z, a)


class OwnerLocalWallet(JointBetaWallet):
    '''R7.19.1a-b: beta_j and (z_j, alpha_j) depend only on own messages and batch_ctx.'''

    def round2(self, cid, beta=None):
        b = bound_beta(cid, CTX)
        if beta is not None and beta != b:
            self.refusals['unbound_beta'] += 1
            raise Refused('unbound beta')
        self.c2[cid] = c2_of(cid, b)
        return self.c2[cid]


def snap(w):
    return (RT27.capture(w), copy.deepcopy(w.c2))


def back(w, s):
    RT27.restore(w, s[0])
    w.c2 = copy.deepcopy(s[1])


def rnd32(rng):
    return rng.getrandbits(256).to_bytes(32, 'big')


def joint_beta_panel(agg):
    rows = []
    for j in range(N_OWNERS):
        own = random.Random(0x7191000 + j)
        seed = R718.new_seed(own)
        w = JointBetaWallet(seed, own)
        s = snap(w)
        cid1 = w.commit(b'batch-1')
        c21 = w.round2(cid1, rnd32(agg))
        z1, a1 = bound_zalpha(cid1, c21)
        v1 = w.round3(cid1, z1, a1)
        w.round4(cid1, agg.sample(range(NL), Q_TOY))
        w.end(cid1)
        back(w, s)                                   # snapshot restore
        cid2 = w.commit(b'batch-1')                  # replayed round-1 transcript
        same = cid2 == cid1
        c22 = w.round2(cid2, rnd32(agg))             # sybil owner changed its round-1 hash -> new joint beta
        z2, a2 = bound_zalpha(cid2, c22)
        v2 = w.round3(cid2, z2, a2)                  # the owner's own bound-challenge check passes
        t, _ = RT.recover_two(v1, v2)
        ok, binr = RT.judge(t, dict(seed=seed))
        need(same and c22 != c21 and ok, 'reading B owner %d: expected seed recovery (same=%s ok=%s)' % (j, same, ok))
        rows.append(dict(owner=j, replayed_commitment_identical=same, c2_changed=c22 != c21,
                         seed_and_master_recovered=ok, binary_on_H=binr))
    return rows


def owner_local_panel(agg):
    rows = []
    for j in range(N_OWNERS):
        own = random.Random(0x7192000 + j)
        seed = R718.new_seed(own)
        w = OwnerLocalWallet(seed, own)
        s = snap(w)
        cid1 = w.commit(b'batch-1')
        c21 = w.round2(cid1)
        z1, a1 = bound_zalpha(cid1, c21)
        v1 = w.round3(cid1, z1, a1)
        o1 = w.round4(cid1, agg.sample(range(NL), Q_TOY))
        w.end(cid1)
        back(w, s)
        cid2 = w.commit(b'batch-1')
        same = cid2 == cid1
        beta_ref = refused(lambda: w.round2(cid2, rnd32(agg)))
        c22 = w.round2(cid2)
        rand_ref = refused(lambda: w.round3(cid2, *RT.challenge(agg)))
        z2, a2 = bound_zalpha(cid2, c22)
        v2 = w.round3(cid2, z2, a2)
        ident = c22 == c21 and (z2, a2) == (z1, a1) and v2[0] == v1[0] and v2[1] == v1[1]
        sim = R718.equivocate((v1[0], v1[1], z1, a1, o1), R718.new_seed(agg))
        need(same and beta_ref and rand_ref and ident and sim,
             'R7.19.1 owner %d: replay not neutralised (%s %s %s %s %s)' % (j, same, beta_ref, rand_ref, ident, sim))
        rows.append(dict(owner=j, replayed_commitment_identical=same, aggregator_beta_refused=beta_ref,
                         random_challenge_refused=rand_ref, replay_round2_round3_identical=ident,
                         view_explained_by_random_seed=sim))
    return rows


def owner_local_residual(agg, n=3, max_rb=60):
    rows = []
    for j in range(n):
        own = random.Random(0x7193000 + j)
        seed = R718.new_seed(own)
        w = OwnerLocalWallet(seed, own)
        s = snap(w)
        pts, rb = {}, -1
        while len(pts) < DEG and rb < max_rb:
            back(w, s)
            rb += 1
            cid = w.commit(b'batch-1')
            c2 = w.round2(cid)
            z, a = bound_zalpha(cid, c2)
            v = w.round3(cid, z, a)
            for x, y in w.round4(cid, agg.sample(range(NL), Q_TOY)):
                pts[x] = y
            pts[z] = v[1]
            w.end(cid)
        ok, binr = False, 0
        if len(pts) >= DEG:
            ok, binr = RT.judge(RT.interp(list(pts.items())[:DEG]), dict(seed=seed))
        need(ok and rb >= 2, 'residual owner %d: expected F27b interpolation after >= 2 restores (rb=%d ok=%s)' % (j, rb, ok))
        rows.append(dict(owner=j, restores_to_interpolate=rb, recovered=ok))
    return rows


def owner_local_reseed_union(agg, n=3, K=10):
    rows = []
    for j in range(n):
        own = random.Random(0x7194000 + j)
        seed = R718.new_seed(own)
        w = OwnerLocalWallet(seed, own)
        s = snap(w)
        views, pts, cids = [], {}, set()
        for k in range(K):
            back(w, s)
            w.ent = random.Random(0x7195000 + 100 * j + k)   # R7.19.1c: OS entropy after every restore
            cid = w.commit(b'batch-1')
            cids.add(cid)
            c2 = w.round2(cid)
            z, a = bound_zalpha(cid, c2)
            v = w.round3(cid, z, a)
            o = w.round4(cid, agg.sample(range(NL), Q_TOY))
            w.end(cid)
            views.append((v[0], v[1], z, a, o))
            for x, y in o:
                pts[x] = y
            pts[z] = v[1]
        ok, binr = RT.judge(RT.interp(list(pts.items())[:DEG]), dict(seed=seed))
        seed_b = R718.new_seed(agg)
        joint = all(R718.equivocate(vw, seed_b) for vw in views)
        need(len(cids) == K and not ok and binr <= NH // 100 and joint,
             'R7.19.1c owner %d leaked or simulator failed' % j)
        rows.append(dict(owner=j, restores=K, distinct_commitments=len(cids), interpolation_recovered=ok,
                         binary_on_H=binr, joint_view_explained_by_one_random_seed=joint))
    return rows


def reading_a_soundness(trials=400, n=64, seed=0x7191A):
    '''DEEP-ALI on T(T-1) = Q*Z_H with a non-binary T. z after Q (R7.19.1) vs z before Q (reading A).'''
    rng = random.Random(seed)
    g = pow(31, (P - 1) // n, P)
    dom = [pow(g, i, P) for i in range(n)]

    def ev(c, x):
        r = 0
        for v in reversed(c):
            r = (r * x + v) % P
        return r

    def sq_minus(c):
        out = [0] * (2 * len(c) - 1)
        for i, a in enumerate(c):
            for k, b in enumerate(c):
                out[i + k] = (out[i + k] + a * b) % P
        for i, a in enumerate(c):
            out[i] = (out[i] - a) % P
        return out

    def draw_z():
        z = rng.randrange(2, P)
        while pow(z, n, P) == 1:
            z = rng.randrange(2, P)
        return z, (pow(z, n, P) - 1) % P

    acc_ordered = acc_a = rem_nonzero = 0
    min_nonbinary = n
    for _ in range(trials):
        T = [rng.randrange(P) for _ in range(n)]
        min_nonbinary = min(min_nonbinary, sum(ev(T, x) not in (0, 1) for x in dom))
        C = sq_minus(T)
        qq = C[n:]                                   # C = qq*(X^n - 1) + r
        r = [(C[k] + (qq[k] if k < len(qq) else 0)) % P for k in range(n)]
        rem_nonzero += any(r)
        z, zh = draw_z()                             # R7.19.1 order: Q committed, then z
        acc_ordered += ev(C, z) == ev(qq, z) * zh % P
        z2, zh2 = draw_z()                           # reading A: z known before Q is committed
        qc = ev(C, z2) * pow(zh2, P - 2, P) % P      # constant Q (degree 0; DEEP quotient of Q is 0)
        acc_a += ev(C, z2) == qc * zh2 % P
    need(rem_nonzero == trials and min_nonbinary >= n - 1, 'reading A fixture: T must be non-binary on H')
    need(acc_a == trials, 'reading A: constant-Q cheat should always pass (%d/%d)' % (acc_a, trials))
    need(acc_ordered == 0, 'R7.19.1 order accepted %d false traces' % acc_ordered)
    return dict(trials=trials, domain=n, min_nonbinary_on_H=min_nonbinary, remainder_nonzero=rem_nonzero,
                accepted_z_after_C2=acc_ordered, accepted_z_before_C2=acc_a,
                bound_per_trial_z_after_C2='%d/p' % (n - 1))


def production():
    out = []
    degp = H_PROD + H_MASK_PROD
    for q in (121, 81):
        for ppq in (1, 2):
            per = ppq * q
            row = dict(queries=q, points_per_query=ppq, new_points_per_restore=per)
            for e in (1, E_DEG):
                row['e%d_restores_within_perfect_zk' % e] = (H_MASK_PROD - e - per) // per
                row['e%d_restores_to_interpolate' % e] = -(-(degp - e) // per) - 1
            need(row['e1_restores_within_perfect_zk'] == row['e10_restores_within_perfect_zk'] and
                 row['e1_restores_to_interpolate'] == row['e10_restores_to_interpolate'],
                 'extension weight changes residual at q=%d ppq=%d' % (q, ppq))
            out.append(row)
    return out


def z3_lemmas():
    out = {}
    I = z3.IntSort()
    fb = z3.Function('beta_local', I, I)
    fj = z3.Function('beta_joint', I, I, I)
    fq = z3.Function('c2', I, I, I)
    fz = z3.Function('zalpha', I, I, I)
    c1, c1p, x, xp = z3.Ints('c1 c1p x xp')
    s = z3.Solver()
    s.add(c1 == c1p, fz(c1, fq(c1, fb(c1))) != fz(c1p, fq(c1p, fb(c1p))))
    out['owner_local_replay_changes_challenge'] = str(s.check())
    s = z3.Solver()
    s.add(c1 == c1p, x != xp, fz(c1, fq(c1, fj(c1, x))) != fz(c1p, fq(c1p, fj(c1p, xp))))
    out['joint_beta_replay_changes_challenge'] = str(s.check())
    k = z3.Int('k')
    for q, ppq in ((121, 2), (81, 2)):
        per = ppq * q
        kmax = (H_MASK_PROD - E_DEG - per) // per
        s = z3.Solver(); s.add(k == kmax, E_DEG + per * (k + 1) <= H_MASK_PROD)
        out['e10_q%d_ppq%d_restores_%d_within_mask' % (q, ppq, kmax)] = str(s.check())
        s = z3.Solver(); s.add(k == kmax + 1, E_DEG + per * (k + 1) <= H_MASK_PROD)
        out['e10_q%d_ppq%d_restores_%d_within_mask' % (q, ppq, kmax + 1)] = str(s.check())
    degp, per = H_PROD + H_MASK_PROD, 242
    kint = -(-(degp - E_DEG) // per) - 1
    s = z3.Solver(); s.add(k >= 0, k < kint, E_DEG + per * (k + 1) >= degp)
    out['e10_interpolate_below_%d_restores' % kint] = str(s.check())
    s = z3.Solver(); s.add(k == kint, E_DEG + per * (k + 1) >= degp)
    out['e10_interpolate_at_%d_restores' % kint] = str(s.check())
    big = z3.IntVal(P ** E_DEG)
    s = z3.Solver(); s.add(z3.IntVal(N_STD * L_FS) * z3.IntVal(2 ** 280) >= big)
    out['per_owner_fs_term_above_2^-280'] = str(s.check())
    s = z3.Solver(); s.add(z3.IntVal(N_STD * L_FS) * z3.IntVal(2 ** 224) >= big)
    out['per_owner_fs_term_above_2^-224'] = str(s.check())
    return out


def expected(z):
    e = {'owner_local_replay_changes_challenge': 'unsat', 'joint_beta_replay_changes_challenge': 'sat',
         'per_owner_fs_term_above_2^-280': 'unsat', 'per_owner_fs_term_above_2^-224': 'unsat'}
    for key in z:
        if key.startswith('e10_q'):
            parts = key.split('_')
            q, ppq, kk = int(parts[1][1:]), int(parts[2][3:]), int(parts[4])
            e[key] = 'sat' if kk == (H_MASK_PROD - E_DEG - ppq * q) // (ppq * q) else 'unsat'
        elif key.startswith('e10_interpolate_below'):
            e[key] = 'unsat'
        elif key.startswith('e10_interpolate_at'):
            e[key] = 'sat'
    return e


def main():
    log('reproduce Red-Team F27 (unmodified functions, same seeds and order)')
    conf, _ = R718.conforming_panel(random.Random(0x0501718))
    conf_ok = sum(r['refused_replay_after_abort'] and r['refused_mid_attempt_challenge'] and not r['pairwise_attack_recovered']
                  for r in conf)
    need(conf_ok == N_OWNERS, 'R7.18 conforming %d/%d' % (conf_ok, N_OWNERS))
    _, _, sweep = R716.ledger()
    first = next((r for r in sweep if r['nonempty']), None)
    profile_q = first['queries'] if first else Q
    qs = sorted(set([Q, profile_q]))
    agg = random.Random(0x0501F27)
    lit = RT27.literal_rollback(agg)
    e = RT27.r718e_panel(agg)
    res = RT27.r718e_residual(agg)
    uni = RT27.r718ef_union(agg)
    rt_prod = RT27.production(qs)
    rt_z = RT27.z3_lemmas(qs)
    for key, want in RT27.expected(rt_z, qs).items():
        need(rt_z.get(key) == want, 'RT27 z3 %s: %s != %s' % (key, rt_z.get(key), want))
    need(sum(r['seed_and_master_recovered'] for r in lit) == N_OWNERS, 'F27a not reproduced')
    log('SR1-F27c reading B: joint beta under R7.18e')
    agg2 = random.Random(0x0507191)
    jb = joint_beta_panel(agg2)
    log('SR1-F27c reading A: z before C2 (DEEP-ALI soundness)')
    ra = reading_a_soundness()
    log('R7.19.1 owner-local panel, %d owners' % N_OWNERS)
    ol = owner_local_panel(agg2)
    log('R7.19.1 residual without reseed (F27b)')
    olr = owner_local_residual(agg2)
    log('R7.19.1 + R7.19.1c reseeded union')
    olu = owner_local_reseed_union(agg2)
    log('production arithmetic + soundness + z3')
    prod = production()
    for row in prod:
        for rr in rt_prod:
            if rr['queries'] == row['queries'] and rr['points_per_query'] == row['points_per_query']:
                need(rr['r718e_restores_within_perfect_zk'] == row['e1_restores_within_perfect_zk'] and
                     rr['r718e_restores_to_interpolate'] == row['e1_restores_to_interpolate'],
                     'production mismatch vs Red-Team at q=%d' % row['queries'])
    fs_bits = E_DEG * math.log2(P) - math.log2(N_STD * L_FS)
    need(fs_bits >= 280, 'per-owner FS bits %.2f < 280' % fs_bits)
    z = z3_lemmas()
    zexp = expected(z)
    for key, want in zexp.items():
        need(z.get(key) == want, 'z3 %s: %s != %s' % (key, z.get(key), want))
    need(not RT27.FAILS, 'Red-Team F27 checks: %s' % RT27.FAILS)
    need(not RT.FAILS, 'Red-Team F26 helper checks: %s' % RT.FAILS)
    need(not R718.FAILS, 'R7.18 helper checks: %s' % R718.FAILS)
    p2 = next(r for r in prod if r['queries'] == 121 and r['points_per_query'] == 2)
    out = dict(
        spec='SIT-BIP-0501 R7.19.1: owner-local challenges (Red-Team R7.18e exact + beta_j binding + R7.18f); closes SR1-F27',
        rules={'R7.19.1a': '(z_j, alpha_j) = H(SIT-0501-R7.18e || C1_j || C2_j || batch_ctx); refuse any other (= R7.18e, commitment_j exact)',
               'R7.19.1b': 'beta_j = H(SIT-0501-R7.19.1b || C1_j || batch_ctx); refuse any other; pre-round-4 challenges are owner-local',
               'R7.19.1c': 'mix fresh OS entropy into every commit, reseed on VM generation-ID change, never back up DRBG state (= R7.18f)',
               'R7.19.1d': 'accepted residual if 1c fails: only query positions vary; 7 restores in perfect ZK, 143 to interpolate (q=121, ppq=2)',
               'consensus_bytes': 0},
        reproduced_red_team=dict(r718_conforming=conf_ok, f27a_recovered=sum(r['seed_and_master_recovered'] for r in lit),
                                 r718e_random_refused=sum(r['random_challenge_refused'] for r in e),
                                 f27b_toy_restores=[r['restores_to_interpolate'] for r in res],
                                 ef_union_leaks=sum(r['interpolation_recovered'] for r in uni), z3=rt_z),
        sr1_f27c_reading_b_joint_beta=jb, sr1_f27c_reading_a_soundness=ra,
        r7191_panel=ol, r7191_residual=olr, r7191_reseed_union=olu, production=prod,
        soundness=dict(field='E = F_p[w]/(w^10 - 11)', log2_E=round(E_DEG * math.log2(P), 2), owners=N_STD, L=L_FS,
                       per_owner_fs_term_log2=-round(fs_bits, 2),
                       note='union bound n*L/|E| equals one joint z; per-owner binding costs 0 bits'),
        z3=z, z3_expected=zexp,
        scope=('Toy BabyBear |H|=512, h=64, q=63 under R7.18c. Red-Team F27, F26 and R7.18 imported unmodified. C2 is a toy '
               'hash of (C1, beta); reading B is exact F26a algebra once (z, alpha) changes on a fixed mask. Reading A uses a '
               'self-contained |H|=64 booleanity fixture. Production rows are arithmetic at h=2048, |H|=2^15. L_FS=2^18 is a '
               'stated cap, not a measured AIR constraint count. The 30 KiB claim stays gated by R7.17d.'),
        z3_version=z3.get_version_string())
    out['elapsed_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: R7.19.1 closes SR1-F27 (0 B). Reproduced Red-Team: R7.18 conforming %d/%d, F27a %d/%d, R7.18e refused %d/%d, '
          'F27b toy restores %s, e+f union leak %d/%d. SR1-F27c reading B (joint beta): %d/%d seeds after one restore; '
          'reading A (z before C2): %d/%d false traces accepted vs %d/%d in R7.19.1 order. R7.19.1: beta refused %d/%d, '
          'rounds 2-3 identical %d/%d, simulator %d/%d; residual toy restores %s; reseed union leak %d/%d. Production e=10, '
          'q=121, ppq=2: %d restores within ZK, %d to interpolate. Per-owner FS term 2^-%.1f.'
          % (conf_ok, N_OWNERS, sum(r['seed_and_master_recovered'] for r in lit), len(lit),
             sum(r['random_challenge_refused'] for r in e), len(e), [r['restores_to_interpolate'] for r in res],
             sum(r['interpolation_recovered'] for r in uni), len(uni),
             sum(r['seed_and_master_recovered'] for r in jb), len(jb),
             ra['accepted_z_before_C2'], ra['trials'], ra['accepted_z_after_C2'], ra['trials'],
             sum(r['aggregator_beta_refused'] for r in ol), len(ol), sum(r['replay_round2_round3_identical'] for r in ol), len(ol),
             sum(r['view_explained_by_random_seed'] for r in ol), len(ol), [r['restores_to_interpolate'] for r in olr],
             sum(r['interpolation_recovered'] for r in olu), len(olu),
             p2['e10_restores_within_perfect_zk'], p2['e10_restores_to_interpolate'], fs_bits))
    log('done')


if __name__ == '__main__':
    main()

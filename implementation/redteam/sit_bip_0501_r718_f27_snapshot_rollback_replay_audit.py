#!/usr/bin/env python3
'''Red-Team SR1-F27: R7.18's state-loss hedge fails when a wallet is restored from a snapshot.

Target. SIT-BIP-0501 R7.18 (Turn 1488). R7.18d: (r_j, M_j) = PRF(seed, 32 fresh owner-RNG bytes ||
round-1 transcript), 'so a wallet that loses its state cannot regenerate a commitment it has already
answered'. R7.18a/b keep the refusal in an owner-side registry.

F27a Snapshot rollback replay. A VM snapshot, app-state backup or phone restore taken after the seed is
     loaded and before the commit restores both the userspace DRBG state and an empty registry.
     If the aggregator replays the same round-1 transcript, the wallet emits the same fresh bytes, the same
     (r_j, M_j) and the same commitment, with no record of having answered it. The aggregator then
     asks a second challenge and F26a returns the seed exactly. This is the classic reset attack on
     interactive ZK (Canetti-Goldreich-Goldwasser-Micali 2000) combined with the VM reset RNG failure
     (Ristenpart-Yilek 2010). Directive 0 forbids stale-backup footguns.
F27b Residual under the fix. With per-owner bound DEEP challenges, a replayed commitment returns
     byte-identical round-3 data, but FRI query positions are batch-global, so each further restore can
     still open ppq*q new points of the same T'_j.

Fix R7.18e (wallet rule, 0 consensus bytes): owner j's DEEP challenge is
     (z_j, alpha_j) = H('SIT-0501-R7.18e' || commitment_j || batch_ctx), computed by the owner. Any other
     (z, alpha) is refused. A replayed commitment then gets identical answers, so F26a is impossible.
     Batch FRI combination coefficients are still drawn from the joint transcript.
Fix R7.18f (wallet rule): before every commit, mix fresh OS entropy (getrandom, reseeded on VM
     generation-ID change) into the PRF input, and never persist DRBG state in backups or snapshots.
'''
import copy
import hashlib
import importlib.util
import json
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
    sys.stderr.write('[rt-sr1f27 %6.2fs] %s' % (time.time() - T0, msg) + chr(10))


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import R7.18 (unmodified; it loads Red-Team F26 and R7.16)')
R718 = load('sit_r718_for_rt_f27', os.path.join(ROOT, 'specs', 'drafts',
                                                 'sit_bip_0501_r7_18_one_commitment_one_challenge.py'))
RT = R718.RT
R716 = R718.R716
need(not R718.FAILS, 'R7.18 import checks: %s' % R718.FAILS)
P, NH, HM, DEG, NL, Q, XS = RT.P, RT.NH, RT.HM, RT.DEG, RT.NL, RT.Q, RT.XS
Q_TOY = R718.Q_TOY
N_OWNERS = R718.N_OWNERS
H_MASK_PROD = RT.H_MASK_PROD
H_PROD = RT.H_PROD
Refused = R718.Refused
CTX = b'SIT-0501-batch-ctx'


def refused(fn):
    try:
        fn()
    except Refused:
        return True
    return False


def capture(w):
    return (w.ent, w.ent.getstate(), copy.deepcopy(w.reg), copy.deepcopy(w.refusals))


def restore(w, snap):
    ent, state, reg, ref = snap
    ent.setstate(state)
    w.ent = ent
    w.reg = copy.deepcopy(reg)
    w.refusals = copy.deepcopy(ref)


def bound_challenge(cid, ctx=CTX):
    k = hashlib.sha256(b'SIT-0501-R7.18e' + cid.encode() + ctx).digest()
    return RT.challenge(random.Random(int.from_bytes(k, 'big')))


class R718eWallet(R718.R718Wallet):
    '''R7.18a-d plus R7.18e: the DEEP challenge is a function of the owner commitment.'''

    def __init__(self, seed, ent, ctx=CTX):
        R718.R718Wallet.__init__(self, seed, ent)
        self.ctx = ctx
        self.refusals['unbound_challenge'] = 0

    def bound(self, cid):
        return bound_challenge(cid, self.ctx)

    def round3(self, cid, z, a):
        if (z, a) != self.bound(cid):
            self.refusals['unbound_challenge'] = self.refusals.get('unbound_challenge', 0) + 1
            raise Refused('unbound challenge')
        return R718.R718Wallet.round3(self, cid, z, a)


def literal_rollback(agg):
    rows = []
    for j in range(N_OWNERS):
        own = random.Random(0xF270000 + j)
        seed = R718.new_seed(own)
        w = R718.R718Wallet(seed, own)
        snap = capture(w)                                   # snapshot after seed load, before commit
        cid1 = w.commit(b'batch-1')
        z1, a1 = RT.challenge(agg)
        v1 = w.round3(cid1, z1, a1)
        w.round4(cid1, agg.sample(range(NL), Q_TOY))
        w.end(cid1)                                         # faked drop-out
        z2, a2 = RT.challenge(agg)
        no_rb_refused = refused(lambda: w.round3(cid1, z2, a2))   # R7.18 works without rollback
        restore(w, snap)                                    # wallet restored from snapshot
        cid2 = w.commit(b'batch-1')                         # aggregator replays round-1 transcript
        same = cid2 == cid1
        v2 = w.round3(cid2, z2, a2)
        t, _ = RT.recover_two(v1, v2)
        ok, binr = RT.judge(t, dict(seed=seed))
        restore(w, snap)                                    # control A: transcript changed
        cid3 = w.commit(b'batch-1-rebuild')
        za, aa = RT.challenge(agg)
        okA, binA = RT.judge(RT.recover_two(v1, w.round3(cid3, za, aa))[0], dict(seed=seed))
        restore(w, snap)                                    # control B: R7.18f OS reseed after restore
        w.ent = random.Random(0xF27B000 + j)
        cid4 = w.commit(b'batch-1')
        zb, ab = RT.challenge(agg)
        okB, binB = RT.judge(RT.recover_two(v1, w.round3(cid4, zb, ab))[0], dict(seed=seed))
        need(no_rb_refused, 'owner %d: R7.18 refusal without rollback did not fire' % j)
        need(same and ok, 'owner %d: literal rollback replay did not recover seed (same=%s)' % (j, same))
        need(not okA and binA <= NH // 100, 'owner %d: changed-transcript control leaked' % j)
        need(not okB and binB <= NH // 100 and cid4 != cid1, 'owner %d: reseed control leaked' % j)
        rows.append(dict(owner=j, refused_without_rollback=no_rb_refused, replayed_commitment_identical=same,
                         seed_and_master_recovered=ok, binary_on_H=binr,
                         changed_transcript_recovered=okA, reseeded_recovered=okB))
    return rows


def r718e_panel(agg):
    rows = []
    for j in range(N_OWNERS):
        own = random.Random(0xF27E000 + j)
        seed = R718.new_seed(own)
        w = R718eWallet(seed, own)
        snap = capture(w)
        cid1 = w.commit(b'batch-1')
        z1, a1 = bound_challenge(cid1)                      # aggregator recomputes publicly
        v1 = w.round3(cid1, z1, a1)
        o1 = w.round4(cid1, agg.sample(range(NL), Q_TOY))
        w.end(cid1)
        restore(w, snap)
        cid2 = w.commit(b'batch-1')
        same = cid2 == cid1
        z2, a2 = RT.challenge(agg)
        unbound = refused(lambda: w.round3(cid2, z2, a2))
        zb, ab = bound_challenge(cid2)
        v2 = w.round3(cid2, zb, ab)
        identical = v2[0] == v1[0] and v2[1] == v1[1]
        sim = R718.equivocate((v1[0], v1[1], z1, a1, o1), R718.new_seed(agg))
        need(same and unbound and identical, 'R7.18e owner %d: replay not neutralised (%s %s %s)' % (j, same, unbound, identical))
        need(sim, 'R7.18e owner %d: simulator failed' % j)
        rows.append(dict(owner=j, replayed_commitment_identical=same, random_challenge_refused=unbound,
                         replay_round3_bytes_identical=identical, view_explained_by_random_seed=sim))
    return rows


def r718e_residual(agg, n=3, max_rb=60):
    rows = []
    for j in range(n):
        own = random.Random(0xF27C000 + j)
        seed = R718.new_seed(own)
        w = R718eWallet(seed, own)
        snap = capture(w)
        pts, rb, v0, ident = {}, -1, None, True
        while len(pts) < DEG and rb < max_rb:
            restore(w, snap)
            rb += 1
            cid = w.commit(b'batch-1')
            z, a = bound_challenge(cid)
            v = w.round3(cid, z, a)
            if v0 is None:
                v0 = v
            ident = ident and v[1] == v0[1] and v[0] == v0[0]
            for x, y in w.round4(cid, agg.sample(range(NL), Q_TOY)):   # batch-global positions vary
                pts[x] = y
            pts[z] = v[1]
            w.end(cid)
        uniq = list(pts.items())[:DEG]
        ok, binr = (False, 0)
        if len(uniq) == DEG:
            ok, binr = RT.judge(RT.interp(uniq), dict(seed=seed))
        need(ident, 'residual owner %d: bound round-3 bytes changed across restores' % j)
        need(ok and 2 <= rb <= max_rb, 'residual owner %d: expected interpolation after >=2 restores (rb=%d ok=%s)' % (j, rb, ok))
        rows.append(dict(owner=j, restores_to_interpolate=rb, points=len(pts), recovered=ok,
                         round3_identical_all_restores=ident))
    return rows


def r718ef_union(agg, n=3, K=10):
    rows = []
    for j in range(n):
        own = random.Random(0xF27D000 + j)
        seed = R718.new_seed(own)
        w = R718eWallet(seed, own)
        snap = capture(w)
        views, pts, cids = [], {}, set()
        for k in range(K):
            restore(w, snap)
            w.ent = random.Random(0xF27F000 + 100 * j + k)  # R7.18f: OS entropy after every restore
            cid = w.commit(b'batch-1')
            cids.add(cid)
            z, a = bound_challenge(cid)
            v = w.round3(cid, z, a)
            o = w.round4(cid, agg.sample(range(NL), Q_TOY))
            w.end(cid)
            views.append((v[0], v[1], z, a, o))
            for x, y in o:
                pts[x] = y
            pts[z] = v[1]
        uniq = list(pts.items())[:DEG]
        ok, binr = RT.judge(RT.interp(uniq), dict(seed=seed))
        seed_b = R718.new_seed(agg)
        joint = all(R718.equivocate(vw, seed_b) for vw in views)
        need(len(cids) == K, 'R7.18f owner %d: reseed repeated a commitment' % j)
        need(not ok and binr <= NH // 100 and joint, 'R7.18e+f owner %d leaked or simulator failed' % j)
        rows.append(dict(owner=j, restores=K, distinct_commitments=len(cids), interpolation_recovered=ok,
                         binary_on_H=binr, joint_view_explained_by_one_random_seed=joint))
    return rows


def production(qs):
    out = []
    degp = H_PROD + H_MASK_PROD
    for q in qs:
        for ppq in (1, 2):
            per = ppq * q
            kmax = (H_MASK_PROD - 1 - per) // per
            kint = -(-(degp - 1) // per) - 1
            out.append(dict(queries=q, points_per_query=ppq, first_answer_points=per + 1,
                            new_points_per_restore=per, literal_r718_restores_to_exact_seed=1,
                            r718e_restores_within_perfect_zk=kmax, r718e_restores_to_interpolate=kint))
    return out


def z3_lemmas(qs):
    out = {}
    k = z3.Int('k')
    for q in qs:
        for ppq in (1, 2):
            per = ppq * q
            kmax = (H_MASK_PROD - 1 - per) // per
            s = z3.Solver(); s.add(k == kmax, 1 + per * (k + 1) <= H_MASK_PROD)
            out['r718e_q%d_ppq%d_restores_%d_within_mask' % (q, ppq, kmax)] = str(s.check())
            s = z3.Solver(); s.add(k == kmax + 1, 1 + per * (k + 1) <= H_MASK_PROD)
            out['r718e_q%d_ppq%d_restores_%d_within_mask' % (q, ppq, kmax + 1)] = str(s.check())
    degp, per = H_PROD + H_MASK_PROD, 2 * Q
    kint = -(-(degp - 1) // per) - 1
    s = z3.Solver(); s.add(k >= 0, k < kint, 1 + per * (k + 1) >= degp)
    out['r718e_interpolate_below_%d_restores' % kint] = str(s.check())
    s = z3.Solver(); s.add(k == kint, 1 + per * (k + 1) >= degp)
    out['r718e_interpolate_at_%d_restores' % kint] = str(s.check())
    c1, c2, h1, h2 = z3.Ints('c1 c2 h1 h2')
    answered = z3.Bool('answered_after_restore')
    accept2 = z3.Bool('accept_second')
    s = z3.Solver()
    s.add(c1 == c2, h1 != h2, answered == False, accept2 == z3.Not(answered), accept2)
    out['literal_r718_restored_registry_accepts_second_challenge'] = str(s.check())
    f = z3.Function('bind', z3.IntSort(), z3.IntSort())
    s = z3.Solver(); s.add(c1 == c2, h1 == f(c1), h2 == f(c2), h1 != h2)
    out['r718e_same_commitment_distinct_challenge'] = str(s.check())
    return out


def expected(z, qs):
    e = {}
    for key in z:
        if key.startswith('r718e_q'):
            parts = key.split('_')
            q, ppq, kk = int(parts[1][1:]), int(parts[2][3:]), int(parts[4])
            e[key] = 'sat' if kk == (H_MASK_PROD - 1 - ppq * q) // (ppq * q) else 'unsat'
        elif key.startswith('r718e_interpolate_below'):
            e[key] = 'unsat'
        elif key.startswith('r718e_interpolate_at'):
            e[key] = 'sat'
    e['literal_r718_restored_registry_accepts_second_challenge'] = 'sat'
    e['r718e_same_commitment_distinct_challenge'] = 'unsat'
    return e


def main():
    log('reproduce R7.18 conforming panel (no rollback)')
    conf, _ = R718.conforming_panel(random.Random(0x0501718))
    need(not R718.FAILS, 'R7.18 conforming panel: %s' % R718.FAILS)
    conf_ok = sum(r['refused_replay_after_abort'] and r['refused_mid_attempt_challenge'] and not r['pairwise_attack_recovered']
                  for r in conf)
    need(conf_ok == N_OWNERS, 'R7.18 conforming closure %d/%d' % (conf_ok, N_OWNERS))
    _, _, sweep = R716.ledger()
    first = next((r for r in sweep if r['nonempty']), None)
    profile_q = first['queries'] if first else Q
    qs = sorted(set([Q, profile_q]))
    agg = random.Random(0x0501F27)
    log('F27a literal R7.18 snapshot rollback, %d owners' % N_OWNERS)
    lit = literal_rollback(agg)
    log('R7.18e bound-challenge panel, %d owners' % N_OWNERS)
    e = r718e_panel(agg)
    log('F27b residual under R7.18e (global query positions)')
    res = r718e_residual(agg)
    log('R7.18e+f reseeded union (10 restores x 3 owners)')
    uni = r718ef_union(agg)
    log('production arithmetic + z3')
    prod = production(qs)
    z = z3_lemmas(qs)
    zexp = expected(z, qs)
    for key, want in zexp.items():
        need(z.get(key) == want, 'z3 %s: %s != %s' % (key, z.get(key), want))
    need(not RT.FAILS, 'Red-Team F26 helper checks: %s' % RT.FAILS)
    need(not R718.FAILS, 'R7.18 helper checks: %s' % R718.FAILS)
    p = next(r for r in prod if r['queries'] == Q and r['points_per_query'] == 2)
    pp = next(r for r in prod if r['queries'] == profile_q and r['points_per_query'] == 2)
    out = dict(
        target='SIT-BIP-0501 R7.18a-d (Turn 1488), state-loss hedge R7.18d under snapshot restore',
        finding_ids=['SR1-F27a snapshot rollback replay (exact seed)', 'SR1-F27b residual global-query budget'],
        closes='SR1-F26 under uninterrupted wallet operation (R7.18 conforming panel reproduced)',
        r718_conforming_closed=conf_ok, f27a=lit, r718e=e, f27b_residual=res, r718ef_union=uni,
        production=prod, profile_queries=profile_q, z3=z, z3_expected=zexp,
        fix={'R7.18e': 'owner DEEP challenge (z_j, alpha_j) = H(SIT-0501-R7.18e || commitment_j || batch_ctx); refuse any other',
             'R7.18f': 'mix fresh OS entropy (getrandom, VM-generation-ID reseed) into every commit; never persist DRBG state in backups',
             'consensus_bytes': 0},
        scope=('Toy BabyBear |H|=512, h=64, q=63 under R7.18c; R7.18, F26 audit and R7.16 imported unmodified. Snapshot is '
               'modelled as restoring the userspace DRBG state plus the answer registry. F27a is exact algebra (F26a) at any size. '
               'Production restore budgets are arithmetic on h=2048, |H|=2^15. Per-owner DEEP soundness under batch FRI must be '
               'confirmed by the Architect; the 30 KiB claim stays gated by R7.17d.'),
        z3_version=z3.get_version_string())
    out['elapsed_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: VETO on SIT-BIP-0501 R7.18. SR1-F26 closed without rollback (%d/%d conforming). SR1-F27a: one snapshot '
          'restore + replayed transcript recovers %d/%d seeds+master (identical commitment %d/%d); controls changed transcript '
          '%d/%d, OS reseed %d/%d. R7.18e: random challenge refused %d/%d, replay bytes identical %d/%d. F27b residual toy '
          'restores to interpolate %s; production q=%d ppq=2: %d restores within ZK, %d to interpolate (q=%d: %d / %d). '
          'R7.18e+f union leak %d/%d. Z3 %s'
          % (conf_ok, N_OWNERS, sum(r['seed_and_master_recovered'] for r in lit), len(lit),
             sum(r['replayed_commitment_identical'] for r in lit), len(lit),
             sum(r['changed_transcript_recovered'] for r in lit), len(lit), sum(r['reseeded_recovered'] for r in lit), len(lit),
             sum(r['random_challenge_refused'] for r in e), len(e), sum(r['replay_round3_bytes_identical'] for r in e), len(e),
             [r['restores_to_interpolate'] for r in res], Q, p['r718e_restores_within_perfect_zk'],
             p['r718e_restores_to_interpolate'], profile_q, pp['r718e_restores_within_perfect_zk'],
             pp['r718e_restores_to_interpolate'], sum(r['interpolation_recovered'] for r in uni), len(uni), z))
    log('done')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''Red-Team SR1-F27c: R7.18e's batch_ctx is aggregator-malleable after a snapshot restore.

Target. Red-Team's own R7.18e fix (Turn 1496): owner j's DEEP challenge is
    (z_j, alpha_j) = H('SIT-0501-R7.18e' || commitment_j || batch_ctx).
R7.18e does not say what batch_ctx is or when the owner learns it.

F27c Late-context malleability. If batch_ctx includes anything delivered after round 1 (for
     example the co-owners' commitments, the natural joint-transcript choice), a snapshot restore
     plus a replayed round-1 transcript reproduces commitment_j, and the aggregator swaps one sybil
     co-owner commitment. The new batch_ctx yields a second challenge that the owner itself accepts as
     bound, so F26a returns the seed exactly. Needs only that R7.18f (OS reseed) fails once, e.g. a VM
     clone on a hypervisor without a generation ID.

Fix R7.18g (wallet rule, 0 consensus bytes): batch_ctx := the exact round-1 transcript the commit PRF
     absorbed. The owner computes the challenge itself and ignores any supplied context. Data arriving
     after commit (co-owner commitments) may enter only the batch FRI combination coefficients.
     A changed transcript changes the commitment (R7.18d), so no second challenge exists for any commitment.
Option R7.18h (wallet rule, 0 consensus bytes): owner query positions = H('SIT-0501-R7.18h' ||
     commitment_j || transcript). Replays then open identical positions, so F27b leaks 0 new points
     per restore. This only fits proofs whose queries are not shared across the batch (solo recovery).
     Batch FRI needs common positions, so batches keep the F27b restore budget and must disclose it.
'''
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
    sys.stderr.write('[rt-sr1f27c %6.2fs] %s' % (time.time() - T0, msg) + chr(10))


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
F27 = load('sit_rt_f27_for_f27c', os.path.join(HERE, 'sit_bip_0501_r718_f27_snapshot_rollback_replay_audit.py'))
need(not F27.FAILS, 'F27 import checks: %s' % F27.FAILS)
R718 = F27.R718
RT = F27.RT
R716 = F27.R716
NL, Q, DEG, NH, HM = RT.NL, RT.Q, RT.DEG, RT.NH, RT.HM
Q_TOY = F27.Q_TOY
N_OWNERS = F27.N_OWNERS
H_MASK_PROD = F27.H_MASK_PROD
H_PROD = F27.H_PROD
Refused = R718.Refused
refused = F27.refused
TR = b'batch-1'


def ctx_with(tr, co):
    return tr + b'|co-owner-commitments|' + co


def bump(w, key):
    w.refusals[key] = w.refusals.get(key, 0) + 1


class LateCtxWallet(R718.R718Wallet):
    '''Literal R7.18e: batch_ctx arrives together with the round-3 challenge.'''

    def round3_ctx(self, cid, z, a, ctx):
        if (z, a) != F27.bound_challenge(cid, ctx):
            bump(self, 'unbound_challenge')
            raise Refused('unbound challenge')
        return R718.R718Wallet.round3(self, cid, z, a)


class R718gWallet(R718.R718Wallet):
    '''R7.18a-d + R7.18g (ctx = commit transcript) + optional R7.18h (owner-bound positions).'''

    def commit(self, transcript):
        cid = R718.R718Wallet.commit(self, transcript)
        self.reg[cid]['tr'] = bytes(transcript)
        return cid

    def bound(self, cid):
        return F27.bound_challenge(cid, b'R7.18g|' + self.reg[cid]['tr'])

    def round3_ctx(self, cid, z, a, ctx=None):
        if (z, a) != self.bound(cid):            # supplied ctx is ignored by rule
            bump(self, 'unbound_challenge')
            raise Refused('unbound challenge')
        return R718.R718Wallet.round3(self, cid, z, a)

    def positions(self, cid, q):
        k = hashlib.sha256(b'SIT-0501-R7.18h' + cid.encode() + self.reg[cid]['tr']).digest()
        return random.Random(int.from_bytes(k, 'big')).sample(range(NL), q)

    def round4_bound(self, cid, positions):
        if list(positions) != self.positions(cid, len(positions)):
            bump(self, 'unbound_positions')
            raise Refused('unbound positions')
        return R718.R718Wallet.round4(self, cid, positions)


def agg_bound_g(cid, tr):
    return F27.bound_challenge(cid, b'R7.18g|' + tr)


def f27c_panel(agg):
    rows = []
    for j in range(N_OWNERS):
        own = random.Random(0xF27C100 + j)
        seed = R718.new_seed(own)
        w = LateCtxWallet(seed, own)
        snap = F27.capture(w)                               # snapshot after seed load, before commit
        cid1 = w.commit(TR)
        ctx1 = ctx_with(TR, b'honest-%d' % j)
        z1, a1 = F27.bound_challenge(cid1, ctx1)
        v1 = w.round3_ctx(cid1, z1, a1, ctx1)
        w.round4(cid1, agg.sample(range(NL), Q_TOY))
        w.end(cid1)
        F27.restore(w, snap)                                # R7.18f failed once (no VM generation ID)
        cid2 = w.commit(TR)                                 # replayed round-1 transcript
        same = cid2 == cid1
        ctx2 = ctx_with(TR, b'sybil-%d' % j)                # aggregator swaps one co-owner commitment
        zr, ar = RT.challenge(agg)
        unbound = refused(lambda: w.round3_ctx(cid2, zr, ar, ctx2))
        z2, a2 = F27.bound_challenge(cid2, ctx2)
        v2 = w.round3_ctx(cid2, z2, a2, ctx2)
        t, _ = RT.recover_two(v1, v2)
        ok, binr = RT.judge(t, dict(seed=seed))
        need(same and unbound and ok, 'F27c owner %d: late-ctx attack failed (same=%s unbound=%s ok=%s)'
             % (j, same, unbound, ok))
        rows.append(dict(owner=j, replayed_commitment_identical=same, random_challenge_refused=unbound,
                         ctx_swap_challenge_accepted=True, seed_and_master_recovered=ok, binary_on_H=binr))
    return rows


def r718g_panel(agg):
    rows = []
    for j in range(N_OWNERS):
        own = random.Random(0xF27C200 + j)
        seed = R718.new_seed(own)
        w = R718gWallet(seed, own)
        snap = F27.capture(w)
        cid1 = w.commit(TR)
        z1, a1 = agg_bound_g(cid1, TR)
        v1 = w.round3_ctx(cid1, z1, a1, ctx_with(TR, b'honest-%d' % j))
        o1 = w.round4_bound(cid1, w.positions(cid1, Q_TOY))
        w.end(cid1)
        F27.restore(w, snap)
        cid2 = w.commit(TR)
        same = cid2 == cid1
        ctx2 = ctx_with(TR, b'sybil-%d' % j)
        z2, a2 = F27.bound_challenge(cid2, ctx2)            # the F27c challenge
        swap_refused = refused(lambda: w.round3_ctx(cid2, z2, a2, ctx2))
        zb, ab = agg_bound_g(cid2, TR)
        v2 = w.round3_ctx(cid2, zb, ab)
        identical = v2[0] == v1[0] and v2[1] == v1[1]
        pos_refused = refused(lambda: w.round4_bound(cid2, agg.sample(range(NL), Q_TOY)))
        o2 = w.round4_bound(cid2, w.positions(cid2, Q_TOY))
        same_open = o2 == o1
        w.end(cid2)
        F27.restore(w, snap)                                # control: aggregator changes transcript
        tr3 = TR + b'-rebuild'
        cid3 = w.commit(tr3)
        zc, ac = agg_bound_g(cid3, tr3)
        v3 = w.round3_ctx(cid3, zc, ac)
        okc, binc = RT.judge(RT.recover_two(v1, v3)[0], dict(seed=seed))
        w.end(cid3)
        sim = R718.equivocate((v1[0], v1[1], z1, a1, o1), R718.new_seed(agg))
        need(same and swap_refused and identical and pos_refused and same_open,
             'R7.18g owner %d: replay not neutralised (%s %s %s %s %s)'
             % (j, same, swap_refused, identical, pos_refused, same_open))
        need(cid3 != cid1 and not okc and binc <= NH // 100, 'R7.18g owner %d: changed-transcript control leaked' % j)
        need(sim, 'R7.18g owner %d: simulator failed' % j)
        rows.append(dict(owner=j, replayed_commitment_identical=same, ctx_swap_refused=swap_refused,
                         replay_round3_bytes_identical=identical, aggregator_positions_refused=pos_refused,
                         replay_openings_identical=same_open, changed_transcript_recovered=okc,
                         view_explained_by_random_seed=sim))
    return rows


def residual(agg, bound_positions, n=3, max_rb=40):
    rows = []
    for j in range(n):
        own = random.Random(0xF27C300 + 16 * int(bound_positions) + j)
        seed = R718.new_seed(own)
        w = R718gWallet(seed, own)
        snap = F27.capture(w)
        pts, views, rb = {}, [], -1
        while len(pts) < DEG and rb < max_rb:
            F27.restore(w, snap)
            rb += 1
            cid = w.commit(TR)
            z, a = w.bound(cid)
            v = w.round3_ctx(cid, z, a)
            if bound_positions:
                o = w.round4_bound(cid, w.positions(cid, Q_TOY))
            else:
                o = w.round4(cid, agg.sample(range(NL), Q_TOY))   # batch-global positions
            w.end(cid)
            views.append((v[0], v[1], z, a, o))
            for x, y in o:
                pts[x] = y
            pts[z] = v[1]
        ok, binr = False, 0
        if len(pts) >= DEG:
            ok, binr = RT.judge(RT.interp(list(pts.items())[:DEG]), dict(seed=seed))
        if bound_positions:
            ident = all(vw[0] == views[0][0] and vw[1] == views[0][1] and vw[4] == views[0][4] for vw in views)
            sim = R718.equivocate(views[0], R718.new_seed(agg))
            need(not ok and rb == max_rb and len(pts) <= Q_TOY + 1 and ident and sim,
                 'R7.18h owner %d: restores leaked (rb=%d pts=%d ok=%s ident=%s sim=%s)'
                 % (j, rb, len(pts), ok, ident, sim))
            rows.append(dict(owner=j, positions='owner-bound R7.18h', restores=rb, points=len(pts),
                             recovered=ok, views_identical=ident, view_explained_by_random_seed=sim))
        else:
            need(ok and 2 <= rb <= max_rb, 'global-position owner %d: expected interpolation (rb=%d ok=%s)' % (j, rb, ok))
            rows.append(dict(owner=j, positions='batch-global', restores_to_interpolate=rb, points=len(pts),
                             recovered=ok))
    return rows


def production(qs):
    out = []
    degp = H_PROD + H_MASK_PROD
    for q in qs:
        for ppq in (1, 2):
            per = ppq * q
            out.append(dict(queries=q, points_per_query=ppq,
                            batch_global_restores_within_zk=(H_MASK_PROD - 1 - per) // per,
                            batch_global_restores_to_interpolate=-(-(degp - 1) // per) - 1,
                            r718h_points_after_any_restores=per + 1,
                            r718h_within_mask_for_all_restores=per + 1 <= H_MASK_PROD))
            need(per + 1 <= H_MASK_PROD, 'R7.18h over mask at q=%d ppq=%d' % (q, ppq))
    return out


def z3_lemmas(qs):
    out = {}
    I = z3.IntSort()
    bind = z3.Function('bind', I, I, I)
    com = z3.Function('commit', I, I, I)
    pos = z3.Function('pos', I, I, I)
    c1, c2, x1, x2, h1, h2, t1, t2, s1, s2, p1, p2, k, rev = z3.Ints('c1 c2 x1 x2 h1 h2 t1 t2 s1 s2 p1 p2 k rev')
    s = z3.Solver()
    s.add(c1 == c2, x1 != x2, h1 == bind(c1, x1), h2 == bind(c2, x2), h1 != h2)
    out['f27c_late_ctx_same_commitment_distinct_challenge'] = str(s.check())
    s = z3.Solver()
    s.add(c1 == com(s1, t1), c2 == com(s2, t2), s1 == s2, t1 == t2, h1 == bind(c1, t1), h2 == bind(c2, t2), h1 != h2)
    out['r718g_replay_distinct_challenge'] = str(s.check())
    s = z3.Solver()
    s.add(c1 == c2, t1 == t2, p1 == pos(c1, t1), p2 == pos(c2, t2), p1 != p2)
    out['r718h_replay_new_positions'] = str(s.check())
    for q in qs:
        per = 2 * q
        s = z3.Solver()
        s.add(k >= 0, rev == 1 + per + 0 * k, rev > H_MASK_PROD)
        out['r718h_q%d_ppq2_any_restores_exceed_mask' % q] = str(s.check())
        kmax = (H_MASK_PROD - 1 - per) // per
        s = z3.Solver()
        s.add(k == kmax + 1, 1 + per * (k + 1) > H_MASK_PROD)
        out['batch_global_q%d_ppq2_exceeds_mask_at_%d_restores' % (q, kmax + 1)] = str(s.check())
    return out


def expected(z):
    e = {}
    for key in z:
        if key.startswith('f27c_') or key.startswith('batch_global_'):
            e[key] = 'sat'
        else:
            e[key] = 'unsat'
    return e


def main():
    _, _, sweep = R716.ledger()
    first = next((r for r in sweep if r['nonempty']), None)
    profile_q = first['queries'] if first else Q
    qs = sorted(set([Q, profile_q]))
    agg = random.Random(0x0501F27C)
    log('F27c literal R7.18e with late batch_ctx, %d owners' % N_OWNERS)
    att = f27c_panel(agg)
    log('R7.18g ctx = commit transcript, %d owners' % N_OWNERS)
    g = r718g_panel(agg)
    log('residual: batch-global positions under R7.18g')
    res_g = residual(agg, False, max_rb=60)
    log('residual: owner-bound positions R7.18h (40 restores x 3 owners)')
    res_h = residual(agg, True, max_rb=40)
    log('production arithmetic + z3')
    prod = production(qs)
    z = z3_lemmas(qs)
    zexp = expected(z)
    for key, want in zexp.items():
        need(z.get(key) == want, 'z3 %s: %s != %s' % (key, z.get(key), want))
    need(not F27.FAILS, 'F27 helper checks: %s' % F27.FAILS)
    need(not R718.FAILS, 'R7.18 helper checks: %s' % R718.FAILS)
    p = next(r for r in prod if r['queries'] == Q and r['points_per_query'] == 2)
    out = dict(
        target='Red-Team R7.18e (Turn 1496) as written: batch_ctx unspecified',
        finding_ids=['SR1-F27c late batch_ctx malleability (exact seed after one restore)'],
        f27c=att, r718g=g, residual_batch_global=res_g, residual_owner_bound=res_h,
        production=prod, profile_queries=profile_q, z3=z, z3_expected=zexp,
        fix={'R7.18e+g': 'owner computes (z_j, alpha_j) = H(SIT-0501-R7.18e || commitment_j || round-1 transcript absorbed by the commit PRF); supplied context ignored; post-commit data enters only batch FRI coefficients',
             'R7.18f': 'mandatory: OS entropy into every commit, reseed on VM generation-ID change, never persist DRBG state',
             'R7.18h': 'solo proofs: query positions = H(SIT-0501-R7.18h || commitment_j || transcript); replays open identical positions',
             'batch_disclosure': 'batch FRI keeps batch-global positions; F27b restore budget must be stated in the spec',
             'consensus_bytes': 0},
        scope=('Toy BabyBear |H|=512, h=64, q=63; F27, R7.18, F26 and R7.16 imported unmodified. A snapshot restores '
               'the userspace DRBG state and the answer registry. F27c is exact F26a algebra at any size. Production '
               'rows are arithmetic on h=2048, |H|=2^15. R7.18h applies only to proofs with unshared query positions; '
               'its proof-byte cost against the Turn 1495 shared-path openings is unmeasured.'),
        z3_version=z3.get_version_string())
    out['elapsed_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: VETO stays on SIT-BIP-0501. SR1-F27c: literal R7.18e with late batch_ctx, one restore + sybil ctx swap '
          'recovers %d/%d seeds (identical commitment %d/%d, random challenge refused %d/%d). R7.18g: ctx swap refused '
          '%d/%d, replay bytes identical %d/%d, aggregator positions refused %d/%d, changed transcript leak %d/%d, '
          'simulator %d/%d. Residual batch-global restores to interpolate %s; R7.18h owner-bound after %s restores '
          'points %s, leaks %d/%d. Production q=%d ppq=2 batch: %d restores within ZK, %d to interpolate; R7.18h: %d '
          'points for any restore count. Z3 %s'
          % (sum(r['seed_and_master_recovered'] for r in att), len(att),
             sum(r['replayed_commitment_identical'] for r in att), len(att),
             sum(r['random_challenge_refused'] for r in att), len(att),
             sum(r['ctx_swap_refused'] for r in g), len(g), sum(r['replay_round3_bytes_identical'] for r in g), len(g),
             sum(r['aggregator_positions_refused'] for r in g), len(g),
             sum(r['changed_transcript_recovered'] for r in g), len(g),
             sum(r['view_explained_by_random_seed'] for r in g), len(g),
             [r['restores_to_interpolate'] for r in res_g], [r['restores'] for r in res_h],
             [r['points'] for r in res_h], sum(r['recovered'] for r in res_h), len(res_h),
             Q, p['batch_global_restores_within_zk'], p['batch_global_restores_to_interpolate'],
             p['r718h_points_after_any_restores'], z))
    log('done')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
'''Red-Team SR1-F27e: R7.19.1 reseeds only future commits; a snapshot taken after round 3 still leaks.

Target. SIT-BIP-0501 R7.19.1 (Turn 1503) adopts R7.18e/f, binds beta_j and (z_j, alpha_j) to the owner's own
messages, and states R7.19.1d: only if the OS reseed R7.19.1c fails do query positions vary on replay (F27b,
7 restores in perfect ZK, 143 to interpolate at q=121, ppq=2). Its reseed test (owner_local_reseed_union)
restores only snapshots taken BEFORE commit.

F27e-a  Snapshot after round 3, before round 4. The committed mask and bound challenge come back from the
        snapshot, so R7.19.1c (fresh OS entropy on every restore) changes nothing for this attempt. Under
        R7.19.1b the joint transcript still sets the query positions, so each restore opens new positions
        on the same mask. The R7.19.1d residual therefore applies even when R7.19.1c works.
F27e-b  R7.19.1 inherits R7.18c (ppq*k + 1 <= h per answer) and never limits an answer to q positions, so
        the per-restore leak is (h-1)//ppq = 1,023 positions: 0 restores within ZK, 17 to interpolate
        (F27d-c, still open in R7.19.1).

Fix (wallet rules, 0 consensus bytes):
  R7.18i  one opening per commitment, of exactly the profile q positions.
  R7.18j  of those q positions, q - s come from the owner's own (C1_j, C2_j, batch_ctx) and only s from the
          joint transcript. s is a declared batch parameter. Solo and single-holder proofs use s = 0: replays
          are byte-identical with no limit on restores. Batches must disclose
          r_zk(s) = floor((h - 1 - ppq*q) / (ppq*s)).
Bytes per s are Benchmarker Turn 1501 RunPod medians (12 wallets, q = 81, best grouping).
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
    sys.stderr.write('[rt-sr1f27e %6.2fs] %s' % (time.time() - T0, msg) + chr(10))


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import R7.19.1 (unmodified; it loads Red-Team F27 -> R7.18 -> F26 -> R7.16)')
R7191 = load('sit_r7191_for_f27e', os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_19_1_owner_local_challenges.py'))
need(not R7191.FAILS, 'R7.19.1 import checks: %s' % R7191.FAILS)
log('import Red-Team SR1-F27d audit (unmodified; it loads R7.19)')
F27D = load('sit_rt_f27d_for_f27e', os.path.join(ROOT, 'implementation', 'redteam',
                                                 'sit_bip_0501_r719_f27d_frozen_panel_snapshot_audit.py'))
need(not F27D.FAILS, 'F27d import checks: %s' % F27D.FAILS)

R718, RT = R7191.R718, R7191.RT
Refused = R7191.Refused
refused = R7191.refused
DEG, NL, Q_TOY = R7191.DEG, R7191.NL, R7191.Q_TOY
N_OWNERS = R7191.N_OWNERS
CTX = R7191.CTX
H = R7191.H_MASK_PROD
DEGP = R7191.H_PROD + H
PPQ = 2
Q_FIX = 15
Q_PROD = 81
OVERASK = (H - 1) // PPQ
BYTES_T1501 = {81: 169573, 60: 249445, 40: 318373, 20: 382757, 0: 443429}


def min_restores(first, per):
    return max(0, -(-(DEG - first) // per))


def open_view(w, cid):
    c2 = w.round2(cid)
    z, a = R7191.bound_zalpha(cid, c2)
    v = w.round3(cid, z, a)
    return c2, z, a, v


def mid_attempt_reseed_panel(agg):
    rows = []
    for j in range(N_OWNERS):
        own = random.Random(0xF27E100 + j)
        seed = R718.new_seed(own)
        w = R7191.OwnerLocalWallet(seed, own)
        cid = w.commit(b'batch-1')
        c2, z, a, v = open_view(w, cid)
        st = R7191.snap(w)                                    # snapshot after round 3, before round 4
        pts, rb = {z: v[1]}, -1
        while len(pts) < DEG and rb < 60:
            R7191.back(w, st)
            rb += 1
            w.ent = random.Random(0xF27E900 + 1000 * j + rb)   # R7.19.1c: fresh OS entropy on every restore
            for x, y in w.round4(cid, agg.sample(range(NL), Q_TOY)):
                pts[x] = y
        ok, binr = False, 0
        if len(pts) >= DEG:
            ok, binr = RT.judge(RT.interp(list(pts.items())[:DEG]), dict(seed=seed))
        R7191.back(w, st)
        w.ent = random.Random(0xF27EA00 + j)
        fresh_cid = w.commit(b'batch-1')                      # control: reseed does change future commitments
        lb = min_restores(1 + Q_TOY, Q_TOY)
        need(ok and rb >= lb, 'F27e-a owner %d: expected seed after >= %d restores with reseed (rb=%d ok=%s)' % (j, lb, rb, ok))
        need(fresh_cid != cid, 'F27e-a owner %d: reseed did not change a fresh commitment' % j)
        rows.append(dict(owner=j, restores_with_os_reseed=rb, lower_bound=lb, seed_and_master_recovered=ok,
                         binary_on_H=binr, fresh_commit_after_reseed_differs=fresh_cid != cid))
    return rows


def owner_positions(cid, c2, k):
    if k <= 0:
        return []
    d = hashlib.sha256(b'SIT-0501-R7.18j-own' + cid.encode() + c2.encode() + CTX).digest()
    return random.Random(int.from_bytes(d, 'big')).sample(range(NL), k)


def joint_positions(joint, k):
    if k <= 0:
        return []
    d = hashlib.sha256(b'SIT-0501-R7.18j-joint' + joint).digest()
    return random.Random(int.from_bytes(d, 'big')).sample(range(NL), k)


class CandidateWallet(R7191.OwnerLocalWallet):
    '''R7.19.1a-c + R7.18i (exactly q positions, one opening) + R7.18j (q - s owner-bound, s joint).'''

    def __init__(self, seed, ent, q, s):
        R7191.OwnerLocalWallet.__init__(self, seed, ent)
        self.qf, self.s = q, s

    def expected(self, cid, joint):
        return owner_positions(cid, self.c2[cid], self.qf - self.s) + joint_positions(joint, self.s)

    def round4(self, cid, positions, joint=b''):
        if len(positions) != self.qf:
            raise Refused('R7.18i: exactly q positions')
        if cid not in self.c2 or list(positions) != self.expected(cid, joint):
            raise Refused('R7.18j: positions must come from own commitment and the joint transcript')
        return R7191.OwnerLocalWallet.round4(self, cid, positions)


def candidate_run(agg, j, s, max_rb, salt):
    own = random.Random(salt + j)
    seed = R718.new_seed(own)
    w = CandidateWallet(seed, own, Q_FIX, s)
    cid = w.commit(b'batch-1')
    c2, z, a, v = open_view(w, cid)
    st = R7191.snap(w)
    pts, rb, bad_try, bad_ref, opens = {z: v[1]}, -1, 0, 0, None
    while len(pts) < DEG and rb < max_rb:
        R7191.back(w, st)
        rb += 1
        w.ent = random.Random(salt + 7919 * (j + 1) + rb)
        joint = agg.getrandbits(256).to_bytes(32, 'big')       # sybil changes the joint transcript every restore
        bad_try += 2
        bad_ref += refused(lambda: w.round4(cid, agg.sample(range(NL), Q_TOY), joint))
        bad_ref += refused(lambda: w.round4(cid, agg.sample(range(NL), Q_FIX), joint))
        opens = w.round4(cid, owner_positions(cid, c2, Q_FIX - s) + joint_positions(joint, s), joint)
        for x, y in opens:
            pts[x] = y
    ok, binr = False, 0
    if len(pts) >= DEG:
        ok, binr = RT.judge(RT.interp(list(pts.items())[:DEG]), dict(seed=seed))
    sim = None
    if s == 0:
        sim = R718.equivocate((v[0], v[1], z, a, opens), R718.new_seed(agg))
    return dict(owner=j, s=s, restores=rb, points=len(pts), bad_requests=bad_try, bad_refused=bad_ref,
                seed_recovered=ok, binary_on_H=binr, view_explained_by_random_seed=sim)


def candidate_panels(agg):
    b = [candidate_run(agg, j, 0, 20, 0xF27EB00) for j in range(N_OWNERS)]
    for r in b:
        need(not r['seed_recovered'] and r['points'] <= 1 + Q_FIX and r['bad_refused'] == r['bad_requests']
             and r['view_explained_by_random_seed'], 'R7.18i+j s=0 owner %d: %s' % (r['owner'], r))
    c = [candidate_run(agg, j, Q_FIX, 300, 0xF27EC00) for j in range(3)]
    lbc = min_restores(1 + Q_FIX, Q_FIX)
    for r in c:
        need(r['seed_recovered'] and r['restores'] >= lbc and r['bad_refused'] == r['bad_requests'],
             'R7.18i s=q owner %d: expected leak after >= %d restores: %s' % (r['owner'], lbc, r))
    s_h = 5
    d = [candidate_run(agg, j, s_h, 800, 0xF27ED00) for j in range(3)]
    lbd = min_restores(1 + Q_FIX, s_h)
    for r in d:
        need(r['seed_recovered'] and r['restores'] >= lbd and r['bad_refused'] == r['bad_requests'],
             'R7.18j s=%d owner %d: expected leak after >= %d restores: %s' % (s_h, r['owner'], lbd, r))
    return b, c, d, lbc, lbd, s_h


def prod_row(q, s, ppq=PPQ):
    base = 1 + ppq * q
    row = dict(queries=q, shared_positions=s, owner_bound_positions=q - s, points_first_attempt=base,
               new_points_per_restore=ppq * s)
    if s == 0:
        row.update(restores_within_zk='unbounded', restores_to_interpolate='never')
    else:
        row.update(restores_within_zk=(H - base) // (ppq * s), restores_to_interpolate=-(-(DEGP - base) // (ppq * s)))
    return row


def production():
    rows = []
    zk81 = prod_row(Q_PROD, 81)['restores_within_zk']
    for s in (81, 60, 40, 20, 0):
        r = prod_row(Q_PROD, s)
        r['opening_bytes_turn1501'] = BYTES_T1501[s]
        r['extra_bytes_vs_s81'] = BYTES_T1501[s] - BYTES_T1501[81]
        if s not in (0, 81):
            r['bytes_per_extra_zk_restore'] = round(r['extra_bytes_vs_s81'] / float(r['restores_within_zk'] - zk81), 1)
        rows.append(r)
    q121 = prod_row(121, 121)
    over = dict(positions_per_answer=OVERASK, points_first_attempt=1 + PPQ * OVERASK,
                restores_within_zk=(H - 1 - PPQ * OVERASK) // (PPQ * OVERASK),
                restores_to_interpolate=-(-(DEGP - 1 - PPQ * OVERASK) // (PPQ * OVERASK)))
    return rows, q121, over


def chk(*fs):
    s = z3.Solver()
    s.add(*fs)
    return str(s.check())


def z3_lemmas(rows):
    out, exp = {}, {}
    r = z3.Int('r')

    def put(key, val, want):
        out[key] = val
        exp[key] = want

    base = 1 + PPQ * Q_PROD
    for row in rows:
        s = row['shared_positions']
        if s == 0:
            put('q81_s0_any_restores_exceed_h', chk(r >= 0, base + r * PPQ * 0 > H), 'unsat')
            continue
        zk, it = row['restores_within_zk'], row['restores_to_interpolate']
        put('q81_s%d_restores_%d_within_h' % (s, zk), chk(r == zk, base + r * PPQ * s <= H), 'sat')
        put('q81_s%d_restores_%d_within_h' % (s, zk + 1), chk(r == zk + 1, base + r * PPQ * s <= H), 'unsat')
        put('q81_s%d_interpolate_below_%d' % (s, it), chk(r >= 0, r < it, base + r * PPQ * s >= DEGP), 'unsat')
        put('q81_s%d_interpolate_at_%d' % (s, it), chk(r == it, base + r * PPQ * s >= DEGP), 'sat')
    ob = 1 + PPQ * OVERASK
    put('literal_r7191_overask_0_restores_within_h', chk(r == 0, ob + r * PPQ * OVERASK <= H), 'sat')
    put('literal_r7191_overask_1_restore_within_h', chk(r == 1, ob + r * PPQ * OVERASK <= H), 'unsat')
    put('literal_r7191_overask_interpolate_below_17', chk(r >= 0, r < 17, ob + r * PPQ * OVERASK >= DEGP), 'unsat')
    put('literal_r7191_overask_interpolate_at_17', chk(r == 17, ob + r * PPQ * OVERASK >= DEGP), 'sat')
    I = z3.IntSort()
    mask_of = z3.Function('mask_of_commit_entropy', I, I)
    jpos = z3.Function('joint_positions', I, I)
    opos = z3.Function('owner_positions', I, I)
    e0, e1, e2, j1, j2, m1, m2 = z3.Ints('e0 e1 e2 j1 j2 m1 m2')
    put('r7191c_post_round3_restore_two_position_sets',
        chk(m1 == mask_of(e0), m2 == mask_of(e0), e1 != e2, j1 != j2, jpos(j1) != jpos(j2)), 'sat')
    put('r718j_s0_one_mask_two_position_sets', chk(m1 == m2, opos(m1) != opos(m2)), 'unsat')
    return out, exp


def main():
    agg = random.Random(0x0501F27E)
    log('reproduce R7.19.1 pre-commit reseed union (its own test, unmodified)')
    uni = R7191.owner_local_reseed_union(random.Random(0x0507191))
    need(sum(r['interpolation_recovered'] for r in uni) == 0, 'R7.19.1 pre-commit union leaked')
    log('F27e-a literal R7.19.1: snapshot after round 3, OS reseed on every restore, %d owners' % N_OWNERS)
    a = mid_attempt_reseed_panel(agg)
    log('R7.18i + R7.18j candidate panels (s = 0, s = q, s = 5)')
    b, c, d, lbc, lbd, s_h = candidate_panels(agg)
    log('production frontier + cross-checks + z3')
    rows, q121, over = production()
    p81 = dict((r['shared_positions'], r) for r in rows)
    want = {81: (11, 214), 60: (15, 289), 40: (23, 434), 20: (47, 867)}
    for s, pair in want.items():
        need((p81[s]['restores_within_zk'], p81[s]['restores_to_interpolate']) == pair, 'frontier s=%d: %s' % (s, p81[s]))
    need(q121['restores_within_zk'] == 7 and q121['restores_to_interpolate'] == 143, 'q121 %s' % q121)
    need(over['restores_within_zk'] == 0 and over['restores_to_interpolate'] == 17, 'overask %s' % over)
    rp = next((x for x in R7191.production() if x['queries'] == 121 and x['points_per_query'] == 2), None)
    if need(rp is not None, 'R7.19.1 production row q=121 ppq=2 missing'):
        need(rp['e10_restores_within_perfect_zk'] == q121['restores_within_zk'] and
             rp['e10_restores_to_interpolate'] == q121['restores_to_interpolate'], 'R7.19.1 production mismatch %s' % rp)
    fp = next((x for x in F27D.production() if x['queries'] == Q_PROD and x['points_per_query'] == PPQ), None)
    if need(fp is not None, 'F27d production row q=81 ppq=2 missing'):
        need(fp['r718i_restores_within_zk'] == p81[81]['restores_within_zk'] and
             fp['r718i_restores_to_interpolate'] == p81[81]['restores_to_interpolate'], 'F27d production mismatch %s' % fp)
        need(fp['overask_restores_within_zk'] == over['restores_within_zk'] and
             fp['overask_restores_to_interpolate'] == over['restores_to_interpolate'], 'F27d overask mismatch %s' % fp)
    z, zexp = z3_lemmas(rows)
    for key, wv in zexp.items():
        need(z.get(key) == wv, 'z3 %s: %s != %s' % (key, z.get(key), wv))
    need(not R7191.FAILS, 'R7.19.1 helper checks: %s' % R7191.FAILS)
    need(not F27D.FAILS, 'F27d helper checks: %s' % F27D.FAILS)
    out = dict(
        target='SIT-BIP-0501 R7.19.1 (Turn 1503) owner-local challenges + R7.19.1c reseed + R7.19.1d residual',
        finding_ids=['SR1-F27e-a snapshot after round 3: restored mask + joint-transcript positions leak with R7.19.1c working',
                     'SR1-F27e-b R7.19.1 keeps R7.18c per-answer cap of (h-1)//ppq positions (F27d-c open): 0 in ZK, 17 to interpolate'],
        r7191_precommit_union=uni, f27e_a_post_round3_reseed=a,
        r718ij_s0=b, r718i_s_eq_q=c, r718j_hybrid=d, hybrid_s=s_h, lower_bounds=dict(s_eq_q=lbc, hybrid=lbd),
        production_frontier_q81=rows, production_q121_s_eq_q=q121, production_literal_overask=over,
        fix={'R7.18i': 'one opening per commitment, exactly the profile q positions',
             'R7.18j': 'q - s positions = H(SIT-0501-R7.18j-own || C1_j || C2_j || batch_ctx); s positions from the joint transcript',
             'solo_and_single_holder': 's = 0: replay byte-identical, no restore budget',
             'batch_disclosure': 'declare s and r_zk(s) = floor((h - 1 - ppq*q)/(ppq*s)); q=81: s=81 11, s=40 23, s=20 47',
             'R7.19.1d_erratum': 'residual applies whenever a snapshot postdates round 3, independent of R7.19.1c',
             'consensus_bytes': 0},
        z3=z, z3_expected=zexp,
        scope=('Toy BabyBear |H|=512, h=64 from R7.16/R7.18, R7.19.1 imported unmodified. Toy candidate q=15. Seed recovery is '
               'exact interpolation of the masked column (F26/F27 judge). Production rows are arithmetic at h=2048, |H|=2^15, ppq=2; '
               'opening bytes are Turn 1501 RunPod medians (Merkle openings only, q=81), not re-measured here. Candidate rules are '
               'written from text, not imported from a draft.'),
        z3_version=z3.get_version_string())
    out['elapsed_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: VETO stays on SIT-BIP-0501 R7.19.1. Own pre-commit reseed union leak %d/%d (reproduced). SR1-F27e-a: snapshot '
          'after round 3 + OS reseed every restore recovers %d/%d seeds+master after restores %s (lower bound %d); fresh commit '
          'after reseed differs %d/%d. R7.18i+j s=0: leak %d/%d, max %d points, bad requests refused %d/%d, simulator %d/%d. '
          's=q: leak %d/%d after restores %s (>= %d). s=%d: leak %d/%d after restores %s (>= %d). Production q=81 ppq=2: '
          's=81 %d/%d, s=60 %d/%d, s=40 %d/%d, s=20 %d/%d, s=0 unbounded (+%d B, Turn 1501). Literal overask: %d within ZK / %d '
          'to interpolate even with R7.19.1c.'
          % (sum(r['interpolation_recovered'] for r in uni), len(uni),
             sum(r['seed_and_master_recovered'] for r in a), len(a), [r['restores_with_os_reseed'] for r in a], a[0]['lower_bound'],
             sum(r['fresh_commit_after_reseed_differs'] for r in a), len(a),
             sum(r['seed_recovered'] for r in b), len(b), max(r['points'] for r in b),
             sum(r['bad_refused'] for r in b), sum(r['bad_requests'] for r in b),
             sum(bool(r['view_explained_by_random_seed']) for r in b), len(b),
             sum(r['seed_recovered'] for r in c), len(c), [r['restores'] for r in c], lbc,
             s_h, sum(r['seed_recovered'] for r in d), len(d), [r['restores'] for r in d], lbd,
             p81[81]['restores_within_zk'], p81[81]['restores_to_interpolate'], p81[60]['restores_within_zk'],
             p81[60]['restores_to_interpolate'], p81[40]['restores_within_zk'], p81[40]['restores_to_interpolate'],
             p81[20]['restores_within_zk'], p81[20]['restores_to_interpolate'], p81[0]['extra_bytes_vs_s81'],
             over['restores_within_zk'], over['restores_to_interpolate']))
    log('done')


if __name__ == '__main__':
    main()

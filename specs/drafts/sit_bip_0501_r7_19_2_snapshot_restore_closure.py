#!/usr/bin/env python3
'''SIT-BIP-0501 R7.19.2: close Red-Team SR1-F27d (snapshot restore of the R7.19 frozen wallet). 0 consensus bytes.

Red-Team Turn 1507 (SR1-F27d) showed three gaps in the R7.19 freeze (R7.18a-d):
  a) pre-commit snapshot + restore: the hedged wallet replays its RNG and answers a second challenge on one mask;
  b) mid-attempt snapshot: the committed mask comes back from memory, so R7.18f's OS reseed does not help;
  c) R7.18c caps points per commitment but not positions per answer: 1,023-position requests end ZK after 1 restore.

Rule text (R7.19.2), layered on R7.19.1 (commitment_j := (C1_j, C2_j); beta_j = H(tag || C1_j || ctx)):
  R7.19.2a  (= R7.18e) DEEP challenge z_j = H('SIT-0501-R7.18e' || C1_j || C2_j || ctx). Any other challenge is refused.
  R7.19.2b  (= R7.18g) ctx is exactly the round-1 transcript the mask PRF absorbed; context supplied later is ignored.
  R7.19.2c  (= R7.18h) solo and single-holder proofs: positions = H('SIT-0501-R7.18h' || C1_j || C2_j || ctx).
            Batch FRI: positions = FS(joint transcript), recomputed by the owner; the transcript must contain (C1_j, C2_j).
  R7.19.2d  (= R7.18i) one opening per commitment, of exactly the profile's q positions.
  R7.19.2e  (= R7.18f) keep the OS reseed on restore; it covers only snapshots taken before commit.
  R7.19.2f  batch disclosure (normative): shared-position batch FRI tolerates floor((h-1-ppq*q)/(ppq*q)) restores of one
            in-flight attempt (7 at q=121 and 11 at q=81, ppq=2). Wallets that can be snapshot-restored mid-attempt
            (VM images, phone backups) MUST use the solo or single-holder profile, where any number of restores replays
            byte-identical answers.
  R7.19.2g  the freeze panel includes snapshot and restore events that bring back RNG and attempt state.

This script imports Red-Team's F27d audit unmodified (it loads R7.19), reruns its targeted panels, fuzz kinds and Z3
lemmas, then checks a second wallet written from the text above:
  - accept/refuse differential against Red-Team's Fixed(e+g+h+i) model on identical event streams (target 0 mismatches);
  - F27d-a/b/c targeted on the R7.19.2 wallet (target 0 leaks, 12/12 owners);
  - batch budget: with 7 restores the union stays <= h, and with 8 it exceeds h (verifies the R7.19.2f disclosure is tight);
  - snapshot fuzz in solo and batch mode: 0 multi-challenge masks, 0 reopenings without a restore, and every mask over h
    needed at least the disclosed number of restore-separated openings.
'''
import copy
import hashlib
import importlib.util
import json
import os
import random
import sys
import time

import numpy as np
import z3

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
FAILS = []


def log(msg):
    sys.stderr.write('[r7.19.2 %6.2fs] %s\n' % (time.time() - T0, msg))
    sys.stderr.flush()


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import Red-Team SR1-F27d audit (unmodified; it loads R7.19)')
RT = load('rt_sr1f27d_for_r7192',
          os.path.join(ROOT, 'implementation', 'redteam', 'sit_bip_0501_r719_f27d_frozen_panel_snapshot_audit.py'))
H = RT.H
QO, QR = RT.QO, RT.QR
LDE = RT.LDE_PAIRS
TRS = RT.TRS
DEGP = RT.DEGP
N = RT.N_TARGET


def hb(*parts):
    h = hashlib.sha256()
    for p in parts:
        h.update(len(p).to_bytes(4, 'big'))
        h.update(p)
    return h.digest()


def derive_positions(digest, q):
    return tuple(np.random.default_rng(int.from_bytes(digest[:8], 'big')).integers(0, LDE, q).tolist())


class R7192Wallet:
    '''Written from the R7.19.2 rule text; no code shared with Red-Team's Fixed model.'''

    def __init__(self, seed, ppq, ent, q, mode):
        assert mode in ('solo', 'batch')
        self.seed, self.ppq, self.ent, self.q, self.mode = seed, ppq, ent, q, mode
        self.ctr = 0
        self.cur = None
        self.refusals = {}

    def state(self):
        return copy.deepcopy(self.__dict__)

    def load(self, st):
        self.__dict__ = copy.deepcopy(st)

    def _ref(self, key):
        self.refusals[key] = self.refusals.get(key, 0) + 1
        return None

    def start(self, ctx):
        fresh = self.ent.getrandbits(256).to_bytes(32, 'big')          # R7.18d fresh owner bytes
        tag = self.ctr.to_bytes(8, 'big')
        self.ctr += 1
        mask = hb(b'SIT-0501-R7.19.2/mask', self.seed, fresh, tag, ctx)  # R7.19.2b: PRF absorbs ctx
        c1 = hb(b'SIT-0501/C1', mask)
        beta = hb(b'SIT-0501-R7.19.1b/beta', c1, ctx)                    # R7.19.1b owner-local beta
        c2 = hb(b'SIT-0501/C2', mask, beta)
        self.cur = dict(mask=mask, ctx=ctx, c1=c1, c2=c2, answered=False, opens=0)
        return (c1, c2)

    def commitment(self):
        return None if self.cur is None else (self.cur['c1'], self.cur['c2'])

    def bound(self):
        if self.cur is None:
            return None
        c = self.cur
        d = hb(b'SIT-0501-R7.18e/z', c['c1'], c['c2'], c['ctx'])
        return int.from_bytes(d[:8], 'big')

    def bound_positions(self, joint=None):
        if self.cur is None:
            return None
        c = self.cur
        if self.mode == 'solo':
            return derive_positions(hb(b'SIT-0501-R7.18h/pos', c['c1'], c['c2'], c['ctx']), self.q)
        if joint is None or (c['c1'], c['c2']) not in joint:
            return None
        return derive_positions(hb(b'SIT-0501-R7.19.2c/batch-pos', *[x for pair in joint for x in pair]), self.q)

    def answer(self, ch):
        if self.cur is None:
            return None
        if ch is None or ch != self.bound():
            return self._ref('R7.19.2a')
        self.cur['answered'] = True
        return self.cur['mask']

    def open(self, positions, joint=None):
        cur = self.cur
        if cur is None or not cur['answered']:
            return None
        if len(positions) != self.q or cur['opens'] >= 1:
            return self._ref('R7.19.2d')
        bp = self.bound_positions(joint)
        if bp is None or tuple(positions) != bp:
            return self._ref('R7.19.2c')
        if 1 + self.ppq * len(positions) > H:
            return self._ref('R7.18c')
        cur['opens'] += 1
        return cur['mask']

    def abort(self):
        self.cur = None


def sybils(variant, owner=0):
    return tuple((hb(b'sybil', bytes([variant % 256, owner % 256, k]), b'1'),
                  hb(b'sybil', bytes([variant % 256, owner % 256, k]), b'2')) for k in range(11))


# ------------------------------------------------------------------ differential vs Red-Team Fixed(e+g+h+i)
def differential(sequences, events, seed):
    rnd = random.Random(seed)
    res = dict(sequences=sequences, decisions=0, mismatches=0, accepted=0, refused=0)
    for _ in range(sequences):
        ppq = rnd.choice((1, 2))
        q = rnd.choice((QO, QR))
        sb = rnd.getrandbits(512).to_bytes(64, 'big')
        es = rnd.getrandbits(64)
        a = R7192Wallet(sb, ppq, random.Random(es), q, 'solo')
        b = RT.Fixed(sb, ppq, random.Random(es), q, True, True)
        npr = np.random.default_rng(rnd.getrandbits(63))
        snaps = []
        for _ in range(events):
            u = rnd.random()
            ra = rb = 'skip'
            if u < 0.12:
                snaps.append((a.state(), b.state()))
            elif u < 0.24:
                if snaps:
                    sa, sbb = snaps[rnd.randrange(len(snaps))]
                    a.load(sa)
                    b.load(sbb)
            elif u < 0.40:
                tr = TRS[rnd.randrange(3)]
                a.start(tr)
                b.start(tr)
            elif u < 0.64:
                if rnd.random() < 0.7:
                    ca, cb = a.bound(), b.bound()
                else:
                    ca = cb = rnd.getrandbits(64)
                ra, rb = a.answer(ca), b.answer(cb)
            elif u < 0.92:
                v = rnd.random()
                if v < 0.5:
                    pa, pb = a.bound_positions(), b.bound_positions()
                    pa, pb = (pa or ()), (pb or ())
                elif v < 0.8:
                    pa = pb = tuple(npr.integers(0, LDE, q).tolist())
                else:
                    pa = pb = tuple(npr.integers(0, LDE, RT.kmax(ppq)).tolist())
                ra, rb = a.open(pa), b.open(pb)
            else:
                a.abort()
                b.abort()
            if ra != 'skip':
                res['decisions'] += 1
                if (ra is None) != (rb is None):
                    res['mismatches'] += 1
                elif ra is None:
                    res['refused'] += 1
                else:
                    res['accepted'] += 1
    return res


# ------------------------------------------------------------------ targeted F27d panels on R7.19.2
def targeted_mine():
    agg = random.Random(0x07192)
    npr = np.random.default_rng(0x7192)
    res = dict(precommit_same_ctx_single_challenge=0, precommit_swapped_ctx_fresh_mask=0,
               mid_attempt_random_refused=0, mid_attempt_replay_identical=0, overask_refused=0,
               solo_restore_points=[], batch_foreign_joint_refused=0, batch_second_open_refused=0,
               batch_points_by_openings=[])
    for j in range(N):
        rnd = random.Random(0x7192000 + j)
        seed = rnd.getrandbits(512).to_bytes(64, 'big')
        es = rnd.getrandbits(64)

        def mk(mode):
            return R7192Wallet(seed, 2, random.Random(es), QR, mode)

        # F27d-a: pre-commit snapshot, RNG replays (R7.18f assumed to fail)
        w = mk('solo')
        st = w.state()
        w.start(TRS[0]); z1 = w.bound(); m1 = w.answer(z1)
        w.load(st)
        w.start(TRS[0])
        rnd_ref = w.answer(agg.getrandbits(64)) is None
        z2 = w.bound(); m2 = w.answer(z2)
        res['precommit_same_ctx_single_challenge'] += int(rnd_ref and m1 is not None and m1 == m2 and z1 == z2)
        w.load(st)
        w.start(TRS[1]); m3 = w.answer(w.bound())
        res['precommit_swapped_ctx_fresh_mask'] += int(m3 is not None and m3 != m1)

        # F27d-b: mid-attempt snapshot
        w = mk('solo')
        w.start(TRS[0]); st = w.state()
        m1 = w.answer(w.bound()); p1 = w.bound_positions(); o1 = w.open(p1)
        w.load(st)
        rr = w.answer(agg.getrandbits(64)) is None
        m2 = w.answer(w.bound()); p2 = w.bound_positions(); o2 = w.open(p2)
        res['mid_attempt_random_refused'] += int(rr)
        res['mid_attempt_replay_identical'] += int(m1 == m2 and p1 == p2 and o1 is not None and o2 is not None)
        res['solo_restore_points'].append(1 + 2 * len(set(p1) | set(p2)))

        # F27d-c: overask
        w = mk('solo')
        w.start(TRS[0]); w.answer(w.bound()); st = w.state()
        r1 = w.open(tuple(npr.integers(0, LDE, RT.kmax(2)).tolist())) is None
        w.load(st)
        r2 = w.open(tuple(npr.integers(0, LDE, QR).tolist())) is None
        w.load(st)
        r3 = w.open(w.bound_positions()) is not None
        res['overask_refused'] += int(r1 and r2 and r3)

        # batch residual: aggregator swaps one sybil set per restore
        w = mk('batch')
        w.start(TRS[0]); w.answer(w.bound()); st = w.state(); com = w.commitment()
        foreign = sybils(255, j)
        res['batch_foreign_joint_refused'] += int(w.open(tuple(npr.integers(0, LDE, QR).tolist()), foreign) is None)
        w.load(st)
        union, pts, second_ref = set(), [], True
        for r in range(9):
            w.load(st)
            joint = (com,) + sybils(r, j)
            p = w.bound_positions(joint)
            if w.open(p, joint) is None:
                break
            second_ref = second_ref and (w.open(p, joint) is None)
            union.update(p)
            pts.append(1 + 2 * len(union))
        res['batch_second_open_refused'] += int(second_ref)
        res['batch_points_by_openings'].append(pts)
    return res


# ------------------------------------------------------------------ snapshot fuzz on R7.19.2 (solo and batch)
def my_fuzz(mode, sequences, events, seed):
    rnd = random.Random(seed)
    tot = dict(mode=mode, sequences=sequences, events=0, snapshots=0, restores=0, starts=0, answered=0, refused=0,
               opens_accepted=0, multi_challenge_masks=0, over_h_masks=0, over_h_below_disclosed_openings=0,
               reopen_without_restore=0, max_points_one_mask=0, max_openings_one_mask=0)
    for _ in range(sequences):
        ppq = rnd.choice((1, 2))
        q = rnd.choice((QO, QR))
        w = R7192Wallet(rnd.getrandbits(512).to_bytes(64, 'big'), ppq, random.Random(rnd.getrandbits(64)), q, mode)
        npr = np.random.default_rng(rnd.getrandbits(63))
        snaps, chal, pos, opens, last_rc = [], {}, {}, {}, {}
        rc = 0
        for _ in range(events):
            tot['events'] += 1
            u = rnd.random()
            if u < 0.12:
                snaps.append(w.state()); tot['snapshots'] += 1
            elif u < 0.24:
                if snaps:
                    w.load(snaps[rnd.randrange(len(snaps))]); tot['restores'] += 1; rc += 1
            elif u < 0.40:
                w.start(TRS[rnd.randrange(3)]); tot['starts'] += 1
            elif u < 0.64:
                b = w.bound()
                c = b if (b is not None and rnd.random() < 0.7) else rnd.getrandbits(64)
                m = w.answer(c)
                if m is None:
                    tot['refused'] += 1
                else:
                    tot['answered'] += 1
                    chal.setdefault(m, set()).add(c)
            elif u < 0.92:
                joint = None
                if mode == 'batch':
                    com = w.commitment()
                    if com is not None:
                        joint = (com,) + sybils(rnd.randrange(16))
                bp = w.bound_positions(joint)
                if bp is not None and rnd.random() < 0.6:
                    p = bp
                else:
                    k = q if rnd.random() < 0.65 else RT.kmax(ppq)
                    p = tuple(npr.integers(0, LDE, k).tolist())
                m = w.open(p, joint)
                if m is None:
                    tot['refused'] += 1
                else:
                    tot['opens_accepted'] += 1
                    if m in last_rc and last_rc[m] == rc:
                        tot['reopen_without_restore'] += 1
                    last_rc[m] = rc
                    opens[m] = opens.get(m, 0) + 1
                    pos.setdefault(m, set()).update(p)
            else:
                w.abort()
        for m in set(chal) | set(pos):
            n = ppq * len(pos.get(m, ())) + len(chal.get(m, ()))
            tot['max_points_one_mask'] = max(tot['max_points_one_mask'], n)
            tot['max_openings_one_mask'] = max(tot['max_openings_one_mask'], opens.get(m, 0))
            if len(chal.get(m, ())) >= 2:
                tot['multi_challenge_masks'] += 1
            if n > H:
                tot['over_h_masks'] += 1
                if opens.get(m, 0) < (H - 1) // (ppq * q) + 1:
                    tot['over_h_below_disclosed_openings'] += 1
    return tot


# ------------------------------------------------------------------ production disclosure table + Z3
def production():
    rows = []
    for q in (QO, QR):
        for ppq in (1, 2):
            per = ppq * q
            rows.append(dict(queries=q, points_per_query=ppq,
                             solo_points_any_restores=per + 1,
                             batch_restores_within_zk=(H - 1 - per) // per,
                             batch_restores_to_interpolate=-(-(DEGP - 1) // per) - 1))
    return rows


def chk(*fs):
    s = z3.Solver()
    s.add(*fs)
    return str(s.check())


def z3_lemmas():
    I = z3.IntSort()
    C1 = z3.Function('C1', I, I)
    BETA = z3.Function('beta', I, I, I)
    C2 = z3.Function('C2', I, I, I)
    ZF = z3.Function('z', I, I, I, I)
    POS = z3.Function('pos', I, I, I, I)
    BPOS = z3.Function('bpos', I, I)
    m1, m2, x1, x2, j1, j2, r = z3.Ints('m1 m2 x1 x2 j1 j2 r')

    def zz(m, x):
        c1 = C1(m)
        return ZF(c1, C2(m, BETA(c1, x)), x)

    def pp(m, x):
        c1 = C1(m)
        return POS(c1, C2(m, BETA(c1, x)), x)

    return {
        'r7192_replay_distinct_challenge': chk(m1 == m2, x1 == x2, zz(m1, x1) != zz(m2, x2)),
        'r7192_solo_replay_distinct_positions': chk(m1 == m2, x1 == x2, pp(m1, x1) != pp(m2, x2)),
        'r7192_batch_sybil_swap_distinct_positions': chk(m1 == m2, x1 == x2, j1 != j2, BPOS(j1) != BPOS(j2)),
        'batch_q121_ppq2_7_restores_within_h': chk(r == 7, 1 + 2 * QR * (r + 1) <= H),
        'batch_q121_ppq2_8_restores_within_h': chk(r == 8, 1 + 2 * QR * (r + 1) <= H),
        'batch_q81_ppq2_11_restores_within_h': chk(r == 11, 1 + 2 * QO * (r + 1) <= H),
        'batch_q81_ppq2_12_restores_within_h': chk(r == 12, 1 + 2 * QO * (r + 1) <= H),
        'solo_profile_over_h': chk(z3.Or(r == QO, r == QR), 1 + 2 * r > H),
    }


Z3_EXPECTED = {
    'r7192_replay_distinct_challenge': 'unsat',
    'r7192_solo_replay_distinct_positions': 'unsat',
    'r7192_batch_sybil_swap_distinct_positions': 'sat',
    'batch_q121_ppq2_7_restores_within_h': 'sat',
    'batch_q121_ppq2_8_restores_within_h': 'unsat',
    'batch_q81_ppq2_11_restores_within_h': 'sat',
    'batch_q81_ppq2_12_restores_within_h': 'unsat',
    'solo_profile_over_h': 'unsat',
}


def main():
    log('reproduce R7.19 hedged panel via Red-Team import (10,000 x 64, no snapshots)')
    repro = RT.R719.run_panel('hedged', 10000, 64, 0x5019)
    need(repro['sequences_with_leak'] == 0, 'R7.19 reproduction leaked')

    log('reproduce Red-Team F27d targeted panels (unmodified functions)')
    t = RT.targeted()
    need(t['pre_commit_no_reseed_leak'] == N, 'F27d-a not reproduced')
    need(t['mid_attempt_reseed_leak'] == N, 'F27d-b not reproduced')
    need(t['overask_literal_over_h'] == N and t['overask_r718eg_over_h'] == N, 'F27d-c not reproduced')
    need(t['r718egi_overask_refused'] == N, 'Red-Team R7.18i control not reproduced')
    need(t['r718eghi_replay_identical'] == N, 'Red-Team R7.18e+g+h replay not reproduced')

    log('reproduce Red-Team fuzz kinds r719_literal and r718eghi (same seeds)')
    rt_fz = {}
    for kind in ('r719_literal', 'r718eghi'):
        rt_fz[kind] = RT.fuzz(kind, 4000, 64, 0xF27D500 + RT.KINDS.index(kind))
        log('  %s done' % kind)
    need(rt_fz['r719_literal']['multi_challenge_masks'] > 0, 'literal fuzz found no leak')
    need(rt_fz['r718eghi']['multi_challenge_masks'] == 0 and rt_fz['r718eghi']['over_budget_masks'] == 0,
         'Red-Team e+g+h+i fuzz leaked')
    rt_z = RT.z3_lemmas()
    need(rt_z == RT.Z3_EXPECTED, 'Red-Team z3 lemmas not reproduced')

    log('differential: R7.19.2 wallet (from text) vs Red-Team Fixed(e+g+h+i)')
    diff = differential(3000, 64, 0x7192D1F)
    need(diff['mismatches'] == 0, 'differential mismatches %d' % diff['mismatches'])
    need(diff['accepted'] > 0 and diff['refused'] > 0, 'differential did not exercise both outcomes')

    log('targeted F27d panels on R7.19.2, %d owners' % N)
    tm = targeted_mine()
    for key in ('precommit_same_ctx_single_challenge', 'precommit_swapped_ctx_fresh_mask', 'mid_attempt_random_refused',
                'mid_attempt_replay_identical', 'overask_refused', 'batch_foreign_joint_refused',
                'batch_second_open_refused'):
        need(tm[key] == N, '%s %d/%d' % (key, tm[key], N))
    need(max(tm['solo_restore_points']) <= 1 + 2 * QR, 'solo restore points exceed 1+2q')
    bp = tm['batch_points_by_openings']
    need(all(len(x) == 9 for x in bp), 'batch openings refused before 9')
    need(all(x[7] <= H for x in bp if len(x) == 9), 'batch 8 openings (7 restores) exceed h')
    need(all(x[8] > H for x in bp if len(x) == 9), 'batch 9 openings (8 restores) within h: disclosure not tight')

    log('snapshot fuzz on R7.19.2 (4,000 x 64 events, solo and batch)')
    fz = {}
    for i, mode in enumerate(('solo', 'batch')):
        fz[mode] = my_fuzz(mode, 4000, 64, 0x7192F00 + i)
        log('  %s done' % mode)
    for mode in ('solo', 'batch'):
        need(fz[mode]['multi_challenge_masks'] == 0, '%s multi-challenge %d' % (mode, fz[mode]['multi_challenge_masks']))
        need(fz[mode]['reopen_without_restore'] == 0, '%s reopen without restore' % mode)
        need(fz[mode]['over_h_below_disclosed_openings'] == 0, '%s over h below disclosed openings' % mode)
        need(fz[mode]['restores'] > 0 and fz[mode]['opens_accepted'] > 0, '%s fuzz not exercised' % mode)
    need(fz['solo']['over_h_masks'] == 0, 'solo over h %d' % fz['solo']['over_h_masks'])
    need(fz['solo']['max_points_one_mask'] <= 1 + 2 * QR, 'solo max points %d' % fz['solo']['max_points_one_mask'])

    log('production disclosure + z3')
    prod = production()
    p121 = next(x for x in prod if x['queries'] == QR and x['points_per_query'] == 2)
    p81 = next(x for x in prod if x['queries'] == QO and x['points_per_query'] == 2)
    need(p121['batch_restores_within_zk'] == 7 and p121['batch_restores_to_interpolate'] == 143, 'q121 row %s' % p121)
    need(p81['batch_restores_within_zk'] == 11, 'q81 row %s' % p81)
    z = z3_lemmas()
    for k, want in Z3_EXPECTED.items():
        need(z.get(k) == want, 'z3 %s: %s != %s' % (k, z.get(k), want))

    out = dict(
        spec='SIT-BIP-0501 R7.19.2: snapshot-restore closure of SR1-F27d (R7.18e+g+h+i adopted on R7.19.1), 0 consensus bytes',
        rule={'R7.19.2a': 'z_j = H(SIT-0501-R7.18e || C1_j || C2_j || ctx); any other challenge refused',
              'R7.19.2b': 'ctx = exactly the round-1 transcript the mask PRF absorbed; later context ignored',
              'R7.19.2c': 'solo/single-holder positions = H(SIT-0501-R7.18h || C1_j || C2_j || ctx); batch positions = FS(joint transcript) recomputed by owner, must contain (C1_j, C2_j)',
              'R7.19.2d': 'one opening per commitment, exactly q positions',
              'R7.19.2e': 'OS reseed on restore (pre-commit snapshots only)',
              'R7.19.2f': 'batch FRI discloses floor((h-1-ppq*q)/(ppq*q)) in-flight restores (7 at q=121, 11 at q=81, ppq=2); snapshot-capable wallets MUST use solo/single-holder profile',
              'R7.19.2g': 'freeze panel includes snapshot/restore events',
              'consensus_bytes': 0},
        reproduced_red_team=dict(r719_panel=repro, targeted=t, fuzz=rt_fz, z3_match=(rt_z == RT.Z3_EXPECTED)),
        differential=diff, targeted_r7192=tm, fuzz_r7192=fz, production=prod, z3=z, z3_expected=Z3_EXPECTED,
        reopen_conditions=['an R7.19.2-conforming solo wallet reveals > 1+ppq*q points of one mask',
                           'a conforming wallet answers one mask under two distinct challenges',
                           'a batch wallet exceeds h with fewer than the disclosed restore-separated openings'],
        scope=('Wallets abstract a proof attempt as (mask digest, C1, C2, challenge, positions) as in Red-Team F27d. A snapshot '
               'restores the full object, including the userspace RNG; R7.18f is assumed to fail. Batch sybil transcripts are '
               'synthetic. Proof bytes and prover time are unchanged by these wallet rules and are not remeasured here.'),
        z3_version=z3.get_version_string())
    out['runtime_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: R7.19.2 closes SR1-F27d (0 B). Red-Team reproduced: F27d-a %d/%d, F27d-b %d/%d, overask %d/%d; literal fuzz '
          'multi-challenge %d, e+g+h+i %d. Differential vs Red-Team Fixed: %d decisions, %d mismatches. R7.19.2 targeted: '
          'pre-commit single challenge %d/%d, mid-attempt replay identical %d/%d, overask refused %d/%d. Batch: 8 openings '
          'max %d pts <= %d, 9 openings min %d pts. Fuzz solo/batch multi-challenge %d/%d, reopen-without-restore %d/%d, '
          'solo max %d pts. Disclosure q=121 ppq=2: 7 restores within ZK, 143 to interpolate; q=81: 11.'
          % (t['pre_commit_no_reseed_leak'], N, t['mid_attempt_reseed_leak'], N, t['overask_literal_over_h'], N,
             rt_fz['r719_literal']['multi_challenge_masks'], rt_fz['r718eghi']['multi_challenge_masks'],
             diff['decisions'], diff['mismatches'],
             tm['precommit_same_ctx_single_challenge'], N, tm['mid_attempt_replay_identical'], N, tm['overask_refused'], N,
             max(x[7] for x in bp), H, min(x[8] for x in bp),
             fz['solo']['multi_challenge_masks'], fz['batch']['multi_challenge_masks'],
             fz['solo']['reopen_without_restore'], fz['batch']['reopen_without_restore'],
             fz['solo']['max_points_one_mask']))
    log('done')


if __name__ == '__main__':
    main()

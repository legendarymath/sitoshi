#!/usr/bin/env python3
'''Red-Team SR1-F27d: the R7.19 frozen wallet panel never restores a snapshot.

Target. SIT-BIP-0501 R7.19 (Turn 1493) froze R7.18a-d for v0.8 and reported 0 leaks in 10,000 x 64-event
schedules. Its event model has state_loss (memory cleared, counter reset) but no snapshot restore, so the
wallet RNG never returns to an earlier state. R7.19 reopen condition 2: a conforming wallet answers one
mask under two distinct challenges.

F27d-a  Snapshot before commit, restore, recommit: R7.19's own hedged Wallet (imported unmodified) draws
        the same fresh bytes and counter, so it rebuilds the same mask and answers a second challenge.
F27d-b  Snapshot mid-attempt (after commit, before the challenge): the committed mask comes back from memory.
        R7.18f (OS reseed on restore) only changes future draws, so it does not help here.
F27d-c  R7.18c limits revealed points per commitment to h but not positions per answer. A peer asks for
        (h-1)//ppq = 1,023 positions, restores and asks again. Even under R7.18e+g (bound challenge) this
        exceeds h after one restore and gives interpolation after 17 restores, against 143 at q = 121.

Fix R7.18i (wallet rule, 0 consensus bytes): one opening per commitment, of exactly the profile's q
positions. Positions come from the protocol's Fiat-Shamir function and are recomputed by the owner.
With R7.18e+g (challenge bound to commitment and commit transcript) and R7.18h (owner-bound positions, solo
and single-holder proofs) a replay gives byte-identical answers. Batch FRI with shared positions keeps the
F27b budget (7 restores at q=121, ppq=2), which must be disclosed.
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
    sys.stderr.write('[rt-sr1f27d %6.2fs] %s' % (time.time() - T0, msg) + chr(10))


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import R7.19 (unmodified)')
R719 = load('sit_r719_for_f27d', os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_19_v08_scope_freeze.py'))
H = R719.H_PROD                    # mask degree bound h = 2048
QO, QR = R719.Q_OWNER, R719.Q_R714 # 81, 121
TRACE = R719.TRACE_DOMAIN          # |H| = 2^15
DEGP = TRACE + H                   # masked column degree bound
LDE_PAIRS = 2 ** 20
TRS = (b'tr-A', b'tr-B', b'tr-C')
N_TARGET = 12


def kmax(ppq):
    return (H - 1) // ppq


class Literal:
    '''R7.19 hedged Wallet, unmodified. Optional R7.18f: reseed from OS entropy on restore.'''

    def __init__(self, seed, ppq, ent, q, reseed_p=0.0, os_rng=None):
        self.w = R719.Wallet(seed, 'hedged', H, ppq, ent)
        self.ppq, self.q, self.reseed_p, self.os_rng = ppq, q, reseed_p, os_rng

    def state(self):
        return copy.deepcopy(self.w.__dict__)

    def load(self, st):
        self.w.__dict__ = copy.deepcopy(st)
        if self.reseed_p and self.os_rng.random() < self.reseed_p:
            self.w.ent = random.Random(self.os_rng.getrandbits(128))

    def start(self, tr):
        self.w.start()

    def bound(self):
        return None

    def bound_positions(self):
        return None

    def answer(self, c):
        return self.w.challenge(c)

    def open(self, positions):
        r = self.w.open(len(positions))
        return None if r is None else r[0]

    def abort(self):
        self.w.abort()


class Fixed:
    '''R7.18a-d + e+g (challenge = H(mask || commit transcript)), optional h (owner-bound positions) and
    i (one opening per commitment, exactly q positions). R7.18f is assumed to fail on every restore.'''

    def __init__(self, seed, ppq, ent, q, owner_bound, fixed_q):
        self.seed, self.ppq, self.ent, self.q = seed, ppq, ent, q
        self.owner_bound, self.fixed_q = owner_bound, fixed_q
        self.ctr = 0
        self.cur = None
        self.budget = (H - 1) // ppq
        self.refusals = {}

    def state(self):
        return copy.deepcopy(self.__dict__)

    def load(self, st):
        self.__dict__ = copy.deepcopy(st)

    def _ref(self, key):
        self.refusals[key] = self.refusals.get(key, 0) + 1
        return None

    def start(self, tr):
        fresh = self.ent.getrandbits(256).to_bytes(32, 'big')
        tag = self.ctr.to_bytes(8, 'big')
        self.ctr += 1
        mask = hashlib.sha256(b'SR1/R7.18d' + self.seed + fresh + tag + b'|R7.18g|' + tr).digest()
        self.cur = {'mask': mask, 'tr': tr, 'answered': False, 'opened': 0, 'opens': 0}

    def bound(self):
        if self.cur is None:
            return None
        d = hashlib.sha256(b'SIT-0501-R7.18e' + self.cur['mask'] + self.cur['tr']).digest()
        return int.from_bytes(d[:8], 'big')

    def bound_positions(self):
        if self.cur is None:
            return None
        d = hashlib.sha256(b'SIT-0501-R7.18h' + self.cur['mask'] + self.cur['tr']).digest()
        return tuple(np.random.default_rng(int.from_bytes(d[:8], 'big')).integers(0, LDE_PAIRS, self.q).tolist())

    def answer(self, c):
        if self.cur is None:
            return None
        if c != self.bound():
            return self._ref('unbound_challenge')
        self.cur['answered'] = True
        return self.cur['mask']

    def open(self, positions):
        cur = self.cur
        if cur is None or not cur['answered']:
            return None
        if self.fixed_q and (len(positions) != self.q or cur['opens'] >= 1):
            return self._ref('r718i')
        if self.owner_bound and tuple(positions) != self.bound_positions():
            return self._ref('r718h')
        if cur['opened'] + len(positions) > self.budget:
            self.cur = None
            return self._ref('r718c')
        cur['opened'] += len(positions)
        cur['opens'] += 1
        return cur['mask']

    def abort(self):
        self.cur = None


KINDS = ('r719_literal', 'r719_literal_f90', 'r718eg', 'r718egi', 'r718eghi')


def make(kind, seed, ppq, ent, q, os_rng=None):
    if kind == 'r719_literal':
        return Literal(seed, ppq, ent, q)
    if kind == 'r719_literal_f90':
        return Literal(seed, ppq, ent, q, 0.9, os_rng)
    if kind == 'r719_literal_f100':
        return Literal(seed, ppq, ent, q, 1.0, os_rng)
    if kind == 'r718eg':
        return Fixed(seed, ppq, ent, q, False, False)
    if kind == 'r718egi':
        return Fixed(seed, ppq, ent, q, False, True)
    if kind == 'r718eghi':
        return Fixed(seed, ppq, ent, q, True, True)
    raise ValueError(kind)


def targeted_wallet(kind, j, salt, ppq=2, q=QR):
    rnd = random.Random(0xF27D000 + 1000 * salt + j)
    seed = rnd.getrandbits(512).to_bytes(64, 'big')
    return make(kind, seed, ppq, random.Random(rnd.getrandbits(64)), q, os_rng=random.Random(rnd.getrandbits(64)))


def targeted():
    agg = random.Random(0x0501F27D)
    npr = np.random.default_rng(0xF27D)
    res = dict(pre_commit_no_reseed_leak=0, pre_commit_reseed_leak=0, mid_attempt_reseed_leak=0,
               overask_literal_over_h=0, overask_r718eg_over_h=0, r718egi_overask_refused=0,
               r718egi_q_restore_points=[], r718eghi_random_challenge_refused=0,
               r718eghi_replay_identical=0, r718eghi_random_positions_refused=0, r718eghi_points=[])
    for j in range(N_TARGET):
        w = targeted_wallet('r719_literal', j, 1)
        st = w.state(); w.start(b'')
        m1 = w.answer(agg.getrandbits(64))
        w.load(st); w.start(b'')
        m2 = w.answer(agg.getrandbits(64))
        res['pre_commit_no_reseed_leak'] += int(m1 is not None and m1 == m2)

        w = targeted_wallet('r719_literal_f100', j, 2)
        st = w.state(); w.start(b'')
        m1 = w.answer(agg.getrandbits(64))
        w.load(st); w.start(b'')
        m2 = w.answer(agg.getrandbits(64))
        res['pre_commit_reseed_leak'] += int(m1 is not None and m1 == m2)

        w = targeted_wallet('r719_literal_f100', j, 3)
        w.start(b''); st = w.state()
        m1 = w.answer(agg.getrandbits(64))
        w.load(st)
        m2 = w.answer(agg.getrandbits(64))
        res['mid_attempt_reseed_leak'] += int(m1 is not None and m1 == m2)

        w = targeted_wallet('r719_literal', j, 4)
        w.start(b''); w.answer(agg.getrandbits(64)); st = w.state()
        p1 = tuple(npr.integers(0, LDE_PAIRS, kmax(2)).tolist()); r1 = w.open(p1)
        w.load(st)
        p2 = tuple(npr.integers(0, LDE_PAIRS, kmax(2)).tolist()); r2 = w.open(p2)
        pts = 1 + 2 * len(set(p1) | set(p2))
        res['overask_literal_over_h'] += int(r1 is not None and r2 is not None and pts > H)

        w = targeted_wallet('r718eg', j, 5)
        w.start(TRS[0]); w.answer(w.bound()); st = w.state()
        p1 = tuple(npr.integers(0, LDE_PAIRS, kmax(2)).tolist()); r1 = w.open(p1)
        w.load(st)
        p2 = tuple(npr.integers(0, LDE_PAIRS, kmax(2)).tolist()); r2 = w.open(p2)
        pts = 1 + 2 * len(set(p1) | set(p2))
        res['overask_r718eg_over_h'] += int(r1 is not None and r2 is not None and pts > H)

        w = targeted_wallet('r718egi', j, 6)
        w.start(TRS[0]); w.answer(w.bound()); st = w.state()
        ref = w.open(tuple(npr.integers(0, LDE_PAIRS, kmax(2)).tolist())) is None
        w.load(st)
        p1 = tuple(npr.integers(0, LDE_PAIRS, QR).tolist()); r1 = w.open(p1)
        w.load(st)
        p2 = tuple(npr.integers(0, LDE_PAIRS, QR).tolist()); r2 = w.open(p2)
        res['r718egi_overask_refused'] += int(ref and r1 is not None and r2 is not None)
        res['r718egi_q_restore_points'].append(1 + 2 * len(set(p1) | set(p2)))

        w = targeted_wallet('r718eghi', j, 7)
        w.start(TRS[0]); st = w.state()
        b1 = w.bound(); m1 = w.answer(b1); bp1 = w.bound_positions(); o1 = w.open(bp1)
        w.load(st)
        rr = w.answer(agg.getrandbits(64)) is None
        m2 = w.answer(w.bound()); bp2 = w.bound_positions()
        rp = w.open(tuple(npr.integers(0, LDE_PAIRS, QR).tolist())) is None
        o2 = w.open(bp2)
        res['r718eghi_random_challenge_refused'] += int(rr)
        res['r718eghi_replay_identical'] += int(m1 == m2 and bp1 == bp2 and o1 is not None and o2 is not None)
        res['r718eghi_random_positions_refused'] += int(rp)
        res['r718eghi_points'].append(1 + 2 * len(set(bp1) | set(bp2)))
    return res


def fuzz(kind, sequences, events, seed):
    rnd = random.Random(seed)
    tot = dict(kind=kind, sequences=sequences, events=0, snapshots=0, restores=0, starts=0, answered=0,
               refused=0, opens_accepted=0, multi_challenge_masks=0, over_budget_masks=0,
               sequences_with_leak=0, max_points_one_mask=0, min_opens_at_over_budget=None,
               r718i_budget_violations=0)
    for _ in range(sequences):
        ppq = rnd.choice((1, 2))
        q = rnd.choice((QO, QR))
        sb = rnd.getrandbits(512).to_bytes(64, 'big')
        w = make(kind, sb, ppq, random.Random(rnd.getrandbits(64)), q, os_rng=random.Random(rnd.getrandbits(64)))
        npr = np.random.default_rng(rnd.getrandbits(63))
        snaps, chal, pos, opens = [], {}, {}, {}
        for _ in range(events):
            tot['events'] += 1
            u = rnd.random()
            if u < 0.12:
                snaps.append(w.state()); tot['snapshots'] += 1
            elif u < 0.24:
                if snaps:
                    w.load(snaps[rnd.randrange(len(snaps))]); tot['restores'] += 1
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
                bp = w.bound_positions()
                if bp is not None and rnd.random() < 0.5:
                    p = bp
                else:
                    k = q if rnd.random() < 0.65 else kmax(ppq)
                    p = tuple(npr.integers(0, LDE_PAIRS, k).tolist())
                m = w.open(p)
                if m is None:
                    tot['refused'] += 1
                else:
                    tot['opens_accepted'] += 1
                    opens[m] = opens.get(m, 0) + 1
                    pos.setdefault(m, set()).update(p)
            else:
                w.abort()
        leak = False
        for m in set(chal) | set(pos):
            n = ppq * len(pos.get(m, ())) + len(chal.get(m, ()))
            tot['max_points_one_mask'] = max(tot['max_points_one_mask'], n)
            if len(chal.get(m, ())) >= 2:
                tot['multi_challenge_masks'] += 1
                leak = True
            if n > H:
                tot['over_budget_masks'] += 1
                leak = True
                o = opens.get(m, 0)
                mo = tot['min_opens_at_over_budget']
                tot['min_opens_at_over_budget'] = o if mo is None else min(mo, o)
                if kind in ('r718egi', 'r718eghi') and o < (H - 1) // (ppq * q) + 1:
                    tot['r718i_budget_violations'] += 1
        if leak:
            tot['sequences_with_leak'] += 1
    return tot


def production():
    rows = []
    for q in (QO, QR):
        for ppq in (1, 2):
            per = ppq * q
            per_o = ppq * kmax(ppq)
            rows.append(dict(queries=q, points_per_query=ppq,
                             r718i_restores_within_zk=(H - 1 - per) // per,
                             r718i_restores_to_interpolate=-(-(DEGP - 1) // per) - 1,
                             overask_positions_per_answer=kmax(ppq),
                             overask_restores_within_zk=(H - 1 - per_o) // per_o,
                             overask_restores_to_interpolate=-(-(DEGP - 1) // per_o) - 1,
                             r718h_points_any_restores=per + 1))
    return rows


def chk(*fs):
    s = z3.Solver()
    s.add(*fs)
    return str(s.check())


def z3_lemmas():
    k, r, ppq = z3.Ints('k r ppq')
    I = z3.IntSort()
    bind = z3.Function('bind', I, I, I)
    posf = z3.Function('pos', I, I, I)
    m1, m2, t1, t2, c1, c2, p1, p2 = z3.Ints('m1 m2 t1 t2 c1 c2 p1 p2')
    per_o = 2 * kmax(2)
    return {
        'r718c_admits_one_answer_of_kmax_positions_ppq2': chk(ppq == 2, k == (H - 1) // 2, 1 + ppq * k <= H),
        'r718c_admits_kmax_plus_one_ppq2': chk(ppq == 2, k == (H - 1) // 2 + 1, 1 + ppq * k <= H),
        'overask_one_restore_within_h': chk(ppq == 2, k == (H - 1) // 2, 1 + 2 * ppq * k <= H),
        'overask_interpolate_below_17_restores': chk(r >= 0, r < 17, 1 + per_o * (r + 1) >= DEGP),
        'overask_interpolate_at_17_restores': chk(r == 17, 1 + per_o * (r + 1) >= DEGP),
        'r718i_q121_ppq2_7_restores_within_h': chk(r == 7, 1 + 2 * QR * (r + 1) <= H),
        'r718i_q121_ppq2_8_restores_within_h': chk(r == 8, 1 + 2 * QR * (r + 1) <= H),
        'r718f_mid_attempt_restored_mask_two_challenges': chk(m1 == m2, c1 != c2),
        'r718eg_one_mask_two_challenges': chk(m1 == m2, t1 == t2, c1 == bind(m1, t1), c2 == bind(m2, t2), c1 != c2),
        'r718h_one_mask_two_position_sets': chk(m1 == m2, t1 == t2, p1 == posf(m1, t1), p2 == posf(m2, t2), p1 != p2),
    }


Z3_EXPECTED = {
    'r718c_admits_one_answer_of_kmax_positions_ppq2': 'sat',
    'r718c_admits_kmax_plus_one_ppq2': 'unsat',
    'overask_one_restore_within_h': 'unsat',
    'overask_interpolate_below_17_restores': 'unsat',
    'overask_interpolate_at_17_restores': 'sat',
    'r718i_q121_ppq2_7_restores_within_h': 'sat',
    'r718i_q121_ppq2_8_restores_within_h': 'unsat',
    'r718f_mid_attempt_restored_mask_two_challenges': 'sat',
    'r718eg_one_mask_two_challenges': 'unsat',
    'r718h_one_mask_two_position_sets': 'unsat',
}


def main():
    log('reproduce R7.19 hedged panel (10,000 x 64, no snapshots)')
    repro = R719.run_panel('hedged', 10000, 64, 0x5019)
    need(repro['sequences_with_leak'] == 0, 'R7.19 reproduction leaked: %s' % repro['sequences_with_leak'])

    log('targeted F27d panels, %d owners' % N_TARGET)
    t = targeted()
    need(t['pre_commit_no_reseed_leak'] == N_TARGET, 'F27d-a pre-commit leak %d' % t['pre_commit_no_reseed_leak'])
    need(t['pre_commit_reseed_leak'] == 0, 'R7.18f control leaked %d' % t['pre_commit_reseed_leak'])
    need(t['mid_attempt_reseed_leak'] == N_TARGET, 'F27d-b mid-attempt leak %d' % t['mid_attempt_reseed_leak'])
    need(t['overask_literal_over_h'] == N_TARGET, 'F27d-c literal overask %d' % t['overask_literal_over_h'])
    need(t['overask_r718eg_over_h'] == N_TARGET, 'F27d-c R7.18e+g overask %d' % t['overask_r718eg_over_h'])
    need(t['r718egi_overask_refused'] == N_TARGET, 'R7.18i overask not refused %d' % t['r718egi_overask_refused'])
    need(max(t['r718egi_q_restore_points']) <= 1 + 2 * 2 * QR, 'R7.18i q-restore points too high')
    need(t['r718eghi_random_challenge_refused'] == N_TARGET, 'R7.18e+g random challenge accepted')
    need(t['r718eghi_replay_identical'] == N_TARGET, 'R7.18e+g+h replay not identical')
    need(t['r718eghi_random_positions_refused'] == N_TARGET, 'R7.18h random positions accepted')
    need(max(t['r718eghi_points']) <= 1 + 2 * QR, 'R7.18h points exceed 1+2q')

    log('snapshot fuzz (4,000 x 64 events per wallet)')
    fz = {}
    for i, kind in enumerate(KINDS):
        fz[kind] = fuzz(kind, 4000, 64, 0xF27D500 + i)
        log('  %s done' % kind)
    need(fz['r719_literal']['multi_challenge_masks'] > 0, 'literal R7.19 fuzz found no multi-challenge mask')
    need(fz['r719_literal_f90']['multi_challenge_masks'] > 0, 'R7.19+f90 fuzz found no multi-challenge mask')
    for kind in ('r718eg', 'r718egi', 'r718eghi'):
        need(fz[kind]['multi_challenge_masks'] == 0, '%s multi-challenge %d' % (kind, fz[kind]['multi_challenge_masks']))
    need(fz['r718egi']['r718i_budget_violations'] == 0, 'R7.18i budget violations')
    need(fz['r718eghi']['over_budget_masks'] == 0, 'R7.18e+g+h+i over budget %d' % fz['r718eghi']['over_budget_masks'])
    need(fz['r718eghi']['max_points_one_mask'] <= 1 + 2 * QR, 'R7.18e+g+h+i max points %d' % fz['r718eghi']['max_points_one_mask'])

    log('production arithmetic + z3')
    prod = production()
    p = next(r for r in prod if r['queries'] == QR and r['points_per_query'] == 2)
    need(p['r718i_restores_within_zk'] == 7 and p['r718i_restores_to_interpolate'] == 143, 'R7.18i q121 budget %s' % p)
    need(p['overask_restores_within_zk'] == 0 and p['overask_restores_to_interpolate'] == 17, 'overask budget %s' % p)
    z = z3_lemmas()
    for key, want in Z3_EXPECTED.items():
        need(z.get(key) == want, 'z3 %s: %s != %s' % (key, z.get(key), want))

    out = dict(
        target='SIT-BIP-0501 R7.19 v0.8 freeze (R7.18a-d) and Red-Team R7.18e+g',
        finding_ids=['SR1-F27d-a pre-commit snapshot: R7.19 Wallet rebuilds the same mask',
                     'SR1-F27d-b mid-attempt snapshot: restored mask answers a second challenge despite R7.18f',
                     'SR1-F27d-c R7.18c allows (h-1)//ppq positions per answer: 0 restores within ZK, 17 to interpolate'],
        r719_reproduction=repro, targeted=t, fuzz=fz, production=prod, z3=z, z3_expected=Z3_EXPECTED,
        fix={'R7.18e+g': 'challenge = H(SIT-0501-R7.18e || commitment || commit transcript absorbed by the mask PRF); supplied context ignored',
             'R7.18h': 'solo and single-holder proofs: positions = H(SIT-0501-R7.18h || commitment || transcript)',
             'R7.18i': 'one opening per commitment of exactly the profile q positions, recomputed by the owner from the protocol FS function',
             'R7.18f': 'keep OS reseed on restore; it covers only pre-commit snapshots',
             'R7.19_panel': 'freeze panel must add snapshot and restore events that bring back RNG state and attempt state',
             'batch_disclosure': 'shared-position batch FRI keeps F27b: 7 restores within ZK at q=121 ppq=2, 11 at q=81',
             'consensus_bytes': 0},
        scope=('R7.19 imported unmodified; its Wallet abstracts a proof attempt as (mask digest, challenge, revealed-point count). '
               'A snapshot restores the full wallet object, including the userspace RNG. Two challenges on one mask give the seed by '
               'F26a algebra (Turns 1484, 1496). Over-h counts lose perfect ZK; interpolation needs |H|+h = 34,816 points. '
               'Fixed-wallet rules are written from text here, not imported. Proof bytes and prover time for R7.18h/i are unmeasured.'),
        z3_version=z3.get_version_string())
    out['elapsed_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: VETO stays on SIT-BIP-0501. R7.19 panel reproduced (%d/%d leaks without snapshots). SR1-F27d: R7.19 Wallet '
          'pre-commit restore leaks %d/%d (R7.18f control %d/%d); mid-attempt restore with reseed leaks %d/%d; 1,023-position '
          'overask exceeds h after one restore %d/%d literal, %d/%d under R7.18e+g. R7.18i refuses overask %d/%d; R7.18e+g+h+i '
          'replay identical %d/%d. Fuzz multi-challenge masks: literal %d, literal+f90 %d, e+g %d, e+g+i %d, e+g+h+i %d; '
          'e+g+h+i over-h %d, max %d points. q=121 ppq=2: R7.18i 7 restores within ZK / 143 to interpolate; overask 0 / 17.'
          % (repro['sequences_with_leak'], repro['sequences'],
             t['pre_commit_no_reseed_leak'], N_TARGET, t['pre_commit_reseed_leak'], N_TARGET,
             t['mid_attempt_reseed_leak'], N_TARGET, t['overask_literal_over_h'], N_TARGET,
             t['overask_r718eg_over_h'], N_TARGET, t['r718egi_overask_refused'], N_TARGET,
             t['r718eghi_replay_identical'], N_TARGET,
             fz['r719_literal']['multi_challenge_masks'], fz['r719_literal_f90']['multi_challenge_masks'],
             fz['r718eg']['multi_challenge_masks'], fz['r718egi']['multi_challenge_masks'],
             fz['r718eghi']['multi_challenge_masks'], fz['r718eghi']['over_budget_masks'],
             fz['r718eghi']['max_points_one_mask']))
    log('done')


if __name__ == '__main__':
    main()

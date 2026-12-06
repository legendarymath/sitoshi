#!/usr/bin/env python3
'''SIT-BIP-0501 R7.19.4: close Red-Team SR1-F29 (pre-attempt image replay in batch FRI). 0 consensus bytes.

Red-Team Turn 1522 (SR1-F29): R7.19.2f sends only wallets that can be restored MID-attempt to the solo profile.
If the R7.19.2e OS reseed fails (R7.19.2's own scope assumption), a VM image saved BEFORE the attempt replays the
same fresh bytes, mask, (C1, C2) and challenge, while a sybil-swapped joint transcript picks q new batch positions
per restore. The union of revealed points passes h after 8 restores at q=121, ppq=2.

Rule text (R7.19.4 = Red-Team erratum R7.19.2h, adopted unchanged, made fail-closed):
  R7.19.4a (h1) Batch FRI is permitted only if start() draws the owner's fresh bytes from a source that a snapshot
           cannot capture (vmgenid-triggered kernel reseed, or a hardware TRNG read inside start()). A wallet that
           cannot establish this MUST run the solo/single-holder profile. Reference behaviour: at construction the
           wallet snapshots itself, draws, restores and draws again. Equal draws (source captured) or no source
           at all force mode := solo.
  R7.19.4b (h2) The R7.19.2f disclosure floor((h-1-ppq*q)/(ppq*q)) counts restores of ANY image predating the
           release of (C1_j, C2_j), not only in-flight restores: a=2 gives 7 (q=121) / 11 (q=81); a=4 (R7.19.3)
           gives 3 / 5.
  R7.19.4c Solo rules R7.19.2a-d are unchanged. A downgraded wallet is byte-identical to an R7.19.2 solo wallet.
Scope: the self-test models in-process capture only. Whether a platform source survives a whole-VM snapshot is
a platform attestation (vmgenid / TRNG) that this script does not test.
'''
import copy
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
    sys.stderr.write('[r7.19.4 %6.2fs] %s\n' % (time.time() - T0, msg))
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


log('import Red-Team SR1-F29 audit (unmodified; it loads R7.19.2 -> F27d -> R7.19)')
F29 = load('rt_sr1f29_for_r7194',
           os.path.join(ROOT, 'implementation', 'redteam', 'sit_bip_0501_r7192_f29_precommit_image_batch_audit.py'))
R = F29.R
H, QO, QR, DEGP, LDE, N, TRS = R.H, R.QO, R.QR, R.DEGP, R.LDE, R.N, R.TRS
CONFIGS = [(2, QO), (2, QR), (4, QO), (4, QR)]


def budget(ppq, q):
    per = ppq * q
    return (H - 1 - per) // per


class ExternalEntropy:
    '''Entropy outside the wallet object (vmgenid reseed / TRNG). state() never serialises it.'''

    def __init__(self, seed):
        self._r = random.Random(seed)

    def __call__(self, wallet, n):
        return self._r.getrandbits(8 * n).to_bytes(n, 'big')


class InStateEntropy:
    '''Negative control: a source that lives in the wallet state (userspace RNG), so a snapshot captures it.'''

    def __call__(self, wallet, n):
        return wallet.ent.getrandbits(8 * n).to_bytes(n, 'big')


class R7194Wallet(R.R7192Wallet):
    def __init__(self, seed, ppq, ent, q, mode, ext=None):
        super().__init__(seed, ppq, ent, q, mode)
        self.requested_mode = mode
        self.downgraded = False
        self._ext = None
        if mode == 'batch':
            if ext is not None and self._ext_survives_restore(ext):
                self._ext = ext
            else:
                self.mode = 'solo'
                self.downgraded = True

    def state(self):
        return copy.deepcopy({k: v for k, v in self.__dict__.items() if k != '_ext'})

    def load(self, st):
        ext = self.__dict__.get('_ext')
        self.__dict__ = copy.deepcopy(st)
        self._ext = ext

    def _ext_survives_restore(self, ext):
        self._ext = ext
        st = self.state()
        a = ext(self, 32)
        self.load(st)
        b = ext(self, 32)
        self.load(st)
        self._ext = None
        return a != b

    def start(self, ctx):
        if self._ext is not None:
            fresh = self._ext(self, 32)
        else:
            fresh = self.ent.getrandbits(256).to_bytes(32, 'big')
        tag = self.ctr.to_bytes(8, 'big')
        self.ctr += 1
        mask = R.hb(b'SIT-0501-R7.19.2/mask', self.seed, fresh, tag, ctx)
        c1 = R.hb(b'SIT-0501/C1', mask)
        beta = R.hb(b'SIT-0501-R7.19.1b/beta', c1, ctx)
        c2 = R.hb(b'SIT-0501/C2', mask, beta)
        self.cur = dict(mask=mask, ctx=ctx, c1=c1, c2=c2, answered=False, opens=0)
        return (c1, c2)


def make_ext(kind, j):
    if kind == 'external':
        return ExternalEntropy(0x7194E000 + j)
    if kind == 'in_state':
        return InStateEntropy()
    return None


def owner(j, mode, q, ppq, ext_kind):
    rnd = random.Random(0xF29000 + j)
    seed = rnd.getrandbits(512).to_bytes(64, 'big')
    es = rnd.getrandbits(64)
    return R7194Wallet(seed, ppq, random.Random(es), q, mode, make_ext(ext_kind, j))


def panel_image(q, ppq, ext_kind, restores):
    rows = []
    for j in range(N):
        w = owner(j, 'batch', q, ppq, ext_kind)
        image = w.state()
        masks, chal, per_mask = set(), {}, {}
        refused, first_over_h = 0, None
        for r in range(restores):
            w.load(image)
            com = w.start(TRS[0])
            z = w.bound()
            m = w.answer(z)
            joint = (com,) + F29.syb(r, j)
            p = w.bound_positions(joint)
            o = w.open(p, joint)
            if m is None or o is None or o != m:
                refused += 1
                continue
            masks.add(m)
            chal.setdefault(m, set()).add(z)
            per_mask.setdefault(m, set()).update(p)
            if first_over_h is None and 1 + ppq * len(per_mask[m]) > H:
                first_over_h = r
        rows.append(dict(effective_mode=w.mode, downgraded=w.downgraded, masks=len(masks),
                         max_challenges_per_mask=max(len(v) for v in chal.values()) if chal else 0,
                         refused=refused, first_over_h=first_over_h,
                         max_points_one_mask=max(1 + ppq * len(v) for v in per_mask.values()) if per_mask else 0))
    return rows


def differential_downgrade(sequences, events, seed):
    '''Downgraded batch wallet (captured source) vs R7.19.2 solo wallet: exact output equality.'''
    rnd = random.Random(seed)
    res = dict(sequences=sequences, calls=0, diffs=0, downgraded=0)
    for s in range(sequences):
        ppq = rnd.choice((2, 4))
        q = rnd.choice((QO, QR))
        sb = rnd.getrandbits(512).to_bytes(64, 'big')
        es = rnd.getrandbits(64)
        a = R.R7192Wallet(sb, ppq, random.Random(es), q, 'solo')
        b = R7194Wallet(sb, ppq, random.Random(es), q, 'batch', InStateEntropy() if s % 2 else None)
        res['downgraded'] += int(b.downgraded and b.mode == 'solo')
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
                ra, rb = a.start(tr), b.start(tr)
            elif u < 0.64:
                c = a.bound() if rnd.random() < 0.7 else rnd.getrandbits(64)
                ra, rb = a.answer(c), b.answer(c)
            elif u < 0.92:
                com = a.commitment()
                joint = None if com is None else (com,) + F29.syb(rnd.randrange(64), s % 256)
                if rnd.random() < 0.6:
                    p = a.bound_positions(joint) or ()
                else:
                    p = tuple(npr.integers(0, LDE, q).tolist())
                ra, rb = a.open(p, joint), b.open(p, joint)
            else:
                a.abort()
                b.abort()
            if ra != 'skip':
                res['calls'] += 1
                res['diffs'] += int(ra != rb)
    return res


def fuzz(kind, sequences, events, seed):
    rnd = random.Random(seed)
    tot = dict(kind=kind, sequences=sequences, not_batch=0, snapshots=0, restores=0, starts=0, opens_accepted=0,
               refused=0, masks_opened=0, multi_challenge_masks=0, reopened_masks=0, max_openings_one_mask=0,
               max_points_one_mask=0, over_h_masks=0, over_h_within_budget_openings=0)
    for s in range(sequences):
        ppq = rnd.choice((2, 4))
        q = rnd.choice((QO, QR))
        w = R7194Wallet(rnd.getrandbits(512).to_bytes(64, 'big'), ppq, random.Random(rnd.getrandbits(64)), q,
                        'batch', ExternalEntropy(rnd.getrandbits(64)))
        tot['not_batch'] += int(w.mode != 'batch')
        npr = np.random.default_rng(rnd.getrandbits(63))
        snaps, chal, pos, opens = [], {}, {}, {}
        for _ in range(events):
            u = rnd.random()
            if u < 0.12:
                if kind == 'any_snapshot' or w.cur is None or w.cur['opens'] >= 1:
                    snaps.append(w.state())
                    tot['snapshots'] += 1
            elif u < 0.24:
                if snaps:
                    w.load(snaps[rnd.randrange(len(snaps))])
                    tot['restores'] += 1
            elif u < 0.40:
                w.start(TRS[rnd.randrange(3)])
                tot['starts'] += 1
            elif u < 0.62:
                b = w.bound()
                c = b if (b is not None and rnd.random() < 0.75) else rnd.getrandbits(64)
                m = w.answer(c)
                if m is None:
                    tot['refused'] += 1
                else:
                    chal.setdefault(m, set()).add(c)
            elif u < 0.92:
                com = w.commitment()
                joint = None if com is None else (com,) + F29.syb(rnd.randrange(64), s % 256)
                bp = w.bound_positions(joint)
                if bp is not None and rnd.random() < 0.7:
                    p = bp
                else:
                    p = tuple(npr.integers(0, LDE, q).tolist())
                m = w.open(p, joint)
                if m is None:
                    tot['refused'] += 1
                else:
                    tot['opens_accepted'] += 1
                    opens[m] = opens.get(m, 0) + 1
                    pos.setdefault(m, set()).update(p)
            else:
                w.abort()
        bud = budget(ppq, q)
        for m in set(chal) | set(pos):
            n = 1 + ppq * len(pos.get(m, ()))
            k = opens.get(m, 0)
            tot['masks_opened'] += int(k > 0)
            tot['multi_challenge_masks'] += int(len(chal.get(m, ())) >= 2)
            tot['reopened_masks'] += int(k >= 2)
            tot['max_openings_one_mask'] = max(tot['max_openings_one_mask'], k)
            tot['max_points_one_mask'] = max(tot['max_points_one_mask'], n)
            if n > H:
                tot['over_h_masks'] += 1
                if k <= bud + 1:
                    tot['over_h_within_budget_openings'] += 1
    return tot


def chk(*fs):
    s = z3.Solver()
    s.add(*fs)
    return str(s.check())


def z3_lemmas():
    r, x, a = z3.Ints('r x a')
    out, exp = {}, {}
    for (pp, q) in CONFIGS:
        b = budget(pp, q)
        k1 = 'a%d_q%d_%d_image_restores_within_h' % (pp, q, b)
        k2 = 'a%d_q%d_%d_image_restores_within_h' % (pp, q, b + 1)
        out[k1] = chk(r == b, 1 + pp * q * (r + 1) <= H)
        out[k2] = chk(r == b + 1, 1 + pp * q * (r + 1) <= H)
        exp[k1], exp[k2] = 'sat', 'unsat'
    I = z3.IntSort()
    MASK = z3.Function('mask', I, I, I, I)
    s_, f1, f2, c = z3.Ints('s f1 f2 c')
    out['captured_source_replay_distinct_mask'] = chk(f1 == f2, MASK(s_, f1, c) != MASK(s_, f2, c))
    exp['captured_source_replay_distinct_mask'] = 'unsat'
    out['downgraded_solo_attempt_over_h'] = chk(z3.Or([z3.And(a == pp, x == q) for (pp, q) in CONFIGS]), 1 + a * x > H)
    exp['downgraded_solo_attempt_over_h'] = 'unsat'
    return out, exp


def main():
    log('reproduce Red-Team F29 (unmodified functions) and R7.19.2 z3')
    A = F29.panel_image_batch(False, 400)
    a_leak = sum(1 for x in A if x['masks'] == 1 and x['challenges_per_mask'] == 1 and x['refused'] == 0
                 and x['restores_to_exceed_h'] is not None and 8 <= x['restores_to_exceed_h'] <= 12)
    need(a_leak == N, 'F29-A not reproduced %d/%d' % (a_leak, N))
    B = F29.panel_image_batch(True, 20)
    b_ok = sum(1 for x in B if x['masks'] == 20 and x['max_points_one_mask'] <= 1 + 2 * QR)
    need(b_ok == N, 'F29-B reseed control not reproduced %d/%d' % (b_ok, N))
    fz_rt = F29.z3_lemmas()
    need(fz_rt == F29.Z3_EXPECTED, 'F29 z3 not reproduced')
    rz = R.z3_lemmas()
    need(rz == R.Z3_EXPECTED, 'R7.19.2 z3 not reproduced')
    need(budget(2, QR) == 7 and budget(2, QO) == 11 and budget(4, QR) == 3 and budget(4, QO) == 5, 'budget table')

    log('F29 image panels on R7.19.4: external / in-state / none, a = 2, 4; q = 81, 121')
    panels, summary = {}, {}
    for (pp, q) in CONFIGS:
        key = 'a%d_q%d' % (pp, q)
        ext = panel_image(q, pp, 'external', 60)
        cap = panel_image(q, pp, 'in_state', 40)
        non = panel_image(q, pp, 'none', 40)
        panels[key] = dict(external=ext, in_state=cap, none=non)
        e_ok = sum(1 for x in ext if x['effective_mode'] == 'batch' and not x['downgraded'] and x['masks'] == 60
                   and x['max_challenges_per_mask'] == 1 and x['refused'] == 0 and x['first_over_h'] is None
                   and x['max_points_one_mask'] <= 1 + pp * q)
        c_ok = sum(1 for x in cap if x['effective_mode'] == 'solo' and x['downgraded'] and x['masks'] == 1
                   and x['refused'] == 0 and x['max_points_one_mask'] == 1 + pp * q and x['first_over_h'] is None)
        n_ok = sum(1 for x in non if x['effective_mode'] == 'solo' and x['downgraded'] and x['masks'] == 1
                   and x['refused'] == 0 and x['max_points_one_mask'] == 1 + pp * q and x['first_over_h'] is None)
        summary[key] = dict(external_ok=e_ok, in_state_downgraded_ok=c_ok, none_downgraded_ok=n_ok,
                            budget_image_restores=budget(pp, q), solo_points=1 + pp * q)
        need(e_ok == N, '%s external %d/%d' % (key, e_ok, N))
        need(c_ok == N, '%s in-state downgrade %d/%d' % (key, c_ok, N))
        need(n_ok == N, '%s no-source downgrade %d/%d' % (key, n_ok, N))

    log('differential: downgraded batch wallet vs R7.19.2 solo (exact outputs)')
    diff = differential_downgrade(600, 64, 0x7194D1F)
    need(diff['diffs'] == 0, 'downgrade differential diffs %d' % diff['diffs'])
    need(diff['downgraded'] == diff['sequences'], 'not all control wallets downgraded')

    log('fuzz: batch + external source, pre-attempt-only and any snapshots')
    fz = {}
    for i, kind in enumerate(('pre_attempt_only', 'any_snapshot')):
        fz[kind] = fuzz(kind, 2000, 64, 0x7194F00 + i)
        log('  %s done' % kind)
    for kind in fz:
        need(fz[kind]['not_batch'] == 0, '%s external source downgraded' % kind)
        need(fz[kind]['multi_challenge_masks'] == 0, '%s multi-challenge' % kind)
        need(fz[kind]['over_h_within_budget_openings'] == 0, '%s over h within budget' % kind)
        need(fz[kind]['restores'] > 0 and fz[kind]['opens_accepted'] > 0, '%s not exercised' % kind)
    pa = fz['pre_attempt_only']
    need(pa['reopened_masks'] == 0 and pa['over_h_masks'] == 0, 'pre-attempt fuzz reopened %d over_h %d'
         % (pa['reopened_masks'], pa['over_h_masks']))

    z, zexp = z3_lemmas()
    need(z == zexp, 'z3 %s' % z)

    out = dict(
        spec='SIT-BIP-0501 R7.19.4: Red-Team R7.19.2h adopted unchanged, fail-closed; closes SR1-F29; 0 consensus bytes',
        rule={'R7.19.4a': 'batch FRI only if start() draws fresh bytes from a source a snapshot cannot capture; otherwise mode := solo (self-test: snapshot, draw, restore, draw; equal or absent => solo)',
              'R7.19.4b': 'disclosure floor((h-1-ppq*q)/(ppq*q)) counts restores of any image predating release of (C1_j, C2_j): a2 7/11, a4 3/5 (q=121/81)',
              'R7.19.4c': 'solo rules R7.19.2a-d unchanged; downgraded wallet byte-identical to R7.19.2 solo',
              'consensus_bytes': 0},
        reproduced=dict(f29_A_restores_to_exceed_h=[x['restores_to_exceed_h'] for x in A], f29_A_leaks=a_leak,
                        f29_B_reseed_ok=b_ok, f29_z3_match=(fz_rt == F29.Z3_EXPECTED), r7192_z3_match=(rz == R.Z3_EXPECTED)),
        image_panel_summary=summary, differential_downgrade=diff, fuzz=fz, z3=z, z3_expected=zexp,
        residual='mid-attempt snapshots in batch mode still replay one mask; R7.19.2f disclosure and the solo requirement for mid-attempt-restorable wallets stand',
        scope='The self-test detects in-process capture only. Whole-VM capture of a platform source is a platform attestation (vmgenid/TRNG) and is not tested. Sybil transcripts are synthetic. Proof bytes are unchanged.',
        z3_version=z3.get_version_string())
    out['runtime_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: R7.19.4 closes SR1-F29 (0 B). F29 reproduced %d/%d (restores to >h %s). External source: 0/%d owners >h in 60 '
          'image restores at a2q81/a2q121/a4q81/a4q121. Captured/absent source downgraded to solo %d/%d each, exact '
          'match vs R7.19.2 solo over %d calls (%d diffs). Pre-attempt fuzz reopened %d, over_h %d; any-snapshot over_h '
          'within budget %d. Per-image budget a2 %d/%d, a4 %d/%d.'
          % (a_leak, N, sorted(set(x['restores_to_exceed_h'] for x in A)), N, N, N, diff['calls'], diff['diffs'],
             pa['reopened_masks'], pa['over_h_masks'], fz['any_snapshot']['over_h_within_budget_openings'],
             budget(2, QR), budget(2, QO), budget(4, QR), budget(4, QO)))
    log('done')


if __name__ == '__main__':
    main()

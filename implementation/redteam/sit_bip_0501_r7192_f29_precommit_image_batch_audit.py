#!/usr/bin/env python3
'''Red-Team SR1-F29: SIT-BIP-0501 R7.19.2 batch-profile scope gap (pre-attempt snapshot images).

R7.19.2f (Turn 1513) requires the solo/single-holder profile only for wallets that can be snapshot-restored
MID-attempt, and budgets batch FRI at floor((h-1-ppq*q)/(ppq*q)) restores "of one in-flight attempt".
R7.19.2's own scope assumes the R7.19.2e OS reseed fails (userspace RNG restored).  Under that assumption a
wallet image saved BEFORE the attempt starts (VM image, emulator snapshot, kernel CSPRNG restored without vmgenid)
replays: same fresh bytes, same ctr, same ctx -> same mask, same (C1, C2), same DEEP challenge.  The
multi-challenge detector never fires, but each restore opens q new batch positions picked by a sybil-swapped joint
transcript, so the union of revealed points grows exactly like the disclosed in-flight case, in a deployment that
R7.19.2f classifies as batch-eligible.

This audit imports R7.19.2 unmodified, reproduces its targeted panels, a differential slice and its Z3 lemmas, and then:
  A  batch, pre-attempt image, no reseed: masks/challenges per owner and restores until > h (target 1/1, 8..12)
  B  batch, pre-attempt image, reseed on restore (control): fresh mask each restore, <= 1+2q points per mask
  C  solo, pre-attempt image, no reseed: byte-identical replay, <= 1+2q points
  D  solo, post-round-3 snapshot (F27e-a on R7.19.2), 20 restores: identical positions, foreign q-sets refused
Erratum R7.19.2h (0 consensus bytes):
  h1 batch FRI is permitted only if every restore path reseeds the owner's fresh bytes from entropy the snapshot
     cannot capture (e.g. vmgenid-triggered kernel reseed or hardware TRNG read at start()); otherwise solo/single-holder.
  h2 the R7.19.2f budget counts restores of ANY image predating the release of (C1_j, C2_j), not only in-flight ones.
'''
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
    sys.stderr.write('[rt-sr1f29 %6.2fs] %s\n' % (time.time() - T0, msg))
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


log('import R7.19.2 (unmodified; it loads Red-Team F27d -> R7.19)')
R = load('r7192_for_rt_f29', os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_19_2_snapshot_restore_closure.py'))
H, QO, QR, DEGP, LDE, N, TRS = R.H, R.QO, R.QR, R.DEGP, R.LDE, R.N, R.TRS
W = R.R7192Wallet


def syb(r, j):
    return tuple((R.hb(b'f29-sybil', r.to_bytes(4, 'big'), bytes([j % 256, k]), b'1'),
                  R.hb(b'f29-sybil', r.to_bytes(4, 'big'), bytes([j % 256, k]), b'2')) for k in range(11))


def owner(j, mode, q=None):
    rnd = random.Random(0xF29000 + j)
    seed = rnd.getrandbits(512).to_bytes(64, 'big')
    es = rnd.getrandbits(64)
    return W(seed, 2, random.Random(es), q or QR, mode)


def reseed(w):
    w.ent = random.Random(os.urandom(16))


def panel_image_batch(do_reseed, cap):
    out = []
    for j in range(N):
        w = owner(j, 'batch')
        image = w.state()
        masks, chals, union = set(), set(), set()
        per_mask = {}
        first_over_h = None
        first_degp = None
        refused = 0
        for r in range(cap):
            w.load(image)
            if do_reseed:
                reseed(w)
            com = w.start(TRS[0])
            z = w.bound()
            m = w.answer(z)
            joint = (com,) + syb(r, j)
            p = w.bound_positions(joint)
            o = w.open(p, joint)
            if m is None or o is None or o != m:
                refused += 1
                continue
            masks.add(m)
            chals.add((m, z))
            per_mask.setdefault(m, set()).update(p)
            union.update(p)
            pts = 1 + 2 * len(per_mask[m])
            if first_over_h is None and pts > H:
                first_over_h = r
            if first_degp is None and pts >= DEGP:
                first_degp = r
            if not do_reseed and first_over_h is not None and (first_degp is not None or r > 160):
                break
        out.append(dict(masks=len(masks), challenges_per_mask=max(
            sum(1 for (mm, _) in chals if mm == m) for m in masks) if masks else 0,
            refused=refused, restores_to_exceed_h=first_over_h, restores_to_degp=first_degp,
            max_points_one_mask=max(1 + 2 * len(v) for v in per_mask.values()) if per_mask else 0))
    return out


def panel_solo_image(cap):
    out = []
    for j in range(N):
        w = owner(j, 'solo')
        image = w.state()
        masks, pos_sets, union = set(), set(), set()
        ok = True
        for r in range(cap):
            w.load(image)
            w.start(TRS[0])
            m = w.answer(w.bound())
            p = w.bound_positions()
            o = w.open(p)
            ok = ok and m is not None and o == m
            masks.add(m)
            pos_sets.add(p)
            union.update(p)
        out.append(dict(ok=ok, masks=len(masks), position_sets=len(pos_sets), points=1 + 2 * len(union)))
    return out


def panel_solo_post_round3(cap):
    npr = np.random.default_rng(0xF29D)
    out = []
    for j in range(N):
        w = owner(j, 'solo')
        w.start(TRS[0])
        m0 = w.answer(w.bound())
        st = w.state()
        pos_sets, union, foreign_refused, ok = set(), set(), 0, True
        for r in range(cap):
            w.load(st)
            reseed(w)  # R7.19.2e working: irrelevant after commit, as F27e-a showed
            foreign = tuple(npr.integers(0, LDE, QR).tolist())
            foreign_refused += int(w.open(foreign) is None)
            w.load(st)
            p = w.bound_positions()
            o = w.open(p)
            ok = ok and o == m0
            pos_sets.add(p)
            union.update(p)
        out.append(dict(ok=ok, position_sets=len(pos_sets), foreign_refused=foreign_refused,
                        points=1 + 2 * len(union)))
    return out


def chk(*fs):
    s = z3.Solver()
    s.add(*fs)
    return str(s.check())


def z3_lemmas():
    I = z3.IntSort()
    MASK = z3.Function('mask', I, I, I, I)
    BPOS = z3.Function('bpos', I, I, I)
    SPOS = z3.Function('spos', I, I, I)
    s, f1, f2, c1, c2, j1, j2, r = z3.Ints('s f1 f2 c1 c2 j1 j2 r')
    m1, m2 = MASK(s, f1, c1), MASK(s, f2, c2)
    return {
        'f29_image_replay_forces_same_mask': chk(f1 == f2, c1 == c2, m1 != m2),
        'f29_reseed_permits_distinct_masks': chk(f1 != f2, c1 == c2, m1 != m2),
        'f29_batch_same_mask_sybil_swap_new_positions': chk(f1 == f2, c1 == c2, j1 != j2,
                                                           BPOS(m1, j1) != BPOS(m2, j2)),
        'f29_solo_same_mask_new_positions': chk(f1 == f2, c1 == c2, SPOS(m1, c1) != SPOS(m2, c2)),
        'f29_image_q121_7_restores_within_h': chk(r == 7, 1 + 2 * QR * (r + 1) <= H),
        'f29_image_q121_8_restores_within_h': chk(r == 8, 1 + 2 * QR * (r + 1) <= H),
        'f29_image_q81_11_restores_within_h': chk(r == 11, 1 + 2 * QO * (r + 1) <= H),
        'f29_image_q81_12_restores_within_h': chk(r == 12, 1 + 2 * QO * (r + 1) <= H),
    }


Z3_EXPECTED = {
    'f29_image_replay_forces_same_mask': 'unsat',
    'f29_reseed_permits_distinct_masks': 'sat',
    'f29_batch_same_mask_sybil_swap_new_positions': 'sat',
    'f29_solo_same_mask_new_positions': 'unsat',
    'f29_image_q121_7_restores_within_h': 'sat',
    'f29_image_q121_8_restores_within_h': 'unsat',
    'f29_image_q81_11_restores_within_h': 'sat',
    'f29_image_q81_12_restores_within_h': 'unsat',
}


def main():
    log('reproduce R7.19.2 targeted panels, differential slice and z3 (unmodified functions)')
    tm = R.targeted_mine()
    for key in ('precommit_same_ctx_single_challenge', 'mid_attempt_replay_identical', 'overask_refused',
                'batch_foreign_joint_refused', 'batch_second_open_refused'):
        need(tm[key] == N, 'R7.19.2 %s not reproduced: %d/%d' % (key, tm[key], N))
    bp = tm['batch_points_by_openings']
    need(all(len(x) == 9 and x[7] <= H and x[8] > H for x in bp), 'R7.19.2 batch 7/8 disclosure not reproduced')
    diff = R.differential(300, 64, 0xF29D1F)
    need(diff['mismatches'] == 0, 'R7.19.2 differential mismatches %d' % diff['mismatches'])
    rz = R.z3_lemmas()
    need(rz == R.Z3_EXPECTED, 'R7.19.2 z3 not reproduced')

    log('A: batch, pre-attempt image, no reseed, %d owners' % N)
    A = panel_image_batch(False, 400)
    log('B: batch, pre-attempt image, reseed on restore (control)')
    B = panel_image_batch(True, 20)
    log('C: solo, pre-attempt image, no reseed')
    C = panel_solo_image(20)
    log('D: solo, post-round-3 snapshot (F27e-a on R7.19.2)')
    D = panel_solo_post_round3(20)

    a_leak = sum(1 for x in A if x['masks'] == 1 and x['challenges_per_mask'] == 1 and x['refused'] == 0
                 and x['restores_to_exceed_h'] is not None and 8 <= x['restores_to_exceed_h'] <= 12)
    need(a_leak == N, 'F29 batch image leak %d/%d' % (a_leak, N))
    b_ok = sum(1 for x in B if x['masks'] == 20 and x['max_points_one_mask'] <= 1 + 2 * QR and x['refused'] == 0)
    need(b_ok == N, 'reseed control %d/%d' % (b_ok, N))
    c_ok = sum(1 for x in C if x['ok'] and x['masks'] == 1 and x['position_sets'] == 1 and x['points'] <= 1 + 2 * QR)
    need(c_ok == N, 'solo image replay %d/%d' % (c_ok, N))
    d_ok = sum(1 for x in D if x['ok'] and x['position_sets'] == 1 and x['foreign_refused'] == 20
               and x['points'] <= 1 + 2 * QR)
    need(d_ok == N, 'solo post-round-3 %d/%d' % (d_ok, N))

    z = z3_lemmas()
    need(z == Z3_EXPECTED, 'z3 %s' % z)

    out = dict(
        finding='SR1-F29: R7.19.2f solo trigger covers only mid-attempt restores; a pre-attempt image (RNG restored, '
                'R7.19.2e failing as R7.19.2 scope assumes) replays one mask and accumulates batch openings uncounted',
        severity='blocking (spec text); 0 consensus bytes to fix',
        erratum_r7192h={'h1': 'batch FRI only if every restore path reseeds fresh bytes from entropy a snapshot cannot capture '
                              '(vmgenid kernel reseed or TRNG read at start()); otherwise solo/single-holder',
                        'h2': 'R7.19.2f budget counts restores of any image predating release of (C1_j, C2_j)'},
        params=dict(h=H, q81=QO, q121=QR, degp=DEGP, lde_pairs=LDE, owners=N),
        reproduced_r7192=dict(targeted=tm, differential=diff, z3_match=(rz == R.Z3_EXPECTED)),
        panel_A_batch_image_no_reseed=A, panel_B_batch_image_reseed=B,
        panel_C_solo_image=C, panel_D_solo_post_round3=D,
        closures={'F27d-c': 'closed by R7.19.2d (overask refused %d/%d)' % (tm['overask_refused'], N),
                  'F27e-a': 'closed for solo (%d/%d identical replays); batch residual disclosed' % (d_ok, N)},
        z3=z, z3_expected=Z3_EXPECTED, z3_version=z3.get_version_string())
    out['runtime_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: VETO stays on SIT-BIP-0501 R7.19.2 for SR1-F29. R7.19.2 reproduced (targeted 12/12, differential %d '
          'mismatches, z3 match). F27d-c closed (overask refused %d/%d); F27e-a closed for solo (%d/%d). F29: batch '
          'pre-attempt image without reseed keeps 1 mask/1 challenge and exceeds h after restores %s (%d/%d); '
          'restores to deg+1 points %s. Reseed control %d/%d, solo image %d/%d at <= %d pts.'
          % (diff['mismatches'], tm['overask_refused'], N, d_ok, N, [x['restores_to_exceed_h'] for x in A], a_leak, N,
             [x['restores_to_degp'] for x in A], b_ok, N, c_ok, N, 1 + 2 * QR))
    log('done')


if __name__ == '__main__':
    main()

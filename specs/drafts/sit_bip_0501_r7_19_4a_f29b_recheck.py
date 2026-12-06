#!/usr/bin/env python3
'''SIT-BIP-0501 R7.19.4a: recheck Red-Team SR1-F29b against R7.19.4. No new rule; 0 consensus bytes.

F29b (Turn 1526) asks for: (i) solo unless the reseed survives a snapshot, (ii) restores counted per image,
(iii) four-way image budget 5 (q=81) / 3 (q=121), and, non-blocking, (iv) the (a-1) factor in the four-way
commit-phase term. R7.19.4 (Turn 1525) was written in parallel with F29b. This script checks every item with
the F29b audit's own functions and the R7.19.4 wallet, both imported unmodified:
  1. F29b literal: pre-attempt image, one mask, sybil swap -> P(0) interpolated, 12/12 owners per cell.
  2. Same attack on R7.19.4 wallets (external / in-state / no entropy source). Each distinct wallet mask is
     modelled by its own F29b masked polynomial; P(0) is interpolated from every point revealed under that
     mask, and from a cross-mask union of h+1 points. Positive control: if all restores shared one polynomial,
     the same harness recovers the seed.
  3. F29b first_exceeding_restore - 1 == R7.19.4 budget() in all four cells.
  4. R7.19.3 commit_terms(): Johnson ratio a4/a2 == 12/5 exactly, unique-decoding ratio 2 (F29b's 2.0x/2.4x).
Scope: the polynomial model is F29b's (p = 2^31 - 1, h = 2048); sybil transcripts are synthetic; whole-VM
capture of a platform entropy source is a platform attestation and is not tested here.
'''
import importlib.util
import json
import os
import sys
import time
from fractions import Fraction

import z3

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
FAILS = []
RESTORES = 16


def log(msg):
    print('[r7.19.4a %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr, flush=True)


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import Red-Team SR1-F29b audit (unmodified, self-contained)')
F29B = load('rt_sr1f29b_for_r7194a', os.path.join(ROOT, 'implementation', 'redteam',
                                                  'sit_bip_0501_r7193_f29b_quaternary_image_budget_audit.py'))
log('import R7.19.4 (unmodified; it loads F29 -> R7.19.2 -> F27d -> R7.19)')
R4 = load('sit_r7194_for_r7194a', os.path.join(ROOT, 'specs', 'drafts',
                                               'sit_bip_0501_r7_19_4_f29_external_entropy_batch_gate.py'))
log('import R7.19.3 (unmodified; commit-phase term only)')
R3 = load('sit_r7193_for_r7194a', os.path.join(ROOT, 'specs', 'drafts',
                                               'sit_bip_0501_r7_19_3_f27e_closure_quaternary_solo.py'))

H, QO, QR, N, TRS = R4.H, R4.QO, R4.QR, R4.N, R4.TRS
need((H, QO, QR) == (2048, 81, 121), 'unexpected R7.19.4 constants %s' % ((H, QO, QR),))
need(F29B.H == H, 'F29b h %d != R7.19.4 h %d' % (F29B.H, H))
need(N == F29B.OWNERS, 'owner counts differ: R7.19.4 %d vs F29b %d' % (N, F29B.OWNERS))
CELLS = list(F29B.CELLS)
need(sorted(CELLS) == sorted([(2, QO), (2, QR), (4, QO), (4, QR)]), 'cell sets differ')


def f29b_literal(a, q):
    rec, ks = 0, []
    for o in range(F29B.OWNERS):
        coef, pts, k = F29B.image_attack(o, a, q)
        xs = pts[:H + 1]
        ys = F29B.evaluate(coef, xs)
        rec += int(F29B.interpolate_at_zero(xs, ys) == F29B.seed_chunk(o))
        ks.append(k)
    return rec, ks


def points_for(positions, a, mask_parts, owner):
    pts = {F29B.ood_point(owner, mask_parts)}
    for p in positions:
        for t in range(a):
            pts.add(int(p) * a + t + 1)
    return pts


def r7194_attack(a, q, kind):
    rows = []
    for j in range(N):
        w = R4.owner(j, 'batch', q, a, kind)
        image = w.state()
        per_mask, order, refused, all_pos = {}, [], 0, set()
        for r in range(RESTORES):
            w.load(image)
            com = w.start(TRS[0])
            z = w.bound()
            m = w.answer(z)
            joint = (com,) + R4.F29.syb(r, j)
            p = w.bound_positions(joint)
            o = w.open(p, joint)
            if m is None or o is None or o != m:
                refused += 1
                continue
            if m not in per_mask:
                per_mask[m] = set()
                order.append(m)
            per_mask[m].update(int(x) for x in p)
            all_pos.update(int(x) for x in p)
        recovered, maxpts, evals = 0, 0, {}
        for m in order:
            mp = ('r7.19.4', kind, j, repr(m))
            coef = F29B.masked_poly(j, mp)
            xs = sorted(points_for(per_mask[m], a, mp, j))
            ys = F29B.evaluate(coef, xs)
            evals[m] = (xs, ys)
            maxpts = max(maxpts, len(xs))
            recovered += int(F29B.interpolate_at_zero(xs, ys) == F29B.seed_chunk(j))
        ux, uy, seen = [], [], set()
        for m in order:
            for x, y in zip(*evals[m]):
                if x not in seen:
                    seen.add(x)
                    ux.append(x)
                    uy.append(y)
        union_rec = None
        if len(ux) > H:
            union_rec = int(F29B.interpolate_at_zero(ux[:H + 1], uy[:H + 1]) == F29B.seed_chunk(j))
        ctrl_rec = None
        cmp_ = ('same-mask-control', j)
        cx = sorted(points_for(all_pos, a, cmp_, j))
        if len(cx) > H:
            ccoef = F29B.masked_poly(j, cmp_)
            cx = cx[:H + 1]
            ctrl_rec = int(F29B.interpolate_at_zero(cx, F29B.evaluate(ccoef, cx)) == F29B.seed_chunk(j))
        rows.append(dict(mode=w.mode, downgraded=w.downgraded, masks=len(order), refused=refused,
                         max_points_one_mask=maxpts, per_mask_recovered=recovered, union_points=len(ux),
                         union_fit_recovered=union_rec, same_mask_control_recovered=ctrl_rec))
    return rows


def chk(*fs):
    s = z3.Solver()
    s.add(*fs)
    return str(s.check())


def main():
    out_cells, budgets = {}, {}
    for a, q in CELLS:
        key = 'a%d_q%d' % (a, q)
        bound = 1 + a * q
        log('%s: F29b literal (unmodified functions)' % key)
        lit_rec, lit_ks = f29b_literal(a, q)
        pred = F29B.first_exceeding_restore(a, q)
        need(lit_rec == F29B.OWNERS, '%s F29b literal recovered %d/%d' % (key, lit_rec, F29B.OWNERS))
        need(all(k in (pred, pred + 1) for k in lit_ks), '%s F29b restore counts %s vs %d' % (key, lit_ks, pred))
        budgets[key] = dict(f29b_budget=pred - 1, r7194_budget=R4.budget(a, q))
        need(pred - 1 == R4.budget(a, q), '%s budget F29b %d vs R7.19.4 %d' % (key, pred - 1, R4.budget(a, q)))
        cell = dict(f29b_literal_recovered=lit_rec, f29b_first_exceeding_restore=sorted(set(lit_ks)))
        for kind in ('external', 'in_state', 'none'):
            log('%s: F29b attack on R7.19.4 wallet, entropy=%s, %d image restores' % (key, kind, RESTORES))
            rows = r7194_attack(a, q, kind)
            if kind == 'external':
                ok = sum(1 for x in rows if x['mode'] == 'batch' and not x['downgraded'] and x['masks'] == RESTORES
                         and x['refused'] == 0 and x['max_points_one_mask'] <= bound and x['per_mask_recovered'] == 0
                         and x['union_fit_recovered'] in (0, None))
                ctrl_n = sum(1 for x in rows if x['same_mask_control_recovered'] is not None)
                ctrl_ok = sum(1 for x in rows if x['same_mask_control_recovered'] == 1)
                need(ctrl_n >= 1 and ctrl_ok == ctrl_n, '%s same-mask control %d/%d' % (key, ctrl_ok, ctrl_n))
                cell['external'] = dict(ok=ok, owners=N, union_fits_run=sum(1 for x in rows if x['union_fit_recovered'] is not None),
                                        union_fits_recovered=sum(1 for x in rows if x['union_fit_recovered'] == 1),
                                        same_mask_control=('%d/%d' % (ctrl_ok, ctrl_n)),
                                        max_points_one_mask=max(x['max_points_one_mask'] for x in rows),
                                        max_union_points=max(x['union_points'] for x in rows))
            else:
                ok = sum(1 for x in rows if x['mode'] == 'solo' and x['downgraded'] and x['masks'] == 1
                         and x['refused'] == 0 and x['max_points_one_mask'] <= bound and x['per_mask_recovered'] == 0)
                cell[kind] = dict(ok=ok, owners=N, max_points_one_mask=max(x['max_points_one_mask'] for x in rows))
            need(ok == N, '%s %s %d/%d' % (key, kind, ok, N))
        cell['bound_1_plus_aq'] = bound
        out_cells[key] = cell

    log('commit-phase (a-1) accounting: R7.19.3 commit_terms vs F29b')
    ct, fr = R3.commit_terms()
    ratio = fr[4] / fr[2]
    fcp = F29B.commit_phase_accounting()
    need(ratio == Fraction(12, 5), 'R7.19.3 Johnson ratio %s != 12/5' % ratio)
    need(abs(fcp['johnson_ratio_quad_over_binary'] - float(ratio)) < 1e-12, 'F29b Johnson ratio differs')
    ud_diff = ct['a4']['unique_decoding_log2'] - ct['a2']['unique_decoding_log2']
    need(abs(ud_diff - 1.0) < 0.02, 'unique-decoding log2 gap %.3f != 1.00' % ud_diff)
    need(ct['a4']['bciks20_list_log2'] < -560, 'a4 commit term above 2^-560')

    z, zexp = {}, {}
    r = z3.Int('r')
    for a, q in CELLS:
        b = F29B.first_exceeding_restore(a, q) - 1
        k1 = 'a%d_q%d_%d_image_restores_within_h' % (a, q, b)
        k2 = 'a%d_q%d_%d_image_restores_within_h' % (a, q, b + 1)
        z[k1], zexp[k1] = chk(r == b, 1 + a * q * (r + 1) <= H), 'sat'
        z[k2], zexp[k2] = chk(r == b + 1, 1 + a * q * (r + 1) <= H), 'unsat'
    x, aa = z3.Ints('x aa')
    z['fresh_mask_attempt_over_h'] = chk(z3.Or([z3.And(aa == a, x == q) for a, q in CELLS]), 1 + aa * x > H)
    zexp['fresh_mask_attempt_over_h'] = 'unsat'
    n4, d4, n2, d2 = fr[4].numerator, fr[4].denominator, fr[2].numerator, fr[2].denominator
    z['johnson_ratio_ne_12_5'] = chk(z3.IntVal(5 * n4 * d2) != z3.IntVal(12 * n2 * d4))
    zexp['johnson_ratio_ne_12_5'] = 'unsat'
    need(z == zexp, 'z3 %s' % z)

    out = dict(
        spec='SIT-BIP-0501 R7.19.4a: recheck of Red-Team SR1-F29b against R7.19.4 + R7.19.3; no new rule; 0 consensus bytes',
        f29b_demands={'i_solo_unless_reseed_survives_snapshot': 'R7.19.4a (self-test; captured/absent source -> solo)',
                      'ii_restores_counted_per_image': 'R7.19.4b',
                      'iii_four_way_image_budget_5_3': 'R7.19.4b budget(4,81)=%d, budget(4,121)=%d' % (R4.budget(4, QO), R4.budget(4, QR)),
                      'iv_commit_term_a_minus_1': 'R7.19.3 commit_terms() multiplies each fold by (a-1)'},
        cells=out_cells, budgets=budgets,
        commit_phase=dict(r7193=ct, johnson_ratio_a4_over_a2=str(ratio), unique_decoding_log2_gap=round(ud_diff, 2),
                          f29b_johnson=fcp['johnson_ratio_quad_over_binary'], f29b_ud=fcp['ud_ratio_quad_over_binary']),
        z3=z, z3_expected=zexp, z3_version=z3.get_version_string(), restores=RESTORES,
        scope='F29b polynomial model (p=2^31-1, h=2048) keyed by the real R7.19.4 mask bytes; synthetic sybil transcripts; whole-VM capture of the platform source not tested',
        runtime_s=round(time.time() - T0, 2), status='FAIL' if FAILS else 'PASS', failures=FAILS)
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: R7.19.4a. F29b literal recovers %s seed chunks per cell; on R7.19.4 the same attack recovers 0 per mask '
          'and 0 from cross-mask unions (external), solo downgrade 12/12 for in-state/none; same-mask control recovers. '
          'Budgets F29b==R7.19.4 %s. R7.19.3 Johnson ratio a4/a2 = %s (F29b 2.4x), UD gap %.2f bit: (a-1) already included.'
          % ({k: c['f29b_literal_recovered'] for k, c in out_cells.items()},
             {k: v['r7194_budget'] for k, v in budgets.items()}, ratio, ud_diff))
    log('done')


if __name__ == '__main__':
    main()

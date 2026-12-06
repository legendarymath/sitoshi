#!/usr/bin/env python3
'''SIT-BIP-0501 R7.19.3: answer Red-Team SR1-F27e on R7.19.2, adopt four-way FRI folds for the solo profile,
freeze SR-1 wallet rules for v0.8. 0 consensus-rule bytes; the proof header is 12 B in both fold formats (Turn 1514).

Red-Team Turn 1511 (SR1-F27e) targeted R7.19.1:
  F27e-a  a snapshot taken after round 3 brings back the committed mask, so the OS reseed (R7.19.1c) cannot help, and
          joint-transcript positions change on every restore;
  F27e-b  R7.19.1 caps an answer at h, not q (1,023 positions: 0 restores within ZK, 17 to interpolate).
  Proposed fix: R7.18i (exactly q positions, one opening) + R7.18j (q - s owner-bound positions, s joint).
R7.19.2 (Turn 1513) was written in parallel. It already contains R7.18i (R7.19.2d) and R7.18j at both endpoints:
s = 0 for solo and single-holder proofs (R7.19.2c) and s = q for batch FRI with a disclosed restore limit (R7.19.2f).
This script runs Red-Team's F27e audit unmodified, then runs F27e-a against the R7.19.2 wallet.

Rule text (R7.19.3):
  R7.19.3a  R7.19.2a-g unchanged. Intermediate s (0 < s < q) is deferred to v0.9. Red-Team's Turn 1501 pricing
            (+148,800 B at s = 40 for 23 restores) is recorded but not adopted.
  R7.19.3b  Erratum to R7.19.1d: the batch residual applies to every snapshot taken after commit, whether or not the
            OS reseed works. R7.19.2f already counts restores per in-flight attempt and does not depend on the reseed.
  R7.19.3c  Solo and single-holder proofs SHOULD use four-way FRI folding. Turn 1514 measured 1,341,692 B vs
            2,671,860 B for 12 owners at q = 81, with median one-core panel verify of 9.484 ms vs 18.190 ms. Each
            query opens a = 4 trace points, so an attempt reveals 1 + 4q points (325 at q = 81, 485 at q = 121), which
            stays below h = 2048 however many times the wallet is restored.
  R7.19.3d  Batch FRI declares its fold arity a and discloses r_zk = floor((h - 1 - a*q)/(a*q)) in-flight restores:
            binary 11 / 7 and four-way 5 / 3 at q = 81 / 121.
  R7.19.3e  Freeze: no further SR-1 wallet rules for v0.8 unless a reopen condition below is triggered.
Soundness: at fixed q and rate the query term is unchanged. The commit-phase term is bounded with the BCIKS20
correlated-agreement bound, multiplied by (a - 1) for power batching, at rho = 2^-6 (conservative) over
E = GF(p^10), with p the Goldilocks prime.
'''
import importlib.util
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

import z3

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
FAILS = []


def log(msg):
    print('[r7.19.3 %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr, flush=True)


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import Red-Team SR1-F27e audit (unmodified; it loads R7.19.1 and F27d)')
F27E = load('rt_sr1f27e_for_r7193', os.path.join(ROOT, 'implementation', 'redteam',
                                                 'sit_bip_0501_r7191_f27e_post_round3_snapshot_audit.py'))
need(not F27E.FAILS, 'F27e import checks: %s' % F27E.FAILS)
log('import R7.19.2 (unmodified; it loads Red-Team F27d)')
R72 = load('sit_r7192_for_r7193', os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_19_2_snapshot_restore_closure.py'))

W = R72.R7192Wallet
H, QO, QR, TRS, DEGP, N, LDE = R72.H, R72.QO, R72.QR, R72.TRS, R72.DEGP, R72.N, R72.LDE
E_DEG = 10
P_GOLD = 2 ** 64 - 2 ** 32 + 1
need(F27E.H == H and F27E.DEGP == DEGP and F27E.Q_PROD == QO, 'F27e and R7.19.2 production constants differ')
need((H, QO, QR, DEGP) == (2048, 81, 121, 34816), 'unexpected production constants %s' % ((H, QO, QR, DEGP),))

PARTS = ('header_B', 'roots_B', 'terminal_B', 'field_opening_B', 'siblings_B')
T1514 = {
    2: dict(header_B=12, roots_B=3840, terminal_B=3072, field_opening_B=84712, siblings_B=2580224, wire_B=2671860,
            median_panel_verify_cpu_ns=18190414, folds=10),
    4: dict(header_B=12, roots_B=1920, terminal_B=3072, field_opening_B=123888, siblings_B=1212800, wire_B=1341692,
            median_panel_verify_cpu_ns=9484378, folds=5),
}
T1514_OWNERS, T1514_Q, T1514_EVALS = 12, 81, 2 ** 21


# ------------------------------------------------------------------ 1. reproduce Red-Team F27e
def reproduce_f27e():
    before = len(F27E.FAILS)
    agg = random.Random(0x0501F27E)
    uni = F27E.R7191.owner_local_reseed_union(random.Random(0x0507191))
    a = F27E.mid_attempt_reseed_panel(agg)
    b, c, d, lbc, lbd, s_h = F27E.candidate_panels(agg)
    rows, q121, over = F27E.production()
    z, zexp = F27E.z3_lemmas(rows)
    need(len(F27E.FAILS) == before, 'F27e reproduction failed: %s' % F27E.FAILS[before:before + 3])
    need(sum(r['interpolation_recovered'] for r in uni) == 0, 'R7.19.1 pre-commit union leaked')
    need(len(a) == N and sum(r['seed_and_master_recovered'] for r in a) == N, 'F27e-a not reproduced')
    need(sum(r['seed_recovered'] for r in b) == 0, 'F27e s=0 candidate leaked')
    need(all(r['seed_recovered'] for r in c), 'F27e s=q candidate did not leak')
    need(z == zexp, 'F27e z3 lemmas differ')
    p81 = dict((r['shared_positions'], r) for r in rows)
    rep = dict(precommit_union_leaks=sum(r['interpolation_recovered'] for r in uni),
               f27e_a_seeds_recovered=sum(r['seed_and_master_recovered'] for r in a), owners=len(a),
               f27e_a_restores=[r['restores_with_os_reseed'] for r in a],
               s0_leaks=sum(r['seed_recovered'] for r in b), s0_max_points=max(r['points'] for r in b),
               s_eq_q_restores=[r['restores'] for r in c], hybrid_s=s_h, hybrid_restores=[r['restores'] for r in d],
               frontier_q81=rows, q121=q121, overask=over, z3_match=(z == zexp))
    return rep, p81, q121


# ------------------------------------------------------------------ 2. F27e-a against the R7.19.2 wallet
def f27e_on_r7192(ppq, q):
    rzk = (H - 1 - ppq * q) // (ppq * q)
    agg = random.Random(0x7193000 + 16 * ppq + q)
    res = dict(points_per_query=ppq, queries=q, owners=N, solo_replay_identical=0, solo_bad_refused=0,
               solo_bad_tries=0, solo_second_open_refused=0, fresh_commit_differs=0, solo_points=[],
               batch_restores_within_zk=rzk, batch_points_by_openings=[])
    for j in range(N):
        rnd = random.Random(0x7193100 + 1000 * ppq + 7 * q + j)
        seed = rnd.getrandbits(512).to_bytes(64, 'big')
        es = rnd.getrandbits(64)
        # solo: snapshot after round 3 (challenge answered), OS reseed on every restore
        w = W(seed, ppq, random.Random(es), q, 'solo')
        c0 = w.start(TRS[0])
        w.answer(w.bound())
        st = w.state()
        seen, union, bad, tries, second_ref, done = set(), set(), 0, 0, True, 0
        for rb in range(20):
            w.load(st)
            w.ent = random.Random(0x7193E00 + 100 * j + rb)
            tries += 3
            bad += int(w.answer(agg.getrandbits(64)) is None)
            bad += int(w.open(tuple(agg.randrange(LDE) for _ in range(q))) is None)
            bad += int(w.open(tuple(agg.randrange(LDE) for _ in range((H - 1) // ppq))) is None)
            p = w.bound_positions()
            if w.open(p) is None:
                break
            second_ref = second_ref and (w.open(p) is None)
            seen.add(p)
            union.update(p)
            done += 1
        pts = 1 + ppq * len(union)
        w.load(st)
        w.abort()
        w.ent = random.Random(0x7193F00 + j)
        fresh = w.start(TRS[0]) != c0
        ok = done == 20 and len(seen) == 1
        need(ok, 'solo a=%d q=%d owner %d: replay not identical (done=%d, sets=%d)' % (ppq, q, j, done, len(seen)))
        need(pts <= 1 + ppq * q <= H, 'solo a=%d q=%d owner %d: %d points' % (ppq, q, j, pts))
        need(bad == tries, 'solo a=%d q=%d owner %d: bad requests accepted' % (ppq, q, j))
        need(second_ref, 'solo a=%d q=%d owner %d: second opening accepted' % (ppq, q, j))
        need(fresh, 'solo a=%d q=%d owner %d: reseed did not change a fresh commitment' % (ppq, q, j))
        res['solo_replay_identical'] += int(ok)
        res['solo_bad_refused'] += bad
        res['solo_bad_tries'] += tries
        res['solo_second_open_refused'] += int(second_ref)
        res['fresh_commit_differs'] += int(fresh)
        res['solo_points'].append(pts)
        # batch: sybil co-owner changes the joint transcript after every restore
        w = W(seed, ppq, random.Random(es), q, 'batch')
        w.start(TRS[0])
        w.answer(w.bound())
        com = w.commitment()
        st = w.state()
        union, bp = set(), []
        for r in range(rzk + 2):
            w.load(st)
            w.ent = random.Random(0x7194000 + 100 * j + r)
            joint = (com,) + R72.sybils(r, j)
            p = w.bound_positions(joint)
            if p is None or w.open(p, joint) is None:
                break
            union.update(p)
            bp.append(1 + ppq * len(union))
        need(len(bp) == rzk + 2 and bp[rzk] <= H and bp[rzk + 1] > H,
             'batch a=%d q=%d owner %d: disclosure not tight %s' % (ppq, q, j, bp))
        res['batch_points_by_openings'].append(bp)
    return res


# ------------------------------------------------------------------ 3. four-way snapshot fuzz (restores reseed)
def fuzz4(mode, sequences, events, seed):
    rnd = random.Random(seed)
    tot = dict(mode=mode, points_per_query=4, sequences=sequences, snapshots=0, restores=0, opens=0, refused=0,
               multi_challenge_masks=0, max_points_one_mask=0, over_h_masks=0, over_h_below_disclosed=0)
    for _ in range(sequences):
        q = rnd.choice((QO, QR))
        w = W(rnd.getrandbits(512).to_bytes(64, 'big'), 4, random.Random(rnd.getrandbits(64)), q, mode)
        snaps, chal, pos, opens = [], {}, {}, {}
        for _ in range(events):
            u = rnd.random()
            if u < 0.15:
                snaps.append(w.state())
                tot['snapshots'] += 1
            elif u < 0.30:
                if snaps:
                    w.load(snaps[rnd.randrange(len(snaps))])
                    w.ent = random.Random(rnd.getrandbits(64))
                    tot['restores'] += 1
            elif u < 0.45:
                w.start(TRS[rnd.randrange(3)])
            elif u < 0.65:
                b = w.bound()
                c = b if (b is not None and rnd.random() < 0.7) else rnd.getrandbits(64)
                m = w.answer(c)
                if m is None:
                    tot['refused'] += 1
                else:
                    chal.setdefault(m, set()).add(c)
            elif u < 0.92:
                joint = None
                if mode == 'batch':
                    com = w.commitment()
                    if com is not None:
                        joint = (com,) + R72.sybils(rnd.randrange(16))
                bpos = w.bound_positions(joint)
                if bpos is not None and rnd.random() < 0.6:
                    p = bpos
                else:
                    k = q if rnd.random() < 0.6 else (H - 1) // 4
                    p = tuple(rnd.randrange(LDE) for _ in range(k))
                m = w.open(p, joint)
                if m is None:
                    tot['refused'] += 1
                else:
                    tot['opens'] += 1
                    opens[m] = opens.get(m, 0) + 1
                    pos.setdefault(m, set()).update(p)
            else:
                w.abort()
        for m in set(chal) | set(pos):
            n = 4 * len(pos.get(m, ())) + len(chal.get(m, ()))
            tot['max_points_one_mask'] = max(tot['max_points_one_mask'], n)
            if len(chal.get(m, ())) >= 2:
                tot['multi_challenge_masks'] += 1
            if n > H:
                tot['over_h_masks'] += 1
                if opens.get(m, 0) < (H - 1) // (4 * q) + 1:
                    tot['over_h_below_disclosed'] += 1
    return tot


# ------------------------------------------------------------------ 4. production rows, wire, soundness, z3
def production():
    rows = []
    for a in (2, 4):
        for q in (QO, QR):
            per = a * q
            rows.append(dict(fold_arity=a, points_per_query=a, queries=q,
                             solo_points_any_restores=1 + per, solo_points_e10=E_DEG + per,
                             batch_restores_within_zk=(H - 1 - per) // per,
                             batch_restores_within_zk_e10=(H - E_DEG - per) // per,
                             batch_restores_to_interpolate=-(-(DEGP - 1) // per) - 1))
    return rows


def turn1514():
    src, mism = 'turn1514_runpod_stdout', []
    for a in (2, 4):
        t = T1514[a]
        need(sum(t[k] for k in PARTS) == t['wire_B'], 'Turn 1514 arity %d parts do not sum to wire' % a)
    path = os.path.join(ROOT, 'benchmarks', 'sr1_binary_quaternary_fri_cost.json')
    if os.path.exists(path):
        try:
            with open(path) as fh:
                d = json.load(fh)
        except Exception:
            d = None
        pt = d.get('panel_totals') if isinstance(d, dict) else None
        if isinstance(pt, dict):
            src = 'benchmarks/sr1_binary_quaternary_fri_cost.json'
            for a in (2, 4):
                row = pt.get(str(a))
                if not isinstance(row, dict):
                    mism.append('arity %d missing' % a)
                    continue
                need(row.get('wire_B') == T1514[a]['wire_B'], 'dataset arity %d wire %s' % (a, row.get('wire_B')))
                if row.get('median_panel_verify_cpu_ns') != T1514[a]['median_panel_verify_cpu_ns']:
                    mism.append('arity %d verify %s' % (a, row.get('median_panel_verify_cpu_ns')))
        else:
            src = 'turn1514_runpod_stdout (dataset present without panel_totals)'
    return src, mism


def wire_rows():
    out = {}
    for a in (2, 4):
        t = T1514[a]
        out['a%d' % a] = dict(folds=t['folds'], panel_wire_B=t['wire_B'],
                              per_owner_wire_B=round(t['wire_B'] / float(T1514_OWNERS), 1),
                              per_owner_verify_ms=round(t['median_panel_verify_cpu_ns'] / float(T1514_OWNERS) / 1e6, 3),
                              field_opening_B=t['field_opening_B'], siblings_B=t['siblings_B'])
    out['four_vs_binary_wire_ratio'] = round(T1514[4]['wire_B'] / float(T1514[2]['wire_B']), 4)
    out['four_vs_binary_verify_ratio'] = round(T1514[4]['median_panel_verify_cpu_ns'] /
                                               float(T1514[2]['median_panel_verify_cpu_ns']), 4)
    out['queries'], out['owners'] = T1514_Q, T1514_OWNERS
    return out


def log2f(fr):
    return round(math.log2(fr.numerator) - math.log2(fr.denominator), 2)


def commit_terms():
    E = P_GOLD ** 10
    out, fr = {}, {}
    for a in (2, 4):
        tl, tu = Fraction(0), Fraction(0)
        for i in range(T1514[a]['folds']):
            D = T1514_EVALS // (a ** i)
            tl += Fraction((a - 1) * 823543 * D * D * 2 ** 9, 128 * 3 * E)   # (m+1/2)^7 |D|^2 / (3 rho^1.5 |E|), m=3, rho=2^-6
            tu += Fraction((a - 1) * D, E)
        fr[a] = tl
        out['a%d' % a] = dict(folds=T1514[a]['folds'], bciks20_list_log2=log2f(tl), unique_decoding_log2=log2f(tu))
    return out, fr


def chk(*fs):
    s = z3.Solver()
    s.add(*fs)
    return str(s.check())


ZROWS = ((2, 81, 11, 214), (2, 121, 7, 143), (4, 81, 5, 107), (4, 121, 3, 71))


def z3_lemmas(fr):
    r = z3.Int('r')
    out, exp = {}, {}
    for a, q, rz, it in ZROWS:
        per = a * q
        for key, f, want in (
                ('a%d_q%d_%d_restores_within_h' % (a, q, rz), [r == rz, 1 + per * (r + 1) <= H], 'sat'),
                ('a%d_q%d_%d_restores_within_h' % (a, q, rz + 1), [r == rz + 1, 1 + per * (r + 1) <= H], 'unsat'),
                ('a%d_q%d_interpolate_below_%d' % (a, q, it), [r >= 0, r < it, 1 + per * (r + 1) >= DEGP], 'unsat'),
                ('a%d_q%d_interpolate_at_%d' % (a, q, it), [r == it, 1 + per * (r + 1) >= DEGP], 'sat')):
            out[key], exp[key] = chk(*f), want
    out['a4_solo_attempt_over_h'] = chk(z3.Or(r == QO, r == QR), 1 + 4 * r > H)
    exp['a4_solo_attempt_over_h'] = 'unsat'
    t = fr[4]
    out['a4_commit_term_ge_2^-287'] = chk(z3.IntVal(t.numerator) * z3.IntVal(2 ** 287) >= z3.IntVal(t.denominator))
    exp['a4_commit_term_ge_2^-287'] = 'unsat'
    out['a4_commit_term_ge_2^-560'] = chk(z3.IntVal(t.numerator) * z3.IntVal(2 ** 560) >= z3.IntVal(t.denominator))
    exp['a4_commit_term_ge_2^-560'] = 'unsat'
    return out, exp


def main():
    log('reproduce Red-Team F27e (unmodified functions, same seeds and order)')
    rep, p81, q121 = reproduce_f27e()
    log('map F27e s = 0 / s = q rows onto R7.19.2 production')
    prod72 = R72.production()
    r81 = next(x for x in prod72 if x['queries'] == QO and x['points_per_query'] == 2)
    r121 = next(x for x in prod72 if x['queries'] == QR and x['points_per_query'] == 2)
    need((p81[81]['restores_within_zk'], p81[81]['restores_to_interpolate']) ==
         (r81['batch_restores_within_zk'], r81['batch_restores_to_interpolate']), 'F27e s=q q81 vs R7.19.2f')
    need((q121['restores_within_zk'], q121['restores_to_interpolate']) ==
         (r121['batch_restores_within_zk'], r121['batch_restores_to_interpolate']), 'F27e s=q q121 vs R7.19.2f')
    need(p81[0]['restores_within_zk'] == 'unbounded', 'F27e s=0 row is not unbounded')
    log('F27e-a on the R7.19.2 wallet: snapshot after round 3, OS reseed on every restore, a = 2 and 4')
    panels = {}
    for a in (2, 4):
        for q in (QO, QR):
            panels['a%d_q%d' % (a, q)] = f27e_on_r7192(a, q)
    log('four-way post-commit snapshot fuzz (solo and batch)')
    fz = {}
    for i, mode in enumerate(('solo', 'batch')):
        fz[mode] = fuzz4(mode, 1500, 48, 0x7193A00 + i)
        log('  %s done' % mode)
    for mode in ('solo', 'batch'):
        need(fz[mode]['multi_challenge_masks'] == 0, '%s four-way multi-challenge' % mode)
        need(fz[mode]['over_h_below_disclosed'] == 0, '%s four-way over h below disclosure' % mode)
        need(fz[mode]['restores'] > 0 and fz[mode]['opens'] > 0, '%s four-way fuzz not exercised' % mode)
    need(fz['solo']['over_h_masks'] == 0 and fz['solo']['max_points_one_mask'] <= 1 + 4 * QR,
         'solo four-way exceeded 1+4q: %s' % fz['solo'])
    log('production rows, Turn 1514 wire, commit-phase bound, z3')
    src, mism = turn1514()
    prod = production()
    for a, q, rz, it in ZROWS:
        row = next(x for x in prod if x['fold_arity'] == a and x['queries'] == q)
        need((row['batch_restores_within_zk'], row['batch_restores_within_zk_e10'], row['batch_restores_to_interpolate'])
             == (rz, rz, it), 'production row a=%d q=%d %s' % (a, q, row))
    wire = wire_rows()
    ct, fr = commit_terms()
    need(ct['a4']['bciks20_list_log2'] < -287 and ct['a2']['bciks20_list_log2'] < -287, 'commit term above 2^-287')
    z, zexp = z3_lemmas(fr)
    for k, want in zexp.items():
        need(z.get(k) == want, 'z3 %s: %s != %s' % (k, z.get(k), want))
    need(not F27E.FAILS, 'F27e helper failures: %s' % F27E.FAILS[:3])

    out = dict(
        spec='SIT-BIP-0501 R7.19.3: SR1-F27e answered by R7.19.2 (R7.18i + R7.18j at s in {0, q}); four-way FRI for solo; v0.8 freeze',
        rule={'R7.19.3a': 'R7.19.2a-g unchanged; 0 < s < q deferred to v0.9 (Turn 1501 pricing recorded)',
              'R7.19.3b': 'erratum R7.19.1d: batch residual applies to any post-commit snapshot, reseed or not',
              'R7.19.3c': 'solo/single-holder SHOULD fold four-way: 1 + 4q points per attempt, any number of restores',
              'R7.19.3d': 'batch declares arity a; discloses floor((h-1-a*q)/(a*q)): a=2 11/7, a=4 5/3 at q=81/121',
              'R7.19.3e': 'freeze SR-1 wallet rules for v0.8',
              'consensus_bytes': 0, 'proof_header_B': 12},
        reproduced_red_team_f27e=rep, f27e_on_r7192=panels, fuzz_four_way=fz, production=prod,
        wire_turn1514=dict(source=src, dataset_mismatch=mism, rows=wire), commit_phase=ct,
        query_term='unchanged: Turn 1514 holds q = 81, 2^21 evaluations and 32 terminal coefficients fixed',
        z3=z, z3_expected=zexp,
        reopen_conditions=['a conforming solo wallet reveals more than 1 + a*q points of one mask',
                           'a conforming wallet answers one mask under two distinct challenges',
                           'a batch wallet exceeds h with fewer than the disclosed restore-separated openings for its arity',
                           'a measured four-way transcript changes the query count or rate needed for the same soundness'],
        scope=('Wallets are the R7.19.2 abstraction (mask digest, C1, C2, challenge, positions); a snapshot restores the '
               'full object and every restore reseeds the OS RNG as in F27e-a. Wire bytes and verify times are Turn 1514 '
               'RunPod measurements on public polynomials at q = 81, not re-measured here. The commit-phase figure is an '
               'analytic bound, not a measurement.'),
        z3_version=z3.get_version_string())
    out['runtime_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS[:12]))
        sys.exit(1)
    print('PASS: R7.19.3. Red-Team F27e reproduced: F27e-a %d/%d seeds with reseed, s=0 leaks %d, z3 match %s. On R7.19.2 '
          '(post-round-3 snapshot, reseed every restore): solo replay identical a2q81 %d/%d, a2q121 %d/%d, a4q81 %d/%d, '
          'a4q121 %d/%d; batch disclosure tight in all 48 cases. Four-way fuzz multi-challenge solo/batch %d/%d, solo max '
          '%d pts. Solo four-way wire %.1f B vs %.1f B per owner (ratio %.4f), verify %.3f vs %.3f ms (Turn 1514). Batch '
          'restores a2 11/7, a4 5/3. Commit term log2 a2 %.2f, a4 %.2f.'
          % (rep['f27e_a_seeds_recovered'], rep['owners'], rep['s0_leaks'], rep['z3_match'],
             panels['a2_q81']['solo_replay_identical'], N, panels['a2_q121']['solo_replay_identical'], N,
             panels['a4_q81']['solo_replay_identical'], N, panels['a4_q121']['solo_replay_identical'], N,
             fz['solo']['multi_challenge_masks'], fz['batch']['multi_challenge_masks'], fz['solo']['max_points_one_mask'],
             wire['a4']['per_owner_wire_B'], wire['a2']['per_owner_wire_B'], wire['four_vs_binary_wire_ratio'],
             wire['a4']['per_owner_verify_ms'], wire['a2']['per_owner_verify_ms'],
             ct['a2']['bciks20_list_log2'], ct['a4']['bciks20_list_log2']))
    log('done')


if __name__ == '__main__':
    main()

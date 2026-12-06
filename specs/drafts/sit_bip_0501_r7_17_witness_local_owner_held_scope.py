#!/usr/bin/env python3
'''SIT-BIP-0501 R7.17: witness-local batches (adopts Red-Team R7.15e) + owner-held cross-owner pooling.

Closes the rule-text part of Red-Team SR1-F25 (Turn 1479) with 0 consensus bytes.

R7.17a (normative, wallet) Witness locality = R7.15e(a) verbatim in effect: every statement in an
       R7.13c shared-position (joint-row) batch MUST be witnessed by the prover. A wallet MUST NOT
       export a seed, trace, LDE row, mask or quotient to any other party.
R7.17b (claim scope) = R7.15e(b): the single-holder 30,720 B class [n_min, N_STD] applies only to
       a holder proving >= n_min of their own seeds. A single-seed solo recovery is SHARED + PER.
R7.17c (cross-owner pooling) Owners pool only through the R7.16 owner-held protocol (per-owner
       sub-leaves, masks and quotients; the aggregator relays and sums). Its 30 KiB profile is the
       R7.16 blowup-sweep point; it must keep q*log2(blowup) >= R7.14's Q*4. R6.2 SR-B stays a fallback.
R7.17d (gate) The 30 KiB claim for single-seed owners lifts only after a serialized owner-held wire
       at |H| = 2^15, checked by an independent verifier, is <= 30,720 B per recovery for some n in
       the window, with a seed-free aggregator view. Until then every owner-held byte figure is a model.

This script imports Red-Team's SR1-F25 audit and R7.16 unmodified and reproduces their results.
'''
import importlib.util
import json
import os
import random
import sys
import time

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
P_RT = os.path.join(ROOT, 'implementation', 'redteam', 'sit_bip_0501_sr1_f25_joint_trace_custody_audit.py')
P_R716 = os.path.join(HERE, 'sit_bip_0501_r7_16_owner_held_witness_batch.py')
T0 = time.time()
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def log(msg):
    print('[r7.17 %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr, flush=True)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def reproduce_redteam():
    RT = load('rt_sr1f25_for_r717', P_RT)
    R7151 = load('r7151_for_r717', RT.P_R7151)
    need(not R7151.FAILS, 'R7.15.1 checks: %s' % R7151.FAILS)
    eco = RT.economics(R7151)
    demo = RT.custody_demo(eco['n_min'], random.Random(0x0501F25))
    z = RT.z3_lemmas(eco)
    need(not RT.FAILS, 'Red-Team audit internal checks: %s' % RT.FAILS)
    need(z == RT.EXPECTED, 'Red-Team Z3 lemmas not reproduced')
    need(demo['seeds_recovered_from_leaves'] == eco['n_min'], 'joint-row leak not reproduced')
    need(int(eco['single_seed_recovery_B']) == 268282, 'solo recovery bytes drifted from 268,282')
    return RT, eco, demo, z


def reproduce_r716():
    R716 = load('r716_for_r717', P_R716)
    need(not R716.FAILS, 'R7.16 module checks: %s' % R716.FAILS)
    rng = random.Random(0x0501716)
    owners, leak = R716.custody_leak(rng)
    proto = R716.owner_held(owners, rng)
    lay, rows, sweep = R716.ledger()
    need(not R716.FAILS, 'R7.16 checks after run: %s' % R716.FAILS)
    need(all(r['seed_recovered'] for r in leak), 'R7.16 joint-row leak not reproduced')
    need(proto['cheating_owner_rejected'] and proto['degree_test_pass'], 'owner-held protocol soundness checks')
    need(proto['query_recompute'] == proto['queries'], 'owner-held query recompute')
    need(all(p['binary_values_on_H'] == 0 for p in proto['privacy']), 'owner-held aggregator view leaks')
    return R716, leak, proto, lay, rows, sweep


def choose_profile(R716, sweep):
    R714 = R716.R714
    base_bits = R714.Q * 4
    ok = [r for r in sweep if r['nonempty'] and r['queries'] * r['log2_blowup'] >= base_bits]
    need(len(ok) > 0, 'no owner-held profile with a nonempty window and query bits >= R7.14')
    p = ok[0] if ok else None
    return p, base_bits


def claim_table(eco, prof):
    B = eco['budget_B']
    rows = []
    for n in range(1, eco['n_std'] + 1):
        r = dict(n=n,
                 single_holder_per_recovery_B=round((eco['shared_B'] + eco['per_statement_B'] * n) / n, 1),
                 single_holder_foreign_seeds_if_cross_owner=n - 1)
        if prof:
            ph = (prof['shared'] + prof['per_owner'] * n) / n
            r.update(owner_held_per_recovery_B_model=round(ph, 1), owner_held_foreign_seeds_held=0,
                     owner_held_in_window=prof['n_min'] <= n <= prof['n_max_standard'],
                     owner_held_fits_budget=ph <= B)
        rows.append(r)
    return rows


def z3_new(R716, prof):
    R714 = R716.R714
    sh, pr = prof['shared'], prof['per_owner']
    n = z3.Int('n')
    fits = [sh + pr * n <= R714.BUDGET * n, 219 + sh + n * (pr + 237) <= R714.STD]
    res = {}

    def chk(label, *cs):
        s = z3.Solver()
        s.add(n >= 1, *fits, *cs)
        res[label] = str(s.check())

    chk('owner_held_single_seed_owners_fit_at_n_min', n == prof['n_min'])
    chk('owner_held_fit_below_n_min', n < prof['n_min'])
    chk('owner_held_fit_above_n_max_standard', n > prof['n_max_standard'])
    q, L = z3.Ints('q L')
    s = z3.Solver()
    s.add(q == prof['queries'], L == prof['log2_blowup'], q * L < R714.Q * 4)
    res['owner_held_query_bits_below_r714'] = str(s.check())
    exp = {'owner_held_single_seed_owners_fit_at_n_min': 'sat', 'owner_held_fit_below_n_min': 'unsat',
           'owner_held_fit_above_n_max_standard': 'unsat', 'owner_held_query_bits_below_r714': 'unsat'}
    need(res == exp, 'R7.17 z3 mismatch %s' % res)
    return res, exp


RULES = {
    'R7.17a': 'wallet MUST NOT export seed/trace/LDE/mask/quotient; joint-row R7.13c layout only for single-holder batches (=R7.15e a)',
    'R7.17b': '30,720 B single-holder class only for holder proving >= n_min own seeds; solo single-seed = SHARED+PER (=R7.15e b)',
    'R7.17c': 'cross-owner pooling via R7.16 owner-held protocol at the sweep profile with q*log2(blowup) >= R7.14 Q*4; SR-B fallback',
    'R7.17d': 'gate: measured serialized owner-held wire at |H|=2^15, independent verifier, <= 30,720 B/recovery, seed-free aggregator view',
    'consensus_bytes': 0,
}


def main():
    log('import + reproduce Red-Team SR1-F25 audit (unmodified)')
    RT, eco, demo, zrt = reproduce_redteam()
    log('import + reproduce R7.16 (unmodified)')
    R716, leak, proto, lay, rows, sweep = reproduce_r716()
    log('profile + claims + z3')
    prof, base_bits = choose_profile(R716, sweep)
    table = claim_table(eco, prof) if prof else []
    znew, zexp = z3_new(R716, prof) if prof else ({}, {})
    out = dict(
        spec='SIT-BIP-0501 R7.17: witness-local batches (Red-Team R7.15e) + owner-held cross-owner pooling',
        closes='SR1-F25 rule text (custody); 30 KiB single-seed claim stays model-only until R7.17d gate',
        rules=RULES, redteam_fix_adopted=RT.FIX,
        reproduced=dict(joint_row_seeds_recovered=demo['seeds_recovered_from_leaves'], owners=demo['owners'],
                        rt_z3=zrt, solo_single_seed_B=eco['single_seed_recovery_B'],
                        solo_over_budget_x=eco['single_over_budget_x'], single_holder_window=[eco['n_min'], eco['n_std']],
                        r716_leak_recovered=sum(r['seed_recovered'] for r in leak),
                        owner_held_privacy_binary=[p['binary_values_on_H'] for p in proto['privacy']],
                        owner_held_cheat_rejected=proto['cheating_owner_rejected']),
        owner_held_profile_model=prof, r714_query_bits=base_bits,
        owner_held_prover_lde_points=prof['owner_lde_points'] if prof else None,
        claim_table=table, z3=znew, z3_expected=zexp,
        scope=('Owner-held shared/per bytes are the R7.16 linear sweep model on frozen R7.15 terms, not a measured wire. '
               'Toy privacy test is R7.16 at |H|=512. Consensus cannot see who proved, so R7.17a/b are wallet and '
               'claim-scope rules. Query-bit parity q*log2(blowup) is the conjectured FRI soundness proxy.'),
        z3_version=z3.get_version_string())
    out['elapsed_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: R7.17 adopts R7.15e (0 B). Reproduced joint-row leak %d/%d, RT Z3 %s; solo %d B (%.3fx). '
          'Owner-held model profile log2 blowup %d, q %d (q*L %d >= %d), window %d-%d, 0 foreign seeds; Z3 %s'
          % (demo['seeds_recovered_from_leaves'], demo['owners'], zrt, eco['single_seed_recovery_B'],
             eco['single_over_budget_x'], prof['log2_blowup'], prof['queries'], prof['queries'] * prof['log2_blowup'],
             base_bits, prof['n_min'], prof['n_max_standard'], znew))
    log('done')


if __name__ == '__main__':
    main()

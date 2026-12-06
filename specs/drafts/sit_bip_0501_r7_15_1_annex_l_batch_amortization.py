#!/usr/bin/env python3
'''SIT-BIP-0501 R7.15.1: erratum + Annex L (linear-backend amortization bound).

Erratum. Turn 1470 filed specs/drafts/sit_bip_0501_r2_linear_backend_floor.py under
the label "R2", which is already taken by sit_bip_0501_r2_sunset_gated_batched_recovery.py.
That file is hereby cited as "R7.15 Annex L" and changes no SR-1 rule. Turn 1470's catalog
text said the FRI backend size was unmeasured. That is wrong: the shared FRI wire was measured
at Turn 1310 and is frozen in the R7.15 ledger. The single open SR-1 item is still R7.15's
measured full batched wire at n_min.

Annex L (informative) adds three facts on top of Turn 1470:
 L1  A linear-size backend (MPC/VOLE-in-the-head) commits >= tau*ell bits per statement,
     where ell = secret witness bits. A batch shares only the per-repetition GGM openings,
     so the per-recovery size is always >= tau*ell/8, whatever n is. FRI shares its whole
     transport term, so its per-recovery size SHARED/n + PER falls as n grows.
 L2  For VOLE-in-the-head, tau repetitions need N = 2^ceil(lambda/tau) GGM leaves each. The
     only tau whose bytes fit 30,720 B is tau = 2, which needs 2^64-leaf trees.
 L3  Under an explicit prover budget (PRG_BUDGET_LOG2), no linear point fits at any n.
The script builds a real SHA-256 GGM tree and checks all-but-one openings (k seeds of
16 B open 2^k - 1 leaves), and it measures PRG throughput on one core.
'''
import hashlib
import hmac
import importlib.util
import json
import math
import os
import random
import sys
import time

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
LAMBDA = 128
SEED_B = LAMBDA // 8          # GGM node seed
COM_B = 2 * LAMBDA // 8       # hidden-leaf commitment per repetition
CHAL_B = 32                   # Fiat-Shamir digest
PRG_BUDGET_LOG2 = 40          # explicit wallet-prover budget parameter (PRG calls)
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


LIN = load('sit_0501_annex_l_floor', os.path.join(HERE, 'sit_bip_0501_r2_linear_backend_floor.py'))
R715 = load('sit_r715_for_r7151', os.path.join(HERE, 'sit_bip_0501_r7_15_max_ledger_standard_cap_freeze.py'))
need(not R715.FAILS, 'R7.15 internal checks: %s' % R715.FAILS)
BUDGET = R715.BUDGET
SHARED, PER, N_STD, NORM = R715.SHARED, R715.PER, R715.N_STD, R715.NORM


# ---- witness size from the Annex L circuit (unmodified) ----
def witness_bits():
    rng = random.Random(0x7151)
    counts, ok = set(), 0
    for _ in range(8):
        seed = bytes(rng.getrandbits(8) for _ in range(64))
        ctx = LIN.Ctx()
        out = LIN.master_hmac(ctx, seed)
        ok += out == hmac.new(b'Bitcoin seed', seed, hashlib.sha512).digest()
        counts.add((ctx.total, ctx.secret))
    need(ok == 8, 'Annex L circuit HMAC mismatch (%d/8)' % ok)
    need(len(counts) == 1, 'gate count depends on seed')
    total, secret = counts.pop()
    return total, secret, secret + 512   # ell = secret AND outputs + 512 seed bits


# ---- real GGM all-but-one opening ----
def ggm_check(k, rng):
    calls = [0]

    def prg(s):
        calls[0] += 2
        return hashlib.sha256(b'\x00' + s).digest()[:SEED_B], hashlib.sha256(b'\x01' + s).digest()[:SEED_B]

    def expand(s, depth):
        lvl = [s]
        for _ in range(depth):
            nxt = []
            for x in lvl:
                a, b = prg(x)
                nxt += [a, b]
            lvl = nxt
        return lvl

    root = bytes(rng.getrandbits(8) for _ in range(SEED_B))
    levels = [[root]]
    for _ in range(k):
        nxt = []
        for x in levels[-1]:
            a, b = prg(x)
            nxt += [a, b]
        levels.append(nxt)
    build_calls = calls[0]
    leaves = levels[k]
    hidden = rng.randrange(1 << k)
    copath = []
    for d in range(1, k + 1):
        sib = (hidden >> (k - d)) ^ 1
        copath.append((d, sib, levels[d][sib]))
    rec = {}
    for d, sib, s in copath:
        sub = expand(s, k - d)
        base = sib << (k - d)
        for j, v in enumerate(sub):
            rec[base + j] = v
    good = (hidden not in rec and len(rec) == (1 << k) - 1 and all(rec[i] == leaves[i] for i in rec))
    open_b = len(copath) * SEED_B
    need(good, 'GGM k=%d all-but-one reconstruction failed' % k)
    need(build_calls == (1 << (k + 1)) - 2, 'GGM k=%d call count %d' % (k, build_calls))
    need(open_b == k * SEED_B, 'GGM k=%d opening bytes' % k)
    return dict(k=k, leaves=1 << k, hidden=hidden, reconstructed=len(rec), opening_B=open_b,
                build_prg_calls=build_calls, ok=good)


def prg_rate():
    s = b'\x11' * SEED_B
    n = 1 << 17
    t = time.perf_counter()
    for _ in range(n):
        s = hashlib.sha256(b'\x00' + s).digest()[:SEED_B]
    return n / (time.perf_counter() - t)


# ---- VOLEitH lower-bound byte model ----
def vole(tau, ell, n):
    k = -(-LAMBDA // tau)
    total = -(-(n * tau * ell) // 8) + tau * (k * SEED_B + COM_B) + CHAL_B
    calls_log2 = math.log2(tau) + (k + 1)   # tau trees, ~2^(k+1) PRG calls each
    return dict(tau=tau, k=k, total_B=total, per_recovery_B=round(total / n, 1),
                floor_per_recovery_B=math.ceil(tau * ell / 8), prover_prg_log2=round(calls_log2, 2))


def fri_per(n):
    return (SHARED + PER * n) / n


def main():
    t0 = time.time()
    A_total, A, ell = witness_bits()
    rng = random.Random(0x0501715)
    ggm = [ggm_check(k, rng) for k in (6, 10, 12)]
    rate = prg_rate()

    taus = (1, 2, 3, 4, 5, 6, 8, 11, 16)
    table = {t: [vole(t, ell, n) for n in (1, max(N_STD, 1))] for t in taus}
    feasible = [t for t in taus if vole(t, ell, 1)['prover_prg_log2'] <= PRG_BUDGET_LOG2]
    byte_fit_n1 = [t for t in taus if vole(t, ell, 1)['total_B'] <= BUDGET]
    tau_feas_min = min(feasible) if feasible else None

    # L1: per-recovery floor flat in n; FRI strictly decreasing
    for t in taus:
        prev = None
        for n in range(1, max(N_STD, 1) + 1):
            v = vole(t, ell, n)
            need(v['per_recovery_B'] >= v['floor_per_recovery_B'] - 0.05, 'tau %d n %d below floor' % (t, n))
            if prev is not None:
                need(v['per_recovery_B'] <= prev + 0.05, 'tau %d per-recovery rose at n %d' % (t, n))
            prev = v['per_recovery_B']
    fri_rows = {str(n): round(fri_per(n), 1) for n in range(1, max(N_STD, 1) + 1)}
    if N_STD >= 2:
        need(fri_per(2) < fri_per(1), 'FRI per-recovery not decreasing')
    # L2: only tau <= 2 fits by bytes, and its prover work exceeds the budget
    need(all(t <= 2 for t in byte_fit_n1), 'tau >= 3 fits 30 KiB by bytes: %s' % byte_fit_n1)
    for t in byte_fit_n1:
        need(vole(t, ell, 1)['prover_prg_log2'] > PRG_BUDGET_LOG2, 'byte-fitting tau %d within PRG budget' % t)
    need(tau_feas_min is not None and vole(tau_feas_min, ell, 1)['floor_per_recovery_B'] > BUDGET,
         'a PRG-feasible tau has floor <= budget')

    # Z3
    z = {}
    n = z3.Int('n')

    def chk(label, want, *cs):
        s = z3.Solver()
        s.add(*cs)
        r = s.check()
        need(r == want, 'z3 %s: %s want %s' % (label, r, want))
        z[label] = str(r)

    fits = []
    for t in feasible:
        k = -(-LAMBDA // t)
        over = 8 * (t * (k * SEED_B + COM_B) + CHAL_B)
        fits.append(n * t * ell + over <= 8 * BUDGET * n)
    chk('prg_feasible_linear_fits_any_n', z3.unsat, n >= 1, n <= 4096, z3.Or(*fits) if fits else z3.BoolVal(True))
    t2 = 2
    k2 = -(-LAMBDA // t2)
    over2 = 8 * (t2 * (k2 * SEED_B + COM_B) + CHAL_B)
    chk('linear_batch_beats_flat_floor', z3.unsat, n >= 1, n * t2 * ell + over2 < n * t2 * ell)
    shared_r, per_r = z3.RealVal(str(SHARED)), z3.RealVal(str(PER))
    if NORM.get('nonempty'):
        chk('fri_fits_at_n_min', z3.sat, n == NORM['n_min'], shared_r + per_r * n <= BUDGET * n)
        chk('fri_fits_below_n_min', z3.unsat, n >= 1, n <= NORM['n_min'] - 1, shared_r + per_r * n <= BUDGET * n)

    t2row = vole(2, ell, 1)
    years_py = 2 ** t2row['prover_prg_log2'] / rate / (365.25 * 86400)
    years_2p30 = 2 ** t2row['prover_prg_log2'] / 2 ** 30 / (365.25 * 86400)
    out = dict(
        spec='SIT-BIP-0501 R7.15.1: erratum (Turn 1470 file = R7.15 Annex L) + linear-backend amortization bound',
        erratum=dict(turn_1470_file='specs/drafts/sit_bip_0501_r2_linear_backend_floor.py',
                     cite_as='R7.15 Annex L (informative)',
                     r2_owner='specs/drafts/sit_bip_0501_r2_sunset_gated_batched_recovery.py',
                     fri_status='shared wire measured Turn 1310; frozen in R7.15; open item = full batched wire at n_min'),
        circuit=dict(and_total=A_total, and_secret=A, witness_bits_ell=ell),
        budget_B=BUDGET, prg_budget_log2=PRG_BUDGET_LOG2,
        ggm=ggm, sha256_prg_calls_per_s_1core_python=round(rate),
        tau2=dict(row=t2row, years_at_measured_python_rate=float('%.4g' % years_py),
                  years_at_hypothetical_2p30_per_s=float('%.4g' % years_2p30)),
        voleith_table={str(t): r for t, r in table.items()},
        byte_fitting_taus_n1=byte_fit_n1, prg_feasible_taus=feasible, tau_feasible_min=tau_feas_min,
        feasible_min_floor_per_recovery_B=vole(tau_feas_min, ell, 1)['floor_per_recovery_B'] if tau_feas_min else None,
        r715=dict(shared=SHARED, per_statement=PER, n_min=NORM.get('n_min'), n_std=N_STD,
                  window_nonempty=NORM.get('nonempty'), single_recovery_B=SHARED + PER,
                  per_recovery_B_by_n=fri_rows),
        z3=z,
        scope=('VOLEitH model is a lower bound: witness+corrections tau*ell bits per statement, GGM all-but-one '
               'openings and one commitment per repetition; it omits consistency-check and hash-domain bytes. '
               'PRG budget is a stated parameter, not a measured device limit. FRI numbers are the frozen R7.15 '
               'ledger, not a new measurement.'),
        z3_version=z3.get_version_string())
    out['elapsed_s'] = round(time.time() - t0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: ell=%d bits; byte-fitting taus %s need 2^%.2f PRG calls (%.3g yr @ %d/s python); '
          'min PRG-feasible tau=%s floor %s B/recovery at every n; R7.15 FRI single %s B, n_min %s, N_STD %s; '
          'GGM all-but-one ok k=6/10/12; Z3 %s'
          % (ell, byte_fit_n1, t2row['prover_prg_log2'], years_py, rate, tau_feas_min,
             out['feasible_min_floor_per_recovery_B'], SHARED + PER, NORM.get('n_min'), N_STD, z))


if __name__ == '__main__':
    main()

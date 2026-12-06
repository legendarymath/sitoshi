#!/usr/bin/env python3
'''SIT-BIP-0501 R7.14: fixed LDE coset shift and full-oracle batch byte ledger.

Answers Red-Team SR1-F23 (Turn 1315). R7.13 stays in force. R7.14 adds one
descriptor field and replaces the R7.13d lower-bound batch window with an
additive ledger built on the measured Turn 1310 wire.

R7.14a (normative) LDE coset. The descriptor gains lde_shift, which MUST be the
       int 31, the BabyBear multiplicative generator (bool, float, str and any
       other value are rejected, so one encoding survives). Layer-0 points are
       x_i = 31 * g^i with g of order |L0| = 2^19. 31 generates F_p^*, so
       31^|L0| != 1, 31 is not in <g>, and 31<g> is disjoint from the trace
       subgroup H < <g> (|H| = 2^15). Z_H(x_i) != 0 at every query, so a
       Z_H*r mask never vanishes at an opened point (F23 part b).
R7.14b (normative) Batch oracle layout (extends R7.13c):
       joint trace leaf i = the n rows at x_i plus the R7.9 FRI mask value
       M(x_i) (one E element, 40 B). M is fixed before any challenge, so it is
       committed in the trace round and needs no extra Merkle path.
       Q = one unsplit E-valued quotient (R7.12b) of the E-combination of all n
       statements; own tree; opened at x_i only.
       DEEP (R7.12c) opens T' only at x_i. The g*x relation is checked at z and
       g*z through OOD values: 16 columns x 2 points x 40 B = 1,280 B per
       statement, plus a shared Q(z).
       FRI = Turn 1310 7-layer radix-4 wire, optionally with the Turn 1314
       inherited-value encoding.
R7.14c (normative) The 30,720 B per-recovery class is n in [n_min, n_max],
       where n_max is the largest n at or under 400,000 WU (standard weight).
       Both bounds come from this ledger. Every other n stays valid and pays
       its weight; no recovery is excluded.
R7.14d R7.12 mask/OOD/degree rules and the R7.13 schema gate are unchanged.

Scope: shared FRI and trace bytes are Turn 1310 measurements; the Turn 1314
saving is transferred across fixtures (Benchmarker re-measure pending); Q
authentication is the exact expected multiproof size plus a Monte Carlo max.
'''
import hashlib
import importlib.util
import json
import math
import os
import random
import sys
import time

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
R713_PATH = os.path.join(HERE, 'sit_bip_0501_r7_13_strict_descriptor_batch_ledger.py')
F23_PATH = os.path.join(ROOT, 'implementation', 'redteam', 'sit_bip_0501_sr1_f23_batch_window_domain_audit.py')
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


R713 = load('sit_r713_for_r714', R713_PATH)
F23 = load('sit_f23_for_r714', F23_PATH)

P = 2013265921
GEN = 31
L0, Q, HASH, EVAL, FOLD = R713.L0, R713.Q, R713.HASH, R713.EVAL, R713.FOLD
BLOWUP = 16
HSIZE = L0 // BLOWUP
BUDGET, STD, BLOCK, COINBASE = 30720, 400000, 4000000, 4000
T1314_SAVED = (26880, 26960, 26320)
G = pow(GEN, (P - 1) // L0, P)


def in_lde_group(s):
    return pow(s % P, L0, P) == 1


def zh_classes(s):
    w = pow(G, HSIZE, P)
    sh = pow(s % P, HSIZE, P)
    return [(sh * pow(w, j, P) - 1) % P for j in range(BLOWUP)]


# ---- R7.14a coset shift ----
def shift_tests():
    out = {}
    need(P - 1 == 2 ** 27 * 15, 'BabyBear order')
    need(L0 == 2 ** 19 and F23.N == L0 and F23.Q == Q and F23.P == P, 'geometry mismatch with F23')
    gen = all(pow(GEN, (P - 1) // r, P) != 1 for r in (2, 3, 5))
    need(gen, '31 is not a generator')
    need(pow(G, L0, P) == 1 and pow(G, L0 // 2, P) != 1, 'g order')
    need(not in_lde_group(GEN), '31 lies in the LDE subgroup')
    z31 = zh_classes(GEN)
    z1 = zh_classes(1)
    need(all(z != 0 for z in z31), 'Z_H vanishes on the shifted coset')
    need(sum(1 for z in z1 if z == 0) == 1, 'unshifted domain should meet H in 1 of 16 classes')
    unsafe = {}
    for label, s in (('one', 1), ('minus_one', P - 1), ('g', G), ('g_12345', pow(G, 12345, P))):
        z = zh_classes(s)
        unsafe[label] = dict(in_lde_group=in_lde_group(s), zero_classes=sum(1 for v in z if v == 0))
        need(in_lde_group(s) and unsafe[label]['zero_classes'] == 1, 'control %s should meet H' % label)
    rng = random.Random(1414)
    draws, plain_hits, plain_draws, shift_hits = 1000, 0, 0, 0
    for _ in range(draws):
        c = 0
        for i in rng.sample(range(L0), Q):
            x = pow(G, i, P)
            on_h = pow(x, HSIZE, P) == 1
            need(on_h == (i % BLOWUP == 0), 'H membership vs residue')
            c += on_h
            shift_hits += pow(GEN * x % P, HSIZE, P) == 1
        plain_hits += c
        plain_draws += c > 0
    need(shift_hits == 0, 'shifted query landed on H')
    need(plain_draws >= 0.99 * draws, 'unshifted control rarely hits H')
    toy = F23.toy_mask_leak()
    need(not F23.FAIL, 'F23 toy failed: %s' % F23.FAIL)
    out.update(generator_31=gen, shift_in_lde_group=in_lde_group(GEN),
               zh_nonzero_classes_shift31=sum(1 for z in z31 if z != 0),
               zh_zero_classes_unshifted=sum(1 for z in z1 if z == 0), unsafe_controls=unsafe,
               mc=dict(draws=draws, queries=Q, unshifted_mean_h_hits=round(plain_hits / draws, 3),
                       unshifted_draws_with_hit=plain_draws, shifted_h_hits=shift_hits),
               f23_toy=toy, seven_algebraically_safe=not in_lde_group(7))
    return out


# ---- R7.14a descriptor ----
KEYS = set(R713.KEYS) | {'lde_shift'}
REF = dict(R713.REF)
REF['offsets'] = list(R713.REF['offsets'])
REF['lde_shift'] = GEN


def conforms(d):
    if not isinstance(d, dict) or set(d) != KEYS:
        return 'schema'
    if type(d['lde_shift']) is not int:
        return 'type'
    if d['lde_shift'] != GEN:
        return 'shift'
    return R713.conforms({k: d[k] for k in R713.KEYS})


def descriptor_hash(d):
    if conforms(d) != 'ok':
        raise ValueError('non-conforming descriptor')
    canon = json.dumps(d, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()
    tag = hashlib.sha256(b'SIT-BIP-0501/R7.14/air-descriptor').digest()
    return hashlib.sha256(tag + tag + canon).hexdigest()


def with_(**chg):
    d = dict(REF)
    d['offsets'] = list(REF['offsets'])
    d.update(chg)
    return d


def descriptor_tests():
    out = {}
    missing = with_()
    del missing['lde_shift']
    ctl = [('reference', with_(), 'ok'),
           ('t1310_unshifted_1', with_(lde_shift=1), 'shift'),
           ('shift_0', with_(lde_shift=0), 'shift'),
           ('shift_p_minus_1', with_(lde_shift=P - 1), 'shift'),
           ('shift_g', with_(lde_shift=G), 'shift'),
           ('shift_7_noncanonical', with_(lde_shift=7), 'shift'),
           ('shift_31_plus_p', with_(lde_shift=GEN + P), 'shift'),
           ('shift_float', with_(lde_shift=31.0), 'type'),
           ('shift_bool', with_(lde_shift=True), 'type'),
           ('shift_str', with_(lde_shift='31'), 'type'),
           ('shift_nan', with_(lde_shift=float('nan')), 'type'),
           ('missing_shift', missing, 'schema'),
           ('r713_reference_only', dict(R713.REF), 'schema')]
    res = {}
    for label, d, want in ctl:
        got = conforms(d)
        need(got == want, 'control %s: %s want %s' % (label, got, want))
        res[label] = got
    out['controls'] = res
    att = {}
    for label, chg in R713.F20.ATTACKS:
        got = conforms(with_(**chg))
        need(got != 'ok', 'R7.14 accepts F19/F20 attack %s' % label)
        att[label] = got
    out['f19_f20_attacks'] = att
    agree = 0
    for st in (0, 1, 9, 64, 65, True, 2.0):
        for rb in (63, 64, 66):
            for hb in (17, 32):
                a = R713.conforms(R713.with_(statements=st, trace_row_bytes=rb, hash_bytes=hb))
                b = conforms(with_(statements=st, trace_row_bytes=rb, hash_bytes=hb))
                need(a == b, 'R7.13 parity st=%r rb=%r hb=%r: %s vs %s' % (st, rb, hb, a, b))
                agree += 1
    out['r713_parity_cases'] = agree
    variants = [with_(lde_shift=s, statements=st) for s in (GEN, 31.0, GEN + P, '31', 7, 1, True)
                for st in (1, 1.0, True)]
    acc = [d for d in variants if conforms(d) == 'ok']
    canon = {json.dumps(d, sort_keys=True, separators=(',', ':'), allow_nan=False) for d in acc}
    need(len(canon) == 1, 'accepted encodings %d' % len(canon))
    out['malleability'] = dict(variants=len(variants), accepted_distinct_encodings=len(canon),
                               descriptor_sha256=descriptor_hash(REF))
    return out


# ---- R7.14b/c full-oracle ledger ----
def weight(n, shared, per):
    return 4 * (53 + 41 * n) + 2 + shared + 5 + n * (per + 3 + 70)


def window(shared, per):
    room = BUDGET - per
    nmin = -(-shared // room) if room > 0 else None
    nmax = 0
    while weight(nmax + 1, shared, per) <= STD:
        nmax += 1
    ok = nmin is not None and nmin <= nmax
    row = dict(shared=shared, per_statement=per, n_min=nmin, n_max_standard=nmax, nonempty=ok)
    if ok:
        row['per_recovery_bytes'] = {str(n): round(shared / n + per, 1) for n in (nmin, nmax)}
        w = weight(nmin, shared, per)
        row['weight_at_n_min'] = w
        row['recoveries_per_block_at_n_min'] = ((BLOCK - COINBASE) // w) * nmin
    return row


def ledger():
    marginal = F23.MARGINAL
    shared_meas = {n: b - marginal * n for n, b in F23.T1310.items()}
    s_max = max(shared_meas.values())
    need(all(s % EVAL == 0 for s in T1314_SAVED), 'Turn 1314 savings not whole E values')
    save = min(T1314_SAVED)
    sizes = [L0] + list(R713.FRI_SIZES)
    distinct = sum(R713.exp_tree(Q, s // FOLD)[0] for s in sizes)
    need(max(T1314_SAVED) // EVAL <= distinct, 'Turn 1314 omits more values than distinct fold positions')
    _, ts = R713.exp_tree(Q, L0)
    rng = random.Random(1415)
    depth = L0.bit_length() - 1
    mc = [R713.count_tree(rng.sample(range(L0), Q), depth) for _ in range(500)]
    need(abs(sum(mc) / len(mc) - ts) <= 0.03 * ts, 'Q-tree MC vs exact')
    q_exp = Q * EVAL + HASH * ts + HASH + EVAL
    q_max = Q * EVAL + HASH * max(mc) + HASH + EVAL
    mask_col = Q * EVAL
    cols = R713.REF['trace_row_bytes'] // 4
    ood = cols * len(R713.REF['offsets']) * EVAL
    per = marginal + ood
    sc = {}
    sc['f23_transport_only'] = window(s_max, marginal)
    f23 = sc['f23_transport_only']
    need((f23['n_min'], f23['n_max_standard']) == (10, 21), 'weight model does not reproduce F23 window 10-21')
    for qlabel, qb in (('q_expected', q_exp), ('q_mc_max', q_max)):
        full = s_max + mask_col + int(math.ceil(qb))
        sc['conservative_' + qlabel] = window(full, per)
        sc['inherited_' + qlabel] = window(full - save, per)
    sc['virtual_quotient_inherited'] = window(s_max + mask_col - save, per + marginal)
    terms = dict(t1310_shared_max=s_max, t1310_per_statement_rows=marginal, mask_column=mask_col,
                 quotient_expected=round(q_exp, 1), quotient_mc_max=q_max,
                 q_auth_hashes_expected=round(ts, 2), q_auth_hashes_mc_max=max(mc),
                 ood_per_statement=ood, per_statement=per, t1314_saving_used=save,
                 t1314_omitted_values_max=max(T1314_SAVED) // EVAL,
                 expected_distinct_fold_positions=round(distinct, 1))
    return terms, sc


def z3_facts(sc):
    out = {}
    n = z3.Int('n')

    def chk(label, want, *cs):
        s = z3.Solver()
        s.add(*cs)
        r = s.check()
        need(r == want, 'z3 %s: %s' % (label, r))
        out[label] = str(r)

    def fits(row):
        return row['shared'] + row['per_statement'] * n <= BUDGET * n

    def std(row):
        return 219 + row['shared'] + n * (row['per_statement'] + 237) <= STD

    for label in sorted(sc):
        row = sc[label]
        chk(label + '_window', z3.sat if row['nonempty'] else z3.unsat, n >= 1, fits(row), std(row))
        if row['nonempty']:
            chk(label + '_below_n_min', z3.unsat, n >= 1, n <= row['n_min'] - 1, fits(row))
            chk(label + '_above_n_max', z3.unsat, n >= row['n_max_standard'] + 1, std(row))
    return out


def fmt(r):
    if r['nonempty']:
        return '%s-%s' % (r['n_min'], r['n_max_standard'])
    return 'empty (n_min %s > n_max %s)' % (r['n_min'], r['n_max_standard'])


def main():
    t0 = time.time()
    shift = shift_tests()
    desc = descriptor_tests()
    terms, sc = ledger()
    z = z3_facts(sc)
    norm = sc['inherited_q_mc_max']
    out = dict(spec='SIT-BIP-0501 R7.14 fixed LDE coset shift and full-oracle batch ledger',
               target='Red-Team SR1-F23 (Turn 1315)', reference_descriptor=REF, shift=shift,
               descriptor=desc, ledger_terms=terms, windows=sc, normative_window=norm, z3=z,
               z3_version=z3.get_version_string(),
               scope=('Shift: exact over all 16 residue classes plus a 1,000-draw MC at 2^19. Ledger: Turn 1310 '
                      'measured shared and row bytes; Turn 1314 saving transferred across fixtures; Q auth '
                      'expected and MC max; OOD, mask column and Q(z) at 40 B per E element. No new prover run.'))
    out['elapsed_s'] = round(time.time() - t0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: R7.14 shift 31 keeps %d queries x %d draws off H (unshifted mean %.2f hits); %d F19/F20 attacks '
          'rejected, 1 encoding; F23 window reproduced 10-21; full ledger conservative %s, with Turn 1314 '
          'encoding %s; virtual-Q alternative %s'
          % (Q, shift['mc']['draws'], shift['mc']['unshifted_mean_h_hits'], len(desc['f19_f20_attacks']),
             fmt(sc['conservative_q_mc_max']), fmt(norm), fmt(sc['virtual_quotient_inherited'])))


if __name__ == '__main__':
    main()

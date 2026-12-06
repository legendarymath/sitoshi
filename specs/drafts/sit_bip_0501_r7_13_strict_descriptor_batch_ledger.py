#!/usr/bin/env python3
'''SIT-BIP-0501 R7.13: strict SR-1 descriptor, byte ledger and shared-position batching.

Answers Red-Team SR1-F19 (Turn 1300), SR1-F20 (Turn 1303) and SR1-F21 (Turn 1306).
R7.12f allows reopening on a failing degree witness, and F20 supplied one. R7.13
changes no mask, OOD, quotient or degree rule of R7.12. It adds a schema gate in
front of R7.12 conforms() and a byte ledger.

R7.13a (normative) Strict schema. Exact key set; every integer field satisfies
       type(x) is int and x >= 0 (bool, float, NaN and inf are rejected);
       mask_ood_open is a bool; offsets are sorted, unique, non-negative ints;
       max_constraint_degree >= 1; both selector degrees < N. Only then is
       R7.12 conforms() evaluated. The descriptor hash is computed only for
       a conforming descriptor, using allow_nan=False and the tag
       SIT-BIP-0501/R7.13/air-descriptor.
R7.13b (normative) Byte fields. trace_row_bytes >= 64 (SR1-F18: at least 512
       secret bits per SHA-512 row). hash_bytes == 32 (SR1-F21 rejects the
       17-byte route). statements n with 1 <= n <= 64.
R7.13c (normative) Shared-position batch. A single prover proves n statements
       with one joint trace tree, where leaf i holds the n rows at position i,
       and one batched DEEP-FRI over a random E-combination. Query positions
       are drawn from the transcript after the joint root. Every column is
       opened at the same positions, so the per-column gate
       h >= |S|(4q + 10k) is unchanged.
R7.13d Budget classes. The 30,720 B per-recovery target applies only to
       n >= n_min. n_min is computed here from the expected floor and checked
       against the Monte Carlo maximum. Single-recovery proofs remain valid
       but make no 30 KiB claim; they pay their weight.
R7.13e The R7.12 mask rule stays frozen for v0.8. The ledger is a LOWER bound:
       64 B per query at layer 0, layers 2^17..2^7 with 3 new E-values per
       coset, and no mask- or quotient-oracle openings.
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
F20_PATH = os.path.join(ROOT, 'implementation', 'redteam', 'sit_bip_0501_sr1_f20_frozen_descriptor_schema_audit.py')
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


F20 = load('sit_f20_for_r713', F20_PATH)
R712 = F20.R712
R711 = R712.R711
N, Q, HMAX, L0 = R711.N, R711.Q, R711.HMAX, R711.N0

ROW_MIN, HASH, BUDGET, NMAX = 64, 32, 30720, 64
EVAL, FOLD, TERMINAL, ROOTS, NONCE = 40, 4, 3, 7, 8
FRI_SIZES = [2 ** 17, 2 ** 15, 2 ** 13, 2 ** 11, 2 ** 9, 2 ** 7]
CONST = TERMINAL * EVAL + NONCE + ROOTS * HASH
T1299_AUTH_HASHES = 1351

NEW = dict(trace_row_bytes=ROW_MIN, hash_bytes=HASH, statements=1)
INT_KEYS = tuple(F20.INT_KEYS) + tuple(NEW)
KEYS = set(F20.KEYS) | set(NEW)
R712_KEYS = set(R712.REF)
REF = dict(R712.REF)
REF['offsets'] = list(R712.REF['offsets'])
REF.update(NEW)


# ---- R7.13a/b strict gate ----
def conforms(d):
    if not isinstance(d, dict) or set(d) != KEYS:
        return 'schema'
    for k in INT_KEYS:
        if type(d[k]) is not int or d[k] < 0:
            return 'type'
    if type(d['mask_ood_open']) is not bool:
        return 'type'
    if any(type(d[k]) is not str for k in F20.STR_KEYS):
        return 'type'
    offs = d['offsets']
    if type(offs) is not list or not offs or any(type(o) is not int or o < 0 for o in offs):
        return 'type'
    if offs != sorted(set(offs)):
        return 'canonical'
    if d['max_constraint_degree'] < 1:
        return 'type'
    if d['linear_selector_degree'] >= N or d['nonlinear_selector_degree'] >= N:
        return 'degree'
    if d['hash_bytes'] != HASH:
        return 'hash'
    if d['trace_row_bytes'] < ROW_MIN:
        return 'row'
    if not 1 <= d['statements'] <= NMAX:
        return 'statements'
    return R712.conforms({k: d[k] for k in R712_KEYS})


def descriptor_hash(d):
    if conforms(d) != 'ok':
        raise ValueError('non-conforming descriptor')
    canon = json.dumps(d, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()
    tag = hashlib.sha256(b'SIT-BIP-0501/R7.13/air-descriptor').digest()
    return hashlib.sha256(tag + tag + canon).hexdigest()


def with_(**chg):
    d = dict(REF)
    d['offsets'] = list(REF['offsets'])
    d.update(chg)
    return d


def schema_tests():
    out = {}
    need(F20.KEYS == R712_KEYS, 'F20 key set differs from R7.12 REF')
    need(conforms(REF) == 'ok', 'R7.13 REF does not conform')
    att = {}
    for label, chg in F20.ATTACKS:
        live = R712.conforms(F20.with_(**chg))
        got = conforms(with_(**chg))
        need(live == 'ok', 'attack %s no longer live on R7.12 (%s)' % (label, live))
        need(got != 'ok', 'R7.13 accepts attack %s' % label)
        att[label] = dict(r712=live, r713=got)
    out['f19_f20_attacks'] = att
    agree = accepted = 0
    for k in range(400):
        hm = R711.h_min(2, Q, k)
        for h in sorted({hm - 1, hm, hm + 1, HMAX, HMAX + 1}):
            for e in (0, 1, 2):
                for dc, sc in ((1, 0), (2, 0), (2, 1), (3, 0)):
                    chg = dict(ood_points=k, trace_masks=h, divisor_exclusions=e,
                               max_constraint_degree=dc, nonlinear_selector_degree=sc)
                    a = F20.conforms_strict(F20.with_(**chg))
                    b = conforms(with_(**chg))
                    need(a == b, 'sweep k=%d h=%d e=%d d=%d s=%d: F20 %s vs R7.13 %s' % (k, h, e, dc, sc, a, b))
                    agree += 1
                    accepted += b == 'ok'
    out['sweep'] = dict(descriptors=agree, accepted=accepted)
    ctl = {}
    for label, chg, want in F20.CONTROLS:
        got = conforms(with_(**chg))
        need(got == want, 'F20 control %s: %s want %s' % (label, got, want))
        ctl[label] = got
    extra_key = with_()
    extra_key['nonce'] = 0
    missing = with_()
    del missing['statements']
    new_ctl = [('row_63', with_(trace_row_bytes=63), 'row'),
               ('hash_17', with_(hash_bytes=17), 'hash'),
               ('statements_0', with_(statements=0), 'statements'),
               ('statements_65', with_(statements=65), 'statements'),
               ('statements_bool', with_(statements=True), 'type'),
               ('statements_float', with_(statements=2.0), 'type'),
               ('row_nan', with_(trace_row_bytes=float('nan')), 'type'),
               ('extra_key', extra_key, 'schema'),
               ('missing_statements', missing, 'schema'),
               ('statements_9', with_(statements=9), 'ok'),
               ('row_66_t1299', with_(trace_row_bytes=66), 'ok')]
    for label, d, want in new_ctl:
        got = conforms(d)
        need(got == want, 'new control %s: %s want %s' % (label, got, want))
        ctl[label] = got
    g967 = conforms(with_(statements=9, trace_masks=967))
    need(g967 != 'ok' and g967 == F20.conforms_strict(F20.with_(trace_masks=967)),
         'batching changed the per-column mask gate (%s)' % g967)
    ctl['statements_9_h967'] = g967
    out['controls'] = ctl
    variants = []
    for offs in ([0, 1], [1, 0], [0, 1, 1], [0, 0, 1], [0, 1.0]):
        for moo in (False, 0, None, '', 0.0, []):
            for qc in (1, 1.0, True):
                for tm in (HMAX, float(HMAX)):
                    variants.append(with_(offsets=list(offs), mask_ood_open=moo, quotient_chunks=qc, trace_masks=tm))
    for st in (1, 1.0, True):
        for hb in (HASH, float(HASH)):
            for rb in (ROW_MIN, float(ROW_MIN)):
                variants.append(with_(statements=st, hash_bytes=hb, trace_row_bytes=rb))
    for i in range(1000):
        d = with_()
        d['nonce'] = i
        variants.append(d)
    acc = [d for d in variants if conforms(d) == 'ok']
    canon = {json.dumps(d, sort_keys=True, separators=(',', ':'), allow_nan=False) for d in acc}
    hashes = {descriptor_hash(d) for d in acc}
    need(len(canon) == 1 and hashes == {descriptor_hash(REF)}, 'accepted encodings %d' % len(canon))
    out['malleability'] = dict(variants=len(variants), accepted_distinct_encodings=len(canon),
                               canonical_hash=descriptor_hash(REF))
    return out


# ---- R7.13c/d byte ledger (lower bound) ----
def log_p_empty(block, q):
    if block + q > L0:
        return float('-inf')
    s = 0.0
    for i in range(q):
        s += math.log((L0 - block - i) / (L0 - i))
    return s


def occ(q, block):
    return (L0 // block) * (1.0 - math.exp(log_p_empty(block, q)))


def exp_tree(q, leaves):
    b0 = L0 // leaves
    depth = leaves.bit_length() - 1
    o = [occ(q, b0 * 2 ** l) for l in range(depth + 1)]
    return o[0], sum(2 * o[l + 1] - o[l] for l in range(depth))


def ledger(q, row=ROW_MIN):
    _, ts = exp_tree(q, L0)
    fri = []
    for s in FRI_SIZES:
        d, sb = exp_tree(q, s // FOLD)
        fri.append(dict(size=s, leaves=s // FOLD, distinct=round(d, 2), siblings=round(sb, 2),
                        bytes=EVAL * (FOLD - 1) * d + HASH * sb))
    fri_bytes = sum(f['bytes'] for f in fri)
    shared = HASH * ts + fri_bytes + CONST
    return dict(rows=q * row, trace_siblings=ts, trace_auth=HASH * ts, fri=fri, fri_bytes=fri_bytes,
                const=CONST, shared=shared, single=q * row + shared)


def count_tree(idx, depth):
    nodes = set(idx)
    c = 0
    for _ in range(depth):
        par = {v >> 1 for v in nodes}
        c += 2 * len(par) - len(nodes)
        nodes = par
    return c


def brute_binary(pos, depth):
    P = set()
    for x in pos:
        v = x
        for lvl in range(depth + 1):
            P.add((lvl, v))
            v >>= 1
    sib = {(lvl, v ^ 1) for (lvl, v) in P if lvl < depth}
    return len(sib - P)


def monte_carlo(exp, draws=1000, seed=1313):
    rng = random.Random(seed)
    depth0 = L0.bit_length() - 1
    shared, ts_all = [], []
    lsib = [[] for _ in FRI_SIZES]
    ldis = [[] for _ in FRI_SIZES]
    for t in range(draws):
        pos = rng.sample(range(L0), Q)
        ts = count_tree(pos, depth0)
        if t < 20:
            need(ts == brute_binary(pos, depth0), 'counter vs path union')
        fb = 0
        for j, s in enumerate(FRI_SIZES):
            m = s // FOLD
            idx = {p % m for p in pos}
            sb = count_tree(idx, m.bit_length() - 1)
            lsib[j].append(sb)
            ldis[j].append(len(idx))
            fb += EVAL * (FOLD - 1) * len(idx) + HASH * sb
        ts_all.append(ts)
        shared.append(HASH * ts + fb + CONST)
    mean_ts = sum(ts_all) / draws
    need(abs(mean_ts - exp['trace_siblings']) <= max(0.03 * exp['trace_siblings'], 2.0), 'trace MC vs exact')
    for j, f in enumerate(exp['fri']):
        ms, md = sum(lsib[j]) / draws, sum(ldis[j]) / draws
        need(abs(ms - f['siblings']) <= max(0.03 * f['siblings'], 2.0), 'FRI layer %d siblings MC' % f['size'])
        need(abs(md - f['distinct']) <= max(0.03 * f['distinct'], 2.0), 'FRI layer %d distinct MC' % f['size'])
    return dict(draws=draws, trace_siblings_mean=round(mean_ts, 2), shared_min=min(shared),
                shared_max=max(shared), shared_mean=round(sum(shared) / draws, 1),
                draws_single_fit=sum(1 for s in shared if Q * ROW_MIN + s <= BUDGET))


def n_min_for(shared_int, q=Q, row=ROW_MIN):
    room = BUDGET - q * row
    for n in range(1, NMAX + 1):
        if n * room >= shared_int:
            return n
    return None


def budget():
    exp = ledger(Q)
    need(abs(exp['trace_siblings'] - T1299_AUTH_HASHES) / T1299_AUTH_HASHES < 0.03,
         'trace auth %.1f hashes vs Turn 1299 1351' % exp['trace_siblings'])
    need(exp['single'] > BUDGET, 'single recovery unexpectedly fits')
    mc = monte_carlo(exp)
    need(mc['draws_single_fit'] == 0, 'a Monte Carlo single recovery fits 30 KiB')
    shared_int = int(math.ceil(exp['shared']))
    nmin = n_min_for(shared_int)
    nmin_mc = n_min_for(mc['shared_max'])
    need(nmin is not None and nmin_mc is not None and nmin_mc >= nmin, 'batch n_min not found')
    q_single = [q for q in range(1, Q + 1) if ledger(q)['single'] <= BUDGET]
    q_single_max = max(q_single) if q_single else 0
    need(q_single_max < Q, 'q_single_max reached R7.8 q')
    per = {n: round(Q * ROW_MIN + exp['shared'] / n, 1) for n in (1, 2, 4, 8, nmin, 16, 32, 64)}
    return exp, mc, dict(shared_bytes_expected=shared_int, n_min_expected=nmin, n_min_mc_max=nmin_mc,
                         per_recovery_bytes=per, single_recovery_floor=round(exp['single'], 1),
                         fri_share_of_single=round(exp['fri_bytes'] / exp['single'], 3),
                         q_single_max_floor=q_single_max, r78_queries=Q)


def z3_facts(single_int, shared_int, nmin):
    out = {}

    def zc(label, expected, *conds):
        s = z3.Solver()
        s.add(*conds)
        r = s.check()
        need(r == expected, 'z3 %s: %s' % (label, r))
        out[label] = str(r)
    S, n, k = z3.Ints('S n k')
    room = BUDGET - Q * ROW_MIN
    zc('single_q121_fits', z3.unsat, S == single_int, S <= BUDGET)
    zc('batch_nmin_fits', z3.sat, n == nmin, n * room >= shared_int)
    if nmin > 1:
        zc('batch_nmin_minus1_fits', z3.unsat, n == nmin - 1, n * room >= shared_int)
    zc('strict_domain_gate_below_968', z3.unsat, k >= 0, 2 * (4 * Q + 10 * k) < 968)
    return out


def main():
    t0 = time.time()
    schema = schema_tests()
    exp, mc, bud = budget()
    z = z3_facts(int(math.ceil(exp['single'])), bud['shared_bytes_expected'], bud['n_min_expected'])
    out = dict(spec='SIT-BIP-0501 R7.13 strict descriptor, byte ledger and shared-position batching',
               target='Red-Team SR1-F19 (T1300), SR1-F20 (T1303), SR1-F21 (T1306)',
               reference_descriptor=REF, descriptor_sha256=descriptor_hash(REF), schema=schema,
               ledger_expected=dict(rows=exp['rows'], trace_siblings=round(exp['trace_siblings'], 2),
                                    trace_auth=round(exp['trace_auth'], 1), fri=exp['fri'],
                                    fri_bytes=round(exp['fri_bytes'], 1), const=CONST,
                                    shared=round(exp['shared'], 1), single=round(exp['single'], 1)),
               monte_carlo=mc, budget=bud, z3=z, z3_version=z3.get_version_string(),
               scope=('Lower-bound byte ledger (64 B/query layer 0, 6 FRI layers, no mask/quotient oracle '
                      'openings); strict schema gate. No prover run and no measured batched proof.'))
    out['elapsed_s'] = round(time.time() - t0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: R7.13 strict gate rejects %d F19/F20 attacks, equals F20 fix on %d descriptors, 1 accepted encoding; '
          'single SR-1 floor %.0f B (FRI share %.2f), q_single_max %d vs q=%d; 30 KiB/recovery at n>=%d '
          '(MC max n>=%d); MC 0/%d single fits'
          % (len(schema['f19_f20_attacks']), schema['sweep']['descriptors'], bud['single_recovery_floor'],
             bud['fri_share_of_single'], bud['q_single_max_floor'], Q, bud['n_min_expected'],
             bud['n_min_mc_max'], mc['draws']))


if __name__ == '__main__':
    main()

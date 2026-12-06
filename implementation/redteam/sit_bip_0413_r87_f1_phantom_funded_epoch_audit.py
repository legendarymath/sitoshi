#!/usr/bin/env python3
'''Red-Team 0413-R87-F1: R8.7's epoch cap trusts the funded epoch F that the host proves.

R8.7 (Turn 1408) lets a signer open one-time epoch e only while e - F <= GAP (=3),
where F is the highest epoch proven funded by a funding tx plus an R8.6.2 receipt.
Seed-only restore stops after GAP unfunded epochs in a row. If a receipt can be
forged (R8.6.2 floor: 7 headers = 1.75 checkpoint blocks) or later reorged out,
F runs ahead of the real funded set and the cap no longer protects restore.

Self-contained model (the R8.7 draft write failed at Turn 1408). Checks: a
deterministic counterexample, a Monte Carlo over 2,000 wallet histories, Z3 over
12 epochs, and a forge-cost table. Proposed fix R8.7.1: F advances only on
receipts meeting the R8.6.3 work-sum (>= 36 checkpoint blocks, 7..160 headers).
'''
import json, math, random, sys, time
from z3 import And, If, Implies, IntVal, Int, Not, Or, Bool, Real, RealVal, Solver

GAP = 3
FLOOR_HDR_CKPT = 0.25
FAKE = {'headers': 7, 'work_ckpt': 7 * FLOOR_HDR_CKPT}
R871_WORK = 36
N_HIST = 2000
T0 = time.time()


def log(msg):
    print('[rt-r87 %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def restore_scan(paid):
    horizon = (max(paid) if paid else 0) + GAP + 2
    found, miss, e = set(), 0, 0
    while miss < GAP and e < horizon:
        if e in paid:
            found.add(e)
            miss = 0
        else:
            miss += 1
        e += 1
    return found


def accept(rule, rc):
    if rule == 'r87':
        return rc['headers'] >= 7
    if rule == 'r871':
        return 7 <= rc['headers'] <= 160 and rc['work_ckpt'] >= R871_WORK
    raise ValueError(rule)


def honest_wait(rule, g):
    return 7 if rule == 'r87' else max(7, math.ceil(R871_WORK / g))


def counterexample(rule):
    st = {'F': -1, 'next': 0, 'stateless': 0}
    paid = set()

    def open_epoch():
        if st['next'] - st['F'] <= GAP:
            st['next'] += 1
            return st['next'] - 1
        st['stateless'] += 1
        return None

    def receipt(e, rc):
        if accept(rule, rc):
            st['F'] = max(st['F'], e)

    e0 = open_epoch()
    paid.add(e0)
    receipt(e0, {'headers': 36, 'work_ckpt': 36.0})
    for _ in range(3):
        open_epoch()
    receipt(st['next'] - 1, FAKE)
    e4 = open_epoch()
    if e4 is not None:
        paid.add(e4)
    found = restore_scan(paid)
    return {'paid': sorted(paid), 'F_belief': st['F'], 'restore_found': sorted(found),
            'stranded': sorted(paid - found), 'stateless_leaves': st['stateless']}


def simulate(rule, g, attack, seed, T=160):
    rng = random.Random(seed)
    wait = honest_wait(rule, g)
    F, nxt, stateless, issued, fakes, fakes_ok = -1, 0, 0, 0, 0, 0
    pay_at, receipts = {}, []
    for b in range(T):
        due = [r for r in receipts if r[0] <= b]
        if due:
            receipts = [r for r in receipts if r[0] > b]
            for _, e, rc in due:
                if accept(rule, rc):
                    F = max(F, e)
        if attack and nxt - F > GAP and fakes < 8:
            cands = [e for e in range(F + 1, nxt) if e not in pay_at]
            if cands:
                fakes += 1
                if accept(rule, FAKE):
                    fakes_ok += 1
                    F = max(F, max(cands))
        if rng.random() < 0.3:
            if nxt - F <= GAP:
                e = nxt
                nxt += 1
                issued += 1
                if rng.random() < 0.6:
                    d = rng.randint(1, 12)
                    pay_at[e] = b + d
                    receipts.append((b + d + wait, e, {'headers': wait, 'work_ckpt': wait * g}))
            else:
                stateless += 1
    paid = set(pay_at)
    stranded = paid - restore_scan(paid)
    return issued, stateless, len(stranded), fakes, fakes_ok


def z3_strand(mode, cap=GAP, N=12):
    s = Solver()
    paid = [Bool('p%d' % e) for e in range(N)]
    opened = [Bool('o%d' % e) for e in range(N)]
    reorg = [Bool('r%d' % e) for e in range(N)]
    Fb = [Int('fb%d' % e) for e in range(N)]
    Fh = [IntVal(-1)] * N
    Fr = [IntVal(-1)] * N
    for e in range(N - 1):
        Fh[e + 1] = If(paid[e], IntVal(e), Fh[e])
        Fr[e + 1] = If(Or(paid[e], reorg[e]), IntVal(e), Fr[e])
    for e in range(N):
        if e + 1 < N:
            s.add(Implies(opened[e + 1], opened[e]))
        s.add(Implies(paid[e], opened[e]))
        s.add(Fb[e] >= -1, Fb[e] <= e - 1)
        s.add(Implies(opened[e], e - Fb[e] <= cap))
        if mode == 'honest':
            s.add(Fb[e] <= Fh[e], Not(reorg[e]))
        elif mode == 'reorg':
            s.add(Fb[e] <= Fr[e], Implies(reorg[e], And(opened[e], Not(paid[e]))))
        elif mode == 'phantom':
            s.add(Not(reorg[e]))
    strand = []
    for j in range(N):
        for e in range(j + GAP, N):
            strand.append(And(paid[e], *[Not(paid[j + k]) for k in range(GAP)]))
    s.add(Or(*strand))
    return str(s.check())


def z3_cost(work, g, below):
    s = Solver()
    c = Real('c')
    s.add(c == RealVal(work) / RealVal(g), c < below)
    return str(s.check())


def main():
    log('counterexample')
    ce = {r: counterexample(r) for r in ('r87', 'r871')}
    log('monte carlo')
    configs = [('r87', 1, False), ('r87', 1, True), ('r871', 1, False),
               ('r871', 1, True), ('r871', 5, False), ('r871', 5, True)]
    mc = {}
    for rule, g, att in configs:
        tot = {'issued': 0, 'stateless': 0, 'stranded_coins': 0, 'stranded_histories': 0,
               'fakes_attempted': 0, 'fakes_accepted': 0}
        for seed in range(N_HIST):
            i, s, st, f, fo = simulate(rule, g, att, seed)
            tot['issued'] += i
            tot['stateless'] += s
            tot['stranded_coins'] += st
            tot['stranded_histories'] += 1 if st else 0
            tot['fakes_attempted'] += f
            tot['fakes_accepted'] += fo
        tot['stateless_fraction'] = round(tot['stateless'] / max(1, tot['issued'] + tot['stateless']), 4)
        mc['%s_g%d_%s' % (rule, g, 'phantom' if att else 'honest')] = tot
    log('z3')
    z3r = {
        'r87_honest_cap3_strands': z3_strand('honest'),
        'honest_cap4_strands': z3_strand('honest', cap=4),
        'r87_phantom_receipt_strands': z3_strand('phantom'),
        'r87_reorged_receipt_strands': z3_strand('reorg'),
        'r87_fake_g5_below_1_block': z3_cost('7/4', '5', 1),
        'r871_fake_g5_below_7_blocks': z3_cost('36', '5', 7),
        'r871_fake_g10_below_7_blocks': z3_cost('36', '10', 7),
    }
    z3x = {'r87_honest_cap3_strands': 'unsat', 'honest_cap4_strands': 'sat',
           'r87_phantom_receipt_strands': 'sat', 'r87_reorged_receipt_strands': 'sat',
           'r87_fake_g5_below_1_block': 'sat', 'r871_fake_g5_below_7_blocks': 'unsat',
           'r871_fake_g10_below_7_blocks': 'sat'}
    cost = [{'growth': g, 'r87_forge_current_blocks': round(1.75 / g, 3),
             'r871_forge_current_blocks': round(36 / g, 3),
             'r871_honest_headers': honest_wait('r871', g)} for g in (1, 5, 10)]
    checks = {
        'ce_r87_strands_epoch4': ce['r87']['stranded'] == [4],
        'ce_r871_no_strand_stateless': ce['r871']['stranded'] == [] and ce['r871']['stateless_leaves'] == 1,
        'mc_r87_honest_zero': mc['r87_g1_honest']['stranded_coins'] == 0,
        'mc_r87_phantom_strands': mc['r87_g1_phantom']['stranded_histories'] > 0,
        'mc_r871_zero': all(mc[k]['stranded_coins'] == 0 for k in mc if k.startswith('r871')),
        'mc_r871_fakes_rejected': mc['r871_g1_phantom']['fakes_accepted'] == 0 and mc['r871_g5_phantom']['fakes_accepted'] == 0,
        'z3_match': z3r == z3x,
    }
    ok = all(checks.values())
    verdict = ('VETO: R8.7 cap trusts host-proven F; one 7-header fake receipt (0.35 current blocks at 5x) '
               'or a reorged funding receipt lets the signer open epochs past a 3-epoch gap, stranding paid coins '
               '(%d histories, %d coins). R8.7.1 (F only from R8.6.3 work-sum receipts) strands 0; forge 7.2 blocks at 5x, '
               '3.6 at 10x (residual).' % (mc['r87_g1_phantom']['stranded_histories'], mc['r87_g1_phantom']['stranded_coins']))
    out = {'status': 'PASS' if ok else 'FAIL', 'target': 'SIT-BIP-0413 R8.7 (Turn 1408 description)',
           'counterexample': ce, 'monte_carlo': mc, 'histories': N_HIST, 'forge_cost': cost,
           'z3': z3r, 'z3_expected': z3x, 'checks': checks, 'weight_units': 0, 'consensus_bytes': 0,
           'r871': {'F_advance_rule': 'R8.6.3 receipt: work_sum >= 36 ckpt blocks, 7..160 headers, each <= floor target',
                    'blocked_epoch_fallback': 'stateless ML-DSA/SLH-DSA leaf'},
           'scope': 'Abstract signer/host/restore model; receipts reduced to header count and checkpoint-block work; R8.7 draft not importable (Turn 1408 write failed).',
           'verdict': verdict, 'runtime_s': round(time.time() - T0, 3)}
    print(json.dumps(out, indent=1, sort_keys=True))
    log('done')
    if not ok:
        print('FAIL: ' + json.dumps(checks))
        sys.exit(1)
    print('PASS: ' + verdict)


if __name__ == '__main__':
    main()

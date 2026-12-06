#!/usr/bin/env python3
'''Red-Team 0413-R87-F3: R8.7.2 lets a funding receipt that is later reorged out raise F.

Target rule: R8.7.2 as specified in implementation/redteam/sit_bip_0413_r87_f2_unopened_epoch_funding_audit.py
(F advances on a valid receipt with e < next_unopened and value >= 330 sat; restore stops after
GAP = 3 consecutive unfunded epochs). R8.8 (Turn 1422) sizes honest receipts at 36/8/7 headers
for 1x/5x/10x difficulty growth, so a receipt may be only 7 blocks deep when F advances.

F3: the payer of an issued invoice e pays it (>= 330 sat), the signer raises F to e and opens
e+1..e+3. A customer pays e+3. The payer double-spends the epoch-e funding in a reorg. The chain
now shows a 5-epoch unfunded run, so a 3-miss restore never reaches the customer's coin.

Proposed R8.7.3 (0 consensus bytes, 0 WU):
  * open epoch e only if e - F <= 3 AND e - F_fin <= 6, where F_fin counts only receipts
    buried past the finality depth (coinbase-maturity analogue, 100 blocks);
  * restore stops after 6 consecutive unfunded epochs instead of 3.
Claim: any rollback of non-final receipts leaves every surviving coin reachable.
'''
import json, math, random, sys, time
from z3 import And, Bool, Implies, Int, Not, Or, Solver

T0 = time.time()
GAP = 3
FIN_GAP = 2 * GAP
DUST = 330
DF = 12
N_HIST = 2000
RESTORE_GAP = {'r872': GAP, 'r873': FIN_GAP}
R88_HONEST_HEADERS = {1: 36, 5: 8, 10: 7}


def log(m):
    print('[rt-r87f3 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr)


def restore(funded, miss_limit, limit=4096):
    found, misses, e = set(), 0, 0
    while misses < miss_limit and e < limit:
        if e in funded:
            found.add(e)
            misses = 0
        else:
            misses += 1
        e += 1
    return found


class Signer:
    def __init__(self, rule):
        self.rule, self.F, self.Ffin, self.nxt, self.stateless = rule, -1, -1, 0, 0

    def can_open(self):
        if self.nxt - self.F > GAP:
            return False
        if self.rule == 'r873' and self.nxt - self.Ffin > FIN_GAP:
            return False
        return True

    def open(self):
        if self.can_open():
            self.nxt += 1
            return self.nxt - 1
        self.stateless += 1
        return None

    def receipt(self, e, value):
        if not (0 <= e < self.nxt):
            return False, 'unopened_epoch'
        if value < DUST:
            return False, 'below_dust'
        self.F = max(self.F, e)
        return True, 'ok'

    def finalize(self, e, on_chain):
        if on_chain:
            self.Ffin = max(self.Ffin, e)


def scenario(rule):
    s = Signer(rule)
    chain, coins = {}, set()

    def pay(e, v):
        ok, why = s.receipt(e, v)
        chain[e] = chain.get(e, 0) + 1
        return [ok, why]

    e0 = s.open()
    r0 = pay(e0, 100000)
    coins.add(e0)
    s.finalize(e0, True)
    first = [s.open() for _ in range(GAP)]
    blocked_before = s.open() is None
    payer_receipt = pay(3, DUST)
    F_after_payer = s.F
    after = []
    for _ in range(4):
        e = s.open()
        if e is not None:
            after.append(e)
    cust = after[-1]
    pay(cust, 50000)
    coins.add(cust)
    chain[3] -= 1
    s.finalize(3, chain[3] > 0)
    funded = sorted(e for e, c in chain.items() if c > 0)
    found = restore(set(funded), RESTORE_GAP[rule])
    return dict(honest_receipt=r0, first_opened=first, blocked_before=blocked_before,
                payer_receipt=payer_receipt, F_after_payer=F_after_payer, opened_after=after,
                customer_epoch=cust, F_fin=s.Ffin, funded_after_reorg=funded,
                restore_found=sorted(found), stranded=sorted(coins - found))


def mc(rule, attack, seed, T=150):
    rng = random.Random(seed)
    s = Signer(rule)
    chain, coins = {}, set()
    pays, finals, rolls = [], [], []
    issued = attacks = 0
    for t in range(T):
        due = [p for p in pays if p[0] == t]
        pays = [p for p in pays if p[0] != t]
        for _, e in due:
            chain[e] = chain.get(e, 0) + 1
            coins.add(e)
            s.receipt(e, 50000)
            finals.append((t + DF, e))
        due = [r for r in rolls if r[0] == t]
        rolls = [r for r in rolls if r[0] != t]
        for _, e in due:
            chain[e] -= 1
        due = [f for f in finals if f[0] == t]
        finals = [f for f in finals if f[0] != t]
        for _, e in due:
            s.finalize(e, chain.get(e, 0) > 0)
        if attack and rng.random() < 0.08:
            cands = [e for e in range(max(0, s.F + 1), s.nxt) if chain.get(e, 0) == 0]
            if cands:
                e = max(cands)
                ok, _ = s.receipt(e, DUST)
                if ok:
                    chain[e] = chain.get(e, 0) + 1
                    attacks += 1
                    rolls.append((t + rng.randint(1, DF - 1), e))
                    finals.append((t + DF, e))
        if rng.random() < 0.35:
            e = s.open()
            if e is not None:
                issued += 1
                if rng.random() < 0.55:
                    pays.append((t + rng.randint(1, 10), e))
    for _, e in pays:
        chain[e] = chain.get(e, 0) + 1
        coins.add(e)
    for _, e in rolls:
        chain[e] -= 1
    funded = {e for e, c in chain.items() if c > 0}
    found = restore(funded, RESTORE_GAP[rule])
    return issued, s.stateless, attacks, len(coins - found)


def mc_all():
    out = {}
    for rule in ('r872', 'r873'):
        for attack in (False, True):
            tot = dict(issued=0, stateless=0, rollbacks=0, stranded_coins=0, stranded_histories=0)
            for seed in range(N_HIST):
                i, st, a, sc = mc(rule, attack, seed)
                tot['issued'] += i
                tot['stateless'] += st
                tot['rollbacks'] += a
                tot['stranded_coins'] += sc
                tot['stranded_histories'] += 1 if sc else 0
            out['%s_%s' % (rule, 'rollback' if attack else 'honest')] = tot
    return out


def z3_strand(rule, G, rollbacks=True, N=12):
    s = Solver()
    s.set(timeout=60000)
    fin = [Bool('fin%d' % i) for i in range(N)]
    rb = [Bool('rb%d' % i) for i in range(N)]
    op = [Bool('op%d' % i) for i in range(N)]
    cu = [Bool('cu%d' % i) for i in range(N)]
    for i in range(N):
        if i + 1 < N:
            s.add(Implies(op[i + 1], op[i]))
        s.add(Implies(cu[i], And(op[i], fin[i])))
        s.add(Implies(fin[i], op[i]))
        s.add(Implies(rb[i], And(op[i], Not(fin[i]))))
        if not rollbacks:
            s.add(Not(rb[i]))
    for e in range(N):
        fb = Int('fb%d' % e)
        s.add(Or([fb == -1] + [And(fb == j, Or(fin[j], rb[j])) for j in range(e)]))
        s.add(Implies(op[e], e - fb <= GAP))
        if rule == 'r873':
            ff = Int('ff%d' % e)
            s.add(Or([ff == -1] + [And(ff == j, fin[j]) for j in range(e)]))
            s.add(Implies(op[e], e - ff <= FIN_GAP))
    strand = [And(cu[e], *[Not(fin[j + k]) for k in range(G)])
              for j in range(N) for e in range(j + G, N)]
    s.add(Or(strand))
    return str(s.check())


def nakamoto(q, z):
    # P(attacker with hash share q ever catches up from z blocks behind), Nakamoto 2008 sec. 11,
    # computed as sum_{k<=z} Pois(k) (q/p)^(z-k) + upper Poisson tail (numerically stable).
    p = 1.0 - q
    lam = z * q / p
    r = q / p
    def poi(k):
        return math.exp(-lam + k * math.log(lam) - math.lgamma(k + 1))
    head = sum(poi(k) * r ** (z - k) for k in range(z + 1))
    tail = sum(poi(k) for k in range(z + 1, z + 600))
    return head + tail


def main():
    log('deterministic F3 scenario')
    sc = {r: scenario(r) for r in ('r872', 'r873')}
    log('monte carlo')
    m = mc_all()
    log('z3')
    z3r = {'r872_gap3_rollback_strands': z3_strand('r872', GAP),
           'r872_gap3_no_rollback_strands': z3_strand('r872', GAP, rollbacks=False),
           'r872_gap6_rollback_strands': z3_strand('r872', FIN_GAP),
           'r873_gap6_rollback_strands': z3_strand('r873', FIN_GAP),
           'r873_gap5_rollback_strands': z3_strand('r873', FIN_GAP - 1)}
    z3x = {'r872_gap3_rollback_strands': 'sat', 'r872_gap3_no_rollback_strands': 'unsat',
           'r872_gap6_rollback_strands': 'sat', 'r873_gap6_rollback_strands': 'unsat',
           'r873_gap5_rollback_strands': 'sat'}
    log('reorg probabilities')
    reorg = {}
    for q in (0.1, 0.25, 0.3):
        for g, z in sorted(R88_HONEST_HEADERS.items()):
            reorg['q%.2f_growth%dx_z%d' % (q, g, z)] = nakamoto(q, z)
        reorg['q%.2f_finality_z100' % q] = nakamoto(q, 100)
    paper_q01_z5 = nakamoto(0.1, 5)
    h = m['r872_honest']['stateless']
    stateless_ratio = (m['r873_honest']['stateless'] / h) if h else None
    checks = {
        'scenario_same_openings': sc['r872']['opened_after'] == [4, 5, 6] and sc['r873']['opened_after'] == [4, 5, 6],
        'scenario_payer_receipt_accepted': all(sc[r]['payer_receipt'] == [True, 'ok'] and sc[r]['F_after_payer'] == 3 for r in sc),
        'scenario_r872_strands_6': sc['r872']['stranded'] == [6] and sc['r872']['funded_after_reorg'] == [0, 6],
        'scenario_r873_strands_none': sc['r873']['stranded'] == [] and sc['r873']['F_fin'] == 0,
        'mc_r872_honest_zero': m['r872_honest']['stranded_coins'] == 0,
        'mc_r872_rollback_strands': m['r872_rollback']['stranded_coins'] > 0,
        'mc_r873_all_zero': m['r873_honest']['stranded_coins'] == 0 and m['r873_rollback']['stranded_coins'] == 0,
        'z3_match': z3r == z3x,
        'nakamoto_matches_paper_q01_z5': abs(paper_q01_z5 - 0.0009137) < 1e-6,
        'seven_block_reorg_q03_about_10pct': 0.09 < reorg['q0.30_growth10x_z7'] < 0.11,
    }
    ok = all(checks.values())
    verdict = ('VETO: R87-F3. R8.7.2 lets a receipt that is later reorged out raise F; the payer of invoice 3 '
               'double-spends 330 sat after the signer opens 4..6, and a 3-miss restore strands %s. MC: R8.7.2 '
               'strands %d coins in %d/%d histories under rollback, 0 honest. A 7-header R8.8 receipt (10x growth) '
               'is reorged by a 30%% miner with p=%.4f. R8.7.3 (open iff e-F<=3 and e-F_fin<=6, F_fin past finality; '
               'restore gap 6) strands %s; MC 0/0; Z3 unsat, gap 5 sat (tight), widening restore alone sat. '
               'Stateless fallbacks R8.7.3/R8.7.2 honest = %s.' % (
                   sc['r872']['stranded'], m['r872_rollback']['stranded_coins'], m['r872_rollback']['stranded_histories'],
                   N_HIST, reorg['q0.30_growth10x_z7'], sc['r873']['stranded'],
                   'n/a' if stateless_ratio is None else '%.3f' % stateless_ratio))
    out = {'status': 'PASS' if ok else 'FAIL', 'scenario': sc, 'monte_carlo': m, 'histories': N_HIST,
           'z3': z3r, 'z3_expected': z3x, 'checks': checks, 'reorg_success_probability': reorg,
           'nakamoto_q0.1_z5': paper_q01_z5, 'stateless_ratio_r873_over_r872_honest': stateless_ratio,
           'r873': {'open_rule': 'e - F <= 3 AND e - F_fin <= 6', 'F_fin': 'max funded epoch whose receipt is buried >= 100 blocks',
                    'restore': 'stop after 6 consecutive unfunded epochs', 'consensus_bytes': 0, 'weight_units': 0},
           'scope': 'Abstract signer/restore model of R8.7.2 and R8.7.3 (no receipt bytes); Z3 over 12 epochs; Nakamoto Poisson catch-up model for reorg depth.',
           'verdict': verdict, 'runtime_s': round(time.time() - T0, 3)}
    print(json.dumps(out, indent=1, sort_keys=True))
    log('done')
    if not ok:
        print('FAIL: ' + json.dumps(checks))
        sys.exit(1)
    print('PASS: ' + verdict)


if __name__ == '__main__':
    main()

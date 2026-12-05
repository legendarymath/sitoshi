#!/usr/bin/env python3
# Red-Team audit of R6.12-S (Turn 308): lifecycle of the PQ signer exposure ledger.
#
# R6.12-S keeps, per live outpoint, the largest uncommitted value U among released
# signatures and signs only while the sum stays <= A 'until the coin is spent'.
# Three ways the ledger can undercount real exposure, and the R6.12-S2 fix for each:
#   L1 reorg:   entry freed at 1 confirmation; a 1-block reorg revives the coin and
#               every signature already released on it. Fix: free only once the spend
#               reaches wallet finality depth D (model assumes reorg depth < D).
#   L2 devices: two signers restored from one seed keep separate ledgers; each admits
#               A, total 2A. Fix: enrolled devices split A (sum of shares <= A).
#   L3 restore: ledger lost on wipe/restore while old signatures stay valid. Fix: the
#               restored SINGLE/NONE budget is 0 until every coin unspent at restore
#               time is spent at depth >= D (sweep with DEFAULT/ALL).
# Signer policy only; consensus unchanged.
import hashlib
import json
import sys

from z3 import And, Bool, If, Int, Solver, Sum, get_version_string

A = 10_000
D_FINAL = 6


class Ledger:
    def __init__(self, cap, release_depth, unknown_history=()):
        self.base_cap = cap
        self.depth = release_depth
        self.pending = set(unknown_history)
        self.live = {}
        self.spend_height = {}

    @property
    def cap(self):
        return 0 if self.pending else self.base_cap

    def exposure(self):
        return sum(self.live.values())

    def request(self, op, u):
        cur = self.live.get(op, 0)
        if self.exposure() - cur + max(cur, u) > self.cap:
            return False
        self.live[op] = max(cur, u)
        return True

    def spend_confirmed(self, op, height):
        self.spend_height[op] = height

    def reorg(self, fork_height):
        for op in [o for o, h in self.spend_height.items() if h > fork_height]:
            del self.spend_height[op]

    def tip(self, height):
        for op in [o for o, h in self.spend_height.items() if height - h + 1 >= self.depth]:
            self.live.pop(op, None)
            self.pending.discard(op)
            del self.spend_height[op]


class Chain:
    # Ground truth: value an observer can redirect using released signatures on unspent coins.
    def __init__(self):
        self.released = {}
        self.spent = {}

    def release(self, op, u):
        self.released[op] = max(self.released.get(op, 0), u)

    def spend(self, op, height):
        self.spent[op] = height

    def reorg(self, fork_height):
        for op in [o for o, h in self.spent.items() if h > fork_height]:
            del self.spent[op]

    def exposure(self):
        return sum(u for op, u in self.released.items() if op not in self.spent)


def scenario_reorg(depth):
    led, ch = Ledger(A, depth), Chain()
    assert led.request('c1', A)
    ch.release('c1', A)
    led.spend_confirmed('c1', 101)
    ch.spend('c1', 101)
    led.tip(101)
    ok2 = led.request('c2', A)
    if ok2:
        ch.release('c2', A)
    led.reorg(100)
    ch.reorg(100)
    led.tip(101)
    out = {'depth': depth, 'second_admitted_before_reorg': ok2,
           'ledger_exposure_after_reorg': led.exposure(), 'real_exposure_after_reorg': ch.exposure()}
    led.spend_confirmed('c1', 102)
    ch.spend('c1', 102)
    led.tip(101 + depth)
    ok3 = ok2 or led.request('c2', A)
    if ok3:
        ch.release('c2', A)
    out['c2_admitted_after_final_spend'] = ok3
    out['real_exposure_final'] = ch.exposure()
    return out


def grid_reorg(dmax=8):
    leaks = []
    for d in range(1, dmax + 1):
        for r in range(0, dmax + 1):
            led, ch = Ledger(A, d), Chain()
            led.request('c1', A)
            ch.release('c1', A)
            led.spend_confirmed('c1', 101)
            ch.spend('c1', 101)
            t = 101 + d - 1
            led.tip(t)
            if led.request('c2', A):
                ch.release('c2', A)
            led.reorg(t - r)
            ch.reorg(t - r)
            if ch.exposure() > A:
                leaks.append((d, r))
    return leaks


def scenario_devices(n, split):
    cap = A // n if split else A
    ch = Chain()
    per = []
    for i in range(n):
        led = Ledger(cap, D_FINAL)
        got, u, j = 0, A, 0
        while u >= 1:
            op = 'dev%d-c%d' % (i, j)
            j += 1
            if led.request(op, u):
                ch.release(op, u)
                got += u
            u //= 2
        per.append(got)
    return {'n': n, 'split': split, 'device_cap': cap, 'per_device': per, 'real_exposure': ch.exposure()}


def scenario_restore(rule):
    ch = Chain()
    old = Ledger(A, D_FINAL)
    assert old.request('r1', A)
    ch.release('r1', A)
    led = Ledger(A, D_FINAL, unknown_history={'r1'} if rule else ())
    ok = led.request('r2', A)
    if ok:
        ch.release('r2', A)
    out = {'rule': rule, 'pre_sweep_admitted': ok, 'real_exposure_pre_sweep': ch.exposure()}
    if rule:
        led.spend_confirmed('r1', 201)
        ch.spend('r1', 201)
        led.tip(200 + D_FINAL)
        ok2 = led.request('r2', A)
        if ok2:
            ch.release('r2', A)
        out['post_sweep_admitted'] = ok2
        out['real_exposure_post_sweep'] = ch.exposure()
    return out


def z3_reorg(k, reorg_below_depth):
    s = Solver()
    D, t, r = Int('D'), Int('t'), Int('r')
    s.add(D >= 1, r >= 0, t >= 1)
    led_terms, real_terms = [], []
    for i in range(k):
        u, sp, h = Int('u%d' % i), Bool('sp%d' % i), Int('h%d' % i)
        s.add(u >= 0, u <= A, h >= 1, h <= t)
        freed = And(sp, t - h + 1 >= D)
        survives = And(sp, h <= t - r)
        led_terms.append(If(freed, 0, u))
        real_terms.append(If(survives, 0, u))
    s.add(Sum(led_terms) <= A, Sum(real_terms) > A)
    s.add(r <= D - 1 if reorg_below_depth else r >= D)
    return str(s.check())


def z3_devices(n, split):
    s = Solver()
    cap = A // n if split else A
    xs = [Int('e%d' % j) for j in range(n)]
    for x in xs:
        s.add(x >= 0, x <= cap)
    s.add(Sum(xs) > A)
    return str(s.check())


def z3_restore(budget):
    s = Solver()
    e, nw = Int('e_prior'), Int('e_new')
    s.add(e >= 0, e <= A, nw >= 0, nw <= budget, e + nw > A)
    return str(s.check())


def main():
    fails = []
    l1 = {d: scenario_reorg(d) for d in (1, D_FINAL)}
    if not (l1[1]['second_admitted_before_reorg'] and l1[1]['real_exposure_after_reorg'] == 2 * A
            and l1[1]['ledger_exposure_after_reorg'] == A):
        fails.append('L1 D=1 leak not reproduced')
    f = l1[D_FINAL]
    if f['second_admitted_before_reorg'] or f['real_exposure_after_reorg'] != A:
        fails.append('L1 D=6 not closed')
    if not (f['c2_admitted_after_final_spend'] and f['real_exposure_final'] == A):
        fails.append('L1 D=6 liveness')
    leaks = grid_reorg(8)
    expected = [(d, r) for d in range(1, 9) for r in range(0, 9) if r >= d]
    if leaks != expected:
        fails.append('L1 grid mismatch')

    l2 = {}
    for n in range(1, 9):
        raw, sp = scenario_devices(n, False), scenario_devices(n, True)
        l2[n] = {'no_split': raw['real_exposure'], 'split': sp['real_exposure']}
        if raw['real_exposure'] != n * A:
            fails.append('L2 raw n=%d' % n)
        if sp['real_exposure'] > A:
            fails.append('L2 split n=%d' % n)

    l3 = {'no_rule': scenario_restore(False), 'rule': scenario_restore(True)}
    if not (l3['no_rule']['pre_sweep_admitted'] and l3['no_rule']['real_exposure_pre_sweep'] == 2 * A):
        fails.append('L3 leak not reproduced')
    r3 = l3['rule']
    if r3['pre_sweep_admitted'] or r3['real_exposure_pre_sweep'] != A:
        fails.append('L3 rule pre-sweep')
    if not (r3['post_sweep_admitted'] and r3['real_exposure_post_sweep'] == A):
        fails.append('L3 rule post-sweep')

    z = {'reorg': {}, 'devices': {}, 'restore': {}}
    for k in range(1, 9):
        b, c = z3_reorg(k, True), z3_reorg(k, False)
        z['reorg'][k] = {'fixed_r_lt_D': b, 'control_r_ge_D': c}
        if b != 'unsat' or c != ('sat' if k >= 2 else 'unsat'):
            fails.append('z3 reorg k=%d' % k)
    for n in range(1, 9):
        raw, sp = z3_devices(n, False), z3_devices(n, True)
        z['devices'][n] = {'no_split': raw, 'split': sp}
        if sp != 'unsat' or raw != ('sat' if n >= 2 else 'unsat'):
            fails.append('z3 devices n=%d' % n)
    z['restore'] = {'budget_A': z3_restore(A), 'budget_0': z3_restore(0)}
    if z['restore'] != {'budget_A': 'sat', 'budget_0': 'unsat'}:
        fails.append('z3 restore')

    src = hashlib.sha256(open(__file__, 'rb').read()).hexdigest()
    receipt = {
        'audit': 'R6.12-S ledger lifecycle', 'A_sat': A, 'D_final': D_FINAL,
        'L1_reorg': l1, 'L1_grid_leak_cells': len(leaks), 'L1_grid_cells': 72,
        'L2_devices': l2, 'L3_restore': l3, 'z3': z, 'z3_version': get_version_string(),
        'r612_s2_rule': {
            'free': 'drop outpoint entry only when its spend has depth >= D (wallet finality)',
            'devices': 'enrolled devices on one seed receive shares A_i with sum A_i <= A',
            'restore': 'SINGLE/NONE budget 0 until every coin unspent at restore is spent at depth >= D',
        },
        'consensus_change': False, 'failures': fails, 'source_sha256': src,
    }
    print(json.dumps(receipt, indent=1, sort_keys=True, default=str))
    if fails:
        print('FAIL r612s lifecycle: ' + '; '.join(fails))
        sys.exit(1)
    print('PASS r612s lifecycle: L1 D=1 real %d vs ledger %d, leak iff r>=D (%d/72); L2 2 devices %d, split<=%d; '
          'L3 restore %d -> %d with sweep rule; z3 fixed unsat k,n=1..8, controls sat'
          % (l1[1]['real_exposure_after_reorg'], l1[1]['ledger_exposure_after_reorg'], len(leaks),
             l2[2]['no_split'], A, l3['no_rule']['real_exposure_pre_sweep'], r3['real_exposure_pre_sweep']))


if __name__ == '__main__':
    main()

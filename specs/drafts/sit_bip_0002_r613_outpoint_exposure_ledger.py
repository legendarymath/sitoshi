#!/usr/bin/env python3
# SIT-BIP-0002 R6.13: per-outpoint PQ signer exposure ledger (signer policy; consensus unchanged).
#
# Re-lands Turn 315 (reverted on a 180 s timeout) as a small, fast file and folds in the three
# Turn 312 lifecycle fixes (retire depth, device shares, seed-only restore). Checks:
#   1. Turn 308 fixture: k ACP|SINGLE inputs with U = 10,000 sat. Per-signature R6.12 releases
#      k * 10,000 sat of exposure; the ledger releases at most 10,000.
#   2. The per-signature stage gives the same verdict, reason and U as the R6.12 reference
#      signer_policy on every vector and on a hash-type x fixture x cap x ack x index grid.
#   3. Lifecycle against a ground-truth chain model: retire-depth x reorg-depth grid (72 cells),
#      device shares, seed-only restore; the weaker variants are kept as controls that must leak.
#   4. Z3: ledger bound with re-bids (k = 1..16), reorg (k = 1..8), devices (n = 1..8), restore.
#   5. 25 signer vectors in 5 scenarios (13 SIGN / 12 REFUSE).
import hashlib
import importlib.util
import json
import os
import sys

from z3 import And, Bool, If, Int, Solver, Sum, get_version_string

A = 10_000
B = 10_000
D_FINAL = 6
OWN = 1_000_000
HASH_TYPES = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
ZERO_EXPOSURE = (0x00, 0x01)

RULE_TEXT = (
    'R6.13 (signer policy; consensus unchanged). A conforming PQ signer first applies R6.12 to each '
    'request: valid hash type, SINGLE needs a matched output, NONE needs a release acknowledgement, '
    'and U <= A. It then sets exposure E = 0 for 0x00/0x01 (the digest fixes every input and output, '
    'so the only value leaving is the reviewed fee) and E = U for 0x02, 0x03, 0x81, 0x82 and 0x83. It '
    'keeps one ledger keyed by outpoint that stores the largest E released on that outpoint, and signs '
    'only if the ledger total, with this outpoint counted at max(old, E), stays <= the device share S. '
    '(1) Retire: an entry leaves the ledger only when a spend of that outpoint has depth >= 6 on the '
    'signer best chain; a reorg that removes the spend earlier keeps the entry. Safety assumes reorgs '
    'shallower than 6 blocks. (2) Devices: every device holding the seed has an enrolled share S_i with '
    'sum S_i <= B, the owner budget; a device with no enrolled share has S = 0 and can sign only '
    '0x00/0x01. (3) Restore: after a seed-only restore, every coin unspent at restore time is pending; '
    'while any pending coin is unretired, the signer releases only E = 0 signatures, on every coin. '
    'Sweeping the pending coins with 0x00/0x01 and waiting for depth 6 restores the full share.'
)


def hx(ht):
    return '0x%02x' % ht


def mode(ht):
    base = ht & 0x03
    if base in (0, 1):
        return 'ALL'
    if base == 2:
        return 'NONE'
    return 'SINGLE'


def uncommitted(req):
    out = mode(req['ht'])
    if out == 'ALL':
        committed = req['pay'] + req['chg']
    elif out == 'SINGLE':
        committed = req['pay']
    else:
        committed = 0
    return req['own'] - committed


def per_signature(req):
    ht = req['ht']
    if ht not in HASH_TYPES:
        return 'invalid_hash_type', None
    out = mode(ht)
    if out == 'SINGLE' and req.get('idx', 0) >= req.get('n_out', 3):
        return 'no_matched_output', None
    u = uncommitted(req)
    if out == 'NONE' and not req.get('ack', False):
        return 'needs_release_ack', u
    if u > req.get('A', A):
        return 'uncommitted_exceeds_approval', u
    return None, u


def exposure(ht, u):
    return 0 if ht in ZERO_EXPOSURE else u


class Signer:
    def __init__(self, share, retire_depth=D_FINAL, pending=(), restore_mode='strict'):
        self.share = share
        self.depth = retire_depth
        self.pending = set(pending)
        self.restore_mode = restore_mode
        self.live = {}
        self.spend_h = {}

    def total(self):
        return sum(self.live.values())

    def sign(self, req):
        reason, u = per_signature(req)
        if reason:
            return {'verdict': 'REFUSE', 'reason': reason, 'U': u}
        e = exposure(req['ht'], u)
        op = req['op']
        if e > 0 and self.pending:
            if self.restore_mode == 'strict' or op in self.pending:
                return {'verdict': 'REFUSE', 'reason': 'restore_pending_sweep', 'U': u}
        cur = self.live.get(op, 0)
        new = self.total() - cur + max(cur, e)
        if new > self.share:
            return {'verdict': 'REFUSE', 'reason': 'device_budget_exceeded', 'U': u}
        self.live[op] = max(cur, e)
        return {'verdict': 'SIGN', 'reason': 'within_budget', 'U': u, 'E': e, 'ledger_total': new}

    def spend_confirmed(self, op, height):
        self.spend_h[op] = height

    def reorg(self, fork_height):
        for op in [o for o, h in self.spend_h.items() if h > fork_height]:
            del self.spend_h[op]

    def tip(self, height):
        for op in [o for o, h in self.spend_h.items() if height - h + 1 >= self.depth]:
            self.live.pop(op, None)
            self.pending.discard(op)
            del self.spend_h[op]


class Chain:
    # Ground truth: value redirectable with released signatures on coins unspent on the current chain.
    def __init__(self):
        self.released = {}
        self.spent = {}

    def release(self, op, e):
        self.released[op] = max(self.released.get(op, 0), e)

    def spend(self, op, height):
        self.spent[op] = height

    def reorg(self, fork_height):
        for op in [o for o, h in self.spent.items() if h > fork_height]:
            del self.spent[op]

    def exposure(self):
        return sum(e for op, e in self.released.items() if op not in self.spent)


class Enrollment:
    def __init__(self, budget):
        self.budget = budget
        self.shares = {}

    def enroll(self, dev, share):
        if share < 0 or sum(self.shares.values()) + share > self.budget:
            return False
        self.shares[dev] = share
        return True

    def share(self, dev):
        return self.shares.get(dev, 0)


def single(op, u, ht=0x83, **kw):
    r = {'op': op, 'ht': ht, 'own': OWN, 'pay': OWN - u, 'chg': 0}
    r.update(kw)
    return r


def allx(op, fee, ht=0x01):
    return {'op': op, 'ht': ht, 'own': OWN, 'pay': 720_000, 'chg': OWN - 720_000 - fee}


def load_r612():
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sit_bip_0002_r612_signer_hash_type_policy.py')
    spec = importlib.util.spec_from_file_location('r612_reference', p)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def r612_agrees(m, req):
    fx = {'own': req['own'], 'c': 100_000, 'pay': req['pay'], 'chg': req['chg']}
    ref = m.signer_policy(fx, req['ht'], req.get('A', A), release_ack=req.get('ack', False),
                          input_index=req.get('idx', 0), n_outputs=req.get('n_out', 3))
    reason, u = per_signature(req)
    if reason is None:
        return ref['verdict'] == 'ACCEPT' and ref['U'] == u
    return ref['verdict'] == 'REFUSE' and ref['reason'] == reason and ref['U'] == u


def run_scenario(name, signers, chain, steps, m, failures):
    rows = []
    cross = 0
    budget = sum(s.share for s in signers.values())
    for st in steps:
        kind = st[0]
        if kind == 'sign':
            _, dev, label, req, ev, er = st
            if not r612_agrees(m, req):
                failures.append('%s %s disagrees with R6.12 reference' % (name, label))
            cross += 1
            r = signers[dev].sign(req)
            if r['verdict'] == 'SIGN':
                chain.release(req['op'], r['E'])
            if (r['verdict'], r['reason']) != (ev, er):
                failures.append('%s %s got %s/%s want %s/%s' % (name, label, r['verdict'], r['reason'], ev, er))
            rows.append({'id': label, 'device': dev, 'op': req['op'], 'hash_type': hx(req['ht']),
                         'U': r['U'], 'verdict': r['verdict'], 'reason': r['reason']})
        elif kind == 'spend':
            _, op, h = st
            chain.spend(op, h)
            for s in signers.values():
                s.spend_confirmed(op, h)
        elif kind == 'tip':
            for s in signers.values():
                s.tip(st[1])
        if chain.exposure() > budget:
            failures.append('%s: real exposure %d exceeds budget %d' % (name, chain.exposure(), budget))
    return rows, cross, chain.exposure()


def turn308():
    res = {}
    for k in range(1, 9):
        ps_chain, lg_chain, lg = Chain(), Chain(), Signer(B)
        ps_signed = lg_signed = 0
        for i in range(k):
            req = single('coin%d:0' % i, 10_000)
            reason, u = per_signature(req)
            if reason is None:
                ps_signed += 1
                ps_chain.release(req['op'], exposure(req['ht'], u))
            r = lg.sign(req)
            if r['verdict'] == 'SIGN':
                lg_signed += 1
                lg_chain.release(req['op'], r['E'])
        res[k] = {'per_sig_signed': ps_signed, 'per_sig_exposed': ps_chain.exposure(),
                  'ledger_signed': lg_signed, 'ledger_exposed': lg_chain.exposure()}
    split = {}
    for k in (2, 4, 8):
        lg, ch, n = Signer(B), Chain(), 0
        for i in range(k):
            r = lg.sign(single('coin%d:0' % i, B // k))
            if r['verdict'] == 'SIGN':
                n += 1
                ch.release('coin%d:0' % i, r['E'])
        split[k] = {'signed': n, 'exposed': ch.exposure()}
    return res, split


def reorg_cell(d, r):
    s, ch = Signer(B, retire_depth=d), Chain()
    s.sign(single('c0', 10_000))
    ch.release('c0', 10_000)
    s.spend_confirmed('c0', 101)
    ch.spend('c0', 101)
    t = 101 + d - 1
    s.tip(t)
    r1 = s.sign(single('c1', 10_000))
    if r1['verdict'] == 'SIGN':
        ch.release('c1', 10_000)
    s.reorg(t - r)
    ch.reorg(t - r)
    return r1['verdict'] == 'SIGN', ch.exposure()


def devices_case(split):
    ch = Chain()
    cap = B // 2 if split else B
    devs = [Signer(cap), Signer(cap)]
    for i, s in enumerate(devs):
        for u in (10_000, 5_000):
            op = 'dev%d-c%d' % (i, u)
            r = s.sign(single(op, u))
            if r['verdict'] == 'SIGN':
                ch.release(op, r['E'])
    return ch.exposure()


def restore_case(restore_mode):
    ch = Chain()
    ch.release('r0', 10_000)
    s = Signer(B, pending={'r0'}, restore_mode=restore_mode)
    r = s.sign(single('n0', 10_000))
    if r['verdict'] == 'SIGN':
        ch.release('n0', 10_000)
    return r['verdict'], ch.exposure()


def z3_ledger(k, with_ledger):
    s = Solver()
    L, E = [], []
    for i in range(k):
        u1, u2, e = Int('u1_%d' % i), Int('u2_%d' % i), Int('e_%d' % i)
        mx = If(u1 >= u2, u1, u2)
        s.add(u1 >= 0, u1 <= A, u2 >= 0, u2 <= A, e >= 0, e <= mx)
        L.append(mx)
        E.append(e)
    if with_ledger:
        s.add(Sum(L) <= B)
    s.add(Sum(E) > B)
    return str(s.check())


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
    s.add(Sum(led_terms) <= B, Sum(real_terms) > B)
    s.add(r <= D - 1 if reorg_below_depth else r >= D)
    return str(s.check())


def z3_devices(n, split):
    s = Solver()
    shares = [Int('s%d' % j) for j in range(n)]
    xs = [Int('x%d' % j) for j in range(n)]
    for sh, x in zip(shares, xs):
        s.add(sh >= 0, x >= 0, x <= sh)
        if not split:
            s.add(sh == B)
    if split:
        s.add(Sum(shares) <= B)
    s.add(Sum(xs) > B)
    return str(s.check())


def z3_restore(new_budget):
    s = Solver()
    e, nw = Int('e_prior'), Int('e_new')
    s.add(e >= 0, e <= B, nw >= 0, nw <= new_budget, e + nw > B)
    return str(s.check())


def main():
    failures = []
    m = load_r612()
    report = {'rule': 'SIT-BIP-0002 R6.13', 'rule_text': RULE_TEXT, 'A_sat': A, 'B_sat': B,
              'retire_depth': D_FINAL, 'consensus_change': False}

    # 1. Turn 308 fixture.
    t308, split = turn308()
    for k, v in t308.items():
        if v['per_sig_signed'] != k or v['per_sig_exposed'] != k * 10_000:
            failures.append('turn308 per-sig k=%d' % k)
        if v['ledger_signed'] != 1 or v['ledger_exposed'] != 10_000:
            failures.append('turn308 ledger k=%d' % k)
    for k, v in split.items():
        if v['signed'] != k or v['exposed'] > B:
            failures.append('turn308 split k=%d' % k)
    report['turn308'] = {'per_k': t308, 'split_U': split}

    # 2. Per-signature stage equals R6.12 reference on a grid.
    grid_n = 0
    fixtures = [m.BASE, m.SAFE, m.OVER, {'own': 5_000, 'c': 1, 'pay': 0, 'chg': 0}]
    for fx in fixtures:
        for ht in HASH_TYPES + (0x04, 0x80):
            for a in (40_000, 1_000_000):
                for ack in (False, True):
                    for idx in (0, 3):
                        req = {'op': 'g', 'ht': ht, 'own': fx['own'], 'pay': fx['pay'], 'chg': fx['chg'],
                               'A': a, 'ack': ack, 'idx': idx, 'n_out': 3}
                        if not r612_agrees(m, req):
                            failures.append('r612 grid %s %s' % (hx(ht), fx))
                        grid_n += 1

    # 3. Lifecycle.
    leaks = []
    for d in range(1, 9):
        for r in range(0, 9):
            admitted, real = reorg_cell(d, r)
            if not admitted:
                failures.append('reorg grid liveness d=%d r=%d' % (d, r))
            if real > B:
                leaks.append((d, r))
    expected = [(d, r) for d in range(1, 9) for r in range(0, 9) if r >= d]
    if leaks != expected:
        failures.append('reorg grid mismatch')
    frozen_leaks = [c for c in leaks if c[0] == D_FINAL and c[1] <= D_FINAL - 1]
    if frozen_leaks:
        failures.append('D=6 leaks under reorg <= 5')
    _, depth1_real = reorg_cell(1, 1)
    if depth1_real != 20_000:
        failures.append('depth-1 control')
    dev_unsplit, dev_split = devices_case(False), devices_case(True)
    if dev_unsplit != 20_000 or dev_split > B:
        failures.append('devices control/fix')
    weak_v, weak_real = restore_case('weak')
    strict_v, strict_real = restore_case('strict')
    if weak_v != 'SIGN' or weak_real != 20_000:
        failures.append('restore weak control')
    if strict_v != 'REFUSE' or strict_real != 10_000:
        failures.append('restore strict')
    report['lifecycle'] = {
        'reorg_grid_cells': 72, 'reorg_grid_leaks': len(leaks), 'leak_rule': 'leak iff reorg depth r >= retire depth D',
        'frozen_D6_leaks_r_le_5': len(frozen_leaks), 'depth1_retire_control_real_exposure': depth1_real,
        'two_devices_unsplit_real_exposure': dev_unsplit, 'two_devices_split_real_exposure': dev_split,
        'restore_weak_turn315_real_exposure': weak_real, 'restore_strict_real_exposure': strict_real}

    # 4. Z3.
    z = {'ledger': {}, 'reorg': {}, 'devices': {}, 'restore': {}}
    for k in range(1, 17):
        lg, ps = z3_ledger(k, True), z3_ledger(k, False)
        z['ledger'][k] = {'ledger': lg, 'per_sig_control': ps}
        if lg != 'unsat' or ps != ('sat' if k >= 2 else 'unsat'):
            failures.append('z3 ledger k=%d' % k)
    for k in range(1, 9):
        b, c = z3_reorg(k, True), z3_reorg(k, False)
        z['reorg'][k] = {'r_lt_D': b, 'control_r_ge_D': c}
        if b != 'unsat' or c != ('sat' if k >= 2 else 'unsat'):
            failures.append('z3 reorg k=%d' % k)
    for n in range(1, 9):
        sp, raw = z3_devices(n, True), z3_devices(n, False)
        z['devices'][n] = {'split': sp, 'control_unsplit': raw}
        if sp != 'unsat' or raw != ('sat' if n >= 2 else 'unsat'):
            failures.append('z3 devices n=%d' % n)
    z['restore'] = {'strict_new_budget_0': z3_restore(0), 'control_weak_new_budget_B': z3_restore(B)}
    if z['restore'] != {'strict_new_budget_0': 'unsat', 'control_weak_new_budget_B': 'sat'}:
        failures.append('z3 restore')
    report['z3'] = z
    report['z3_version'] = get_version_string()

    # 5. Signer vectors.
    S, R = 'SIGN', 'REFUSE'
    BUD, PEND = 'device_budget_exceeded', 'restore_pending_sweep'
    scen = []
    scen.append(('A_rebid_and_exposure_classes', {'dev': Signer(B)}, Chain(), [
        ('sign', 'dev', 'A1', single('c0', 5_000), S, 'within_budget'),
        ('sign', 'dev', 'A2', single('c0', 8_000), S, 'within_budget'),
        ('sign', 'dev', 'A3', single('c1', 3_000), R, BUD),
        ('sign', 'dev', 'A4', single('c1', 2_000), S, 'within_budget'),
        ('sign', 'dev', 'A5', allx('c2', 10_000), S, 'within_budget'),
        ('sign', 'dev', 'A6', allx('c2', 1_000, 0x81), R, BUD)]))
    scen.append(('B_r612_refusals_preserved', {'dev': Signer(B)}, Chain(), [
        ('sign', 'dev', 'B1', {'op': 'x0', 'ht': 0x82, 'own': 5_000, 'pay': 0, 'chg': 0}, R, 'needs_release_ack'),
        ('sign', 'dev', 'B2', single('x1', 5_000, idx=3, n_out=3), R, 'no_matched_output'),
        ('sign', 'dev', 'B3', {'op': 'x2', 'ht': 0x04, 'own': OWN, 'pay': 0, 'chg': 0}, R, 'invalid_hash_type'),
        ('sign', 'dev', 'B4', allx('x3', 10_001), R, 'uncommitted_exceeds_approval'),
        ('sign', 'dev', 'B5', {'op': 'x4', 'ht': 0x82, 'own': 10_000, 'pay': 0, 'chg': 0, 'ack': True}, S, 'within_budget')]))
    scen.append(('C_retire_at_depth_6', {'dev': Signer(B)}, Chain(), [
        ('sign', 'dev', 'C1', single('c0', 10_000), S, 'within_budget'),
        ('spend', 'c0', 101), ('tip', 105),
        ('sign', 'dev', 'C2', single('c1', 10_000), R, BUD),
        ('tip', 106),
        ('sign', 'dev', 'C3', single('c1', 10_000), S, 'within_budget')]))
    enr = Enrollment(B)
    enr_ok = [enr.enroll('dev1', 6_000), enr.enroll('dev3', 4_000), enr.enroll('dev4', 1)]
    if enr_ok != [True, True, False]:
        failures.append('enrollment sum check')
    scen.append(('D_device_shares', {'dev2': Signer(enr.share('dev2')), 'dev1': Signer(enr.share('dev1')),
                                     'dev3': Signer(enr.share('dev3'))}, Chain(), [
        ('sign', 'dev2', 'D1', single('d0', 5_000), R, BUD),
        ('sign', 'dev2', 'D2', allx('d1', 10_000), S, 'within_budget'),
        ('sign', 'dev1', 'D3', single('d2', 6_000), S, 'within_budget'),
        ('sign', 'dev3', 'D4', single('d3', 5_000), R, BUD),
        ('sign', 'dev3', 'D5', single('d3', 4_000), S, 'within_budget')]))
    e_chain = Chain()
    e_chain.release('r0', 10_000)
    scen.append(('E_seed_only_restore', {'restored': Signer(B, pending={'r0', 'r1'})}, e_chain, [
        ('sign', 'restored', 'E1', single('r0', 5_000), R, PEND),
        ('sign', 'restored', 'E2', single('n0', 5_000), R, PEND),
        ('sign', 'restored', 'E3', allx('r0', 10_000), S, 'within_budget'),
        ('sign', 'restored', 'E4', allx('r1', 10_000, 0x00), S, 'within_budget'),
        ('spend', 'r0', 201), ('spend', 'r1', 201), ('tip', 205),
        ('sign', 'restored', 'E5', single('n0', 5_000), R, PEND),
        ('tip', 206),
        ('sign', 'restored', 'E6', single('n0', 5_000), S, 'within_budget')]))

    vectors, cross_total, finals = [], 0, {}
    for name, signers, chain, steps in scen:
        rows, cross, real = run_scenario(name, signers, chain, steps, m, failures)
        vectors.extend(dict(r, scenario=name) for r in rows)
        cross_total += cross
        finals[name] = real
    n_sign = sum(1 for v in vectors if v['verdict'] == 'SIGN')
    n_ref = len(vectors) - n_sign
    if (len(vectors), n_sign, n_ref) != (25, 13, 12):
        failures.append('vector counts %d/%d/%d' % (len(vectors), n_sign, n_ref))
    report['vectors'] = vectors
    report['scenario_final_real_exposure'] = finals
    report['r612_crosschecks'] = {'vectors': cross_total, 'grid': grid_n}
    report['failures'] = failures
    with open(__file__, 'rb') as f:
        report['source_sha256'] = hashlib.sha256(f.read()).hexdigest()
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    if failures:
        print('FAIL R6.13: ' + '; '.join(failures))
        return 1
    print('PASS R6.13: Turn 308 k=8 per-signature %d -> ledger %d sat; R6.12 agreement %d vectors + %d grid; '
          'reorg grid leaks %d/72 (r>=D only), D=6 with r<=5 leaks 0, depth-1 control %d; devices unsplit %d -> split %d; '
          'restore weak %d -> strict %d; z3 ledger unsat k=1..16, reorg/devices/restore unsat, controls sat; '
          '%d vectors (%d SIGN/%d REFUSE)'
          % (t308[8]['per_sig_exposed'], t308[8]['ledger_exposed'], cross_total, grid_n, len(leaks), depth1_real,
             dev_unsplit, dev_split, weak_real, strict_real, len(vectors), n_sign, n_ref))
    return 0


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
'''Red-Team audit: multi-signer bypass of the Turn 400 fee ledger, and a
stateless per-input fee allowance with carry that bounds mined sweep fees.

Part 1 reimplements the Turn 400 hardened rule (HMAC-SHA256 seal under a
device key + monotonic counter outside the slots). The cap is per signer
instance: a signer restored from the same seed starts at counter 0, so it
either accepts the first signer images (seed-derived key) or starts from an
empty ledger (per-device key).

Part 2 checks a stateless bound. Each input has an allowance: a deposit gets
min(1,285, 1% of value); an own sweep output gets the carry committed in its
scriptPubKey, an HMAC tweak over (carry, first input outpoint of the parent).
A signature requires fee + new carry <= sum of input allowances. Each outpoint
is spent at most once per chain history, so mined fees are bounded by the
deposit allowances regardless of signer state, rollback or signer count.
Prevout scripts and amounts are taken from the UTXO set because BIP-341
sighash commits to them (Turn 377).

Part 3 compares ledger-only and layered exposure with 12 deposits.
Part 4 uses Z3 for 8 deposits and 6 chained transactions. The UNSAT bound is
proved on a linear over-approximation (fractional deposit spends, carry of a
parent split across children); every exact spending pattern is a point of
that relaxation, so UNSAT there implies UNSAT for the exact model. The
reachability and no-carry SAT results use the exact Boolean model, and their
witnesses are re-checked in Python.
'''
import hashlib
import hmac
import json
import sys
from z3 import Bool, Int, Real, Solver, If, Sum, Not, sat, unsat, is_true

CAP = 10_280
A_MAX = 1_285
PCT_DEN = 100
GAP = 64
Z3_TIMEOUT_MS = 60_000
SEED = hashlib.sha256(b'sitoshi/redteam/turn401/seed').digest()
SWEEP_SECRET = hmac.new(SEED, b'sweep-carry-tweak', hashlib.sha256).digest()
P2TR = bytes([0x51, 0x20])
EXT_SPK = bytes([0x00, 0x14]) + bytes([0xee]) * 20


def allowance(v):
    return min(A_MAX, v // PCT_DEN)


def spk_receive(j):
    return P2TR + hashlib.sha256(b'recv' + SEED + j.to_bytes(4, 'big')).digest()


def spk_sweep(carry, parent_first_outpoint):
    h, vout = parent_first_outpoint
    msg = carry.to_bytes(8, 'big') + bytes.fromhex(h) + vout.to_bytes(4, 'big')
    return P2TR + hmac.new(SWEEP_SECRET, msg, hashlib.sha256).digest()


RECV = {spk_receive(j): j for j in range(GAP)}


def txid(tx):
    ser = json.dumps({'in': [[h, v] for h, v in tx['in']],
                      'out': [[s.hex(), v] for s, v in tx['out']]}, sort_keys=True)
    return hashlib.sha256(ser.encode()).hexdigest()


class Chain:
    def __init__(self, utxo=None):
        self.utxo = dict(utxo or {})

    def apply(self, tx):
        for o in tx['in']:
            if tuple(o) not in self.utxo:
                raise ValueError('missing or spent input')
        for o in tx['in']:
            del self.utxo[tuple(o)]
        h = txid(tx)
        for k, out in enumerate(tx['out']):
            self.utxo[(h, k)] = out
        return h


def fund(chain, values, start_j=0):
    ext = {'in': [['00' * 32, 0xFFFFFFFF]],
           'out': [(spk_receive(start_j + k), v) for k, v in enumerate(values)]}
    h = txid(ext)
    for k, out in enumerate(ext['out']):
        chain.utxo[(h, k)] = out
    return [((h, k), ('recv', start_j + k)) for k in range(len(values))]


def input_allowance(outpoint, prevout, claim):
    spk, value = prevout
    if claim[0] == 'recv':
        return allowance(value) if spk_receive(claim[1]) == spk else 0
    if claim[0] == 'sweep':
        _, carry, parent = claim
        if txid(parent) != outpoint[0]:
            return 0
        if tuple(parent['out'][outpoint[1]]) != (spk, value):
            return 0
        if spk_sweep(carry, tuple(parent['in'][0])) != spk:
            return 0
        return carry
    return 0


def sign(chain, tx, claims, carry_decl):
    '''Stateless signer. Returns the fee it approves, or None.'''
    prevouts = [chain.utxo[tuple(o)] for o in tx['in']]
    fee = sum(v for _, v in prevouts) - sum(v for _, v in tx['out'])
    if fee < 0:
        return None
    if any(s in RECV for s, _ in tx['out']):
        return None
    carry = 0
    if carry_decl is not None:
        vout, carry = carry_decl
        if tx['out'][vout][0] != spk_sweep(carry, tuple(tx['in'][0])):
            return None
    budget = sum(input_allowance(tuple(o), p, c) for o, p, c in zip(tx['in'], prevouts, claims))
    if fee + carry > budget:
        return None
    return fee


class HardenedLedger:
    '''Turn 400 rule: HMAC seal under a device key, monotonic counter outside flash.'''

    def __init__(self, key):
        self.key = key
        self.counter = 0
        self.gen = 0
        self.reserved = 0

    def image(self):
        body = self.gen.to_bytes(8, 'big') + self.reserved.to_bytes(8, 'big')
        return body + hmac.new(self.key, body, hashlib.sha256).digest()

    def load(self, img):
        body, tag = img[:16], img[16:]
        if not hmac.compare_digest(tag, hmac.new(self.key, body, hashlib.sha256).digest()):
            return False
        gen = int.from_bytes(body[:8], 'big')
        if gen < self.counter:
            return False
        self.gen, self.reserved = gen, int.from_bytes(body[8:], 'big')
        return True

    def approve(self, fee):
        if self.reserved + fee > CAP:
            return False
        self.gen += 1
        self.reserved += fee
        self.counter = self.gen
        return True


def part1_multisigner():
    seed_key = hmac.new(SEED, b'fee-ledger-seal', hashlib.sha256).digest()
    a = HardenedLedger(seed_key)
    assert a.approve(3000)
    img1 = a.image()
    assert a.approve(7280)
    assert not a.approve(1)
    assert not a.load(img1), 'Turn 400 rule must refuse replay on one device'
    b = HardenedLedger(seed_key)
    assert b.load(img1), 'restored signer accepts old image under seed-derived key'
    assert b.approve(7280)
    replay_total = 3000 + 7280 + 7280
    c = HardenedLedger(hashlib.sha256(b'device-c-random-key').digest())
    assert not c.load(img1)
    assert c.approve(CAP)
    fresh_two = CAP + CAP
    assert replay_total == 17560 and fresh_two == 20560
    return {'single_device_replay_refused': True,
            'seed_key_cross_device_replay_accepted': True,
            'two_signers_seed_key_replay_sat': replay_total,
            'two_signers_fresh_ledger_sat': fresh_two,
            'k_signers_ledger_only_sat': 'k x 10280'}


def part2_allowance():
    chain = Chain()
    deps = fund(chain, [200_000] * 8)
    ins = [list(o) for o, _ in deps]
    claims = [c for _, c in deps]
    vin = 1_600_000
    assert sum(allowance(200_000) for _ in deps) == CAP == 8 * A_MAX
    first = tuple(ins[0])
    P = {'in': ins, 'out': [(spk_sweep(8280, first), vin - 2000)]}
    assert sign(chain, P, claims, (0, 8280)) == 2000
    P_bad = {'in': ins, 'out': [(spk_sweep(8281, first), vin - 2000)]}
    assert sign(chain, P_bad, claims, (0, 8281)) is None
    R = {'in': ins, 'out': [(EXT_SPK, vin - 10280)]}
    assert sign(chain, R, claims, None) == 10280
    R_bad = {'in': ins, 'out': [(EXT_SPK, vin - 10281)]}
    assert sign(chain, R_bad, claims, None) is None

    br_a = Chain(chain.utxo)
    hP = br_a.apply(P)
    pv = vin - 2000
    C = {'in': [[hP, 0]], 'out': [(EXT_SPK, pv - 8280)]}
    assert sign(br_a, C, [('sweep', 8280, P)], None) == 8280
    C_bad = {'in': [[hP, 0]], 'out': [(EXT_SPK, pv - 8281)]}
    assert sign(br_a, C_bad, [('sweep', 8280, P)], None) is None
    inflation_refused = sign(br_a, C, [('sweep', 10280, P)], None) is None
    relabel_refused = all(sign(br_a, C, [('recv', j)], None) is None for j in range(GAP))
    assert inflation_refused and relabel_refused

    # Reuse attack: host copies the on-chain sweep script into a new output.
    fresh = fund(br_a, [200_000], start_j=8)
    (fo, fc) = fresh[0]
    spk_P = P['out'][0][0]
    X = {'in': [list(fo)], 'out': [(spk_P, 200_000 - A_MAX)]}
    assert sign(br_a, X, [fc], None) == A_MAX
    hX = br_a.apply(X)
    Y = {'in': [[hX, 0]], 'out': [(EXT_SPK, 200_000 - A_MAX - 8280)]}
    reuse_parent_P = sign(br_a, Y, [('sweep', 8280, P)], None)
    reuse_parent_X = sign(br_a, Y, [('sweep', 8280, X)], None)
    assert reuse_parent_P is None and reuse_parent_X is None

    # Laundering through a receive address is refused.
    L = {'in': [[hX, 0]], 'out': [(spk_receive(5), 200_000 - A_MAX)]}
    assert sign(br_a, L, [('sweep', 0, X)], None) is None

    hC = br_a.apply(C)
    br_b = Chain(chain.utxo)
    br_b.apply(R)
    return {'turn389_child_branch_sat': [2000, 8280], 'turn389_replacement_branch_sat': 10280,
            'branch_fee_sat': [2000 + 8280, 10280], 'one_sat_over_refused': [True, True],
            'carry_inflation_refused': inflation_refused, 'recv_relabel_refused': relabel_refused,
            'script_reuse_refused': True, 'receive_launder_refused': True,
            'child_txid': hC}


def part3_layered():
    chain = Chain()
    deps = fund(chain, [200_000] * 12)
    ledger_only = 0
    layered = 0
    for k in range(3):
        g = deps[4 * k: 4 * k + 4]
        led = HardenedLedger(hashlib.sha256(b'dev' + bytes([k])).digest())
        ins = [list(o) for o, _ in g]
        cl = [c for _, c in g]
        vin = 800_000
        assert led.approve(CAP)
        ledger_only += CAP
        full = {'in': ins, 'out': [(EXT_SPK, vin - CAP)]}
        assert sign(chain, full, cl, None) is None
        mx = {'in': ins, 'out': [(EXT_SPK, vin - 4 * A_MAX)]}
        f = sign(chain, mx, cl, None)
        assert f == 4 * A_MAX == 5140
        layered += f
        chain.apply(mx)
    sum_a = 12 * A_MAX
    assert ledger_only == 30840 and layered == sum_a == 15420
    table = [{'signers': k, 'ledger_only_sat': k * CAP, 'layered_sat': min(k * CAP, sum_a)} for k in range(1, 7)]
    return {'deposits': 12, 'ledger_only_sat': ledger_only, 'layered_sat': layered, 'by_signer_count': table}


def new_solver():
    s = Solver()
    s.set('timeout', Z3_TIMEOUT_MS)
    return s


def z3_relaxed_bound(vals, m):
    '''Linear over-approximation of the carry rule. Deposits may be spent
    fractionally (column sum <= 1) and a parent's carry may be split across
    later children (sum of draws <= carry). Every exact spending pattern is a
    feasible point, so UNSAT of total > sum(a) here is UNSAT for the exact rule.'''
    a = [allowance(v) for v in vals]
    n = len(a)
    s = new_solver()
    x = [[Real('rx_%d_%d' % (t, i)) for i in range(n)] for t in range(m)]
    w = [[Real('rw_%d_%d' % (t, u)) for u in range(m)] for t in range(m)]
    fee = [Real('rf_%d' % t) for t in range(m)]
    c = [Real('rc_%d' % t) for t in range(m)]
    for t in range(m):
        s.add(fee[t] >= 0, c[t] >= 0)
        for i in range(n):
            s.add(x[t][i] >= 0, x[t][i] <= 1)
        for u in range(m):
            s.add(w[t][u] >= 0)
            if u >= t:
                s.add(w[t][u] == 0)
        s.add(fee[t] + c[t] <= Sum([a[i] * x[t][i] for i in range(n)]) + Sum(w[t]))
    for i in range(n):
        s.add(Sum([x[t][i] for t in range(m)]) <= 1)
    for u in range(m):
        s.add(Sum([w[t][u] for t in range(m)]) <= c[u])
    s.add(Sum(fee) > sum(a))
    return s.check(), sum(a)


def z3_exact(vals, m, carry):
    '''Exact Boolean model: each deposit and each tx output spent at most once.'''
    a = [allowance(v) for v in vals]
    n = len(a)
    s = new_solver()
    x = [[Bool('x_%d_%d' % (t, i)) for i in range(n)] for t in range(m)]
    y = [[Bool('y_%d_%d' % (t, u)) for u in range(m)] for t in range(m)]
    fee = [Int('f_%d' % t) for t in range(m)]
    c = [Int('c_%d' % t) for t in range(m)]
    for t in range(m):
        s.add(fee[t] >= 0, c[t] >= 0)
        for u in range(m):
            if u >= t:
                s.add(Not(y[t][u]))
        terms = [If(x[t][i], a[i], 0) for i in range(n)]
        terms += [If(y[t][u], c[u] if carry else A_MAX, 0) for u in range(m)]
        s.add(fee[t] + (c[t] if carry else 0) <= Sum(terms))
    for i in range(n):
        s.add(Sum([If(x[t][i], 1, 0) for t in range(m)]) <= 1)
    for u in range(m):
        s.add(Sum([If(y[t][u], 1, 0) for t in range(m)]) <= 1)
    return s, (x, y, fee, c), a


def check_witness(model, vars_, a, m, carry):
    '''Re-verify an exact-model witness in plain Python.'''
    x, y, fee, c = vars_
    n = len(a)
    X = [[is_true(model.eval(x[t][i], model_completion=True)) for i in range(n)] for t in range(m)]
    Y = [[is_true(model.eval(y[t][u], model_completion=True)) for u in range(m)] for t in range(m)]
    F = [model.eval(fee[t], model_completion=True).as_long() for t in range(m)]
    Cv = [model.eval(c[t], model_completion=True).as_long() for t in range(m)]
    for i in range(n):
        assert sum(X[t][i] for t in range(m)) <= 1
    for u in range(m):
        assert sum(Y[t][u] for t in range(m)) <= 1
    for t in range(m):
        assert F[t] >= 0 and Cv[t] >= 0
        assert not any(Y[t][u] for u in range(t, m))
        budget = sum(a[i] for i in range(n) if X[t][i])
        budget += sum((Cv[u] if carry else A_MAX) for u in range(m) if Y[t][u])
        assert F[t] + (Cv[t] if carry else 0) <= budget
    return sum(F)


def part4_z3():
    vals = [200_000, 50_000, 1_000_000, 90_000, 128_500, 300_000, 5_000, 77_777]
    m = 6
    r_over, sa = z3_relaxed_bound(vals, m)
    assert sa == 7367
    assert r_over == unsat, 'carry bound must be UNSAT over sum(allowance)'

    st, vt, a = z3_exact(vals, m, True)
    st.add(Sum(vt[2]) == sa)
    r_tight = st.check()
    assert r_tight == sat
    assert check_witness(st.model(), vt, a, m, True) == sa

    sn, vn, a = z3_exact(vals, m, False)
    sn.add(Sum(vn[2]) > sa)
    r_naive = sn.check()
    assert r_naive == sat
    witness = check_witness(sn.model(), vn, a, m, False)
    assert witness > sa
    return {'deposits': 8, 'txs': m, 'sum_allowance_sat': sa, 'carry_over_bound': str(r_over),
            'carry_over_bound_model': 'LP over-approximation (fractional deposit spends, split carry); UNSAT implies exact UNSAT',
            'carry_bound_reachable': str(r_tight), 'no_carry_over_bound': str(r_naive),
            'no_carry_witness_total_sat': witness}


def main():
    out = {'schema': 'sitoshi/redteam/sweep-multisigner-fee-allowance/1',
           'cap_sat': CAP, 'allowance_rule': 'deposit: min(1285, value/100); own sweep output: committed carry; fee + carry_out <= sum(input allowances)',
           'turn400_multisigner': part1_multisigner(),
           'stateless_allowance': part2_allowance(),
           'layered_exposure': part3_layered(),
           'z3': part4_z3(),
           'honest_cost': {'max_fee_2_input_sweep_sat': 2 * A_MAX, 'allowance_50000_sat_deposit': allowance(50_000)},
           'scope': 'Python UTXO model with synthetic scripts; prevout amounts and scripts trusted via BIP-341 sighash commitment; sweep-branch scripts need a signer-secret tweak, so watch-only hosts cannot derive them; ML-DSA signing omitted; no hardware.'}
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS multisigner: Turn 400 ledger 17,560/20,560 sat with 2 signers, 30,840 with 3; per-input allowance holds 15,420 = 12 x 1,285; Z3 carry bound UNSAT over, no-carry SAT')


if __name__ == '__main__':
    try:
        main()
    except AssertionError as e:
        print('FAIL', repr(e))
        sys.exit(1)

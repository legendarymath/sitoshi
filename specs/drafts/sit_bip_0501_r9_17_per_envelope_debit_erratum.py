#!/usr/bin/env python3
# SIT-BIP-0501 R9.17 erratum: charge the SR-1H debit per envelope, not per transaction.
#
# R9.14-c and R9.16 state the consensus charge as W_charged = W_tx - E + max(E, D).
# That text subtracts one E and adds one max(E, D) per transaction. The R9.13/R9.14/R9.16
# Z3 lemmas instead model k proofs each charged D (k*D <= 4,000,000). A directly mined
# transaction carrying p > 1 envelopes would pay the D - E = 26,109 WU surcharge once, not
# p times. Relay policy already refuses it (carrier class: solo, W_tx - E <= 6,141 WU), but
# the 1.2x verification bound is a consensus property and must hold for every valid block.
#
# R9.17 (text only, no parameter change): W_charged = W_tx + p * (max(E, D) - E), where p is
# the number of SR-1H envelopes in the transaction. For p <= 1 this equals the R9.16 formula
# exactly, so every single-envelope figure (480,772 WU, 23 claims, 8 proofs/block) stands.
# tau = 16, width 225,601 bits, E = 453,891 B and D = 480,000 WU stay frozen (directive 9).
# Weight model: attacker-favourable F47 layout, one 533 WU skeleton per transaction plus
# 239 WU per claim, at least one claim per envelope.
import json, random, sys, time
from fractions import Fraction as F
import z3

T0 = time.time()
fails = []


def need(cond, msg):
    if not cond:
        fails.append(msg)


BLOCK, STD = 4000000, 400000
P = F('209.77')
CAP = F(6, 5) * P
E, D = 453891, 480000
SURCH = max(E, D) - E
SKEL, PER = 533, 239
B_NONENV = STD - 393859
MAX_CLAIMS = 255
T_EST = F('27.7651')
ALLOW = F(D, BLOCK) * CAP
need(SURCH == 26109, 'surcharge != 26,109 WU')
need(B_NONENV == 6141, 'carrier-class allowance != 6,141 WU')


def charged_r916(W, p):
    return W - E + max(E, D) if p >= 1 else W


def charged_r917(W, p):
    return W + p * (max(E, D) - E)


def charged_r917_alt(W, env_lens):
    c = W
    for L in env_lens:
        c += max(L, D) - L
    return c


def carrier_w(claims, env=None):
    env = [E] * len(claims) if env is None else env
    return sum(env) + SKEL + PER * sum(claims)


def ratio(k, charged, t):
    return (k * t + F(BLOCK - charged, BLOCK) * P) / P


def partitions(k, mx=None):
    mx = k if mx is None else mx
    if k == 0:
        yield []
        return
    for first in range(min(k, mx), 0, -1):
        for rest in partitions(k - first, first):
            yield [first] + rest


def worst_block(fn, t):
    best = (F(0), None, None)
    for k in range(1, 10):
        for parts in partitions(k):
            if any(carrier_w([1] * p) > BLOCK for p in parts):
                continue
            c = sum(fn(carrier_w([1] * p), p) for p in parts)
            if c > BLOCK:
                continue
            r = ratio(k, c, t)
            if r > best[0]:
                best = (r, parts, c)
    return best


# 1. Single-envelope parity: nothing frozen in R9.16 moves.
W1 = carrier_w([1])
need(charged_r916(W1, 1) == charged_r917(W1, 1) == 480772, 'n=1 carrier charge changed')
n_cls = (B_NONENV - SKEL) // PER
need(n_cls == 23, 'carrier class claims != 23')
need(BLOCK // 480772 == 8, 'proofs/block != 8')

# 2. The latent gap in the R9.16 text.
c8_old = charged_r916(carrier_w([1] * 8), 8)
c8_new = charged_r917(carrier_w([1] * 8), 8)
need(c8_old == 3659682, 'R9.16 8-envelope charge != 3,659,682 WU')
need(c8_new == 3842445, 'R9.17 8-envelope charge != 3,842,445 WU')
t_star = (CAP - F(BLOCK - c8_old, BLOCK) * P) / 8
t_break_new = (CAP - F(BLOCK - c8_new, BLOCK) * P) / 8
need(T_EST < t_star < ALLOW, 'unsafe window not inside the G4 acceptance range')
need(t_break_new > ALLOW, 'R9.17 breaks below the G4 ceiling')
wo_est = worst_block(charged_r916, T_EST)
wo_allow = worst_block(charged_r916, ALLOW)
wn_allow = worst_block(charged_r917, ALLOW)
need(wo_est[0] <= F(6, 5), 'R9.16 text already exceeds 1.2x at the 27.7651 ms estimate')
need(wo_allow[0] > F(6, 5), 'R9.16 text does not exceed 1.2x at the G4 ceiling; gap claim wrong')
need(wo_allow[1] == [8], 'worst R9.16 block is not a single 8-envelope transaction')
need(wn_allow[0] <= F(6, 5), 'R9.17 exceeds 1.2x at the G4 ceiling')


# 3. Reference consensus + relay predicate and conformance vectors for the bitcoind replay.
def evaluate(tx):
    env = tx.get('env', [])
    p = len(env)
    W = carrier_w(tx['claims'], env) if p else tx['W']
    c = charged_r917(W, p)
    if p:
        if tx.get('annex'):
            return W, c, False, 'annex_on_carrier', False
        if any(L != E for L in env):
            return W, c, False, 'envelope_length', False
        if len(tx['claims']) != p or any(n < 1 or n > MAX_CLAIMS for n in tx['claims']):
            return W, c, False, 'claims_range', False
    if c > BLOCK:
        return W, c, False, 'block_weight', False
    if p == 0:
        return W, c, True, 'ok' if W <= STD else 'stock_weight', W <= STD
    if p > 1:
        return W, c, True, 'multi_envelope_nonstandard', False
    if not tx.get('solo', False):
        return W, c, True, 'not_solo', False
    if W - E > B_NONENV:
        return W, c, True, 'carrier_class_weight', False
    return W, c, True, 'ok', True


VEC = [
    ('V01 one claim', dict(env=[E], claims=[1], solo=True), True, True, 480772),
    ('V02 23 claims', dict(env=[E], claims=[23], solo=True), True, True, None),
    ('V03 24 claims', dict(env=[E], claims=[24], solo=True), True, False, None),
    ('V04 not solo', dict(env=[E], claims=[1], solo=False), True, False, None),
    ('V05 annex on carrier', dict(env=[E], claims=[1], solo=True, annex=True), False, False, None),
    ('V06 short envelope', dict(env=[E - 1], claims=[1], solo=True), False, False, None),
    ('V07 256 claims', dict(env=[E], claims=[256], solo=True), False, False, None),
    ('V08 two envelopes', dict(env=[E, E], claims=[1, 1], solo=True), True, False, None),
    ('V09 eight envelopes', dict(env=[E] * 8, claims=[1] * 8, solo=True), True, False, 3842445),
    ('V10 nine envelopes', dict(env=[E] * 9, claims=[1] * 9, solo=True), False, False, None),
    ('V11 stock 400,000 WU', dict(W=400000, claims=[]), True, True, 400000),
    ('V12 stock 400,001 WU', dict(W=400001, claims=[]), True, False, 400001),
]
vectors = []
for name, tx, want_c, want_p, want_charge in VEC:
    W, c, cons, why, pol = evaluate(tx)
    vectors.append(dict(name=name, w_tx=W, charged_r917=c, charged_r916=charged_r916(W, len(tx.get('env', []))),
                        consensus_valid=cons, policy_accept=pol, reason=why))
    need(cons == want_c and pol == want_p, '%s: got consensus=%s policy=%s (%s)' % (name, cons, pol, why))
    if want_charge is not None:
        need(c == want_charge, '%s: charge %d != %d' % (name, c, want_charge))

# 4. Differential fuzz: two R9.17 implementations, and R9.17 >= R9.16 with equality at p <= 1.
rng = random.Random(1792)
fz = dict(cases=0, alt_mismatch=0, below_r916=0, p_le1_differ=0)
for _ in range(20000):
    p = rng.randint(0, 8)
    claims = [rng.randint(1, 40) for _ in range(p)]
    W = carrier_w(claims) if p else rng.randint(60, STD + 1000)
    a, b, o = charged_r917(W, p), charged_r917_alt(W, [E] * p), charged_r916(W, p)
    fz['cases'] += 1
    fz['alt_mismatch'] += a != b
    fz['below_r916'] += a < o
    fz['p_le1_differ'] += (p <= 1 and a != o)
need(fz['alt_mismatch'] == 0 and fz['below_r916'] == 0 and fz['p_le1_differ'] == 0, 'fuzz differential failed')


# 5. Z3: block-level bound over any number of carrier transactions m and envelopes k.
def q(x):
    x = F(x)
    return z3.Q(x.numerator, x.denominator)


def z_block(kind, t_lo, t_hi):
    k, m = z3.Ints('k m')
    t = z3.Real('t')
    s = z3.Solver()
    s.add(m >= 1, k >= m, t >= q(t_lo), t <= q(t_hi))
    c = k * (E + PER) + m * SKEL + (m * SURCH if kind == 'r916' else k * SURCH)
    s.add(c <= BLOCK)
    s.add(z3.ToReal(k) * t + (q(BLOCK) - z3.ToReal(c)) * q(P) / q(BLOCK) > q(CAP))
    return str(s.check())


def z_parity():
    W, Ee, Dd, p = z3.Ints('W Ee Dd p')
    M = z3.If(Ee >= Dd, Ee, Dd)
    s1 = z3.Solver()
    s1.add(Ee > 0, Dd > 0, p == 1, W - Ee + M != W + p * (M - Ee))
    s2 = z3.Solver()
    s2.add(Ee > 0, Dd > 0, p >= 1, W + p * (M - Ee) < W - Ee + M)
    return str(s1.check()), str(s2.check())


par1, par2 = z_parity()
z = {
    'r916_exceeds_at_t_est': z_block('r916', T_EST, T_EST),
    'r916_exceeds_at_or_below_t_star': z_block('r916', 0, t_star),
    'r916_exceeds_at_g4_ceiling': z_block('r916', ALLOW, ALLOW),
    'r917_exceeds_up_to_g4_ceiling': z_block('r917', 0, ALLOW),
    'r917_differs_from_r916_at_p1': par1,
    'r917_below_r916_any_p': par2,
}
expect = {'r916_exceeds_at_t_est': 'unsat', 'r916_exceeds_at_or_below_t_star': 'unsat',
          'r916_exceeds_at_g4_ceiling': 'sat', 'r917_exceeds_up_to_g4_ceiling': 'unsat',
          'r917_differs_from_r916_at_p1': 'unsat', 'r917_below_r916_any_p': 'unsat'}
for key, val in expect.items():
    need(z[key] == val, 'z3 %s = %s, expected %s' % (key, z[key], val))

out = {
    'rule': 'SIT-BIP-0501 R9.17: W_charged = W_tx + p*(max(E, D) - E), p = SR-1H envelopes in the tx; E=453,891 B, D=480,000 WU, tau=16 frozen',
    'responds_to': 'R9.14-c/R9.16 formula text vs the R9.13/R9.14/R9.16 Z3 model (k*D <= 4,000,000)',
    'single_envelope_parity': dict(charged_n1=charged_r917(W1, 1), carrier_class_claims=n_cls, proofs_per_block=BLOCK // 480772),
    'latent_gap': dict(
        r916_8env_charged_wu=c8_old, r917_8env_charged_wu=c8_new, undercharge_wu=c8_new - c8_old,
        t_star_ms=round(float(t_star), 4), g4_allowance_ms=round(float(ALLOW), 4),
        unsafe_g4_window_ms=[round(float(t_star), 4), round(float(ALLOW), 4)],
        r916_worst_ratio_at_t_est=round(float(wo_est[0]), 5),
        r916_worst_ratio_at_g4_ceiling=round(float(wo_allow[0]), 5), r916_worst_partition=wo_allow[1],
        r917_worst_ratio_at_g4_ceiling=round(float(wn_allow[0]), 5), r917_worst_partition=wn_allow[1],
        r917_break_t_ms=round(float(t_break_new), 4),
        headroom_8env_r916_ms=round(float(t_star - T_EST), 4), headroom_r917_ms=round(float(ALLOW - T_EST), 4)),
    'vectors': vectors,
    'fuzz': fz,
    'z3': z,
    'gates': [
        'G4 unchanged: D = 480,000 WU iff native t <= %s ms; R9.17 keeps that whole range within 1.2x' % round(float(ALLOW), 4),
        'bitcoind replay should use V01-V12 (consensus and policy columns)',
        'Red-Team: confirm no other R9.x formula is written per transaction while its lemma is per proof',
    ],
    'scope': 'Arithmetic and Z3 over the frozen R9.16 constants and F47 weight layout (one skeleton per tx, which favours the attacker). No new timing, no bitcoind. Relay policy unchanged; consensus text corrected to match the existing lemmas. The debit is block space paid to miners, not a burn. v0.9 unaffected.',
    'status': 'PASS' if not fails else 'FAIL',
    'fails': fails,
    'runtime_s': round(time.time() - T0, 3),
}
print(json.dumps(out, indent=1))
if fails:
    print('FAIL: ' + '; '.join(fails))
    sys.exit(1)
print('PASS: R9.17 8-env charge %d -> %d WU; R9.16 text unsafe for t in (%.4f, %.4f] ms (worst %.4fx); R9.17 worst %.4fx at ceiling, breaks only at %.4f ms; p<=1 parity; vectors %d/%d; fuzz %d; z3 %s' % (
    c8_old, c8_new, float(t_star), float(ALLOW), float(wo_allow[0]), float(wn_allow[0]), float(t_break_new),
    len(vectors), len(VEC), fz['cases'], z))

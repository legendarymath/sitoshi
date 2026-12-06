#!/usr/bin/env python3
# SIT-BIP-0501 R9.15: re-evaluate the frozen R9.13 debit formula D(t) at the measured
# private-HMAC width (225,601 bits, Turns 1767/1780). At tau=16 the envelope is
# ~453,891 B, so no carrier fits Bitcoin Core's 400,000 WU standard weight. R9.15 moves
# SR-1H to tau=14 (~397,425 B) and recomputes D(t) from recorded timings only.
# The formula is unchanged; only its inputs (width, tau) change. No new timing here.
import json, math, sys, time
from fractions import Fraction as F
import z3

T0 = time.time()
fails = []


def need(cond, msg):
    if not cond:
        fails.append(msg)


BLOCK, STD, STEP = 4_000_000, 400_000, 40_000
P = F('209.77')              # R9.12 reference-host honest block time (ms)
CAP = F(6, 5) * P            # 1.2x ceiling = 251.724 ms
W_OLD, W_NEW = 195_590, 225_601
E_R913, CORR_R913 = 393_859, 391_180
SKEL = 394_392 - E_R913      # F47 minimal-layout non-envelope weight (533 WU)
PER_CLAIM = 239
T_R913 = F('29.4401')
T3, T4 = F('70.445'), F('90.947')   # R9.13 prefix-slowdown rows s=3 and s=4
PREFIX = T4 - T3
REST = T3 - 3 * PREFIX
RES_OLD, RES_F48 = F('1.0'), F('1.0862')  # F48 measured XOR propagation + gather
REST48 = REST - RES_OLD + RES_F48

# Turn 1780 medians (fixtures 1 and 2 complete; fixture 0 truncated in the log)
T1780 = {
    1: {(W_OLD, 16): (393780, '111852243.5'), (W_NEW, 14): (397346, '252695198.0'),
        (W_NEW, 15): (425579, '183775543.0'), (W_NEW, 16): (453812, '129157557.0')},
    2: {(W_OLD, 16): (393780, '111174386.5'), (W_NEW, 14): (397346, '251363546.5'),
        (W_NEW, 15): (425579, '182014587.0'), (W_NEW, 16): (453812, '128195603.5')},
}


def ns(f, w, tau):
    return F(T1780[f][(w, tau)][1])


def wire(f, w, tau):
    return T1780[f][(w, tau)][0]


def corrections(w, tau):
    return math.ceil(F(w * tau, 8))


def debit(t):
    return math.ceil(t * BLOCK / CAP / STEP) * STEP


def allowance(d):
    return F(d, BLOCK) * CAP


def leaf_bits(tau):
    base, extra = divmod(128, tau)
    return [base + 1] * extra + [base] * (tau - extra)


need(abs(PREFIX + REST - T_R913) <= F('0.002'), 'R9.13 table not linear in prefix slowdown')
need(corrections(W_OLD, 16) == CORR_R913, 'R9.13 corrections do not equal 195590*16/8')
need(debit(T_R913) == 480_000, 'formula does not reproduce R9.13 480000 WU')
t_f48 = T_R913 - RES_OLD + RES_F48
need(debit(t_f48) == 480_000, 'F48 reserve moves the frozen tau=16 debit')
deltas = {E_R913 - wire(f, W_OLD, 16) for f in T1780}
need(len(deltas) == 1, 'control wire differs across fixtures')
WIRE_DELTA = sorted(deltas)[0]

r_w = max(ns(f, W_NEW, 16) / ns(f, W_OLD, 16) for f in T1780)
rest_scale = F(W_NEW, W_OLD)

rows, ts = {}, {}
for tau in (14, 15, 16):
    wires = {wire(f, W_NEW, tau) for f in T1780}
    need(len(wires) == 1, 'wire differs across fixtures at tau=%d' % tau)
    E = sorted(wires)[0] + WIRE_DELTA
    need(E > corrections(W_NEW, tau), 'envelope smaller than its corrections at tau=%d' % tau)
    r_tau = max(ns(f, W_NEW, tau) / ns(f, W_NEW, 16) for f in T1780)
    t = PREFIX * r_w * r_tau + REST48 * rest_scale
    ts[tau] = t
    D = debit(t)
    Dc = max(E, D)
    n_std = max(0, (STD - E - SKEL) // PER_CLAIM)
    n_ref = max(n_std, 1)
    charged = Dc + SKEL + PER_CLAIM * n_ref
    proofs = BLOCK // charged
    vb = math.ceil(F(charged, 4))
    bits = leaf_bits(tau)
    need(sum(bits) == 128, 'challenge bits != 128 at tau=%d' % tau)
    need(allowance(D) >= t and allowance(D - STEP) < t, 'debit not tight at tau=%d' % tau)
    rows[tau] = dict(
        tau=tau, envelope_bytes=E, corrections_bytes=corrections(W_NEW, tau),
        prefix_tree_ratio=round(float(r_tau), 5), t_proof_ms_est=round(float(t), 4),
        debit_wu=D, charged_debit_wu=Dc, allowance_ms=round(float(allowance(D)), 4),
        headroom_ms=round(float(allowance(D) - t), 4), min_raw_tx_wu=E + SKEL + PER_CLAIM,
        standard=n_std >= 1, n_std=n_std, charged_wu=charged, charged_vb=vb,
        proofs_per_block=proofs, std_claims_per_block=proofs * n_std,
        fee_sat_per_claim_at_1satvb=(math.ceil(F(vb, n_std)) if n_std else None),
        max_leaves_per_tree=2 ** max(bits))

cands = [r for r in rows.values() if r['standard']]
chosen = max(cands, key=lambda r: (r['std_claims_per_block'], -r['debit_wu'])) if cands else None
need(chosen is not None and chosen['tau'] == 14, 'tau=14 is not the chosen standard profile')
need(not rows[16]['standard'], 'frozen tau=16 unexpectedly standard at measured width')
need(not rows[15]['standard'], 'tau=15 unexpectedly standard at measured width')


def q(x):
    x = F(x)
    return z3.Q(x.numerator, x.denominator)


def mix_exceeds(t, D):
    k = z3.Int('k')
    s = z3.Solver()
    kr = z3.ToReal(k)
    s.add(k >= 0, k * D <= BLOCK)
    s.add(kr * q(t) + (q(BLOCK) - kr * q(D)) * q(P) / q(BLOCK) > q(CAP))
    return str(s.check())


def std_fits(E, nmin, nmax=None):
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n >= nmin, E + SKEL + PER_CLAIM * n <= STD)
    if nmax is not None:
        s.add(n <= nmax)
    return str(s.check())


E14, D14 = rows[14]['envelope_bytes'], rows[14]['debit_wu']
z = {
    'tau14_mix_exceeds_1p2_at_D': mix_exceeds(ts[14], D14),
    'tau14_mix_exceeds_1p2_at_D_minus_step': mix_exceeds(ts[14], D14 - STEP),
    'tau16_carrier_standard': std_fits(rows[16]['envelope_bytes'], 1),
    'tau15_carrier_standard': std_fits(rows[15]['envelope_bytes'], 1),
    'tau14_9plus_claims_standard': std_fits(E14, 9),
    'tau14_8_claims_standard': std_fits(E14, 8, 8),
}
expect = {'tau14_mix_exceeds_1p2_at_D': 'unsat', 'tau14_mix_exceeds_1p2_at_D_minus_step': 'sat',
          'tau16_carrier_standard': 'unsat', 'tau15_carrier_standard': 'unsat',
          'tau14_9plus_claims_standard': 'unsat', 'tau14_8_claims_standard': 'sat'}
for key, val in expect.items():
    need(z[key] == val, 'z3 %s = %s, expected %s' % (key, z[key], val))

out = {
    'rule': 'SIT-BIP-0501 R9.15: SR-1H at measured width 225,601 bits uses tau=14; envelope E = %d B; W_charged = W_tx - E + max(E, D(t)); D(t) formula of R9.13 unchanged' % E14,
    'responds_to': ['R9.14 open item: 225,601-bit width vs 195,590-bit envelope', 'Red-Team SR1-F48 (Turn 1783)'],
    'inputs': {
        'r913_prefix_ms': float(PREFIX), 'r913_rest_ms': float(REST), 'f48_rest_ms': float(REST48),
        'width_ratio_prefix_t1780': round(float(r_w), 5), 'width_ratio_rest': round(float(rest_scale), 5),
        'wire_delta_r913_vs_t1780': WIRE_DELTA,
    },
    'f48': {'t_ms': float(t_f48), 'debit_wu_tau16_old_width': debit(t_f48)},
    'profiles': rows,
    'chosen_tau': chosen['tau'] if chosen else None,
    'alternatives_rejected': {
        'tau16_with_policy_exemption': 'needs a new MAX_STANDARD_TX_WEIGHT carve-out on every relay node; R9.15 avoids new policy surface',
        'tau15': 'nonstandard at the measured width and slower than tau=16',
    },
    'z3': z,
    'gates': [
        'G4: native tau=14 verifier at 225,601 bits timed from serialized opening through all checks; D stays %d WU iff t <= %s ms' % (D14, rows[14]['allowance_ms']),
        'G1 (F36), G2 (ARM64/non-AES-NI), G3 (Core BIP-341 vectors) carried from R9.13',
        'bitcoind replay: 8-claim tau=14 carrier accepted at standard weight; 9-claim rejected',
    ],
    'scope': 'Synthesis from recorded R9.13, F47, F48 and Turn 1780 figures; tau ratios come from Turn 1780 same-core prefix medians, max over fixtures 1-2. The remainder is scaled linearly by width. The debit is block space paid to miners, not a burn. No new timing and no bitcoind run. v0.9 unaffected.',
    'status': 'PASS' if not fails else 'FAIL',
    'fails': fails,
    'runtime_s': round(time.time() - T0, 3),
}
print(json.dumps(out, indent=1))
if fails:
    print('FAIL: ' + '; '.join(fails))
    sys.exit(1)
r = rows[14]
print('PASS: R9.15 tau=14 E=%d B t~%.4f ms D=%d WU n_std=%d proofs/block=%d; tau16 E=%d nonstandard; F48 D=%d; z3 %s' % (
    r['envelope_bytes'], r['t_proof_ms_est'], r['debit_wu'], r['n_std'], r['proofs_per_block'],
    rows[16]['envelope_bytes'], debit(t_f48), z))

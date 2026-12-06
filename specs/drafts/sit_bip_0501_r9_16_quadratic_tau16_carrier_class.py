#!/usr/bin/env python3
# SIT-BIP-0501 R9.16: correct R9.15's timing model and freeze SR-1H.
#
# R9.15 scaled the whole non-prefix remainder of the frozen R9.7 circuit (degree-4
# checks, 7.721 ms) linearly by width. At 225,601 bits the circuit is Turn 1767's
# quadratic arithmetization, whose checks Red-Team F49 prices at F43's 11.51 ns per
# single-product check. This script reprices tau = 14/15/16 using F49's method
# (PREFIX x same-core T1780 ratio + quadratic checks + transcript scaled by envelope +
# F48 XOR/gather scaled by width + sighash) under the unchanged R9.13 D(t) formula.
#
# Decision: tau = 16 with a carrier-class relay rule. A carrier is standard iff it is
# solo (R9.14-d) and W_tx - E <= 6,141 WU, the non-envelope room the adopted R9.13
# freeze allowed (400,000 - 393,859). Only the proof object, which is charged at
# max(E, D) >= E, exceeds the 400,000 WU stock limit. Fallback if the council
# rejects the class: tau = 14 at the corrected debit (not R9.15's 920,000 WU).
# Directive 9 freeze: R9.16 is the final Architect parameter revision of SR-1H for
# v0.10. After this, D changes only by applying D(t) to the G4 native timing.
import json, math, statistics, sys, time
from fractions import Fraction as F
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
fails = []


def need(cond, msg):
    if not cond:
        fails.append(msg)


BLOCK, STD, STEP = 4000000, 400000, 40000
P = F('209.77')
CAP = F(6, 5) * P
W_OLD, W_NEW = 195590, 225601
E_R913 = 393859
SKEL, PER_CLAIM = 533, 239
B_NONENV = STD - E_R913
WIRE_DELTA = 79
# F48 / F49 cited terms (ms)
PREFIX = F('20.5023')
CHECKS_R97 = F('7.721')
TRANSCRIPT = F('0.2165')
XOR = F('0.5796')
GATHER = F('0.4904')
SIGHASH = F('0.0163')
T_F48 = F('29.5261')
AND_NS = F('11.51')
T1768_WORST_MED_NS = F('20444777.5')
F49_S1767_T = F('27.7651')
R915_T14 = F('56.8295')
FALLBACK = {(1, 195590, 16): 111852243.5, (1, 225601, 14): 252695198.0, (1, 225601, 15): 183775543.0,
            (1, 225601, 16): 129157557.0, (2, 195590, 16): 111174386.5, (2, 225601, 14): 251363546.5,
            (2, 225601, 15): 182014587.0, (2, 225601, 16): 128195603.5, (0, 225601, 16): 133001762.5}
WIRE = {(225601, 14): 397346, (225601, 15): 425579, (225601, 16): 453812, (195590, 16): 393780}


def load_t1780():
    med, wires, src = {}, {}, 'T1780 printed medians (fallback)'
    path = ROOT / 'benchmarks' / 'sr1h_quadratic_width_tree_frontier.json'
    if path.exists():
        try:
            d = json.loads(path.read_text())
            for pn in d['panels']:
                k = (int(pn['fixture']), int(pn['width_bits']), int(pn['trees']))
                med[k] = float(pn['median_prefix_cpu_ns'])
                if 'wire_bytes' in pn:
                    wires[k[1:]] = int(pn['wire_bytes'])
            src = 'benchmarks/sr1h_quadratic_width_tree_frontier.json'
        except Exception:
            med, wires = {}, {}
    if not med:
        med = dict(FALLBACK)
    mism = sum(1 for k, v in FALLBACK.items() if k in med and abs(med[k] - v) > 0.5)
    return med, wires, src, mism


MED, WIRES, SRC, MISM = load_t1780()
for k, v in WIRE.items():
    if k in WIRES:
        need(WIRES[k] == v, 'T1780 wire bytes differ at %s' % (k,))


def ratio(w, t):
    rs = [MED[(f, w, t)] / MED[(f, W_OLD, 16)] for f in range(3)
          if (f, w, t) in MED and (f, W_OLD, 16) in MED]
    need(len(rs) > 0, 'no same-fixture control for %d/%d' % (w, t))
    return F(str(round(statistics.median(rs), 6))) if rs else F(1)


def debit(t):
    return math.ceil(t * BLOCK / CAP / STEP) * STEP


def allowance(d):
    return F(d, BLOCK) * CAP


# 1. Reproduce R9.15's tau=14 figure exactly (its own linear-width model).
r913_prefix = F('90.947') - F('70.445')
r913_rest48 = F('70.445') - 3 * r913_prefix - 1 + F('1.0862')
r_w915 = max(F(str(FALLBACK[(f, W_NEW, 16)])) / F(str(FALLBACK[(f, W_OLD, 16)])) for f in (1, 2))
r_t915 = max(F(str(FALLBACK[(f, W_NEW, 14)])) / F(str(FALLBACK[(f, W_NEW, 16)])) for f in (1, 2))
t915 = r913_prefix * r_w915 * r_t915 + r913_rest48 * F(W_NEW, W_OLD)
need(abs(t915 - R915_T14) < F('0.0005'), 'cannot reproduce R9.15 t14 = 56.8295 ms')
need(debit(t915) == 920000, 'R9.15 debit not reproduced')
r915_checks_component = CHECKS_R97 * F(W_NEW, W_OLD)

# 2. Quadratic (Turn 1767) pricing per tau, F49 method.
WR = F(W_NEW, W_OLD)
CHECKS_Q = F(W_NEW - 512) * AND_NS / 10 ** 6
rows, ts = {}, {}
for tau in (14, 15, 16):
    E = WIRE[(W_NEW, tau)] + WIRE_DELTA
    r = ratio(W_NEW, tau)
    prefix = PREFIX * r
    rest = CHECKS_Q + TRANSCRIPT * F(E, E_R913) + XOR * WR + GATHER * WR + SIGHASH
    t = prefix + rest
    ts[tau] = t
    D = debit(t)
    Dc = max(E, D)
    n_stock = max(0, (STD - E - SKEL) // PER_CLAIM)
    n_cls = (B_NONENV - SKEL) // PER_CLAIM
    ch1 = Dc + SKEL + PER_CLAIM
    chn = Dc + SKEL + PER_CLAIM * n_cls
    need(allowance(D) >= t and allowance(D - STEP) < t, 'debit not tight at tau=%d' % tau)
    rows[tau] = dict(tau=tau, envelope_bytes=E, prefix_ratio_vs_frozen=float(r), prefix_ms=round(float(prefix), 4),
                     checks_ms=round(float(CHECKS_Q), 4), rest_ms=round(float(rest), 4), t_ms=round(float(t), 4),
                     debit_wu=D, charged_debit_wu=Dc, allowance_ms=round(float(allowance(D)), 4),
                     headroom_ms=round(float(allowance(D) - t), 4), stock_standard_claims=n_stock,
                     carrier_class_claims=n_cls, carrier_class_max_tx_wu=E + B_NONENV,
                     charged_wu_n1=ch1, charged_vb_n1=math.ceil(F(ch1, 4)),
                     proofs_per_block_n1=BLOCK // ch1, proofs_per_block_ncls=BLOCK // chn)

need(ts[16] < ts[15] < ts[14], 'tree-count ordering of verifier time unexpected')
need(abs(ts[16] - F49_S1767_T) < F('0.05'), 'tau16 does not reproduce F49 s1767 row (27.7651 ms)')
need(rows[16]['debit_wu'] == 480000, 'tau16 debit is not 480,000 WU')
need(rows[14]['debit_wu'] < 920000, 'corrected tau14 debit not below R9.15 920,000 WU')
need(rows[16]['stock_standard_claims'] == 0 and rows[15]['stock_standard_claims'] == 0, 'stock standardness changed')
need(rows[14]['stock_standard_claims'] == 8, 'tau14 stock claims != 8')
need(rows[16]['carrier_class_claims'] == 23, 'carrier class claims != 23 (R9.14 parity)')

chosen = max(rows.values(), key=lambda r: (r['proofs_per_block_ncls'], -r['debit_wu']))
need(chosen['tau'] == 16, 'tau16 not chosen under carrier class')
need(rows[16]['proofs_per_block_ncls'] == 2 * rows[14]['proofs_per_block_ncls'], 'tau16 does not double block throughput')

# 3. G1 sensitivity: absolute T1780 receiver instead of the T1768 reference.
ctrl = statistics.median([v for (f, w, t), v in MED.items() if w == W_OLD and t == 16])
gap = F(str(round(ctrl, 1))) / T1768_WORST_MED_NS
t_gap16 = PREFIX * gap * ratio(W_NEW, 16) + (ts[16] - PREFIX * ratio(W_NEW, 16))
d_gap16 = debit(t_gap16)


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


def class_fits(nmin, nmax=None):
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n >= nmin, SKEL + PER_CLAIM * n <= B_NONENV)
    if nmax is not None:
        s.add(n <= nmax)
    return str(s.check())


def charged_below_raw():
    W, E, D = z3.Ints('W E D')
    s = z3.Solver()
    s.add(E > 0, D > 0, W >= E, W - E + z3.If(E >= D, E, D) < W)
    return str(s.check())


def nine_tau16_per_block():
    k = z3.Int('k')
    s = z3.Solver()
    s.add(k >= 9, k * rows[16]['charged_wu_n1'] <= BLOCK)
    return str(s.check())


z = {
    'tau16_mix_exceeds_1p2_at_D': mix_exceeds(ts[16], rows[16]['debit_wu']),
    'tau16_mix_exceeds_1p2_at_D_minus_step': mix_exceeds(ts[16], rows[16]['debit_wu'] - STEP),
    'tau14_mix_exceeds_1p2_at_D': mix_exceeds(ts[14], rows[14]['debit_wu']),
    'tau14_mix_exceeds_1p2_at_D_minus_step': mix_exceeds(ts[14], rows[14]['debit_wu'] - STEP),
    'class_24plus_claims': class_fits(24),
    'class_23_claims': class_fits(23, 23),
    'charged_below_raw_weight': charged_below_raw(),
    'nine_tau16_carriers_per_block': nine_tau16_per_block(),
}
expect = {'tau16_mix_exceeds_1p2_at_D': 'unsat', 'tau16_mix_exceeds_1p2_at_D_minus_step': 'sat',
          'tau14_mix_exceeds_1p2_at_D': 'unsat', 'tau14_mix_exceeds_1p2_at_D_minus_step': 'sat',
          'class_24plus_claims': 'unsat', 'class_23_claims': 'sat',
          'charged_below_raw_weight': 'unsat', 'nine_tau16_carriers_per_block': 'unsat'}
for key, val in expect.items():
    need(z[key] == val, 'z3 %s = %s, expected %s' % (key, z[key], val))

r16, r14 = rows[16], rows[14]
out = {
    'rule': ('SIT-BIP-0501 R9.16: SR-1H = Turn 1767 quadratic private-HMAC circuit, width 225,601 bits, tau=16, '
             'E=%d B, AES-128-CTR leaves; W_charged = W_tx - E + max(E, D(t)), D(t) of R9.13 unchanged; '
             'carrier-class relay: solo (R9.14-d) and W_tx - E <= %d WU' % (r16['envelope_bytes'], B_NONENV)),
    'responds_to': ['Red-Team SR1-F49 (Turn 1788): quadratic re-price, tau=16 confirmed, G1 gap',
                    'R9.15 (Turn 1789) timing model'],
    'r915_correction': {
        'r915_t14_reproduced_ms': round(float(t915), 4),
        'r915_checks_component_ms': round(float(r915_checks_component), 4),
        'quadratic_checks_ms': round(float(CHECKS_Q), 4),
        'overcount_ms': round(float(t915 - ts[14]), 4),
        'corrected_t14_ms': r14['t_ms'], 'corrected_d14_wu': r14['debit_wu'],
    },
    't1780_source': SRC, 't1780_fallback_mismatches': MISM,
    'profiles': rows,
    'chosen_tau': chosen['tau'],
    'fallback_if_class_rejected': {'tau': 14, 'debit_wu': r14['debit_wu'], 'proofs_per_block': r14['proofs_per_block_ncls'] if r14['stock_standard_claims'] else None},
    'per_proof_charge_cut': round(1 - r16['charged_wu_n1'] / r14['charged_wu_n1'], 4),
    'g1_sensitivity': {'t1780_over_t1768': round(float(gap), 3), 't16_ms': round(float(t_gap16), 3), 'd16_wu': d_gap16,
                       'note': 'D is set by the published reference receiver; the slower T1780 receiver is not the reference'},
    'freeze': ('Directive 9: tau, width, arithmetization, envelope and carrier class frozen for v0.10. '
               'D changes only by applying R9.13 D(t) to the G4 native timing; no further Architect revision.'),
    'z3': z,
    'gates': [
        'G4: native tau=16, 225,601-bit quadratic verifier timed from serialized opening through all checks; D = 480000 WU iff t <= %s ms, else D(t) applied mechanically' % r16['allowance_ms'],
        'G1 (F36 independent verifier), G2 (ARM64/non-AES-NI), G3 (Core BIP-341 vectors) carried',
        'bitcoind policy replay: 23-claim tau=16 solo carrier accepted; 24-claim and non-solo rejected; non-carrier 400,001 WU still rejected',
    ],
    'scope': ('Synthesis from cited F48/F49/T1780 figures using F49 pricing; no new timing, no bitcoind. '
              'Carrier class is relay policy only (consensus unchanged); unupgraded nodes already refuse the new leaf version. '
              'Debit is block space paid to miners, not a burn. v0.9 unaffected.'),
    'status': 'PASS' if not fails else 'FAIL',
    'fails': fails,
    'runtime_s': round(time.time() - T0, 3),
}
print(json.dumps(out, indent=1))
if fails:
    print('FAIL: ' + '; '.join(fails))
    sys.exit(1)
print('PASS: R9.16 R9.15 t14 %.4f -> %.4f ms (overcount %.4f); D14 920000 -> %d; tau16 t %.4f D %d headroom %.4f; class %d claims; proofs/block 16:%d vs 14:%d; z3 %s' % (
    float(t915), float(ts[14]), float(t915 - ts[14]), r14['debit_wu'], float(ts[16]), r16['debit_wu'], r16['headroom_ms'],
    r16['carrier_class_claims'], r16['proofs_per_block_ncls'], r14['proofs_per_block_ncls'], z))

#!/usr/bin/env python3
'''SIT-BIP-0001 W3: PQ-share work bound and no-amplification lemma (answers Red-Team W2-F1).

0 consensus bytes, no constant changes. Supersedes the legacy_wu item of W2 (Turn 1853).

W2-F1 (Turn 1858) showed that deployed BIP-342 already allows 79,961 BIP-340 checks per block
(about 11.6x H* on the reference host), so W2's 1-WU stock cap is false for unchanged Bitcoin.
W3 drops that cap and states two bounds instead:

  W3-b  PQ share: the PQ-charged items of any block take at most 1.2*H*_h*W_P/4,000,000.
  W3-c  No amplification: for every block B,
          t(B) <= T_stock(4M) + 1.2*H*_h*max(0, 1 - m_h) + d_P*(o + 50),
        where T_stock(4M) is the worst case of unchanged Bitcoin, d_P = 1.2*H*_h/4M is the
        largest PQ charge density, m_h = (t_schnorr,h/50)/d_P, and o is the weight of a
        one-check BIP-342 filler transaction.

Proof idea: BIP-342 lets a miner fill any residual weight with Schnorr checks at one check per
50 WU, so a stock-only block can always replace W_P weight of PQ items with at least as much
work when m_h >= 1. Z3 proves the abstract lemma over nonlinear reals, plus its tightness. The
filler property is checked byte-exactly against Red-Team's own layout helpers. Part D restates
the T-005 admission metric on the PQ share with paired stock subtraction.
Measured inputs are cited from Turn 1858 (same-run H*, native libsecp256k1); no new timing here.
'''
import json, sys, time, hashlib, importlib.util
from fractions import Fraction as Fr
from pathlib import Path
import z3

T0 = time.time()
WU = 4_000_000
R = Fr(6, 5)
D, SKEL = 1_280_000, 533
RESERVE = 1600
G = 50  # BIP-342: one signature check per 50 WU of witness
fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def q(f):
    f = Fr(f)
    return z3.Q(f.numerator, f.denominator)


ROOT = Path(__file__).resolve().parents[2]
RT_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0001_w2_f1_stock_tapscript_density_audit.py'
W2_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0001_w2_per_item_work_admission.py'


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location('w2f1_audit', RT_PATH)
rt = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rt)

# ---------------------------------------------------------------- PQ items (W2 minus legacy_wu)
PQ = {'ml_dsa_44': (3256, 3256), 'falcon_padded_512': (1446, 1446), 'slh_dsa_128s': (6721, 6721),
      'fe1_0xc4': (1591, 1591), 'sr1h_claim_or_chain': (1664, 1664), 'sr1h_envelope': (D + SKEL, D)}
need(PQ == {k: v for k, v in rt.W2_ITEMS.items() if k != 'legacy_wu'}, 'PQ items differ from W2/W2-F1 table')
need('legacy_wu' in rt.W2_ITEMS, 'W2-F1 table no longer carries legacy_wu')
dens = {k: R * cap / (WU * C) for k, (C, cap) in PQ.items()}
d_P = max(dens.values())
need(d_P == R / WU, 'max PQ density != 1.2/4M')

# ---------------------------------------------------------------- Part A: filler property, byte-exact
o = 4 * 94 + 2 + rt.tap_wit(1)[0]
eco = rt.ecdsa_layout()
tapA = rt.tap_layout(WU - RESERVE)
tapB = rt.tap_layout(WU - RESERVE - eco['wu'])
residuals = sorted(set([o + G, o + G + 1, 600, 700, 1000, 4096, 10_007, 65_537, 100_000, 333_333,
                        1_000_000, WU - RESERVE - eco['wu'], WU - RESERVE] +
                       [o + G + (i * 7919) % 50 + 50 * i for i in range(1, 200)]))
prev, worst_gap = 0, None
for r_ in residuals:
    k = rt.tap_layout(r_)['checks']
    need(G * k >= r_ - o - G, 'filler fails at residual %d (k=%d)' % (r_, k))
    need(k >= prev, 'filler not monotone at %d' % r_)
    prev = k
    gap = G * k - (r_ - o - G)
    worst_gap = gap if worst_gap is None else min(worst_gap, gap)
need(not rt.fails, 'W2-F1 layout helpers raised: %s' % rt.fails)
need(tapA['checks'] == 79961 and eco['checks'] == 80000 and tapB['checks'] == 72405,
     'layout counts drifted from Turn 1858: %s %s %s' % (tapA['checks'], eco['checks'], tapB['checks']))

# ---------------------------------------------------------------- Part B: cited same-run measurements
CITED = {'turn': 1858, 'Hstar_ms': Fr('221.07'), 'schnorr_us': Fr('32.00'), 'ecdsa_us': Fr('31.41'),
         'printed_pure_bip342_x': 11.576, 'printed_mixed_x': 21.833, 'printed_cap_breach_x': 9.65}
r_s = CITED['schnorr_us'] / (CITED['Hstar_ms'] * 1000)
r_e = CITED['ecdsa_us'] / (CITED['Hstar_ms'] * 1000)
raw_pure = tapA['checks'] * r_s
raw_mix = eco['checks'] * r_e + tapB['checks'] * r_s
need(abs(float(raw_pure) / CITED['printed_pure_bip342_x'] - 1) < 0.005, 'pure BIP-342 ratio mismatch')
need(abs(float(raw_mix) / CITED['printed_mixed_x'] - 1) < 0.005, 'mixed ratio mismatch')
d_f = r_s / G
m_h = d_f / d_P
need(abs(float(m_h) / CITED['printed_cap_breach_x'] - 1) < 0.01, 'm_h disagrees with printed 9.65')
d_e = r_e / Fr(eco['wu'], eco['checks'])
need(d_e >= d_P, 'ECDSA density below PQ density')
slack = d_P * (o + G)
excess_term = R * max(Fr(0), 1 - m_h)
need(m_h >= 1 and excess_term == 0, 'reference host fails W3-c margin')


# ---------------------------------------------------------------- Part C: Z3
def z_noamp(mode):
    s = z3.Solver()
    s.set('timeout', 120000)
    tS, tP, T4, WS, WP, dp, df = z3.Reals('tS tP T4 WS WP dp df')
    W = z3.RealVal(WU)
    og = z3.RealVal(o + G)
    s.add(WS >= 0, WP >= 0, WS + WP <= W, tS >= 0, tP >= 0, dp >= 0, df >= 0, tP <= dp * WP)
    s.add(T4 >= tS)  # stock worst case dominates the stock part alone
    s.add(z3.Implies(W - WS >= og, T4 >= tS + df * (W - WS - og)))  # BIP-342 filler (Part A)
    if mode == 'margin':
        s.add(df >= dp, tS + tP > T4 + dp * og)
    elif mode == 'deficit':
        s.add(dp > df, tS + tP > T4 + (dp - df) * W + dp * og)
    elif mode == 'ctrl_density':
        s.add(df * 1000 == dp * 999, dp > 0, tS + tP > T4 + dp * og)
    elif mode == 'ctrl_slack':
        s.add(df >= dp, dp > 0, tS + tP > T4 + dp * og * q(Fr(999, 1000)))
    return str(s.check())


z_margin = z_noamp('margin')
z_deficit = z_noamp('deficit')
z_ctrl_density = z_noamp('ctrl_density')
z_ctrl_slack = z_noamp('ctrl_slack')
need(z_margin == 'unsat', 'W3-c margin lemma: %s' % z_margin)
need(z_deficit == 'unsat', 'W3-c deficit lemma: %s' % z_deficit)
need(z_ctrl_density == 'sat', 'density control: %s' % z_ctrl_density)
need(z_ctrl_slack == 'sat', 'slack tightness control: %s' % z_ctrl_slack)


def z_share(bump=None):
    s = z3.Solver()
    s.set('timeout', 60000)
    n = {k: z3.Int('n_' + k) for k in PQ}
    caps = {k: R * cap / WU for k, (C, cap) in PQ.items()}
    if bump:
        caps[bump] *= Fr(1001, 1000)
    for k in PQ:
        s.add(n[k] >= 0)
    Wp = z3.Sum([n[k] * PQ[k][0] for k in PQ])
    s.add(Wp <= WU)
    s.add(z3.Sum([n[k] * q(caps[k]) for k in PQ]) > q(R / WU) * Wp)
    return str(s.check())


z_share_base = z_share()
z_share_ml = z_share('ml_dsa_44')
z_share_fa = z_share('falcon_padded_512')
need(z_share_base == 'unsat', 'W3-b PQ share: %s' % z_share_base)
need(z_share_ml == 'sat' and z_share_fa == 'sat', 'W3-b tightness: %s %s' % (z_share_ml, z_share_fa))


# ---------------------------------------------------------------- Part D: T-005 admission metric
def metric(t_block, t_stock, W_P):
    if W_P <= 0:
        return None
    return (t_block - t_stock) / (R * Fr(W_P, WU))


cases = []


def case(name, t_block, t_stock, W_P, weight):
    mtr = metric(t_block, t_stock, W_P)
    cases.append({'case': name, 'block_wu': weight, 'raw_ratio_over_Hstar': round(float(t_block), 6),
                  'w2_block_criterion_flags': bool(t_block > R * Fr(weight, WU)),
                  'w3_pq_share_metric': None if mtr is None else round(float(mtr), 6),
                  'w3_actionable': bool(mtr is not None and mtr > 1)})
    return mtr


room = WU - RESERVE - eco['wu']
r_ml = Fr(1, 1024)  # host where ML-DSA-44 sets H* (W1 reference panel)
t_ecdsa = eco['checks'] * r_e
n_ml = room // 3256
n_mu = room // 3255
m1 = case('stock: pure BIP-342 (Turn 1858 layout)', raw_pure, raw_pure, 0, RESERVE + tapA['wu'])
m2 = case('stock: P2WSH ECDSA + BIP-342', raw_mix, raw_mix, 0, RESERVE + eco['wu'] + tapB['wu'])
m3 = case('mixed honest: 80k ECDSA + %d ML-DSA-44 at 3,256 WU' % n_ml, t_ecdsa + n_ml * r_ml, t_ecdsa,
          n_ml * 3256, RESERVE + eco['wu'] + n_ml * 3256)
m4 = case('mutant: 80k ECDSA + %d ML-DSA-44 charged 3,255 WU' % n_mu, t_ecdsa + n_mu * r_ml, t_ecdsa,
          n_mu * 3255, RESERVE + eco['wu'] + n_mu * 3255)
need(m1 is None and m2 is None, 'stock-only blocks must not yield a PQ metric')
need(cases[0]['w2_block_criterion_flags'], 'W2 block criterion should flag unchanged Bitcoin (W2-F1)')
need(m3 == Fr(WU) / (1024 * R * 3256) and m3 < 1, 'honest ML-DSA metric')
need(m4 == Fr(WU) / (1024 * R * 3255) and m4 > 1, 'mutant ML-DSA metric')

DIGEST = [(488, 3964000, 611033482.3961779), (376, 966840, 10882671.810343208),
          (358, 640000, 92.93247567941839), (406, 1280000, 128.0), (421, 810000, 81.0)]
digest = [{'shard': s_, 'block_wu': w, 'claimed_ratio': r,
           'disposition': 'NOT_ACTIONABLE (W3-d): no composition, no W_P, no paired stock-subset timing'}
          for s_, w, r in DIGEST]

out = {
    'spec': 'SIT-BIP-0001 W3: PQ-share bound and no-amplification lemma; supersedes W2 legacy_wu; 0 consensus bytes',
    'pins': {'w2_sha256': sha(W2_PATH), 'w2f1_sha256': sha(RT_PATH)},
    'partA_filler': {'o_wu': o, 'G': G, 'residuals_checked': len(residuals), 'min_gap_wu': worst_gap,
                     'layouts': {'pure_bip342': tapA, 'p2wsh_ecdsa': eco, 'bip342_after_ecdsa': tapB}},
    'partB_cited_turn_1858': {'Hstar_ms': str(CITED['Hstar_ms']), 'schnorr_us': str(CITED['schnorr_us']),
                              'ecdsa_us': str(CITED['ecdsa_us']), 'raw_pure_bip342_x': float(raw_pure),
                              'raw_ecdsa_plus_bip342_x': float(raw_mix), 'm_h': float(m_h),
                              'ecdsa_density_over_d_P': float(d_e / d_P),
                              'slack_Hstar': float(slack), 'slack_ms': float(slack * CITED['Hstar_ms']),
                              'excess_term_Hstar': float(excess_term)},
    'partC_z3': {'W3c_margin': z_margin, 'W3c_deficit': z_deficit, 'ctrl_density_x0.999': z_ctrl_density,
                 'ctrl_slack_x0.999': z_ctrl_slack, 'W3b_share': z_share_base,
                 'W3b_tight_ml_dsa': z_share_ml, 'W3b_tight_falcon': z_share_fa},
    'partD_metric_cases': cases,
    'partD_digest': digest,
    'rule_text': {
        'W3-a': 'W2-a caps apply to PQ-charged items only. The legacy_wu item (1 WU at 1.2*H*/4M) is withdrawn: deployed BIP-342 exceeds it (W2-F1: pure BIP-342 block %.3fx H*).' % float(raw_pure),
        'W3-b': 'PQ share: in every block the PQ-charged items take <= 1.2*H*_h*W_P/4,000,000, W_P = sum of PQ charges (envelopes charged D+533, capped at D). Z3 unsat; each cap tight.',
        'W3-c': 'No amplification: t(B) <= T_stock,h(4M) + 1.2*H*_h*max(0,1-m_h) + d_P*(o+50), m_h = (t_schnorr,h/50)/(1.2*H*_h/4M) timed in the same run as H*, o = %d WU. Host qualification adds m_h >= 1. Turn 1858 host: m_h = %.3f, slack %.6f H* (%.4f ms).' % (o, float(m_h), float(slack), float(slack * CITED['Hstar_ms'])),
        'W3-d': 'T-005 admission: actionable iff the report states the composition with W_P > 0 and the paired median over >= 8 trials of (t(B) - t(stock subset of B)) / (1.2*H*_h*W_P/4M) exceeds 1, or shows a same-run m_h < 1. Raw block ratios that include stock checks are not PQ evidence; stock-only worst cases belong to deployed BIP-141/BIP-342.',
        'W3-e': 'Constitution wording for SIT-BIP-0001: every PQ-charged WU verifies at <= 1.2x the honest-block rate, and Sitoshi items raise unchanged Bitcoin worst-case block verification by at most %.4f%% of H* on qualified hosts.' % float(slack * 100),
        'W3-f': 'Assumption: the stock checks of B are realizable in a stock-only block of the same stock weight. The BIP-342 filler uses no sigop budget, so sigop-limited ECDSA is unaffected.'
    },
    'scope': 'Host-free algebra, byte-exact layouts reused from Red-Team W2-F1, and timings cited from Turn 1858 (one pinned server core). No new timing. Legacy quadratic-sighash and other stock worst cases enter only through T_stock(4M), which W3 does not bound. v0.9 unaffected.',
    'notes': notes, 'fails': fails,
    'status': 'PASS' if not fails else 'FAIL',
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
print('%s: W3 | m_h %.3f | o %d WU slack %.6f H* | Z3 margin %s deficit %s ctrl %s/%s share %s tight %s/%s | stock flagged by W2=%s, by W3=%s | mutant %.6f | %.1f s' % (
    out['status'], float(m_h), o, float(slack), z_margin, z_deficit, z_ctrl_density, z_ctrl_slack,
    z_share_base, z_share_ml, z_share_fa, cases[0]['w2_block_criterion_flags'], cases[0]['w3_actionable'],
    float(m4), out['runtime_s']))
sys.exit(0 if not fails else 1)

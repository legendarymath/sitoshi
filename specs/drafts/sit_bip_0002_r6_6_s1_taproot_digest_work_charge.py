#!/usr/bin/env python3
'''SIT-BIP-0002 R6.6-S1: price the Taproot script-path digest in the composite block work table.

Every R6.5 price row (D1..D4, C1, C2) was derived from liboqs verification on PREPARED digests.
Benchmarker's T2521 measured the step those cells skip: rebuilding the BIP-341 script-path sighash
from transaction fields before the PQ check, on identical signatures, one pinned CPU, 8 paired rounds:
  Falcon-padded-512 /1 input  : +542.375 ns per input  (paired ratio 1.01447)
  ML-DSA-44         /1 input  : +558.805 ns per input  (1.03470)
  Falcon-padded-512 /16 inputs: +305.227 ns per input  (1.00815)
  ML-DSA-44         /16 inputs: +244.668 ns per input  (1.01524)
The C2 rows leave 2 WU of slack on ML-DSA-44 (3,907 vs c_min 3,905) and 12 WU on SLH-DSA-128s, so even a
~1% per-check surcharge can break them. C2.6 sealed R6.5's work model, so this amendment is R6.6.

S1 rules (raise-only, 0 consensus bytes):
  S1.1 Split each scheme's digest cost into per-input s_in and per-transaction s_tx from the two layouts
       (d1 = s_tx + s_in, d16 = s_tx/16 + s_in). Take the componentwise max across schemes.
  S1.2 Convert ns to Falcon units (FU) with the SMALLEST host anchor among the rows that are bare verification:
       Falcon distinct (T2521 /16 prepared over w0_FA*d_used) and ML-DSA-44 a1x (T2521 /16 prepared over 0.557900).
  S1.3 Add s_in to every PQ check's work. Transactions are a free LP variable t with work s_tx and weight
       >= O_TX = 78 WU, the consensus minimum for a transaction's non-input bytes. The SR-1 receiver keeps its
       measured end-to-end r_h (0.768 H at the 2,560,000 WU reserve). A stress variant also surcharges it at the
       2,563,861 WU carrier charge.
  S1.4 Rows: FA = max(C2 FA, c_min); FE-1 = max(C2 FE, ceil(1641*FA/1471), c_min); ML, SLH = max(C2 row, c_min).
       The Z3 composite lemma must be unsat for any class mix, any tx count, 0 or 1 receiver, any weight <= 4 MWU.
  S1.5 The C2.4 K1 intake rescale uses the S1 FA as anchor_wu. The rescale bounds are re-proved at that FA.
Scope: the archived single-host work tables, the T2521 receipt values and static source reads. No new timings.
'''
import hashlib
import importlib.util
import json
import math
import re
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
C1P = HERE / 'sit_bip_0002_r6_5_c1_composite_block_closure.py'
C2P = HERE / 'sit_bip_0002_r6_5_c2_falcon_seal_k1_anchor.py'
T2521P = ROOT / 'implementation' / 'consensus' / 'pq_taproot_sighash_payment_cost.py'
DCELLS = {
    'RT-D2.1': ROOT / 'implementation' / 'redteam' / 'rt_d21_falcon_block_scale_distinct_panel_gate.py',
    'RT-D2.2': ROOT / 'implementation' / 'redteam' / 'rt_d22_falcon_ground_signature_block_gate.py',
    'T2510': ROOT / 'implementation' / 'crypto' / 'falcon_distinct_payment_price_replay.py',
}
SIGHASH_RE = re.compile(r'tapsighash|sha_prevouts', re.I)

# T2521 RunPod receipt values (paired medians, ns per input).
T2521 = {
    ('FA', 1): {'delta': Fr('542.375'), 'ratio': Fr('1.0144652469497641'), 'prepared': None},
    ('ML', 1): {'delta': Fr('558.8046875'), 'ratio': Fr('1.0347047879251217'), 'prepared': Fr('16119.1796875')},
    ('FA', 16): {'delta': Fr('305.2265625'), 'ratio': Fr('1.0081472937179679'), 'prepared': Fr('37463.6953125')},
    ('ML', 16): {'delta': Fr('244.66796875'), 'ratio': Fr('1.0152420012252579'), 'prepared': Fr('16075.40234375')},
}
C2_ROWS = {'FA': 1613, 'FE': 1800, 'ML': 3907, 'SLH': 28105}
O_TX = 78  # version 4 + locktime 4 + vin/vout counts 2 + one empty-script output 9 = 19 B * 4, + marker/flag 2

CHECKS, FAILS = {}, []


def ck(name, ok, detail=None):
    CHECKS[name] = bool(ok)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return bool(ok)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def main():
    pins = {'C1': sha(C1P), 'C2': sha(C2P), 'T2521': sha(T2521P)}
    pins.update({k: sha(p) for k, p in DCELLS.items()})
    if not ck('required_pins_present', pins['C1'] and pins['C2'] and pins['T2521'], pins):
        return finish({'pins_sha256': pins}, 'S1_GATE_FAILED')
    C1 = load(C1P, 'c1_for_s1')
    C2 = load(C2P, 'c2_for_s1')
    q, CAP, BLOCK, H = C1.q, C1.CAP, C1.BLOCK, C1.H

    # Static provenance: T2521 rebuilds the digest; the D-cells priced prepared digests.
    t2521_src = T2521P.read_text(encoding='utf-8')
    ck('t2521_source_rebuilds_tapsighash', bool(SIGHASH_RE.search(t2521_src)))
    dcell_has_sighash = {k: (bool(SIGHASH_RE.search(p.read_text(encoding='utf-8'))) if p.exists() else None)
                         for k, p in DCELLS.items()}

    # Receipt self-consistency: (ratio - 1) ~ delta / prepared where prepared is known.
    cons = {}
    for key, v in T2521.items():
        if v['prepared'] is not None:
            cons['%s/%d' % key] = float(abs((v['ratio'] - 1) - v['delta'] / v['prepared']))
    ck('t2521_receipt_self_consistent', all(x < 0.002 for x in cons.values()), cons)

    # S1.1 split
    split = {}
    for sch in ('FA', 'ML'):
        d1, d16 = T2521[(sch, 1)]['delta'], T2521[(sch, 16)]['delta']
        s_in = (16 * d16 - d1) / 15
        split[sch] = {'s_in_ns': s_in, 's_tx_ns': d1 - s_in}
    ck('split_positive', all(v['s_in_ns'] > 0 and v['s_tx_ns'] > 0 for v in split.values()),
       {k: {a: float(b) for a, b in v.items()} for k, v in split.items()})
    s_in_ns = max(v['s_in_ns'] for v in split.values())
    s_tx_ns = max(v['s_tx_ns'] for v in split.values())

    # Reproduce C2's d_used and rows without the surcharge.
    cells = [C1.LIMIT / ((BLOCK // C1.C_D3) * C1.HEAD), C1.T2505['distinct64'] + C1.UP4,
             C1.T2505['blockN'] + C1.UP4, C2.T2510['k512_d_rel'],
             C2.T2511['d_relN'] + C1.UP4, C2.T2511['d_relG'] + C1.UP4]
    g = max(Fr(1), C2.T2511['d_relG'] / C2.T2511['d_relN'], C2.T2511['gainF'] / C2.T2511['gainML'])
    d_used = max(cells) * g
    w0 = C1.works0()
    wc = C1.corrected(w0, d_used)
    cm0 = {c: C1.cmin(wc, c) for c in ('FA', 'FE', 'ML', 'SLH')}
    ck('c2_rows_reproduce', cm0['FA'] == C2_ROWS['FA'] and max(C1.fe_prov(cm0['FA']), cm0['FE']) == C2_ROWS['FE']
       and cm0['ML'] <= C2_ROWS['ML'] and cm0['SLH'] <= C2_ROWS['SLH'], cm0)

    # S1.2 anchor
    fu_fa = T2521[('FA', 16)]['prepared'] / wc['FA']
    fu_ml = T2521[('ML', 16)]['prepared'] / (Fr(C1.ARCH['a1x']['ML']) + C1.ROUND)
    fu_ns = min(fu_fa, fu_ml)
    s_in, s_tx = s_in_ns / fu_ns, s_tx_ns / fu_ns
    ck('tx_overhead_never_helps', s_tx / O_TX < CAP and (wc['FA'] + s_in + s_tx) / (C2_ROWS['FA'] + O_TX) < CAP,
       float(s_tx / O_TX))

    ws = {c: wc[c] + s_in for c in ('FA', 'FE', 'ML', 'SLH')}

    def lemma(prices, receiver, stress=False):
        s = z3.Solver()
        s.set(timeout=30000)
        n = {c: z3.Real('n_' + c) for c in prices}
        t, r, wt = z3.Real('t'), z3.Real('r'), z3.Real('wt')
        tot = z3.Sum(list(n.values()))
        s.add(*[n[c] >= 0 for c in n], t >= 0, t <= tot, r >= 0, r <= (1 if receiver else 0), wt > 0, wt <= BLOCK)
        rw = C1.CARRIER if stress else C1.RESERVE
        rf = C1.RCV_FU + ((s_in + s_tx) if stress else 0)
        s.add(z3.Sum([n[c] * prices[c] for c in n]) + t * O_TX + r * rw <= wt)
        s.add(z3.Sum([n[c] * q(ws[c]) for c in n]) + t * q(s_tx) + r * q(rf) > q(CAP) * wt)
        return str(s.check())

    cm = {c: math.ceil(ws[c] / CAP) for c in ws}
    fa = max(C2_ROWS['FA'], cm['FA'])
    fe = max(C2_ROWS['FE'], C1.fe_prov(fa), cm['FE'])
    rows = {'FA': fa, 'FE': fe, 'ML': max(C2_ROWS['ML'], cm['ML']), 'SLH': max(C2_ROWS['SLH'], cm['SLH'])}

    c2_under_s = {'with_receiver': lemma(C2_ROWS, True), 'no_receiver': lemma(C2_ROWS, False)}
    s1_lem = {'with_receiver': lemma(rows, True), 'no_receiver': lemma(rows, False),
              'receiver_stress_carrier': lemma(rows, True, True)}
    ck('s1_composite_unsat', all(v == 'unsat' for v in s1_lem.values()), s1_lem)
    tight = {}
    for c in cm:
        tight[c] = (lemma({c: cm[c]}, False), lemma({c: cm[c] - 1}, False))
    ck('s1_each_class_tight', all(a == 'unsat' and b == 'sat' for a, b in tight.values()), tight)
    ck('s1_raise_only', all(rows[c] >= C2_ROWS[c] for c in rows), rows)
    ck('fe_ge_additive_carry', rows['FE'] >= rows['FA'] + C1.FE_DELTA, rows)
    m_lo, m_hi, slope = C1.margins(rows, ws)
    ck('receiver_margins_nonneg', m_lo >= 0 and m_hi >= 0 and slope >= 0, (float(m_lo), float(m_hi), float(slope)))
    t005, excl = C1.t005_rows(rows, ws)
    ck('t005_excluded_under_s1', excl, t005)

    # S1.5 K1 anchor at the S1 FA.
    zr = C2.z3_rescale(rows['FA'])
    ck('k1_rescale_bounds_at_s1_fa', zr['below_exact'] == 'unsat' and zr['above_plus2'] == 'unsat', zr)

    headroom_ns = {c: round(float((rows[c] * CAP - ws[c]) * fu_ns), 1) for c in rows}
    raised = any(rows[c] != C2_ROWS[c] for c in rows)
    token = 'S1_GATE_FAILED' if FAILS else ('S1_DIGEST_PRICED_ROWS_RAISED' if raised else 'S1_DIGEST_COVERED_BY_C2_ROWS')
    rep = {
        'draft': 'SIT-BIP-0002 R6.6-S1 (Taproot script-path digest priced in the composite block work table)',
        'pins_sha256': pins,
        'dcell_sources_build_sighash': dcell_has_sighash,
        't2521_consistency_abs_err': cons,
        'split_ns': {k: {a: round(float(b), 3) for a, b in v.items()} for k, v in split.items()},
        's_in_ns': round(float(s_in_ns), 3), 's_tx_ns': round(float(s_tx_ns), 3),
        'fu_anchor_ns': {'falcon_distinct': round(float(fu_fa), 1), 'mldsa_a1x': round(float(fu_ml), 1),
                         'used_min': round(float(fu_ns), 1)},
        's_in_fu': round(float(s_in), 7), 's_tx_fu': round(float(s_tx), 7),
        'd_used': round(float(d_used), 6),
        'c_min_without_digest': cm0, 'c_min_with_digest': cm,
        'C2_rows_wu': C2_ROWS, 'S1_rows_wu': rows,
        'C2_rows_under_digest_z3': c2_under_s, 'S1_rows_z3': s1_lem, 'tightness_z3': tight,
        'row_headroom_ns_per_check_at_S1': headroom_ns,
        'checks_per_block': {c: {'C2': BLOCK // C2_ROWS[c], 'S1': BLOCK // rows[c]} for c in rows},
        'receiver_margins': {'at_carrier': float(m_lo), 'at_4M': float(m_hi), 'no_receiver_slope': float(slope)},
        't005_under_s1': t005,
        'k1_rescale_at_s1_fa': zr,
        'scope': 'Archived single-host RT-A1X/A3 work tables, C2 d_used, T2521 receipt medians, static source reads. Honest-block H gets no digest credit (conservative). No new timings.',
        'veto_effect': 'Does not lift R6.5. Raises the rows v1.4 must cite. Blockers unchanged: physical arm64/apple_m/riscv64 sit-z9-report/1 records and the direct FE-1 panel.',
    }
    return finish(rep, token, rows)


def finish(rep, token, rows=None):
    rep = dict(rep)
    rep.update({'checks': CHECKS, 'checks_passed': sum(1 for v in CHECKS.values() if v), 'checks_total': len(CHECKS),
                'failures': FAILS, 'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    if FAILS:
        print('FAIL: SIT-BIP-0002 R6.6-S1 | %s' % ','.join(FAILS))
        return 1
    print('PASS: SIT-BIP-0002 R6.6-S1 | %s | FA=%d FE=%d ML=%d SLH=%d | s_in=%.1f ns s_tx=%.1f ns | %d/%d checks' % (
        token, rows['FA'], rows['FE'], rows['ML'], rows['SLH'], rep['s_in_ns'], rep['s_tx_ns'], len(CHECKS), len(CHECKS)))
    return 0


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
'''SIT-BIP-0002 R6.21 candidate (non-normative): floor-debit rows for compact PQ signatures.

Question: after each algorithm pays the R6.5/R6.8 per-check floor
    C = ceil(5 * 4,000,000 / (6 * H)),  H = checks costing one honest worst-case block,
does any compact liboqs signature beat ML-DSA-44 in charged weight per spend?

The formula reproduces the frozen rows exactly: ML-DSA-44 H=1024 -> 3256 WU,
Falcon-512 H=2306 -> 1446 WU, SLH-DSA-SHA2-128s H=496 -> 6721 WU.
This run sets H from ML-DSA-44 timed on the same pinned core in the same process:
    T_honest = 1024 * t_mldsa,   H_x = T_honest / t_x.
Input model (Turn 58 calibration): reference input = 164 WU stripped + 71 B fixed witness
framing + compact_size(sig) + sig  (ML-DSA-44: 164 + 71 + 3 + 2420 = 2,658 WU).
First use adds compact_size(pk) + pk (ML-DSA-44: +1,315 B -> 3,973 WU).
Charged weight = max(input weight, C). Consensus is unchanged; rows are candidates only.
Timings are Python/liboqs wall-clock per verify call (call overhead included in every row).
'''
import gc
import hashlib
import json
import math
import os
import re
import statistics
import time
import warnings
from fractions import Fraction

warnings.filterwarnings('ignore')
import oqs  # noqa: E402
import z3  # noqa: E402

BLOCK_WU = 4_000_000
ANCHOR = 'ML-DSA-44'
ANCHOR_H = 1024
H_FROZEN = {'ML-DSA-44': 1024, 'Falcon-512': 2306, 'SLH-DSA-SHA2-128s': 496}
C_FROZEN = {'ML-DSA-44': 3256, 'Falcon-512': 1446, 'SLH-DSA-SHA2-128s': 6721}
STRIPPED_WU = 164
WITNESS_FIXED = 71
SCHNORR_KEYPATH_WU = 164 + 66
REQUIRED = ('ML-DSA-44', 'Falcon-512', 'SLH-DSA-SHA2-128s')

WANT = [
    ('ML-DSA-44', [r'ML-DSA-44']),
    ('Falcon-512', [r'Falcon-512']),
    ('Falcon-padded-512', [r'Falcon-padded-512']),
    ('SLH-DSA-SHA2-128s', [r'SLH_DSA_PURE_SHA2_128S', r'SLH-DSA-SHA2-128s', r'SPHINCS[+]-SHA2-128s-simple']),
    ('MAYO-1', [r'MAYO[-_]1']),
    ('MAYO-2', [r'MAYO[-_]2']),
    ('CROSS-rsdp-128-small', [r'cross-rsdp-128-small']),
    ('CROSS-rsdpg-128-small', [r'cross-rsdpg-128-small']),
    ('FAEST-128s', [r'FAEST[-_]128S']),
    ('SNOVA-24-5-4', [r'SNOVA[-_]24[-_]5[-_]4']),
]


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def charge(h):
    return math.ceil(Fraction(5 * BLOCK_WU) / (6 * Fraction(h)))


def pick(mechs, patterns):
    for p in patterns:
        rx = re.compile(p, re.I)
        for m in mechs:
            if rx.fullmatch(m):
                return m
    return None


def details(name):
    with oqs.Signature(name) as s:
        return dict(s.details)


def accepts(ver, m, s, pk):
    try:
        return bool(ver.verify(m, s, pk))
    except Exception:
        return False


def measure(name, budget_ns=600_000_000, min_it=21, max_it=500):
    with oqs.Signature(name) as signer, oqs.Signature(name) as ver:
        pk = signer.generate_keypair()
        msgs = [hashlib.sha256(b'SIT-BIP-0002/R6.21|' + name.encode() + b'|' + bytes([i])).digest() for i in range(4)]
        sigs = [signer.sign(m) for m in msgs]
        det = dict(signer.details)
        for m, s in zip(msgs, sigs):
            assert accepts(ver, m, s, pk), 'honest signature rejected: ' + name
        bad_m = bytearray(msgs[0])
        bad_m[0] ^= 1
        bad_s = bytearray(sigs[0])
        bad_s[len(bad_s) // 2] ^= 0x10
        neg = {
            'flipped_message_rejected': not accepts(ver, bytes(bad_m), sigs[0], pk),
            'flipped_signature_rejected': not accepts(ver, msgs[0], bytes(bad_s), pk),
            'wrong_message_rejected': not accepts(ver, msgs[1], sigs[0], pk),
        }
        for i in range(3):
            ver.verify(msgs[i], sigs[i], pk)
        t0 = time.perf_counter_ns()
        ver.verify(msgs[0], sigs[0], pk)
        one = max(1, time.perf_counter_ns() - t0)
        iters = int(max(min_it, min(max_it, budget_ns // one)))
        samples = []
        gc.disable()
        try:
            for i in range(iters):
                m, s = msgs[i & 3], sigs[i & 3]
                t = time.perf_counter_ns()
                ok = ver.verify(m, s, pk)
                samples.append(time.perf_counter_ns() - t)
                if not ok:
                    raise RuntimeError('honest verify failed during timing: ' + name)
        finally:
            gc.enable()
    samples.sort()
    return {
        'mechanism': name,
        'pk_bytes': len(pk),
        'sig_cap': int(det.get('length_signature', max(map(len, sigs)))),
        'sig_obs_max': max(map(len, sigs)),
        'sig_obs_min': min(map(len, sigs)),
        'claimed_nist_level': det.get('claimed_nist_level'),
        'iters': len(samples),
        'median_ns': statistics.median_low(samples),
        'p95_ns': samples[int(0.95 * (len(samples) - 1))],
        'min_ns': samples[0],
        'negatives': neg,
    }


def z3_budget(c, tx_num, tx_den, t_ml2):
    # Violation: n checks fit in the block weight yet exceed 1.2 x (1024 * t_ml).
    # n*t_x > (6/5)*1024*t_ml  <=>  10*n*tx_num > 6*1024*t_ml2*tx_den  (t_ml = t_ml2/2)
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n >= 0, n * c <= BLOCK_WU, 10 * n * tx_num > 6 * ANCHOR_H * t_ml2 * tx_den)
    return str(s.check())


def main():
    core = None
    if hasattr(os, 'sched_getaffinity'):
        cores = sorted(os.sched_getaffinity(0))
        if cores:
            core = cores[len(cores) // 2]
            try:
                os.sched_setaffinity(0, {core})
            except OSError:
                core = None

    calib = {k: charge(h) for k, h in H_FROZEN.items()}
    assert calib == C_FROZEN, calib

    mechs = list(oqs.get_enabled_sig_mechanisms())
    chosen = []
    for label, pats in WANT:
        m = pick(mechs, pats)
        if m:
            chosen.append((label, m))
    sq = []
    for m in mechs:
        if m.lower().startswith('sqisign'):
            try:
                sq.append((int(details(m).get('length_signature', 1 << 30)), m))
            except Exception:
                pass
    if sq:
        chosen.append(('SQIsign-smallest', sorted(sq)[0][1]))
    labels = dict(chosen)
    missing = [lab for lab, _ in WANT if lab not in labels]
    for r in REQUIRED:
        assert r in labels, 'required mechanism missing: ' + r

    a1 = measure(labels[ANCHOR])
    raw, errors = {}, {}
    for label, m in chosen:
        if label == ANCHOR:
            continue
        try:
            raw[label] = measure(m)
        except Exception as e:
            if label in REQUIRED:
                raise
            errors[label] = repr(e)[:200]
    a2 = measure(labels[ANCHOR])
    t_ml2 = a1['median_ns'] + a2['median_ns']
    t_ml = Fraction(t_ml2, 2)
    anchor = dict(a1)
    anchor['median_ns'] = t_ml2 // 2
    anchor['median_ns_runs'] = [a1['median_ns'], a2['median_ns']]
    anchor['p95_ns'] = max(a1['p95_ns'], a2['p95_ns'])
    anchor['negatives'] = {k: a1['negatives'][k] and a2['negatives'][k] for k in a1['negatives']}
    raw[ANCHOR] = anchor
    drift = abs(a1['median_ns'] - a2['median_ns']) / min(a1['median_ns'], a2['median_ns'])

    rows, z3_res = {}, {}
    for label, r in raw.items():
        t_x = t_ml if label == ANCHOR else Fraction(r['median_ns'])
        h = Fraction(ANCHOR_H) * t_ml / t_x
        c = charge(h)
        c95 = charge(Fraction(ANCHOR_H) * t_ml / Fraction(r['p95_ns']))
        sig = r['sig_cap']
        w_ref = STRIPPED_WU + WITNESS_FIXED + cs(sig) + sig
        w_first = w_ref + cs(r['pk_bytes']) + r['pk_bytes']
        ch_ref, ch_first = max(w_ref, c), max(w_first, c)
        n_max = BLOCK_WU // c
        z3_res[label] = z3_budget(c, t_x.numerator, t_x.denominator, t_ml2)
        tight = None
        if c > 1:
            tight = bool((BLOCK_WU // (c - 1)) * t_x > Fraction(6, 5) * ANCHOR_H * t_ml)
        rows[label] = {
            'mechanism': r['mechanism'],
            'pk_bytes': r['pk_bytes'],
            'sig_cap': sig,
            'sig_obs_max': r['sig_obs_max'],
            'claimed_nist_level': r['claimed_nist_level'],
            'iters': r['iters'],
            'median_ns': int(t_x) if label != ANCHOR else t_ml2 // 2,
            'p95_ns': r['p95_ns'],
            'H': round(float(h), 3),
            'floor_wu': c,
            'floor_wu_p95': c95,
            'input_wu_ref': w_ref,
            'input_wu_first': w_first,
            'charged_ref_wu': ch_ref,
            'charged_first_wu': ch_first,
            'binding_ref': 'cpu_floor' if c > w_ref else 'bytes',
            'spends_per_block_ref': BLOCK_WU // ch_ref,
            'spends_per_block_first': BLOCK_WU // ch_first,
            'max_checks_per_block': n_max,
            'block_cpu_ratio': round(float(n_max * t_x / (ANCHOR_H * t_ml)), 5),
            'floor_tight': tight,
            'vs_schnorr_keypath_ref': round(ch_ref / SCHNORR_KEYPATH_WU, 3),
        }
    ml_ref = rows[ANCHOR]['charged_ref_wu']
    ml_first = rows[ANCHOR]['charged_first_wu']
    for label, row in rows.items():
        row['factor_vs_mldsa_ref'] = round(ml_ref / row['charged_ref_wu'], 4)
        row['factor_vs_mldsa_first'] = round(ml_first / row['charged_first_wu'], 4)

    assert rows[ANCHOR]['floor_wu'] == 3256, rows[ANCHOR]
    assert rows[ANCHOR]['input_wu_ref'] == 2658 and ml_ref == 3256, rows[ANCHOR]
    assert ml_first == 3973, rows[ANCHOR]
    bad_neg = [lab for lab, r in raw.items() if not all(r['negatives'].values())]
    assert not bad_neg, bad_neg
    assert all(v == 'unsat' for v in z3_res.values()), z3_res
    assert all(row['block_cpu_ratio'] <= 1.2 for row in rows.values())

    ranking = sorted(rows, key=lambda lab: (rows[lab]['charged_ref_wu'], lab))
    try:
        liboqs_version = oqs.oqs_version()
    except Exception:
        liboqs_version = None
    frozen_drift = {k: {'frozen': C_FROZEN[k], 'same_run': rows[k]['floor_wu']} for k in REQUIRED}
    out = {
        'spec': 'SIT-BIP-0002 R6.21 candidate floor-debit rows for compact PQ signatures (non-normative)',
        'status': 'PASS',
        'liboqs': liboqs_version,
        'pinned_core': core,
        'calibration': {'H_frozen': H_FROZEN, 'C_reproduced': calib},
        'anchor': {
            'mechanism': labels[ANCHOR],
            'median_ns_runs': anchor['median_ns_runs'],
            'run_drift': round(drift, 4),
            'T_honest_ns': round(float(ANCHOR_H * t_ml), 1),
        },
        'frozen_vs_same_run_floor': frozen_drift,
        'rows': rows,
        'ranking_ref': ranking,
        'beats_mldsa_3x_ref': [lab for lab in ranking if rows[lab]['factor_vs_mldsa_ref'] >= 3],
        'beats_mldsa_ref': [lab for lab in ranking if rows[lab]['factor_vs_mldsa_ref'] > 1],
        'missing': missing,
        'errors': errors,
        'z3': z3_res,
        'scope': 'Same-process, one pinned core, Python/liboqs per-call timing; H anchored to ML-DSA-44 = 1024; input-only weight model calibrated to Turn 58; signature bytes at liboqs capacity. No consensus change; no ARM64 data.',
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    parts = []
    for lab in ranking:
        row = rows[lab]
        parts.append('%s floor %d charged %d (%.2fx)' % (lab, row['floor_wu'], row['charged_ref_wu'], row['factor_vs_mldsa_ref']))
    print('PASS: R6.21 anchor ML-DSA-44 median %d ns (run drift %.1f%%); ' % (t_ml2 // 2, 100 * drift)
          + '; '.join(parts) + '; Z3 1.2x budget unsat on %d rows' % len(z3_res))


if __name__ == '__main__':
    main()

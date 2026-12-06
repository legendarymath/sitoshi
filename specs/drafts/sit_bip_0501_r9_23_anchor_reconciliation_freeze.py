#!/usr/bin/env python3
# SIT-BIP-0501 R9.23: one anchor for every SR-1H constant, then freeze R9.22 for v0.10.
# Turn 1829 (Release Editor) found 5,782 WU as the smallest chain-step charge covering its panel,
# against R9.22's frozen U_chain = 1,664 WU. The two figures use different anchors:
#   Turn 1829 prices one CKDpub against an all-ML-DSA block (1,024 stock checks = 4,000,000 WU).
#   R9.19-R9.22 price D, U* and U_chain against W1's honest-block references P (209.77 ms) and H*.
# This script (1) reruns the Turn 1829 panel, (2) moves its CKDpub/ML-DSA ratio onto the W1
# reference basis, (3) checks the chain step against 1,664 WU with a 1.05x margin, (4) asks Z3 for
# a block over 1.2*P or 1.2*H* using the measured chain cost, and (5) shows why the ML-DSA block
# cannot be the anchor: an honest legacy block already exceeds 1.2x of it.
# 0 wire bytes. No constant changes. Charges are block space paid to miners, not a burn. v0.9 unaffected.
import json, os, subprocess, sys, time
from fractions import Fraction as Fr
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
B = 4000000
P_MS = Fr('209.77')
HSTAR_MS = Fr('219.0685')
RHO_P = Fr(6, 5) * P_MS * 10**6 / B
RHO_H = Fr(6, 5) * HSTAR_MS * 10**6 / B
CLAIM, NMAX, STD, D, SKEL = 239, 255, 23, 1280000, 533
T_CEIL = D * RHO_P
ROWS = {'ML-DSA-44': (3256, Fr('5.6144')), 'Falcon-padded-512': (1446, Fr('25.5851')),
        'SLH-DSA-SHA2-128s': (6721, Fr('65.715'))}
ML_FAL = ['ML-DSA-44', 'Falcon-padded-512']
U_STAR, U_CHAIN = 1425, 1664
C_COVER = U_CHAIN * RHO_P
MARGIN = Fr(21, 20)
BATCH = 1024
T_ML_REF = ROWS['ML-DSA-44'][0] * ROWS['ML-DSA-44'][1]
RHO_ML_REF = Fr(6, 5) * BATCH * T_ML_REF / B
H_ML_REF = (B // ROWS['ML-DSA-44'][0]) * T_ML_REF
PUBLISHED_T1829_WU = 5782
ENV_RECEIVER_NS = Fr('78.605') * 10**6
HARNESS = ROOT / 'implementation' / 'formal' / 'release_sr1h_shared_ckd_stock_density_z3.py'
fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def live_panel():
    if os.environ.get('SITOSHI_SKIP_PANEL') == '1' or not HARNESS.exists():
        return None, 'panel skipped or harness missing'
    try:
        r = subprocess.run([sys.executable, str(HARNESS)], capture_output=True, text=True, timeout=900, cwd=str(ROOT))
    except Exception as ex:
        return None, 'harness error ' + type(ex).__name__
    s = r.stdout
    i = s.find('{"')
    if r.returncode != 0 or i < 0:
        return None, 'harness rc=%d' % r.returncode
    try:
        j, _ = json.JSONDecoder().raw_decode(s[i:])
        rows = [(int(t['shared_batch_ns']), int(t['stock_block_ns']), int(t['required_wu'])) for t in j['paired_trials']]
    except Exception as ex:
        return None, 'harness output unreadable ' + type(ex).__name__
    if j.get('harness_status') != 'PASS' or len(rows) != 8:
        return None, 'harness status %s' % j.get('harness_status')
    return {'rows': rows, 'smallest_panel_wu': int(j['smallest_panel_wu']), 'cpu': j.get('cpu')}, 'live'


# 1. Turn 1829 panel: live rerun, or the published figure as an upper bound on the ratio.
panel, source = live_panel()
trials = []
t_abs_max = None
if panel:
    for k, (sh, st, req) in enumerate(panel['rows']):
        ratio = Fr(sh, st)
        wu_ml = -((-5 * B * sh) // (6 * BATCH * st))
        need(wu_ml == req, 'trial %d: recomputed ML-anchor WU %d != harness %d' % (k + 1, wu_ml, req))
        trials.append({'trial': k + 1, 'ckd_ns_host': round(sh / BATCH, 1), 'mldsa_ns_host': round(st / BATCH, 1),
                       'ckd_over_mldsa': round(float(ratio), 4), 'wu_ml_anchor': wu_ml,
                       'wu_P_anchor_ref': ceil_fr(ratio * T_ML_REF / RHO_P)})
    ratio_max = max(Fr(sh, st) for sh, st, _ in panel['rows'])
    t_abs_max = max(Fr(sh, BATCH) for sh, _, _ in panel['rows'])
    need(max(t['wu_ml_anchor'] for t in trials) == panel['smallest_panel_wu'], 'panel minimum mismatch')
else:
    ratio_max = Fr(PUBLISHED_T1829_WU) * Fr(6, 5) * BATCH / B
    notes.append('live panel unavailable (%s); used Turn 1829 published 5,782 WU as an upper bound on CKDpub/ML-DSA' % source)
    source = 'published_T1829_upper_bound'

# 2. Move the same-host ratio onto the W1 reference basis (R9.19-b style normalization).
t_ckd_ref = ratio_max * T_ML_REF
wu_chain_ml = ceil_fr(t_ckd_ref / RHO_ML_REF)
wu_chain_P = ceil_fr(t_ckd_ref / RHO_P)
anchor_ratio = RHO_P / RHO_ML_REF
need(wu_chain_ml == ceil_fr(ratio_max * B / (Fr(6, 5) * BATCH)), 'ML-anchor transfer identity broken')
need(t_ckd_ref * MARGIN <= C_COVER, 'reference-basis CKDpub x1.05 exceeds frozen chain cover')
need(wu_chain_P <= U_CHAIN, 'P-anchored chain step exceeds U_chain')
if t_abs_max is not None:
    need(t_abs_max * MARGIN <= C_COVER, 'host-absolute CKDpub x1.05 exceeds frozen chain cover')

# 3. Anchor facts: why the all-ML-DSA block cannot be the honest-work reference.
legacy_over_hml = P_MS * 10**6 / H_ML_REF
env_over_12hml = ENV_RECEIVER_NS / (Fr(6, 5) * H_ML_REF)
d_equiv_ml = ceil_fr(D * anchor_ratio)
need(legacy_over_hml > Fr(6, 5), 'honest legacy block within 1.2x of all-ML-DSA block; anchor argument fails')


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def exceeds(c_claim, c_chain, classes, bound, max_claims=NMAX):
    s = z3.Solver()
    e, n, leg = z3.Ints('e n leg')
    rv = {k: z3.Int('r_' + k.replace('-', '_')) for k in classes}
    s.add(e >= 0, n >= e, n <= max_claims * e, leg >= 0)
    for v in rv.values():
        s.add(v >= 0)
    ch = D * e + (CLAIM + U_STAR) * n + U_CHAIN * e + leg + z3.Sum([ROWS[k][0] * rv[k] for k in classes] + [z3.IntVal(0)])
    work = (q(T_CEIL) * z3.ToReal(e) + q(c_claim) * z3.ToReal(n) + q(c_chain) * z3.ToReal(e) + q(RHO_P) * z3.ToReal(leg)
            + z3.Sum([q(ROWS[k][0] * ROWS[k][1]) * z3.ToReal(rv[k]) for k in classes] + [z3.RealVal(0)]))
    s.add(ch <= B, work > q(bound))
    res = s.check()
    out = {'result': str(res)}
    if res == z3.sat:
        m = s.model()
        out['witness'] = {'envelopes': m[e].as_long(), 'claims': m[n].as_long(), 'legacy_wu': m[leg].as_long()}
    return out


BP = B * RHO_P
BH = B * RHO_H
c_chain = t_ckd_ref * MARGIN
lemmas = {
    'M1_measured_chain_vs_1p2P_ml_falcon_legacy': exceeds(C_COVER, c_chain, ML_FAL, BP),
    'M2_measured_chain_vs_1p2Hstar_all_classes': exceeds(C_COVER, c_chain, list(ROWS), BH),
    'M3_measured_chain_std23_vs_1p2Hstar_all_classes': exceeds(C_COVER, c_chain, list(ROWS), BH, STD),
}
if t_abs_max is not None:
    lemmas['M4_host_absolute_chain_vs_1p2P'] = exceeds(C_COVER, t_abs_max * MARGIN, ML_FAL, BP)
for k, v in lemmas.items():
    need(v['result'] == 'unsat', k + ' not unsat')
lemmas['A_diag_frozen_rule_vs_1p2_all_ML_block'] = exceeds(C_COVER, c_chain, [], Fr(6, 5) * H_ML_REF)
if lemmas['A_diag_frozen_rule_vs_1p2_all_ML_block']['result'] != 'sat':
    notes.append('diagnostic: no block exceeded 1.2x the all-ML-DSA block; anchor argument weaker than expected')


def charged_tx(n, u, uenv):
    return D + SKEL + n * (CLAIM + u) + uenv


cap = {}
for n in (1, STD, NMAX):
    w = charged_tx(n, U_STAR, U_CHAIN)
    cap['n=%d' % n] = {'charged_wu_R922_frozen': w, 'proofs_per_block': B // w}
need(cap['n=23']['proofs_per_block'] == 3, '23-claim carrier no longer fits 3 per block')

f2 = lambda x: round(float(x), 2)
status = 'PASS' if not fails else 'FAIL'
res = {
    'rule': 'SIT-BIP-0501 R9.23 anchor reconciliation and R9.22 freeze (answers Turn 1829 5,782 WU vs U_chain 1,664 WU)',
    'panel_source': source,
    'panel_cpu': panel['cpu'] if panel else None,
    'trials': trials,
    'ckd_over_mldsa_max': round(float(ratio_max), 4),
    'reference_basis': {'t_mldsa_ref_us': f2(T_ML_REF / 1000), 'rho_P_ns_per_wu': round(float(RHO_P), 4),
                        'rho_ML_ns_per_wu': round(float(RHO_ML_REF), 4), 'anchor_ratio_P_over_ML': f2(anchor_ratio)},
    'chain_step': {'t_ckd_ref_us': f2(t_ckd_ref / 1000), 't_ckd_host_abs_max_us': f2(t_abs_max / 1000) if t_abs_max else None,
                   'wu_ml_anchor': wu_chain_ml, 'wu_P_anchor': wu_chain_P, 'U_chain_frozen': U_CHAIN,
                   'cover_us': f2(C_COVER / 1000), 'headroom_vs_ref_x': f2(C_COVER / t_ckd_ref)},
    'anchor_facts': {'all_ML_block_ref_ms': f2(H_ML_REF / 10**6), 'honest_legacy_over_all_ML_block': f2(legacy_over_hml),
                     'one_envelope_over_1p2_all_ML_block': f2(env_over_12hml), 'D_equivalent_at_ML_anchor_wu': d_equiv_ml,
                     'D_fits_block_at_ML_anchor': d_equiv_ml <= B},
    'lemmas': lemmas,
    'capacity': cap,
    'rule_text': {
        'R9.23-a': 'Every SIT-BIP-0501 charge (D=1,280,000, U*=1,425, U_chain=1,664) is anchored to the W1 honest-block references P and H* (rho_P = %.3f ns/WU). Class-relative densities, such as one operation priced against an all-ML-DSA block, are diagnostics and never set a consensus constant.' % float(RHO_P),
        'R9.23-b': 'Turn 1829 priced the chain step at the all-ML-DSA density (%.3f ns/WU), giving %d WU. Transferred to the P anchor by the same host CKDpub/ML-DSA ratio, the chain step needs %d WU, within U_chain=1,664 with %.2fx headroom.' % (float(RHO_ML_REF), wu_chain_ml, wu_chain_P, float(C_COVER / t_ckd_ref)),
        'R9.23-c': 'Freeze: the R9.22 formula and constants are frozen for v0.10. They change only through R9.22-c pre-activation qualification (consumer-host shards) or a Red-Team block that exceeds 1.2*P or 1.2*H* under the frozen rule.',
        'R9.23-d': '0 wire bytes; no constant changes. Charges are block space paid to miners, not a burn.'
    },
    'gates': ['T-120 / T-0501-F51 consumer-host shards (R9.22-c)', 'G4 full receiver at n=255', 'F36 independent end-to-end verifier'],
    'notes': notes,
    'scope': 'Reference basis = W1 ROWS (ML-DSA 18.28 us/check) with P=209.77 ms; the live panel ratio is same-host. Attacker-favourable block model as in R9.22 (claims at the frozen cover, envelope at the D(t) ceiling). v0.9 unaffected.',
    'fails': fails,
    'status': status,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(res, indent=1))
print('%s: R9.23 source=%s ratio=%.4f chain ref %.2f us -> %d WU (P anchor) vs %d WU (ML anchor); U_chain=%d | legacy/H_ML=%.2fx | M1 %s M2 %s M3 %s' % (
    status, source, float(ratio_max), float(t_ckd_ref) / 1000, wu_chain_P, wu_chain_ml, U_CHAIN, float(legacy_over_hml),
    lemmas['M1_measured_chain_vs_1p2P_ml_falcon_legacy']['result'], lemmas['M2_measured_chain_vs_1p2Hstar_all_classes']['result'],
    lemmas['M3_measured_chain_std23_vs_1p2Hstar_all_classes']['result']))
sys.exit(0 if status == 'PASS' else 1)

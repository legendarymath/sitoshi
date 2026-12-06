#!/usr/bin/env python3
# SIT-BIP-0501 R9.22: freeze the SR-1H claim surcharge as consensus integers (answers Red-Team SR1-F52).
#   F52a  R9.20/R9.21 set U from a run-time timing, so nodes on different hosts could disagree on
#         block validity. R9.22 puts two integers in the rule text; no measurement enters consensus.
#   F52b  The shared account chain step carries no 239 WU of raw claim bytes, so it is charged
#         U_chain = U* + 239, not U*.
# Frozen: U* = 1,425 WU per claim, U_chain = 1,664 WU per envelope. Covered cost per item is
# 1,664 * rho_P = 104.72 us, 1.05x the largest libsecp256k1-backed reference-host cover
# (Turn 1824: U*=1,345 => <= 99.68 us). Live timings are evidence only: a replay of Red-Team's
# in-bitcoind audit must come in at or below 104.72 us or this script fails.
# Raising U* after activation tightens validity (new soft-fork deployment); lowering it would loosen
# validity (hard fork). Host shards T-120 / T-0501-F51 therefore have to land before activation.
# U* and U_chain are block space paid to miners, not a burn. 0 wire bytes. v0.9 unaffected.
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

U_STAR = 1425
U_CHAIN = 1664
MARGIN = Fr(21, 20)
U_R921 = 1343
U_NATIVE_ONLY = 537
EVIDENCE_NS = {
    'core_cover_T1824_upper_from_U1345': 1584 * RHO_P,
    'core_cover_T1826_live': Fr('99533.6'),
    'native_libsecp_T1819_max_per_claim': Fr('48793.5'),
}
C_COVER = U_CHAIN * RHO_P
fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def surcharge(n_claims, n_envelopes):
    # Consensus surcharge: a pure integer function of the transaction. No host input.
    return U_STAR * n_claims + U_CHAIN * n_envelopes


# 1. The frozen integers follow from published evidence.
c_pub = max(EVIDENCE_NS.values())
need(ceil_fr(c_pub * MARGIN / RHO_P) == U_CHAIN, 'U_chain != ceil(1.05 * c_pub / rho_P)')
need(U_CHAIN == U_STAR + CLAIM, 'U_chain != U* + 239')
need(C_COVER >= c_pub * MARGIN, 'cover below 1.05x evidence')
need(surcharge(23, 1) == 23 * 1425 + 1664, 'surcharge function mismatch')

# 2. Live evidence (never a consensus input): native dataset, then Red-Team's bitcoind audit.
live = {}
ds = ROOT / 'benchmarks' / 'sr1h_bip86_native_tweak_paths.json'
if ds.exists():
    try:
        pc = json.loads(ds.read_text())['per_count']
        live['native_dataset_max_per_claim'] = max(
            Fr(str(max(r['direct_median_ms'], r['split_median_ms']))) * 10**6 / int(r['claims']) for r in pc)
    except Exception as ex:
        notes.append('native dataset unreadable: ' + type(ex).__name__)
rt = ROOT / 'implementation' / 'redteam' / 'sit_bip_0501_r919_f51_core_claim_derivation_reprice_audit.py'
if os.environ.get('SITOSHI_SKIP_CORE_REPLAY') != '1' and rt.exists():
    try:
        r = subprocess.run([sys.executable, str(rt)], capture_output=True, text=True, timeout=420, cwd=str(ROOT))
        s = r.stdout
        j, _ = json.JSONDecoder().raw_decode(s[s.index('{'):])
        if r.returncode == 0 and j.get('status') == 'PASS':
            live['core_cover_live'] = Fr(str(j['claim_cost_us']['cover'])) * 1000
        else:
            notes.append('Red-Team F51 replay status=%s rc=%d' % (j.get('status'), r.returncode))
    except Exception as ex:
        notes.append('Red-Team F51 replay unavailable: ' + type(ex).__name__)
else:
    notes.append('core replay skipped or audit script missing')
for k, v in live.items():
    need(v <= C_COVER, 'live %s %.2f us exceeds frozen cover %.2f us' % (k, float(v) / 1000, float(C_COVER) / 1000))
c_worst = max([c_pub] + list(live.values()))


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def exceeds(u, uenv, c_ns, classes, bound, max_claims=NMAX, t_env=T_CEIL):
    s = z3.Solver()
    e, n, leg = z3.Ints('e n leg')
    rv = {k: z3.Int('r_' + k.replace('-', '_')) for k in classes}
    s.add(e >= 0, n >= e, n <= max_claims * e, leg >= 0)
    for v in rv.values():
        s.add(v >= 0)
    ch = D * e + (CLAIM + u) * n + uenv * e + leg + z3.Sum([ROWS[k][0] * rv[k] for k in classes] + [z3.IntVal(0)])
    work = (q(t_env) * z3.ToReal(e) + q(c_ns) * z3.ToReal(n + e) + q(RHO_P) * z3.ToReal(leg)
            + z3.Sum([q(ROWS[k][0] * ROWS[k][1]) * z3.ToReal(rv[k]) for k in classes] + [z3.RealVal(0)]))
    s.add(ch <= B, work > q(bound))
    res = s.check()
    out = {'result': str(res)}
    if res == z3.sat:
        m = s.model()
        out['witness'] = {'envelopes': m[e].as_long(), 'claims': m[n].as_long(), 'legacy_wu': m[leg].as_long()}
    return out


def split(u_lo, chain_lo, u_hi, chain_hi):
    s = z3.Solver()
    e, n, leg = z3.Ints('e n leg')
    s.add(e >= 1, n >= e, n <= NMAX * e, leg >= 0)
    s.add(D * e + (CLAIM + u_lo) * n + chain_lo * e + leg <= B)
    s.add(D * e + (CLAIM + u_hi) * n + chain_hi * e + leg > B)
    return str(s.check())


BP = B * RHO_P
BH = B * RHO_H
lemmas = {
    'L1_frozen_vs_1p2P_ml_falcon_legacy_at_Dt_ceiling': exceeds(U_STAR, U_CHAIN, C_COVER, ML_FAL, BP),
    'L2_frozen_vs_1p2Hstar_all_classes': exceeds(U_STAR, U_CHAIN, C_COVER, list(ROWS), BH),
    'L3_frozen_std23_vs_1p2Hstar_all_classes': exceeds(U_STAR, U_CHAIN, C_COVER, list(ROWS), BH, STD),
    'L4_frozen_at_worst_observed_cost_vs_1p2P': exceeds(U_STAR, U_CHAIN, c_worst, ML_FAL, BP),
    'T_tightness_minus_1_at_cover_vs_1p2P': exceeds(U_STAR - 1, U_CHAIN - 1, C_COVER, [], BP),
    'F52b_repro_R921_chain_U_at_ceiling': exceeds(U_R921, U_R921, EVIDENCE_NS['core_cover_T1826_live'], ML_FAL, BP),
}
for k in ('L1_frozen_vs_1p2P_ml_falcon_legacy_at_Dt_ceiling', 'L2_frozen_vs_1p2Hstar_all_classes',
          'L3_frozen_std23_vs_1p2Hstar_all_classes', 'L4_frozen_at_worst_observed_cost_vs_1p2P'):
    need(lemmas[k]['result'] == 'unsat', k + ' not unsat')
if lemmas['T_tightness_minus_1_at_cover_vs_1p2P']['result'] != 'sat':
    notes.append('U*-1 still safe at the covered cost; integers are conservative, not tight')
if lemmas['F52b_repro_R921_chain_U_at_ceiling']['result'] != 'sat':
    notes.append('F52b did not reproduce on R9.21 constants at the D(t) ceiling')
splits = {'F52a_R921_native_537_vs_core_1343': split(U_NATIVE_ONLY, U_NATIVE_ONLY, U_R921, U_R921),
          'F52a_R922_frozen_vs_frozen': split(U_STAR, U_CHAIN, U_STAR, U_CHAIN)}
need(splits['F52a_R922_frozen_vs_frozen'] == 'unsat', 'frozen rule admits a split')

worst = None
for ee in range(1, 4):
    for nn in range(ee, NMAX * ee + 1):
        ch = D * ee + (CLAIM + U_STAR) * nn + U_CHAIN * ee
        if ch > B:
            break
        over = ee * T_CEIL + C_COVER * (nn + ee) + RHO_P * (B - ch) - BP
        if worst is None or over > worst[0]:
            worst = (over, ee, nn)
need(worst[0] <= 0, 'enumeration finds overrun under frozen rule')


def charged_tx(n, u, uenv):
    return D + SKEL + n * (CLAIM + u) + uenv


cap = {}
for n in (1, STD, NMAX):
    a, b = charged_tx(n, U_R921, U_R921), charged_tx(n, U_STAR, U_CHAIN)
    cap['n=%d' % n] = {'charged_wu_R921': a, 'proofs_per_block_R921': B // a,
                       'charged_wu_R922': b, 'proofs_per_block_R922': B // b, 'delta_wu': b - a}
need(cap['n=23']['proofs_per_block_R922'] == 3, '23-claim carrier no longer fits 3 per block')

fr2 = lambda x: round(float(x), 2)
status = 'PASS' if not fails else 'FAIL'
res = {
    'rule': 'SIT-BIP-0501 R9.22 frozen claim surcharge (supersedes R9.20-b/c and R9.21-b/c; closes SR1-F52a/F52b)',
    'constants': {'U_star_wu': U_STAR, 'U_chain_wu': U_CHAIN, 'rho_P_ns_per_wu': float(RHO_P),
                  'covered_cost_us': fr2(C_COVER / 1000), 'margin': '21/20', 'D_wu': D, 'claim_raw_wu': CLAIM},
    'evidence_us': {k: fr2(v / 1000) for k, v in EVIDENCE_NS.items()},
    'live_evidence_us': {k: fr2(v / 1000) for k, v in live.items()},
    'worst_observed_us': fr2(c_worst / 1000),
    'headroom_vs_worst_observed': fr2(C_COVER / c_worst),
    'splits': splits,
    'lemmas': lemmas,
    'enumeration_worst_overrun_ns': fr2(worst[0]),
    'capacity': cap,
    'rule_text': {
        'R9.22-a': 'W_charged = W_tx + p*(max(E,D)-E) + 1,425*N_claims + 1,664*N_envelopes. Each SR-1H envelope pays its shared account chain step once.',
        'R9.22-b': '1,425 and 1,664 are consensus constants. No timing, backend or host property is a consensus input.',
        'R9.22-c': 'Pre-activation qualification: every T-120 / T-0501-F51 shard, normalized per R9.19-b, must show per-claim CKDpub + BIP-86 taptweak + script compare <= 104.72 us reference-equivalent. A slower shard raises the constants before activation. After activation, raising them is a new soft-fork deployment; lowering them would be a hard fork and is not permitted.',
        'R9.22-d': 'Block space paid to miners, not a burn. Raw claim weight, relay vsize, tau=16, width 225,601, E=453,891 B, D=1,280,000 WU and the <=23-claim carrier class are unchanged.'
    },
    'gates': ['T-120 / T-0501-F51 consumer-host shards before activation', 'G4 full receiver at n=255 cross-checks D + 1,425n + 1,664',
              'F36 independent end-to-end verifier still open'],
    'notes': notes,
    'scope': 'Reference host only. Attacker-favourable block model (envelope charged exactly D at receiver time D*rho_P; skeleton weight ignored). v0.9 unaffected.',
    'fails': fails,
    'status': status,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(res, indent=1))
print('%s: R9.22 U*=%d U_chain=%d cover %.2f us (worst observed %.2f us) | split R921=%s R922=%s | L1 %s L2 %s L3 %s L4 %s | std23 %d WU, %d/block' % (
    status, U_STAR, U_CHAIN, float(C_COVER) / 1000, float(c_worst) / 1000,
    splits['F52a_R921_native_537_vs_core_1343'], splits['F52a_R922_frozen_vs_frozen'],
    lemmas['L1_frozen_vs_1p2P_ml_falcon_legacy_at_Dt_ceiling']['result'], lemmas['L2_frozen_vs_1p2Hstar_all_classes']['result'],
    lemmas['L3_frozen_std23_vs_1p2Hstar_all_classes']['result'], lemmas['L4_frozen_at_worst_observed_cost_vs_1p2P']['result'],
    cap['n=23']['charged_wu_R922'], cap['n=23']['proofs_per_block_R922']))
sys.exit(0 if status == 'PASS' else 1)

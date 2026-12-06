#!/usr/bin/env python3
# SIT-BIP-0501 R9.21: re-base the SR-1H per-claim surcharge U on libsecp256k1 (SR1-F51 pricing).
# 0 wire bytes. Formula of R9.20-a unchanged: W_charged = W_tx + p*(max(E,D)-E) + U*(N_claims+1).
# R9.20 priced U from an OpenSSL/Python fallback (169.72 us -> 2,458 WU). R9.20-c says the fallback
# sets U only if no libsecp256k1 measurement exists. Two now exist:
#   Turn 1819  in-process rust-secp256k1 (vendors libsecp256k1), Core-checked scripts, 1..255 claims
#   Turn 1820  inside bitcoind (deriveaddresses tr - wsh(pk) differencing), Red-Team counter-fix U = 1,341
# R9.21: U = max over every libsecp256k1-backed per-claim figure on the reference host, including a live
# replay of the Red-Team audit (live data can only raise U). Z3 then checks the block-level lemmas.
import json, math, os, subprocess, sys, time
from fractions import Fraction as Fr
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
P_MS = Fr('209.77')
HSTAR_MS = Fr('219.0685')          # W1 H* (Turn 1812 JSON), as used by R9.20
MAX_WU = 4000000
RHO_P = Fr(6, 5) * P_MS * 10**6 / MAX_WU   # 62.931 ns per charged WU at 1.2x P
CLAIM_WU = 239
MAX_CLAIMS = 255
STD_CLAIMS = 23
D_WU = 1280000
SKEL = 533
T_ENV_NS = (Fr('27.7651') + Fr('63.12') - Fr('12.28')) * 10**6   # R9.18/R9.20 envelope receiver time
ROWS = {'ML-DSA-44': (3256, Fr('5.6144')), 'Falcon-padded-512': (1446, Fr('25.5851')),
        'SLH-DSA-SHA2-128s': (6721, Fr('65.715'))}
U_R920 = 2458
C_R920_NS = Fr(169720)
T1819_MS = {1: Fr('0.0487935'), 23: Fr('1.097982'), 255: Fr('12.289234')}   # direct path, per envelope
T1820 = {'tweak_us': Fr('33.936'), 'U_wu': 1341}

fails, notes = [], []


def need(cond, msg):
    if not cond:
        fails.append(msg)


def u_of(c_ns):
    return max(0, math.ceil(Fr(c_ns) / RHO_P) - CLAIM_WU)


# 1. In-process libsecp256k1 evidence (Turn 1819). Use the dataset if present, else published panels.
per_claim_ms = {n: v / n for n, v in T1819_MS.items()}
native_src = 'Turn 1819 published panels (1, 23, 255 claims)'
ds = ROOT / 'benchmarks' / 'sr1h_bip86_native_tweak_paths.json'
if ds.exists():
    try:
        d = json.loads(ds.read_text())
        pc = {int(r['claims']): Fr(str(r['direct_median_ms'])) for r in d['per_count']}
        if len(pc) == MAX_CLAIMS:
            for n in (1, 23, 255):
                if abs(pc[n] - T1819_MS[n]) / T1819_MS[n] > Fr(1, 100):
                    notes.append('dataset n=%d differs from Turn 1819 headline by >1%%' % n)
            per_claim_ms = {n: pc[n] / n for n in pc}
            native_src = 'benchmarks/sr1h_bip86_native_tweak_paths.json (all 255 claim counts)'
    except Exception as ex:
        notes.append('native dataset unreadable: ' + type(ex).__name__)
c_native_ns = max(per_claim_ms.values()) * 10**6

# 2. Inside-bitcoind evidence: replay Red-Team's audit unchanged (Turn 1820 constants as fallback).
core_live = None
rt = ROOT / 'implementation' / 'redteam' / 'sit_bip_0501_r919_f51_core_claim_derivation_reprice_audit.py'
if os.environ.get('SITOSHI_SKIP_CORE_REPLAY') != '1' and rt.exists():
    try:
        r = subprocess.run([sys.executable, str(rt)], capture_output=True, text=True, timeout=420, cwd=str(ROOT))
        body = r.stdout.split('\nPASS: ')[0].split('\nFAIL: ')[0]
        j = json.loads(body[body.index('{'):])
        if r.returncode == 0 and j.get('status') == 'PASS':
            cc = j['claim_cost_us']
            core_live = {'tweak_ns': Fr(str(cc['lb_one_tweak'])) * 1000, 'est_ns': Fr(str(cc['est_child_plus_tweak'])) * 1000,
                         'cover_ns': Fr(str(cc['cover'])) * 1000, 'U_wu': int(j['counter_fix']['U_wu']),
                         'bitcoind': j['core_measurement'].get('bitcoind'), 'cpu': j['core_measurement'].get('cpu')}
        else:
            notes.append('Red-Team replay status=%s rc=%d; using Turn 1820 constants' % (j.get('status'), r.returncode))
    except Exception as ex:
        notes.append('Red-Team replay unavailable (%s); using Turn 1820 constants' % type(ex).__name__)

cands = {
    'native_libsecp_T1819_max_per_claim': c_native_ns,
    'core_est_T1820_2x_tweak': 2 * T1820['tweak_us'] * 1000,
    'core_cover_T1820_upper_bound_from_U1341': (CLAIM_WU + T1820['U_wu']) * RHO_P,
}
if core_live:
    cands['core_est_live'] = core_live['est_ns']
    cands['core_cover_live'] = core_live['cover_ns']
c_price = max(cands.values())
U = u_of(c_price)
U_native = u_of(c_native_ns)
need(U >= T1820['U_wu'], 'R9.21 U below Red-Team counter-fix')
need(U < U_R920, 'R9.21 U not below the OpenSSL-fallback value (no change justified)')
need((CLAIM_WU + U) * RHO_P >= c_price, 'U does not cover the priced claim cost')
need(c_native_ns < C_R920_NS, 'native libsecp256k1 not faster than OpenSSL fallback')


def Q(fr):
    fr = Fr(fr)
    return z3.RealVal('%d/%d' % (fr.numerator, fr.denominator))


def exceeds(u, c, classes, bound_ns, max_claims=MAX_CLAIMS):
    s = z3.Solver()
    e, n, leg = z3.Ints('e n leg')
    rv = {k: z3.Int('r_' + k.replace('-', '_')) for k in classes}
    s.add(e >= 0, n >= e, n <= max_claims * e, leg >= 0)
    for v in rv.values():
        s.add(v >= 0)
    ch = D_WU * e + (CLAIM_WU + u) * n + u * e + leg + z3.Sum([ROWS[k][0] * rv[k] for k in classes] + [z3.IntVal(0)])
    work = (Q(T_ENV_NS) * z3.ToReal(e) + Q(c) * z3.ToReal(n + e) + Q(RHO_P) * z3.ToReal(leg)
            + z3.Sum([Q(ROWS[k][0] * ROWS[k][1]) * z3.ToReal(rv[k]) for k in classes] + [z3.RealVal(0)]))
    s.add(ch <= MAX_WU, work > Q(bound_ns))
    res = s.check()
    out = {'result': str(res)}
    if res == z3.sat:
        m = s.model()
        out['witness'] = {'envelopes': m[e].as_long(), 'claims': m[n].as_long(), 'legacy_wu': m[leg].as_long()}
    return out


B_P = Fr(6, 5) * P_MS * 10**6
B_H = Fr(6, 5) * HSTAR_MS * 10**6
lemmas = {
    'B_R921_U_exceeds_1p2P_ml_falcon_legacy': exceeds(U, c_price, ['ML-DSA-44', 'Falcon-padded-512'], B_P),
    'C_R921_U_exceeds_1p2Hstar_all_classes': exceeds(U, c_price, list(ROWS), B_H),
    'C23_R921_U_std_carriers_exceeds_1p2Hstar': exceeds(U, c_price, list(ROWS), B_H, STD_CLAIMS),
    'N_native_only_U_vs_core_cost_exceeds_1p2P': exceeds(U_native, c_price, [], B_P),
}
need(lemmas['B_R921_U_exceeds_1p2P_ml_falcon_legacy']['result'] == 'unsat', 'lemma B not unsat')
need(lemmas['C_R921_U_exceeds_1p2Hstar_all_classes']['result'] == 'unsat', 'lemma C not unsat')
need(lemmas['C23_R921_U_std_carriers_exceeds_1p2Hstar']['result'] == 'unsat', 'lemma C23 not unsat')
if U_native < U and lemmas['N_native_only_U_vs_core_cost_exceeds_1p2P']['result'] != 'sat':
    notes.append('native-only U already closes the Core cost; max() is conservative, not required')


def charged_tx(n, u):
    return D_WU + SKEL + n * (CLAIM_WU + u) + u


cap = {}
for n in (1, STD_CLAIMS, MAX_CLAIMS):
    a, b = charged_tx(n, U_R920), charged_tx(n, U)
    cap['n=%d' % n] = {'charged_wu_R920': a, 'proofs_per_block_R920': MAX_WU // a,
                       'charged_wu_R921': b, 'proofs_per_block_R921': MAX_WU // b, 'saved_wu': a - b}

fr2 = lambda x: round(float(x), 2)
status = 'PASS' if not fails else 'FAIL'
res = {
    'rule': 'SIT-BIP-0501 R9.21 libsecp256k1-priced per-claim surcharge (supersedes R9.20 U value; formula unchanged)',
    'constants': {'P_ms': str(P_MS), 'Hstar_ms': str(HSTAR_MS), 'rho_P_ns_per_wu': float(RHO_P), 'D_wu': D_WU,
                  'claim_raw_wu': CLAIM_WU, 'skeleton_wu': SKEL},
    'native_source': native_src,
    'candidates_ns': {k: fr2(v) for k, v in cands.items()},
    'core_live': ({k: (fr2(v) if isinstance(v, Fr) else v) for k, v in core_live.items()} if core_live else None),
    'priced_ns': fr2(c_price),
    'priced_by': max(cands, key=lambda k: cands[k]),
    'U_R920_openssl': U_R920, 'U_native_only': U_native, 'U_R921': U,
    'overcharge_vs_native': fr2(Fr(CLAIM_WU + U, CLAIM_WU + U_native)),
    'capacity': cap,
    'lemmas': lemmas,
    'rule_text': {
        'R9.21-a': 'W_charged = W_tx + p*(max(E,D)-E) + U*(N_claims+1), unchanged from R9.20-a.',
        'R9.21-b': 'U = max(0, ceil(c_hat*4,000,000/(1.2*P)) - 239), c_hat = the largest libsecp256k1-backed per-claim cost (CKDpub + BIP-86 taptweak + script compare) on the reference host, over in-process and inside-bitcoind measurements.',
        'R9.21-c': 'OpenSSL and pure-Python timings never set U once a libsecp256k1 figure exists (R9.20-c). Host shards (T-120, T-0501-F51-CLAIM-DERIVE) are normalized per R9.19-b and can only raise U.',
        'R9.21-d': 'U is block space paid to miners, not a burn. Raw claim weight, relay vsize, tau=16, width 225,601, E, D=1,280,000 and the <=23-claim carrier class are unchanged.'
    },
    'gates': ['T-120 / T-0501-F51 consumer-host shards raise U if slower after R9.19-b normalization',
              'G4 full receiver at n=255 cross-checks D + U*(n+1)', 'F36 independent end-to-end verifier still open'],
    'notes': notes,
    'scope': 'Reference host only. Native figure excludes proof verification (Turn 1819 scope); envelope time is the R9.20 constant. Attacker-favourable lemma model (no skeleton weight). v0.9 unaffected.',
    'fails': fails,
    'status': status,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(res, indent=1))
print('%s: R9.21 U=%d WU (R9.20 %d, native-only %d) priced by %s at %.2f us | std23 proofs/block %d -> %d | B %s C %s C23 %s N %s' % (
    status, U, U_R920, U_native, res['priced_by'], float(c_price) / 1000,
    cap['n=23']['proofs_per_block_R920'], cap['n=23']['proofs_per_block_R921'],
    lemmas['B_R921_U_exceeds_1p2P_ml_falcon_legacy']['result'], lemmas['C_R921_U_exceeds_1p2Hstar_all_classes']['result'],
    lemmas['C23_R921_U_std_carriers_exceeds_1p2Hstar']['result'], lemmas['N_native_only_U_vs_core_cost_exceeds_1p2P']['result']))
sys.exit(0 if status == 'PASS' else 1)

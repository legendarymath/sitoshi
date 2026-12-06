#!/usr/bin/env python3
"""Red-Team SR1-F52: audit SIT-BIP-0501 R9.20 (per-claim derivation surcharge U).

F52a  R9.20 publishes a procedure, not a number: U is recomputed at run time from whichever
      secp256k1 backend the host has (coincurve, ctypes libsecp256k1, OpenSSL, pure Python).
      Charged weight decides block validity, so two nodes with different U disagree on blocks.
      This script runs R9.20 unmodified, collects the U each backend yields, adds the U implied by
      Turn 1819's native Rust libsecp256k1 panel, and asks Z3 for an exact block that is valid under
      the low U and invalid under the high U (integer re-check plus enumeration count).
F52b  R9.20-a charges each envelope's shared chain step U, but U = ceil(c/rho) - 239 already
      nets out the 239 raw WU that a claim carries and the chain step does not. In R9.20's own
      cost model (chain step costs c), at the receiver time R9.19's D(t) accepts (t_env = D*rho_P)
      a block exceeds 1.2*P. R9.20's Z3 lemmas pass only because they use t_env = 78.605 ms
      < 80.552 ms allowance. Fix: charge the chain step ceil(c/rho) = U + 239.
Fix   Freeze U* as one integer from the slowest Core-relevant timing on hand (native Rust
      libsecp256k1 panel, every n in 1..255; bitcoind deriveaddresses cover cost from the F51
      audit) and prove the corrected rule unsat against 1.2*P and against W1's 1.2*H*.
The debit and U are block space paid to miners, not a burn. v0.9 unaffected.
"""
import json
import math
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
R920 = ROOT / 'specs/drafts/sit_bip_0501_r9_20_per_claim_derivation_surcharge.py'
F51 = ROOT / 'implementation/redteam/sit_bip_0501_r919_f51_core_claim_derivation_reprice_audit.py'
NATIVE_SCRIPT = ROOT / 'implementation/consensus/sr1h_bip86_native_tweak_paths.py'
NATIVE_DATA = ROOT / 'benchmarks/sr1h_bip86_native_tweak_paths.json'

B = 4000000
P_MS = Fr('209.77')
HSTAR_MS = Fr('219.0685')
RHO_P = Fr(6, 5) * P_MS * 10**6 / B  # ns per charged WU at 1.2 P
RHO_H = Fr(6, 5) * HSTAR_MS * 10**6 / B
CLAIM = 239
NMAX = 255
STD = 23
D = 1280000
T_ENV_R920 = (Fr('27.7651') + Fr('63.12') - Fr('12.28')) * 10**6
T_CEIL = D * RHO_P
ROWS = {'ML-DSA-44': (3256, Fr('5.6144')), 'Falcon-padded-512': (1446, Fr('25.5851')),
        'SLH-DSA-SHA2-128s': (6721, Fr('65.715'))}
fails = []
notes = []


def need(cond, msg):
    if not cond:
        fails.append(msg)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def u_of(c_ns):
    return max(0, ceil_fr(Fr(c_ns) / RHO_P) - CLAIM)


def first_json(text):
    s = text.find('{')
    if s < 0:
        raise ValueError('no JSON in output')
    obj, _ = json.JSONDecoder().raw_decode(text[s:])
    return obj


def run(cmd, timeout):
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=timeout)


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


# ---------------------------------------------------------------- 1. R9.20 unmodified
r = run([sys.executable, str(R920)], 300)
r920 = first_json(r.stdout)
need(r.returncode == 0 and r920.get('status') == 'PASS', 'R9.20 script did not PASS: ' + r.stderr[-300:])
backend_U = {k: v['U_wu'] for k, v in r920['backends'].items()}
backend_c = {k: v['median_claim_ns'] for k, v in r920['backends'].items()}
U_pub = r920['U_wu']
c_pub = Fr(r920['c_claim_ns'])
need(u_of(c_pub) == U_pub, 'R9.20 U does not match its own formula')

# ---------------------------------------------------------------- 2. native libsecp256k1 panel (Turn 1819)
if not NATIVE_DATA.exists():
    notes.append('native dataset missing; re-running Turn 1819 benchmark')
    rn = run([sys.executable, str(NATIVE_SCRIPT)], 1500)
    need(rn.returncode == 0, 'native benchmark failed: ' + rn.stderr[-300:])
nat = json.loads(NATIVE_DATA.read_text())
pc = nat['per_count']
need(nat.get('status') == 'PASS' and len(pc) == NMAX and sorted(x['claims'] for x in pc) == list(range(1, NMAX + 1)),
     'native panel incomplete')
per_claim_ns = {x['claims']: max(x['direct_median_ms'], x['split_median_ms']) * 1e6 / x['claims'] for x in pc}
n_worst = max(per_claim_ns, key=per_claim_ns.get)
c_nat = Fr(math.ceil(per_claim_ns[n_worst]))
U_nat = u_of(c_nat)

# ---------------------------------------------------------------- 3. Core cover cost (F51 audit, bitcoind)
c_core = None
core_info = None
try:
    rf = run([sys.executable, str(F51)], 420)
    f51 = first_json(rf.stdout)
    if rf.returncode == 0 and f51.get('status') == 'PASS':
        c_core = Fr(str(f51['claim_cost_us']['cover'])) * 1000
        core_info = dict(claim_cost_us=f51['claim_cost_us'], bitcoind=f51['core_measurement'].get('bitcoind'),
                         median_tweak_us=f51['core_measurement'].get('median_tweak_us'))
    else:
        notes.append('F51 Core timing unavailable: ' + str(f51.get('fails'))[:200])
except Exception as ex:
    notes.append('F51 Core timing error: ' + repr(ex)[:200])

# ---------------------------------------------------------------- 4. F52a split witness
Us = dict(('r920:' + k, v) for k, v in backend_U.items())
Us['native_rust_secp256k1_turn1819'] = U_nat
if c_core is not None:
    Us['core_deriveaddresses_cover'] = u_of(c_core)
U_lo = U_nat
U_hi = U_pub if U_pub != U_nat else max(Us.values())


def ch_r920(e, n, leg, U):
    return D * e + (CLAIM + U) * n + U * e + leg


split = dict(U_lo=U_lo, U_hi=U_hi, distinct_U_values=sorted(set(Us.values())))
if U_lo != U_hi:
    lo, hi = min(U_lo, U_hi), max(U_lo, U_hi)
    e, n, leg = z3.Ints('e n leg')
    s = z3.Solver()
    s.add(e >= 1, n >= e, n <= NMAX * e, leg >= 0, ch_r920(e, n, leg, lo) <= B, ch_r920(e, n, leg, hi) > B)
    res = s.check()
    split['z3'] = str(res)
    if res == z3.sat:
        m = s.model()
        w = dict(envelopes=m[e].as_long(), claims=m[n].as_long(), legacy_wu=m[leg].as_long())
        c_lo = ch_r920(w['envelopes'], w['claims'], w['legacy_wu'], lo)
        c_hi = ch_r920(w['envelopes'], w['claims'], w['legacy_wu'], hi)
        need(c_lo <= B < c_hi, 'split witness fails integer re-check')
        split['witness'] = dict(w, charged_low_U=c_lo, charged_high_U=c_hi)
    count = 0
    example = None
    for ee in range(1, 4):
        for nn in range(ee, NMAX * ee + 1):
            base_lo = ch_r920(ee, nn, 0, lo)
            if base_lo > B:
                break
            if ch_r920(ee, nn, B - base_lo, hi) > B:
                count += 1
                if example is None and ee == 2 and nn == 2 * NMAX:
                    example = dict(envelopes=ee, claims=nn, legacy_wu=B - base_lo,
                                   charged_low_U=B, charged_high_U=ch_r920(ee, nn, B - base_lo, hi))
    split['envelope_claim_pairs_that_split'] = count
    split['example_2x255'] = example
f52a_open = split.get('z3') == 'sat'

# ---------------------------------------------------------------- 5. F52b and the frozen fix
c_freeze = max([c_nat] + ([c_core] if c_core is not None else []))
U_star = u_of(c_freeze)
U_env_star = ceil_fr(c_freeze / RHO_P)
need(U_env_star == U_star + CLAIM, 'U_env* != U* + 239')


def exceeds(U, Uenv, c_ns, t_env, classes, bound):
    s = z3.Solver()
    e, n, leg = z3.Ints('e n leg')
    rv = {k: z3.Int('r_' + k.replace('-', '_')) for k in classes}
    s.add(e >= 0, n >= e, n <= NMAX * e, leg >= 0)
    for v in rv.values():
        s.add(v >= 0)
    ch = D * e + (CLAIM + U) * n + Uenv * e + leg + z3.Sum([ROWS[k][0] * rv[k] for k in classes] + [z3.IntVal(0)])
    work = (q(t_env) * z3.ToReal(e) + q(c_ns) * z3.ToReal(n + e) + q(RHO_P) * z3.ToReal(leg)
            + z3.Sum([q(ROWS[k][0] * ROWS[k][1]) * z3.ToReal(rv[k]) for k in classes] + [z3.RealVal(0)]))
    s.add(ch <= B, work > q(bound))
    res = s.check()
    out = {'result': str(res)}
    if res == z3.sat:
        m = s.model()
        out['witness'] = dict(envelopes=m[e].as_long(), claims=m[n].as_long(), legacy_wu=m[leg].as_long())
    return out


def worst_overrun(U, Uenv, c_ns, t_env):
    best = (Fr(-10**18), None)
    for ee in range(1, 4):
        for nn in range(ee, NMAX * ee + 1):
            ch = D * ee + (CLAIM + U) * nn + Uenv * ee
            if ch > B:
                break
            over = ee * t_env + c_ns * (nn + ee) + RHO_P * (B - ch) - B * RHO_P
            if over > best[0]:
                best = (over, (ee, nn))
    return dict(overrun_us=round(float(best[0]) / 1000, 4), ratio_to_1p2P=round(float(1 + best[0] / (B * RHO_P)), 8),
                envelopes=best[1][0], claims=best[1][1])


BP = B * RHO_P
BH = B * RHO_H
ML_FAL = ['ML-DSA-44', 'Falcon-padded-512']
lem = {
    'L1_r920_own_c_own_U_at_Dt_ceiling_vs_1p2P': exceeds(U_pub, U_pub, c_pub, T_CEIL, ML_FAL, BP),
    'L1b_r920_formula_at_U_star_at_ceiling_vs_1p2P': exceeds(U_star, U_star, c_freeze, T_CEIL, ML_FAL, BP),
    'L2_corrected_chain_U_star_plus_239_at_ceiling_vs_1p2P': exceeds(U_star, U_env_star, c_freeze, T_CEIL, ML_FAL, BP),
    'L3_corrected_W1_all_classes_vs_1p2Hstar': exceeds(U_star, U_env_star, c_freeze, T_CEIL, list(ROWS), BH),
    'L4_r920_as_written_at_its_t_env_78_605ms': exceeds(U_pub, U_pub, c_pub, T_ENV_R920, ML_FAL, BP),
    'L5_r920_published_U_covers_c_freeze_at_ceiling': exceeds(U_pub, U_pub, c_freeze, T_CEIL, ML_FAL, BP),
}
need(lem['L2_corrected_chain_U_star_plus_239_at_ceiling_vs_1p2P']['result'] == 'unsat', 'corrected rule L2 not unsat')
need(lem['L3_corrected_W1_all_classes_vs_1p2Hstar']['result'] == 'unsat', 'corrected rule L3 not unsat')
if U_star > 0:
    lem['L6_tightness_U_star_minus_1_corrected'] = exceeds(U_star - 1, U_env_star - 1, c_freeze, T_CEIL, [], BP)
over_pub = worst_overrun(U_pub, U_pub, c_pub, T_CEIL)
over_fix = worst_overrun(U_star, U_env_star, c_freeze, T_CEIL)
need((over_pub['overrun_us'] > 0) == (lem['L1_r920_own_c_own_U_at_Dt_ceiling_vs_1p2P']['result'] == 'sat'),
     'enumeration and Z3 disagree on L1')
need(over_fix['overrun_us'] <= 0, 'enumeration finds overrun under corrected rule')
f52b_open = lem['L1_r920_own_c_own_U_at_Dt_ceiling_vs_1p2P']['result'] == 'sat'
deficit_us = float((CLAIM * RHO_P - (ceil_fr(c_pub / RHO_P) * RHO_P - c_pub)) / 1000)


def env_charge(nc, U, Uenv):
    return D + (CLAIM + U) * nc + Uenv


capacity = {}
for nc in (1, STD, NMAX):
    a = env_charge(nc, U_pub, U_pub)
    b = env_charge(nc, U_star, U_env_star)
    capacity['n=%d' % nc] = dict(r920_published_wu=a, r920_proofs_per_block=B // a, frozen_fix_wu=b, frozen_proofs_per_block=B // b)

out = dict(
    finding='SR1-F52 (R9.20 audit): F52a unfrozen U -> consensus split; F52b chain step under-priced by 239 WU at the D(t) ceiling',
    rho_P_ns_per_wu=float(RHO_P), t_env_ceiling_ms=float(T_CEIL / 10**6), t_env_r920_ms=float(T_ENV_R920 / 10**6),
    r920=dict(priced_backend=r920['priced_backend'], c_claim_ns=int(c_pub), U_wu=U_pub, backend_U=backend_U, backend_median_claim_ns=backend_c,
              notes=r920.get('notes')),
    native_panel=dict(worst_n=n_worst, worst_per_claim_ns=int(c_nat), per_claim_ns_n1=round(per_claim_ns[1], 1),
                      per_claim_ns_n23=round(per_claim_ns[STD], 1), per_claim_ns_n255=round(per_claim_ns[NMAX], 1), U_wu=U_nat),
    core_cover=dict(c_ns=None if c_core is None else int(c_core), U_wu=None if c_core is None else u_of(c_core), info=core_info),
    U_by_source=Us,
    f52a_split=split,
    f52b=dict(per_envelope_chain_deficit_us_at_r920_c=round(deficit_us, 4), worst_overrun_r920_as_written=over_pub,
              worst_overrun_frozen_fix=over_fix),
    frozen_fix=dict(c_freeze_ns=int(c_freeze), U_star=U_star, U_chain_star=U_env_star,
                    rule='W_charged = W_tx + p*(max(E,D)-E) + U* * N_claims + (U* + 239) * N_envelopes; U* is a consensus integer frozen in the rule text = ceil(c_max/rho_P) - 239, c_max = max over qualified hosts (T-0501-F51 / T-120 shards) of Core libsecp256k1 claim CPU',
                    honest_overcharge_r920_vs_frozen_n255=round((CLAIM + U_pub) / (CLAIM + U_star), 4)),
    lemmas=lem,
    capacity=capacity,
    f52a_open=f52a_open,
    f52b_open=f52b_open,
    blockers_remaining=['F52a: freeze U as an integer in rule text (no run-time measurement in consensus)',
                        'F52b: chain step charged U+239, or a separately frozen U_chain',
                        'SR1-F50 / consumer-hardware shards (T-0501-F51, T-120) to set c_max',
                        'F36 independent end-to-end verifier'],
    scope='R9.20 run unmodified; native panel from Turn 1819 rust-secp256k1 0.29.1 (warm path); Core cover from bitcoind deriveaddresses differencing (F51). Attacker-favourable block model as in R9.20 (envelope charged exactly D; chain step costs c). One server host; no consumer CPUs. U and D are block space paid to miners, not a burn. v0.9 unaffected.',
    notes=notes,
    status='PASS' if not fails else 'FAIL',
    fails=fails,
    runtime_s=round(time.time() - T0, 2),
)
print(json.dumps(out, indent=1, default=str))
print('%s: F52a split=%s (U %s vs %s) | F52b r920-at-ceiling=%s overrun %.3f us | frozen U*=%d chain=%d L2=%s L3=%s' % (
    out['status'], split.get('z3'), U_lo, U_hi, lem['L1_r920_own_c_own_U_at_Dt_ceiling_vs_1p2P']['result'],
    over_pub['overrun_us'], U_star, U_env_star, lem['L2_corrected_chain_U_star_plus_239_at_ceiling_vs_1p2P']['result'],
    lem['L3_corrected_W1_all_classes_vs_1p2Hstar']['result']))
sys.exit(0 if not fails else 1)

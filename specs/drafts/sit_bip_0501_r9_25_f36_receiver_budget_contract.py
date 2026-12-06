#!/usr/bin/env python3
# SIT-BIP-0501 R9.25: F36 receiver budget contract and t_env erratum (0 wire bytes, 0 constant changes).
# (a) Erratum: Red-Team SR1-F54 (Turn 1840) showed the historical receiver time is exactly
#     27.7651 + 63.12 - 12.28 = 78.6051 ms. R9.23/R9.24 carried the 3-decimal rounding 78.605 ms.
#     R9.25 uses the exact sum everywhere and checks that D(t) is still 1,280,000 WU.
# (b) F36 contract: the envelope ratio e_h = t_env,h / H*_h <= 0.384 (R9.24-b) is split into
#     ks_h (leaf-PRG keystream) + np_h (every other receiver step). F36 must time np_h end to end
#     in the same pinned run as H*_h. Z3 proves the split caps keep every block <= 1.2 H* on any host.
# (c) Capacity cliff: D = 1,280,000 is the last 40,000 WU grid value at which three 23-claim carriers
#     fit a block. Any F36 overrun therefore costs throughput (3 -> 2 per block). The fallback D' is
#     pre-registered here so an F36 result cannot start another re-pricing loop.
# Surcharges and D are block space paid to miners, not a burn. v0.9 unaffected.
import json, os, subprocess, sys, time
from fractions import Fraction as Fr
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
B = 4000000
D, U_STAR, U_CHAIN, CLAIM, NMAX, STD = 1280000, 1425, 1664, 239, 255, 23
GRID = 40000
E_BYTES = 453891
SIX5 = Fr(6, 5)
R_MAX = SIX5 * U_CHAIN / B
ENV_MAX = SIX5 * D / B
P_MS = Fr('209.77')
T_R916_MS = Fr('27.7651')
X_C12_MS = Fr('63.12')
X_AES_MS = Fr('12.28')
NONPRG_HIST_MS = T_R916_MS - X_AES_MS
T_ENV_EXACT_MS = T_R916_MS + X_C12_MS - X_AES_MS
T_ENV_R923_MS = Fr('78.605')
STD23_CHARGED_R922 = 1320469
STD23_OFFSET = STD23_CHARGED_R922 - D
SURCH_STD23 = U_STAR * STD + U_CHAIN
T1840 = {'median_hstar_ms': '226.76', 'median_t_env_ms': '79.74', 'stress_nonprg_ms': '20.35'}
F54 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0501_r923_f54_envelope_debit_same_run_audit.py'
EPS = Fr(1, 10000)
fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def f(x, nd=6):
    return round(float(x), nd)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def find_json(s, key):
    dec = json.JSONDecoder()
    i = 0
    while True:
        i = s.find('{', i)
        if i < 0:
            return None
        try:
            j, _ = dec.raw_decode(s[i:])
            if isinstance(j, dict) and key in j:
                return j
        except ValueError:
            pass
        i += 1


def d_grid(t_ms, h_ms):
    rho = SIX5 * Fr(h_ms) / B
    dmin = ceil_fr(Fr(t_ms) / rho)
    return max(-(-dmin // GRID) * GRID, E_BYTES), dmin


need(CLAIM + U_STAR == U_CHAIN, 'claim charge 239+U* no longer equals U_chain')
need(NONPRG_HIST_MS == Fr('15.4851'), 'non-keystream estimate is not 15.4851 ms')
need(T_ENV_EXACT_MS == Fr('78.6051'), 't_env components do not sum to 78.6051 ms')

# ---------------------------------------------------------------- (a) erratum
d_exact, dmin_exact = d_grid(T_ENV_EXACT_MS, P_MS)
d_round, dmin_round = d_grid(T_ENV_R923_MS, P_MS)
need(d_exact == D and d_round == D, 'D(t) moved off 1,280,000 under the erratum')
need(T_ENV_EXACT_MS >= T_ENV_R923_MS and T_ENV_EXACT_MS - T_ENV_R923_MS < Fr(5, 10000), 'frozen t_env not the half-unit rounding of the exact sum')
erratum = {'t_env_exact_ms': f(T_ENV_EXACT_MS, 4), 't_env_R923_ms': f(T_ENV_R923_MS, 4),
           'gap_ms': f(T_ENV_EXACT_MS - T_ENV_R923_MS, 4), 'D_min_exact_wu': dmin_exact, 'D_min_R923_wu': dmin_round,
           'D_grid_exact_wu': d_exact, 'D_grid_R923_wu': d_round}

# ---------------------------------------------------------------- (c) capacity cliff
D3_lower_bound = B // 3 - SURCH_STD23
D3_published = B // 3 - STD23_OFFSET
need(D <= D3_published <= D3_lower_bound < D + GRID, 'D is not the last grid value admitting three std23 carriers')
s = z3.Solver()
k = z3.Int('k')
s.add(k >= 1, 3 * (D + GRID * k + SURCH_STD23) <= B)
cliff_z3 = str(s.check())
need(cliff_z3 == 'unsat', 'Z3 found a raised grid D still admitting three std23 carriers')
D2_grid = ((B // 2 - STD23_OFFSET) // GRID) * GRID
cliff = {'three_per_block_requires_D_le_wu_lower_bound': D3_lower_bound,
         'three_per_block_requires_D_le_wu_published_offset': D3_published,
         'next_grid_D_wu': D + GRID, 'z3_raised_grid_three_fit': cliff_z3,
         'two_per_block_max_grid_D_wu': D2_grid,
         'std23_offset_wu': STD23_OFFSET, 'surcharge_std23_wu': SURCH_STD23,
         'assumption': 'Three-carrier bound uses only charged >= D + 1,425*23 + 1,664 (p-free). The two-carrier ceiling uses R9.22 published charged weight with a 1 WU per WU slope in D.'}


# ---------------------------------------------------------------- (b) budget panels
def budget(label, h_ms, ks_ms, np_ms):
    h_ms, ks_ms, np_ms = Fr(h_ms), Fr(ks_ms), Fr(np_ms)
    allow = ENV_MAX * h_ms - ks_ms
    dg, dmin = d_grid(ks_ms + np_ms, h_ms)
    return {'label': label, 'hstar_ms': f(h_ms, 4), 'keystream_ms': f(ks_ms, 4), 'np_input_ms': f(np_ms, 4),
            'ks_ratio': f(ks_ms / h_ms, 6), 'np_cap_ratio': f(ENV_MAX - ks_ms / h_ms, 6),
            'np_allowance_ms': f(allow, 4), 'np_allowance_over_estimate_x': f(allow / NONPRG_HIST_MS, 4),
            'np_allowance_at_2_per_block_ms': f(SIX5 * h_ms * D2_grid / B - ks_ms, 4),
            'D_required_grid_wu': dg, 'std23_per_block_at_D_required': B // (dg + STD23_OFFSET),
            'within_cap': np_ms <= allow}


panels = {'historical_reference': budget('historical R9.18/R9.20 basis (P = 209.77 ms)', P_MS, X_C12_MS, NONPRG_HIST_MS)}
need(panels['historical_reference']['within_cap'], 'historical estimate exceeds its own cap')
src = 'historical_only'
if os.environ.get('SITOSHI_SKIP_F54') != '1' and F54.exists():
    try:
        r = subprocess.run([sys.executable, str(F54)], capture_output=True, text=True, timeout=900, cwd=str(ROOT))
        j = find_json(r.stdout, 'audit')
        if r.returncode == 0 and j is not None and j.get('status') == 'PASS':
            src = 'live_F54'
            for key in ('median', 'stress'):
                p = j['panels'][key]
                h, ks, te = Fr(str(p['hstar_ms'])), Fr(str(p['x_c12_ms'])), Fr(str(p['t_env_ms']))
                d = budget('F54 ' + p['label'], h, ks, te - ks)
                d['f54_nonprg_ms_D_absorbs'] = p['nonprg_ms_D_absorbs']
                d['f54_holds'] = bool(p['holds'])
                need(abs(Fr(str(d['np_allowance_ms'])) - Fr(str(p['nonprg_ms_D_absorbs']))) <= Fr(1, 100),
                     key + ': np allowance disagrees with F54 nonprg_ms_D_absorbs')
                need(d['within_cap'] == d['f54_holds'], key + ': cap verdict disagrees with F54 Z3')
                panels['live_' + key] = d
        else:
            notes.append('F54 rc=%d status=%s; historical panel only' % (r.returncode, j.get('status') if j else None))
    except Exception as ex:
        notes.append('F54 unavailable (%s); historical panel only' % type(ex).__name__)
else:
    notes.append('F54 skipped or missing; historical panel only')
if src != 'live_F54':
    panels['published_T1840'] = {'median_hstar_ms': float(T1840['median_hstar_ms']), 'median_t_env_ms': float(T1840['median_t_env_ms']),
                                 'median_ratio': f(Fr(T1840['median_t_env_ms']) / Fr(T1840['median_hstar_ms']), 5),
                                 'stress_np_allowance_ms': float(T1840['stress_nonprg_ms'])}

# Pre-registered fallback table: np measured at m x the 15.49 ms estimate on the reference basis.
fallback = []
for m in ('1', '1.1', '1.1257', '1.25', '1.5', '2', '3', '4'):
    npm = NONPRG_HIST_MS * Fr(m)
    dg, _ = d_grid(X_C12_MS + npm, P_MS)
    fallback.append({'np_multiple_of_estimate': float(Fr(m)), 'np_ms': f(npm, 3), 'D_prime_wu': dg,
                     'std23_per_block': B // (dg + STD23_OFFSET) if dg + STD23_OFFSET <= B else 0})
need(fallback[0]['D_prime_wu'] == D and fallback[0]['std23_per_block'] == 3, 'estimate row does not reproduce D / 3 per block')
need(fallback[-1]['D_prime_wu'] > D, 'fallback table never leaves D')


# ---------------------------------------------------------------- Z3 host-free lemmas (H* cancels)
def exceeds(ks, np_, cc, ch, nmax=NMAX):
    s = z3.Solver()
    e, n, leg = z3.Ints('e n leg')
    s.add(e >= 0, n >= e, n <= nmax * e, leg >= 0)
    s.add(D * e + (CLAIM + U_STAR) * n + U_CHAIN * e + leg <= B)
    R = z3.ToReal
    work = q(ks) * R(e) + q(np_) * R(e) + q(cc) * R(n) + q(ch) * R(e) + q(SIX5 / B) * R(leg)
    s.add(work > q(SIX5))
    res = s.check()
    out = {'result': str(res)}
    if res == z3.sat:
        m = s.model()
        out['witness'] = {'envelopes': m[e].as_long(), 'claims': m[n].as_long(), 'filler_wu': m[leg].as_long()}
    return out


ks_ref = X_C12_MS / P_MS
lemmas = {}
for name, ks in (('ks0', Fr(0)), ('ks_ref', ks_ref), ('ks_all', ENV_MAX)):
    lemmas['V1_split_caps_%s' % name] = exceeds(ks, ENV_MAX - ks, R_MAX, R_MAX)
    lemmas['V1_split_caps_%s_std23' % name] = exceeds(ks, ENV_MAX - ks, R_MAX, R_MAX, STD)
for kk, v in lemmas.items():
    need(v['result'] == 'unsat', kk + ' not unsat')
tight = {'V2_np_cap_plus_1e-4': exceeds(ks_ref, ENV_MAX - ks_ref + EPS * ENV_MAX, R_MAX, R_MAX)}
need(tight['V2_np_cap_plus_1e-4']['result'] == 'sat', 'np cap not tight')

rule_text = {
    'R9.25-a': 'Erratum to R9.23/R9.24: the historical SR-1H receiver time is t_env = 27.7651 + 63.12 - 12.28 = 78.6051 ms exactly (15.4851 ms non-keystream + 63.12 ms ChaCha12 keystream). It replaces 78.605 ms as the evidence figure. D(t) stays 1,280,000 WU (D_min %d WU on the 40,000 WU grid). No constant changes.' % dmin_exact,
    'R9.25-b': 'F36 receiver budget. On host h, in one pinned run with H*_h, time ks_h = leaf-PRG keystream / H*_h and np_h = all other receiver work / H*_h: parsing the E = 453,891 B proof, Merkle openings, the tau = 16 quadratic checks over width 225,601 and Fiat-Shamir transcript hashing. Claim derivations are already priced by U*/U_chain and are excluded. Host h qualifies iff ks_h + np_h <= 0.384. On the reference basis the np allowance is %.2f ms (%.3fx the 15.49 ms estimate).' % (panels['historical_reference']['np_allowance_ms'], panels['historical_reference']['np_allowance_over_estimate_x']),
    'R9.25-c': 'Capacity cliff. Three 23-claim carriers fit a block only while D <= %d WU, so 1,280,000 is the last grid value at which they do. Any raise (>= 1,320,000) leaves two per block. F36 is therefore pass/fail at fixed D.' % D3_lower_bound,
    'R9.25-d': 'Pre-registered fallback. If an F36 host exceeds R9.25-b before activation, D is raised to D_prime = max(E, grid_ceil(4,000,000 * (ks_h + np_h) / 1.2)) using that host value, with no other rule change. On the reference basis this keeps two carriers per block for np up to %.2f ms (D_prime <= %d WU). After activation any change is a new soft fork.' % (panels['historical_reference']['np_allowance_at_2_per_block_ms'], D2_grid),
    'R9.25-e': 'SR-1H pricing stays closed per R9.24-d. The only open SR-1H gates are F36 and G4, which supply measured evidence for R9.25-b, plus consumer-host shards (T-0501-RH) reporting ks_h and np_h as same-run ratios.',
}

hist = panels['historical_reference']
verdict = ('R9.25 contract set: F36 passes iff ks_h + np_h <= 0.384 in one pinned run; reference np allowance %.2f ms (%.3fx estimate). D = 1,280,000 is at the three-carrier cliff; overrun fallback is pre-registered (source: %s).'
           % (hist['np_allowance_ms'], hist['np_allowance_over_estimate_x'], src))
status = 'PASS' if not fails else 'FAIL'
out = {
    'rule': 'SIT-BIP-0501 R9.25 F36 receiver budget contract + t_env erratum (0 bytes, 0 constant changes)',
    'erratum': erratum,
    'capacity_cliff': cliff,
    'budget_source': src,
    'budget_panels': panels,
    'fallback_table_reference_basis': fallback,
    'lemmas': lemmas,
    'tightness': tight,
    'rule_text': rule_text,
    'remaining_gates': ['F36 independent end-to-end receiver timing np_h (R9.25-b)', 'G4 same-run receiver at n=255',
                        'consumer-host shards reporting ks_h, np_h, r_h (V2 T-0501-RH)'],
    'verdict': verdict,
    'scope': 'Reference RunPod host; live panels re-run Red-Team F54 unchanged (H* via liboqs Python inflates H*, favouring D). np in live panels is still the scaled R9.16 estimate until F36 measures it. Universal lemmas are host-free. v0.9 unaffected.',
    'notes': notes,
    'fails': fails,
    'status': status,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
print('%s: R9.25 t_env %.4f ms D(t)=%d | np cap ref %.2f ms (%.3fx est) | 3/block needs D<=%d, cliff z3 %s | V1 %s | V2 %s | src=%s' % (
    status, float(T_ENV_EXACT_MS), d_exact, hist['np_allowance_ms'], hist['np_allowance_over_estimate_x'], D3_lower_bound, cliff_z3,
    'unsat' if all(v['result'] == 'unsat' for v in lemmas.values()) else 'SAT', tight['V2_np_cap_plus_1e-4']['result'], src))
sys.exit(0 if status == 'PASS' else 1)

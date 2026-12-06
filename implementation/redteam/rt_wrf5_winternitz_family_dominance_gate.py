#!/usr/bin/env python3
"""RT-WRF5: family-wide dominance gate for SIT-BIP-0414 (fixed-sum Winternitz).

RT-WRF3/RT-WRF4 priced specific profiles. This gate asks whether ANY
Winternitz-type one-time signature with 32-byte chain values can be charged
below ML-DSA-44 (3,907 WU) at the measured no-SHA-NI floor price.

Counting bound (radix-, encoding- and decoder-independent):
  * A codeword is a deficit vector x in N^L; the verifier hashes sum(x) chain
    steps. If the charged worst case is D steps, every codeword lies in
    {x in N^L : sum(x) <= D}, whose size is C(D+L, L).
  * The scheme needs >= 2^bits codewords (bits = 240 in R3: 2^120 Grover).
  * Each chain step on a 32-byte value is >= 1 SHA-256 compression; hashing
    the L endpoints (32L bytes) is >= ceil(L/2) compressions.
  * Witness is >= 32L bytes, and charge >= witness weight.
  => charge(L) >= max(32L, ceil(PC * (Dmin(L, bits) + ceil(L/2)))).
The unrank cost (PO) is deliberately omitted, so this is a true lower bound.

PC is taken from a live rerun of RT-WRF4 on the same host.
"""
import hashlib
import itertools
import json
import math
import subprocess
import sys
import time
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
WRF4 = ROOT / 'implementation' / 'redteam' / 'rt_wrf4_unrank_floor_charge_gate.py'
BENCH_T2234 = ROOT / 'benchmarks' / 'winternitz_0414_native_unrank_cost.json'

ML_WU, FA_WU, SLH_WU = 3907, 1471, 28105
ML_WITNESS_B = 1312 + 2420
FA_WITNESS_B = 897 + 666
N_B = 32
BITS_SET = (224, 240, 256)
GATED_BITS = (240, 256)
R3 = {'w': 4, 'L': 128, 'T': 241, 'declared_wu': 4864}
FAIL = []


def gate(name, ok, detail=None):
    if not ok:
        FAIL.append('%s: %s' % (name, str(detail)[:400]))
    return ok


# ---------------------------------------------------------------- 1. RT-WRF4
pr = subprocess.run([sys.executable, str(WRF4)], capture_output=True, text=True,
                    timeout=1500, cwd=str(ROOT))
out = pr.stdout
gate('wrf4_exit0', pr.returncode == 0, (pr.returncode, out[-300:], pr.stderr[-300:]))
rep = None
j = out.find('{')
if j >= 0:
    try:
        rep, _ = json.JSONDecoder().raw_decode(out[j:])
    except Exception as e:  # noqa: BLE001
        gate('wrf4_json_parse', False, repr(e))
else:
    gate('wrf4_json_present', False, out[-300:])

if rep is None or 'repaired_rule' not in rep:
    print(json.dumps({'rule': 'RT-WRF5', 'failures': FAIL, 'verdict': 'RTWRF5_GATE_FAILED'}, indent=1))
    print('FAIL: RT-WRF5 | ' + ' ; '.join(FAIL))
    sys.exit(1)

PC = float(rep['repaired_rule']['PC_wu_per_compression'])
PO = float(rep['repaired_rule']['PO_wu_per_unrank_op'])
opt_def = rep['sweeps']['deficit_ascending']['optimum']
opt_dig = rep['sweeps']['digit_ascending']['optimum']
r3c = rep['r3_check']
gate('wrf4_verdict', rep.get('verdict') == 'RTWRF4_R3_UNDERPRICED_WITH_UNRANK', rep.get('verdict'))
gate('wrf4_bits_240', rep.get('bits') == 240, rep.get('bits'))
gate('wrf4_r3_underpriced', r3c['required_wu_floor'] > R3['declared_wu'], r3c)
gate('floor_price_above_r3_assumption', PC > 16.0, PC)
for o in ('digit_ascending', 'deficit_ascending'):
    for b in rep['sweeps'][o]['best_per_w']:
        gate('swept_w%d_%s_not_below_ML' % (b['w'], o), b['charge_wu'] >= ML_WU, b['charge_wu'])

default_pc = None
try:
    default_pc = rep['profiles'][0]['modes']['default']['wu_per_comp']
except Exception:  # noqa: BLE001
    pass


# ------------------------------------------------- 2. exact counting bound
def dmin(L, bits):
    target = 1 << bits
    hi = 1
    while math.comb(hi + L, L) < target:
        hi *= 2
    lo = 0
    while lo < hi:
        mid = (lo + hi) // 2
        if math.comb(mid + L, L) >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def comps_lb(L, D):
    return D + -(-N_B * L // 64)


def charge_lb(L, bits, pc):
    D = dmin(L, bits)
    return max(N_B * L, math.ceil(pc * comps_lb(L, D))), D


# brute-force check of the count identity on small cases
brute_bad = 0
for L in (1, 2, 3, 4):
    for D in range(0, 9):
        cnt = sum(1 for x in itertools.product(range(D + 1), repeat=L) if sum(x) <= D)
        if cnt != math.comb(D + L, L):
            brute_bad += 1
gate('count_identity_bruteforce', brute_bad == 0, brute_bad)
# brute-force dmin on tiny bit targets
dmin_bad = 0
for L in (2, 3, 5):
    for bits in (3, 6, 9):
        D = 0
        while sum(1 for x in itertools.product(range(D + 1), repeat=L) if sum(x) <= D) < (1 << bits):
            D += 1
        if D != dmin(L, bits):
            dmin_bad += 1
gate('dmin_bruteforce', dmin_bad == 0, dmin_bad)

family = {}
for bits in BITS_SET:
    rows = []
    best = None
    L = 1
    while True:
        ch, D = charge_lb(L, bits, PC)
        row = {'L': L, 'Dmin': D, 'compressions_lb': comps_lb(L, D), 'witness_B_lb': N_B * L, 'charge_lb_wu': ch}
        rows.append(row)
        if best is None or ch < best['charge_lb_wu']:
            best = row
        # charge >= 32L, so once 32L exceeds the best found, no larger L can win
        if N_B * L > best['charge_lb_wu']:
            break
        L += 1
    byte_cap = [r for r in rows if r['witness_B_lb'] <= ML_WITNESS_B]
    best_bytecap = min(byte_cap, key=lambda r: r['charge_lb_wu']) if byte_cap else None
    pc_breakeven = ML_WU / best['compressions_lb']
    pc_be_all = max(ML_WU / r['compressions_lb'] for r in rows if r['witness_B_lb'] <= ML_WU)
    family[str(bits)] = {
        'min_charge_lb': best,
        'min_charge_lb_with_witness_le_ML_bytes': best_bytecap,
        'L_scanned_to': L,
        'pc_breakeven_any_L': round(pc_be_all, 4),
        'pc_breakeven_at_opt_L': round(pc_breakeven, 4),
        'beats_ML_at_floor': best['charge_lb_wu'] < ML_WU,
        'shani_host_price_would_beat_ML': (default_pc is not None and default_pc < pc_be_all),
    }

for bits in GATED_BITS:
    f = family[str(bits)]
    gate('family_lb_above_ML_%d' % bits, f['min_charge_lb']['charge_lb_wu'] > ML_WU, f['min_charge_lb'])
    gate('family_lb_above_FA_%d' % bits, f['min_charge_lb']['charge_lb_wu'] > FA_WU, f['min_charge_lb'])

lb240 = family['240']['min_charge_lb']['charge_lb_wu']
gate('lb_not_above_wrf4_deficit_optimum', lb240 <= opt_def['charge_wu'], (lb240, opt_def['charge_wu']))
gate('lb_not_above_wrf4_digit_optimum', lb240 <= opt_dig['charge_wu'], (lb240, opt_dig['charge_wu']))
r3_lb, r3_D = charge_lb(R3['L'], 240, PC)
gate('r3_lb_le_wrf4_required', r3_lb <= r3c['required_wu_floor'], (r3_lb, r3c['required_wu_floor']))
gate('r3_actual_D_ge_lb', R3['L'] * (R3['w'] - 1) - R3['T'] >= r3_D, (R3['L'] * (R3['w'] - 1) - R3['T'], r3_D))

# ------------------------------------- 3. optional T2234 cross-reference
t2234 = {'present': BENCH_T2234.exists()}
if t2234['present']:
    raw = BENCH_T2234.read_bytes()
    t2234['sha256'] = hashlib.sha256(raw).hexdigest()
    try:
        data = json.loads(raw)
        found = []

        def walk(o, path):
            if isinstance(o, dict):
                for k, v in o.items():
                    if k == 'median_paired_ratio_to_mldsa44' and 'prefix' in path:
                        found.append(float(v))
                    walk(v, path + [k])
            elif isinstance(o, list):
                for v in o:
                    walk(v, path)

        walk(data, [])
        if found:
            r = sorted(found)[len(found) // 2]
            D8, L8 = 159, 100
            t2234.update({'prefix_ratio_median': round(r, 5), 'implied_unrank_wu_default_host': round(r * ML_WU, 1),
                          'wrf4_PO_deficit_order_wu': round(PO * (D8 + L8), 1),
                          'wrf4_PO_digit_order_wu': round(PO * (L8 * 7 - D8 + L8), 1),
                          'note': 'informational only; radix-8 L=100 profile of T2223/T2234'})
    except Exception as e:  # noqa: BLE001
        t2234['parse_error'] = repr(e)[:200]

verdict = 'RTWRF5_0414_FAMILY_DOMINATED_REJECT' if not FAIL else 'RTWRF5_GATE_FAILED'
report = {
    'rule': 'RT-WRF5',
    'bound': 'charge >= max(32L, ceil(PC*(Dmin+ceil(L/2)))), Dmin = min D with C(D+L,L) >= 2^bits; unrank cost omitted',
    'floor_price_from_wrf4': {'PC_wu_per_compression': PC, 'PO_wu_per_unrank_op': PO,
                              'default_host_wu_per_comp': default_pc, 'floor_modes': rep.get('floor_modes')},
    'wrf4_rerun': {'verdict': rep.get('verdict'), 'r3_required_wu': r3c['required_wu_floor'],
                   'deficit_optimum': opt_def, 'digit_optimum_wu': opt_dig['charge_wu']},
    'family_lower_bounds': family,
    'r3_profile_lb': {'L': R3['L'], 'Dmin_240': r3_D, 'charge_lb_wu': r3_lb},
    'anchors': {'ML_WU': ML_WU, 'ML_witness_B': ML_WITNESS_B, 'FA_WU': FA_WU, 'FA_witness_B': FA_WITNESS_B, 'SLH_WU': SLH_WU},
    'non_price_blockers': ['stale-backup re-signing of a different payment opens forgeries (T2221/T2226); 0414 already required a stateless sibling leaf'],
    't2234_crossref': t2234,
    'disposition': 'SIT-BIP-0414 REJECTED: dominated by ML-DSA-44 and Falcon-512 on charged WU and witness bytes, plus the stale-restore footgun. Archive R3 as a research note; 0 consensus bytes; frozen v1.2 table unchanged.',
    'failures': FAIL,
    'verdict': verdict,
    'scope': 'Exact-integer counting bound plus a live RT-WRF4 rerun on one pinned core. 32-byte chain values and one-compression chain steps assumed; per-host PC. No Core acceptance test.',
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(report, indent=1, default=str))
if FAIL:
    print('FAIL: RT-WRF5 | ' + ' ; '.join(FAIL))
    sys.exit(1)
f240 = family['240']['min_charge_lb']
f256 = family['256']['min_charge_lb']
f224 = family['224']['min_charge_lb']
print('PASS: RT-WRF5 | %s | PC=%.3f | 240-bit lb %d WU at L=%d D=%d | 256-bit lb %d WU | 224-bit lb %d WU | ML %d | breakeven PC(240)=%.3f vs default %s | WRF4 opt %d WU' % (
    verdict, PC, f240['charge_lb_wu'], f240['L'], f240['Dmin'], f256['charge_lb_wu'], f224['charge_lb_wu'], ML_WU,
    family['240']['pc_breakeven_any_L'], default_pc, opt_def['charge_wu']))

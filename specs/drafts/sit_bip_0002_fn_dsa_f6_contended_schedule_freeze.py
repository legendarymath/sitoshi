#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5.F6 -- Falcon-512 charge and verifier-schedule freeze under self-load SMT contention.

Inputs (all archived from printed RunPod output, plus one live rerun):
  T2064 FE1-T1   arm A idle 1.32044 / 1.32564 %   arm B SHA3 sibling 1.63934 / 1.63826 %
  T2069 FN-DSA-T2 arm A 1.32113 / 1.33049 %  arm V Falcon-verify sibling 1.61537 / 1.61879 %  arm S 1.63978 %
  T2071 R6.5.F5 live FE1-T1  A 1.32964 / 1.32175 %  B 1.63728 / 1.63737 %
  Live: this file reruns Red-Team FN-DSA-T2 unchanged (arms A/V/S/A/V).

Rule F6.1 (charge, unchanged formula from F5):
  C_F = min c >= 1468 with 1.05 * d_max <= G_MIX(c) = c*alpha - 1, d_max over every archived and live delta.
  Must equal 1471 (F5). Otherwise exit 1 (reverted) -> Falcon reopens.
Rule F6.2 (verifier schedule envelope; supersedes F4's derived-delta allowance, closes FNDSA-T2-F2):
  A schedule with paired ratio r to the 1-block reference is permitted iff
        max(r, 1) * (1 + 1.05 * d_max) <= 1 + G_MIX(C_F)
  The per-item form holds in any mixed block. A speedup (r < 1) measured with idle siblings gets
  no credit, because it was not measured under SMT load.
  s_max = (1 + G_MIX) / (1 + 1.05 d_max) - 1.
Rule F6.3 (freeze, Directive 9): Falcon 1471 WU and FE-1 1641 WU (R6.10) are the charges of record.
  Permitted schedules {1-block, 8-block}. Reopen only on the listed triggers.
0 consensus bytes.
'''
import hashlib
import json
import subprocess
import sys
import time
from fractions import Fraction as F
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
T2 = 'implementation/redteam/fn_dsa_512_t2_self_load_smt_grinding_audit.py'
T1 = 'implementation/redteam/fe1_t1_smt_sibling_gate_isolation_audit.py'
F4 = 'specs/drafts/sit_bip_0002_fn_dsa_f4_verifier_schedule_envelope.py'
F5 = 'specs/drafts/sit_bip_0002_fn_dsa_f5_smt_contended_reprice.py'
R69 = 'specs/drafts/sit_bip_0304_r6_9_fe1_charge_of_record_freeze.py'

WU_MAX = 4000000
ALPHA = F(3459, 5000000)
LIM = ALPHA * WU_MAX
assert LIM == F(27672, 10)
MARGIN = F(105, 100)
ANCHOR = 1602
C_F, C_FE = 1471, 1641
C_F_F4 = 1468
F4_SMAX_CLAIM = F('0.005658711951374968')
F4_DELTA_DERIVED = (F(1468, 1446) - 1) / F(3, 2)

ARCH = {
    'T2064_A': [F('0.0132044'), F('0.0132564')],
    'T2064_B_sha3': [F('0.0163934'), F('0.0163826')],
    'T2069_A': [F('0.0132113'), F('0.0133049')],
    'T2069_V_falcon': [F('0.0161537'), F('0.0161879')],
    'T2069_S_sha3': [F('0.0163978')],
    'T2071_A': [F('0.0132964'), F('0.0132175')],
    'T2071_B_sha3': [F('0.0163728'), F('0.0163737')],
}
# Turn 2057 complete-verifier paired medians vs the 1-block reader (idle siblings).
SCHED = {1: F(1), 8: F('0.9970790279350639'), 9: F('1.0091603432916643'), 10: F('1.038887113880584')}


def log(*a):
    print('[0002-f6 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def read(p):
    f = ROOT / p
    return f.read_text(errors='replace') if f.exists() else ''


def gmix(c):
    return c * ALPHA - 1


def falcon_price(d):
    c = C_F_F4
    while MARGIN * d > gmix(c):
        c += 1
    return c


def fe_work(c_f):
    return ANCHOR * ALPHA + F(3, 2) * gmix(c_f)


def fe_price(c_f):
    c = ANCHOR
    while fe_work(c_f) > c * ALPHA:
        c += 1
    return c


def pct(x):
    return round(100 * float(x), 5)


def run_t2():
    t = time.time()
    try:
        cp = subprocess.run([sys.executable, str(ROOT / T2)], cwd=str(ROOT), capture_output=True,
                            text=True, timeout=400)
        rc, so = cp.returncode, cp.stdout or ''
    except subprocess.TimeoutExpired:
        rc, so = -9, ''
    obj = {}
    i = so.find('{')
    if i >= 0:
        try:
            obj, _ = json.JSONDecoder().raw_decode(so[i:])
        except Exception:
            obj = {}
    return rc, obj, round(time.time() - t, 2)


def sched_mult(r, d):
    return max(r, F(1)) * (1 + MARGIN * d)


def z3_checks(d_max):
    from z3 import Solver, Int, Real, ToReal, RealVal

    def Q(f):
        return RealVal(f.numerator) / RealVal(f.denominator)

    def single(c, w):
        s = Solver()
        n = Int('n')
        s.add(n >= 0, n * c <= WU_MAX, ToReal(n) * Q(w) > Q(LIM))
        return str(s.check())

    def mixed(wf, wfe):
        s = Solver()
        a, b = Int('a'), Int('b')
        wo, xo = Real('wo'), Real('xo')
        s.add(a >= 0, b >= 0, wo >= 0, xo >= 0, xo <= wo * Q(ALPHA))
        s.add(ToReal(a) * C_F + ToReal(b) * C_FE + wo <= WU_MAX)
        s.add(ToReal(a) * Q(wf) + ToReal(b) * Q(wfe) + xo > Q(LIM))
        return str(s.check())

    g = 1 + MARGIN * d_max
    return {
        'Z1_1471_8blk_dmax': single(C_F, sched_mult(SCHED[8], d_max)),
        'Z2_1471_9blk_dmax': single(C_F, sched_mult(SCHED[9], d_max)),
        'Z3_1471_10blk_nogrind': single(C_F, SCHED[10]),
        'Z4_mixed_falcon8blk_fe1641_filler': mixed(sched_mult(SCHED[8], d_max), fe_work(C_F)),
        'Z5_1470_dmax': single(1470, g),
    }


Z_EXPECT = {'Z1_1471_8blk_dmax': 'unsat', 'Z2_1471_9blk_dmax': 'sat', 'Z3_1471_10blk_nogrind': 'sat',
            'Z4_mixed_falcon8blk_fe1641_filler': 'unsat', 'Z5_1470_dmax': 'sat'}


def main():
    checks = {}
    f5src, f4src = read(F5), read(F4)
    checks['S1_f5_present_1471_1641'] = 'C_F_NEW, C_FE_NEW = 1471, 1641' in f5src
    checks['S2_f4_present_derived_delta'] = 'C_F = 1468' in f4src and 'delta_f = (F(C_F, C_F_PRE) - 1) / F(3, 2)' in f4src
    checks['S3_t2_present'] = (ROOT / T2).exists()
    checks['S4_fe_rule_gives_1641'] = fe_price(C_F) == C_FE
    arch_all = [x for v in ARCH.values() for x in v]
    d_arch = max(arch_all)
    checks['S5_arch_dmax_prices_1471'] = falcon_price(d_arch) == C_F
    checks['S6_v_arm_below_sha3_control'] = max(ARCH['T2069_V_falcon']) <= max(ARCH['T2069_S_sha3'])
    # FNDSA-T2-F2: F4's allowance came from a derived delta below every measured idle delta.
    n1468 = WU_MAX // C_F_F4
    s_f4_measured = LIM / (n1468 * (1 + MARGIN * max(ARCH['T2064_A'] + ARCH['T2069_A'] + ARCH['T2071_A']))) - 1
    checks['S7_f4_delta_below_measured_idle'] = F4_DELTA_DERIVED < min(ARCH['T2064_A'] + ARCH['T2069_A'] + ARCH['T2071_A'])
    checks['S8_f4_smax_overstated'] = F4_SMAX_CLAIM > s_f4_measured
    log('static', checks, '| d_arch %.5f%% | F4 claim %.4f%% vs idle-measured %.4f%%' % (
        pct(d_arch), pct(F4_SMAX_CLAIM), pct(s_f4_measured)))

    rc, t2, dt = run_t2()
    runs = t2.get('h3_runs') or []
    live = {}
    rcs_ok = len(runs) >= 5
    for r in runs:
        b = r.get('binding_delta')
        if r.get('rc') != 0 or b is None:
            rcs_ok = False
            continue
        live.setdefault(r.get('arm'), []).append(F(repr(b)))
    log('FN-DSA-T2 rc %d %.1fs | verdict %s | live %s' % (
        rc, dt, t2.get('verdict'), {k: [pct(x) for x in v] for k, v in live.items()}))
    checks['L1_t2_rc0'] = rc == 0
    checks['L2_t2_five_runs_all_ok'] = rcs_ok
    checks['L3_live_v_arm_present'] = len(live.get('V', [])) >= 2
    live_all = [x for v in live.values() for x in v]
    d_max = max(arch_all + live_all) if live_all else d_arch
    ceiling = gmix(C_F) / MARGIN
    checks['L4_every_delta_priced_at_1471'] = falcon_price(d_max) == C_F
    checks['L5_fe1641_covers_dmax'] = (fe_work(C_F) <= C_FE * ALPHA and
                                       ANCHOR * ALPHA + F(3, 2) * MARGIN * d_max <= C_FE * ALPHA)

    gplus = 1 + gmix(C_F)
    s_max = gplus / (1 + MARGIN * d_max) - 1
    n_max = WU_MAX // C_F
    rows = {}
    for k, r in SCHED.items():
        m = sched_mult(r, d_max)
        rows[str(k)] = {'ratio': float(r), 'credited_ratio': float(max(r, F(1))),
                        'mult': float(m), 'falcon_only_work': float(n_max * m),
                        'permitted': m <= gplus}
    checks['E1_1blk_permitted'] = rows['1']['permitted']
    checks['E2_8blk_permitted'] = rows['8']['permitted']
    checks['E3_9blk_forbidden'] = not rows['9']['permitted']
    checks['E4_10blk_forbidden'] = not rows['10']['permitted']
    checks['E5_smax_positive_below_f4'] = F(0) < s_max < F4_SMAX_CLAIM

    z = z3_checks(d_max)
    checks['Z_as_expected'] = z == Z_EXPECT

    fails = [k for k, v in checks.items() if not v]
    verdict = 'R65F6_FALCON_1471_FE1_1641_FROZEN_SCHEDULES_1_AND_8' if not fails else 'R65F6_HOLD_FALCON_REOPENS'
    out = {
        'rule': 'SIT-BIP-0002 R6.5.F6 (0 consensus bytes)',
        'archived_pct': {k: [pct(x) for x in v] for k, v in ARCH.items()},
        'live_t2': {'rc': rc, 'runtime_s': dt, 'verdict': t2.get('verdict'),
                    'arms_pct': {k: [pct(x) for x in v] for k, v in live.items()}},
        'd_max_pct': pct(d_max), 'margined_pct': pct(MARGIN * d_max),
        'live_ceiling_pct': pct(ceiling), 'headroom_pp': pct(ceiling - d_max),
        'gmix_1471_pct': pct(gmix(C_F)), 'gmix_1470_pct': pct(gmix(1470)),
        'falcon': {'charge': C_F, 'n_max': n_max, 'lim': float(LIM)},
        'fe1': {'charge': C_FE, 'work_fu': float(fe_work(C_F)), 'charge_fu': float(C_FE * ALPHA)},
        's_max_pct': round(100 * float(s_max), 5),
        'f4_superseded': {'claimed_s_max_pct': pct(F4_SMAX_CLAIM), 'derived_delta_pct': pct(F4_DELTA_DERIVED),
                          'idle_measured_s_max_at_1468_pct': pct(s_f4_measured)},
        'schedules': rows,
        'permitted': ['1-block continuation (reference)', '8-block initial read + continuation (no speedup credit)'],
        'forbidden': ['9-block initial read', '10-block initial read', 'any schedule with paired ratio > 1 + s_max'],
        'z3': z, 'checks': checks, 'fails': fails, 'verdict': verdict,
        'freeze': 'Falcon 1471 WU, FE-1 1641 WU charges of record; Directive 9 freeze for v1.2',
        'reopen_triggers': ['any H3 binding delta (idle, SHA3- or Falcon-loaded sibling) > %.5f%%' % pct(ceiling),
                            'T-118 x86 microarchitecture shard with 1.05*delta > G_MIX(1471)',
                            'T-047 ARM64/RISC-V grind gain > G_MIX(1471)',
                            'new verifier schedule with SMT-loaded paired ratio > 1 + s_max'],
        'scope': ['x86-64 pod only; T-118/T-047 cover other microarchitectures',
                  'FN-DSA-T2 hardcodes C_FALCON 1468, so its verdict string is informational; pricing is recomputed here',
                  'Z4 assumes ML-DSA/SLH-DSA/filler keep work <= charge*alpha (prior adoption)',
                  'FE1-G2 not rerun at 1641 here'],
        'sources_sha256': {p: sha(p) for p in (T2, T1, F4, F5, R69)},
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    print('%s: R6.5.F6 | %s | d_max %.5f%% x1.05 %.5f%% <= G_MIX(1471) %.5f%% | s_max %.4f%% (F4 %.4f%%) | '
          '8blk %.1f 9blk %.1f 10blk %.1f vs LIM %.1f | z3 %s | failed %s | %.1f s' % (
              'PASS' if not fails else 'FAIL', verdict, pct(d_max), pct(MARGIN * d_max), pct(gmix(C_F)),
              100 * float(s_max), pct(F4_SMAX_CLAIM), rows['8']['falcon_only_work'], rows['9']['falcon_only_work'],
              n_max * float(SCHED[10]), float(LIM), z, fails, out['runtime_s']))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

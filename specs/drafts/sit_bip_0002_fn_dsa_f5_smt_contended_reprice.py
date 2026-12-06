#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5.F5 + SIT-BIP-0304 R6.10: price Falcon and FE-1 on the SMT-contended grinding delta.

Red-Team FE1-T1 (T2064) reran H3 unchanged with SMT siblings idle (arm A) and running a SHA3 loop (arm B).
Binding delta: A 1.32044 / 1.32564 %, B 1.63934 / 1.63826 %. Arm B exceeds G_MIX(1468) = 1.55624 %.
Bitcoin Core's script-check threads default to every logical CPU, so a block of ground Falcon checks
loads both hyperthreads of each core with Keccak. Arm B is the adversarial case a node actually faces.

Rule F5 (Falcon, SIT-BIP-0002 R6.5):
  C_F = min c >= 1468 such that 1.05 * d_max <= c * alpha - 1,
  d_max = max H3 binding delta over idle and SMT-contended arms (archived T2064 plus the live rerun).
  The per-item linear form (work <= charge * alpha) holds in any mixed block.
  1.05 is SR-1 R105's r_max margin. Archived: 1.05 * 1.63934 % = 1.72131 %;
  G_MIX(1470) = 1.6946 % fails, G_MIX(1471) = 1.76378 % passes.
Rule R6.10 (FE-1, SIT-BIP-0304), unchanged formula with the new G_MIX:
  C_FE = 1602 + ceil(1.5 * G_MIX / alpha), G_MIX = C_F * alpha - 1  ->  1602 + ceil(132283.5/3459) = 1641.
Live gate: reruns Red-Team FE1-T1 unchanged. Every live binding delta must be covered at 1471,
otherwise the file exits 1 and is reverted. F4's permitted read schedules (1 and 8 block) are not widened.
0 new consensus bytes; two charge constants change.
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
T1 = 'implementation/redteam/fe1_t1_smt_sibling_gate_isolation_audit.py'
H3 = 'implementation/redteam/fn_dsa_512_h3_consistent_keccak_vartime_model_audit.py'
R69 = 'specs/drafts/sit_bip_0304_r6_9_fe1_charge_of_record_freeze.py'
F4 = 'specs/drafts/sit_bip_0002_fn_dsa_f4_verifier_schedule_envelope.py'
WU_MAX = 4000000
LIM = F(27672, 10)
ALPHA = F(3459, 5000000)
assert ALPHA * WU_MAX == LIM
C_F_OLD, C_FE_OLD, ANCHOR = 1468, 1636, 1602
C_F_NEW, C_FE_NEW = 1471, 1641
MARGIN = F(105, 100)
ARCH = {'A': [F('0.0132044'), F('0.0132564')], 'B': [F('0.0163934'), F('0.0163826')]}


def log(*a):
    print('[0002-f5 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def read(p):
    f = ROOT / p
    return f.read_text(errors='replace') if f.exists() else ''


def gmix(c):
    return c * ALPHA - 1


def falcon_price(d):
    c = C_F_OLD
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


def run_t1():
    t = time.time()
    try:
        cp = subprocess.run([sys.executable, str(ROOT / T1)], cwd=str(ROOT), capture_output=True,
                            text=True, timeout=300)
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


def z3_checks(d_live_max):
    from z3 import Solver, Int, Real, ToReal, RealVal

    def Q(f):
        return RealVal(f.numerator) / RealVal(f.denominator)

    def single(c, w):
        s = Solver()
        n = Int('n')
        s.add(n >= 0, n * c <= WU_MAX, ToReal(n) * Q(w) > Q(LIM))
        return str(s.check())

    def mixed(cf, wf, cfe, wfe):
        s = Solver()
        a, b = Int('a'), Int('b')
        wo, xo = Real('wo'), Real('xo')
        s.add(a >= 0, b >= 0, wo >= 0, xo >= 0, xo <= wo * Q(ALPHA))
        s.add(ToReal(a) * cf + ToReal(b) * cfe + wo <= WU_MAX)
        s.add(ToReal(a) * Q(wf) + ToReal(b) * Q(wfe) + xo > Q(LIM))
        return str(s.check())

    d_arch = max(ARCH['B'])
    wf_live = 1 + MARGIN * d_live_max
    wf_arch = 1 + MARGIN * d_arch
    wfe = fe_work(C_F_NEW)
    return {
        'Z1_falcon_1471_live_dmax': single(C_F_NEW, wf_live),
        'Z2_falcon_1470_archived_dmax': single(1470, wf_arch),
        'Z3_fe1_1641_new_gmix': single(C_FE_NEW, wfe),
        'Z4_fe1_1640_new_gmix': single(C_FE_NEW - 1, wfe),
        'Z5_fe1_1636_new_gmix': single(C_FE_OLD, wfe),
        'Z6_mixed_1471_1641_other_priced': mixed(C_F_NEW, wf_live, C_FE_NEW, wfe),
    }


Z_EXPECT = {'Z1_falcon_1471_live_dmax': 'unsat', 'Z2_falcon_1470_archived_dmax': 'sat',
            'Z3_fe1_1641_new_gmix': 'unsat', 'Z4_fe1_1640_new_gmix': 'sat',
            'Z5_fe1_1636_new_gmix': 'sat', 'Z6_mixed_1471_1641_other_priced': 'unsat'}


def main():
    checks = {}
    out = {'rule': 'SIT-BIP-0002 R6.5.F5 + SIT-BIP-0304 R6.10',
           'sources_sha256': {p: sha(p) for p in (T1, H3, R69, F4)}}
    t1src = read(T1)
    d_arch = max(ARCH['B'])
    checks['S1_t1_present_pins_1468_gmix'] = ('C_FALCON = 1468' in t1src and 'G_MIX = C_FALCON * ALPHA - 1' in t1src)
    checks['S2_r69_present_1636'] = '1636' in read(R69)
    checks['S3_gmix_1468_matches_t1'] = gmix(1468) == F(77812, 5000000)
    checks['S4_fe_rule_reproduces_1636'] = fe_price(C_F_OLD) == C_FE_OLD
    checks['S5_archived_dmax_prices_1471'] = falcon_price(d_arch) == C_F_NEW
    checks['S6_1470_fails_archived'] = MARGIN * d_arch > gmix(1470)
    checks['S7_fe_rule_gives_1641'] = fe_price(C_F_NEW) == C_FE_NEW
    checks['S8_archived_b_breaks_old_gmix'] = d_arch > gmix(C_F_OLD)
    log('static', checks, '| G_MIX 1468 %.5f%% 1470 %.5f%% 1471 %.5f%% | 1.05*d_arch %.5f%%' % (
        pct(gmix(1468)), pct(gmix(1470)), pct(gmix(1471)), pct(MARGIN * d_arch)))

    rc, t1, dt = run_t1()
    runs = t1.get('h3_runs') or []
    live = {'A': [], 'B': []}
    rcs_ok = True
    for r in runs:
        b = r.get('binding_delta')
        if r.get('rc') != 0 or b is None:
            rcs_ok = False
            continue
        live.setdefault(r.get('arm'), []).append(F(repr(b)))
    log('FE1-T1 rc %d %.1fs | verdict %s | live A %s B %s' % (
        rc, dt, t1.get('verdict'), [pct(x) for x in live['A']], [pct(x) for x in live['B']]))
    checks['L1_t1_four_h3_runs'] = len(runs) == 4
    checks['L2_all_live_runs_rc0'] = rcs_ok and len(runs) == 4
    checks['L3_live_contended_arm_present'] = len(live['B']) >= 2
    all_d = ARCH['A'] + ARCH['B'] + live['A'] + live['B']
    d_max = max(all_d)
    c_live = falcon_price(d_max)
    checks['L4_live_dmax_covered_at_1471'] = c_live <= C_F_NEW
    checks['L5_fe1_covers_live_falcon_grind'] = fe_work(C_F_NEW) <= C_FE_NEW * ALPHA and \
        ANCHOR * ALPHA + F(3, 2) * MARGIN * d_max <= C_FE_NEW * ALPHA
    shift = None
    if live['A'] and live['B']:
        shift = pct(sum(live['B']) / len(live['B']) - sum(live['A']) / len(live['A']))

    z = z3_checks(d_max)
    checks['Z_as_expected'] = z == Z_EXPECT

    fails = [k for k, v in checks.items() if not v]
    verdict = 'R65F5_FALCON_1471_R610_FE1_1641_SMT_CONTENDED_PRICE' if not fails else 'R65F5_HOLD'
    out.update({
        'archived_t2064_pct': {k: [pct(x) for x in v] for k, v in ARCH.items()},
        'live_t1': {'rc': rc, 'runtime_s': dt, 'verdict': t1.get('verdict'),
                    'topology': t1.get('topology'), 'A_pct': [pct(x) for x in live['A']],
                    'B_pct': [pct(x) for x in live['B']], 'contention_shift_pp': shift},
        'd_max_pct': pct(d_max), 'margined_pct': pct(MARGIN * d_max), 'falcon_price_live': c_live,
        'gmix_pct': {'1468': pct(gmix(1468)), '1470': pct(gmix(1470)), '1471': pct(gmix(1471))},
        'falcon': {'old': C_F_OLD, 'new': C_F_NEW, 'n_max_block': WU_MAX // C_F_NEW,
                   'floor_slack_pct': pct(LIM / (WU_MAX // C_F_NEW) - 1)},
        'fe1': {'old': C_FE_OLD, 'new': C_FE_NEW, 'anchor': ANCHOR,
                'work_fu': float(fe_work(C_F_NEW)), 'charge_fu': float(C_FE_NEW * ALPHA),
                'charge_fu_1640': float((C_FE_NEW - 1) * ALPHA)},
        'z3': z, 'checks': checks, 'fails': fails, 'verdict': verdict,
        'reopen_triggers': ['any H3 binding delta (idle or SMT-loaded) with 1.05x > G_MIX(1471) = 1.76378%',
                            'port s > 51,092 ps', 'x86 U > 145,706 ps',
                            'T-047 ARM64/RISC-V grind gain > G_MIX(1471)'],
        'scope': ['x86-64 pod; SMT load is a SHA3 busy loop on siblings (FE1-T1 arm B)',
                  'mixed-block Z6 assumes ML-DSA/SLH-DSA/filler keep work <= charge*alpha from prior adoption',
                  'F4 schedule list (1 and 8 block) kept; not widened by the extra slack',
                  'FE1-G2 not rerun at 1641; FE1-T1 still hardcodes C_FALCON 1468'],
        'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(out, indent=1, default=str))
    print('%s: R6.5.F5 | %s | d_max %.5f%% x1.05 %.5f%% | Falcon %d->%d (G_MIX %.5f%%) | FE-1 %d->%d | live price %d | z3 %s | failed %s | %.1f s' % (
        'PASS' if not fails else 'FAIL', verdict, pct(d_max), pct(MARGIN * d_max), C_F_OLD, C_F_NEW,
        pct(gmix(C_F_NEW)), C_FE_OLD, C_FE_NEW, c_live, z, fails, out['runtime_s']))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

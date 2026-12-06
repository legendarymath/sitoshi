#!/usr/bin/env python3
'''SIT-BIP-0002 R6.24: native anchor-B check of the frozen table, and v0.8 freeze of SIT-BIP-0002 pricing.

Context. R6.23 (Turn 1350) made H a single CPU anchor: a block may cost at most 1.2 x T_B,
T_B = time to verify 496 honest first-use SLH-DSA-SHA2-128s spends. Its evidence was Python/liboqs.
Red-Team R621-F1b (Turn 1347) built a native dlopen harness and measured p90 ratios to ML-DSA-44 of
2.348 (Falcon-padded-512) and 27.391 (SLH-DSA-128s), and found the frozen rows violate anchor A
(1,024 ML-DSA checks). R6.23 retires anchor A. F1b's own numbers imply Falcon-padded/SLH = 0.0857,
i.e. a C23 floor near 721 WU against the frozen 1,446 WU.

Test. Reuse the unmodified F1b C harness (build, fixtures, preload, runner) but pass SLH-DSA-128s as
the baseline algorithm, so every sample is a native, interleaved, distinct-key ratio
rho = t(candidate) / t(SLH). Admissibility uses rho_max over all samples; Z3 checks every frozen-table
mixture on the odd samples; each frozen row's headroom boundary is confirmed at 0.99x / 1.01x.

Rule (R6.24, zero consensus bytes changed):
  R6.24.1 R6.23.1-R6.23.3 stand. rho in R6.23.2 is measured natively against SLH-DSA-128s
          (rho_max over interleaved distinct-key samples), never through a third scheme.
  R6.24.2 Freeze. SIT-BIP-0002 v0.8 pricing = R6.20 wire + frozen 3,256 / 1,446 / 6,721 WU
          + R6.23 anchor. No further floor revisions in v0.8 (directive 9: R6.21-R6.24 = 4 turns).
  R6.24.3 Deferred to v0.9: R6.22 lower floors (await T-R623-XARCH ARM64 / Apple / RISC-V rho),
          new MAYO / SQIsign rows (reported here as C23 candidates only), anchor C (libsecp256k1).
'''
import hashlib
import importlib.util
import json
import math
import os
import statistics
import sys
import tempfile
import warnings
from fractions import Fraction

warnings.filterwarnings('ignore')
import oqs  # noqa: E402
import z3  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
F1B = os.path.join(REPO, 'implementation', 'redteam', 'sit_bip_0002_r621_f1b_native_rotating_repair_audit.py')

BLOCK_WU = 4_000_000
H_SLH = 496
H_ML = 1024
MU = Fraction(1, 4)
BUDGET = Fraction(6, 5) * H_SLH
SAMPLES = 31
SCALE = 10 ** 6
SLH = 'SLH-DSA-SHA2-128s'
ML = 'ML-DSA-44'
SLH_NAMES = ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']
SLH_FIX, SLH_REPS = 12, 2
FROZEN = {ML: 3256, 'Falcon-512': 1446, 'Falcon-padded-512': 1446, SLH: 6721}
CANDS = [
    (ML, ['ML-DSA-44'], 256, 2),
    ('Falcon-512', ['Falcon-512'], 256, 1),
    ('Falcon-padded-512', ['Falcon-padded-512'], 256, 1),
    ('MAYO-1', ['MAYO-1', 'MAYO_1'], 64, 4),
    ('MAYO-2', ['MAYO-2', 'MAYO_2'], 64, 4),
    ('SQIsign-p324-3', ['SQIsign-p324-3'], 8, 1),
]
REQUIRED = (ML, 'Falcon-512', 'Falcon-padded-512')
# Turn 1347 (R621-F1b) native p90 ratios to ML-DSA-44, as published.
F1B_P90_VS_ML = {'Falcon-padded-512': Fraction('2.348071'), 'Falcon-512': Fraction('2.357129'),
                 SLH: Fraction('27.390973')}


def load_f1b():
    spec = importlib.util.spec_from_file_location('r621_f1b_harness', F1B)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def pick(enabled, names):
    low = {m.lower(): m for m in enabled}
    for n in names:
        if n.lower() in low:
            return low[n.lower()]
    return None


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def c23(rho, margin=MU):
    return math.ceil(Fraction(BLOCK_WU) * rho * (1 + margin) / BUDGET)


def q(xs, p):
    s = sorted(xs)
    return s[max(0, math.ceil(p * len(s)) - 1)]


def mix_check(charges, ns, rhs):
    # Violation: a mixture fits 4,000,000 WU yet 5*sum(n*t) > rhs, rhs = 6*H*t_anchor.
    s = z3.Solver()
    keys = sorted(charges)
    n = {k: z3.Int('n%d' % i) for i, k in enumerate(keys)}
    for v in n.values():
        s.add(v >= 0)
    s.add(z3.Sum([n[k] * int(charges[k]) for k in keys]) <= BLOCK_WU)
    s.add(5 * z3.Sum([n[k] * int(ns[k]) for k in keys]) > int(rhs))
    return str(s.check())


def valid(out):
    return (out is not None and out['pre'] is not None and out['pre'][0] == 0
            and out['pre'][1] == out['pre'][2] and out['timed_bad'] == 0 and len(out['samples']) == SAMPLES)


def main():
    assert c23(Fraction(1), Fraction(0)) == FROZEN[SLH] == 6721
    assert BUDGET == Fraction(2976, 5)
    f1b = load_f1b()
    tmp = tempfile.mkdtemp(prefix='r624_')
    binp = f1b.build(tmp)
    oqs_lib = f1b.liboqs_path()
    preload = f1b.preload_list()
    env = dict(os.environ, R621_PRELOAD=':'.join(preload))
    enabled = list(oqs.get_enabled_sig_mechanisms())
    slh = pick(enabled, SLH_NAMES)
    assert slh, 'SLH-DSA-SHA2-128s not enabled'
    names, files, fx, reps = {SLH: slh}, {SLH: os.path.join(tmp, 'SLH.bin')}, {}, {}
    fx[SLH] = f1b.make_fixtures(slh, SLH_FIX, files[SLH])
    for lab, cand, nfix, r in CANDS:
        m = pick(enabled, cand)
        if m is None:
            continue
        names[lab], reps[lab] = m, r
        files[lab] = os.path.join(tmp, lab + '.bin')
        fx[lab] = f1b.make_fixtures(m, nfix, files[lab])
    miss = [l for l in REQUIRED if l not in names]
    assert not miss, miss
    cpus = sorted(os.sched_getaffinity(0))
    cpu = cpus[len(cpus) // 2]
    os.sched_setaffinity(0, {cpu})

    samples, skipped = {}, []
    for lab, _, _, _ in CANDS:
        if lab not in names:
            skipped.append({'label': lab, 'why': 'not enabled in liboqs'})
            continue
        args = ['oqs', oqs_lib, slh, files[SLH], names[lab], files[lab],
                str(SAMPLES), str(SLH_REPS), str(reps[lab])]
        out, rc, err = f1b.run(binp, args, env)
        if out is not None and out['pre'] is not None and (out['pre'][0] != 0 or out['pre'][1] != out['pre'][2]):
            raise RuntimeError('fixture integrity failure for %s: %r' % (lab, out['pre']))
        if not valid(out):
            if lab in REQUIRED:
                raise RuntimeError('required native run failed %s rc=%s err=%s' % (lab, rc, err))
            skipped.append({'label': lab, 'why': 'rc=%s %s' % (rc, (err or '')[-160:])})
            continue
        samples[lab] = out['samples']

    rho, ns_int, slh_ns = {}, {}, []
    for lab, ss in samples.items():
        r = [Fraction(tc) / Fraction(ta) for ta, tc in ss]
        rho[lab] = r
        ns_int[lab] = [math.ceil(x * SCALE) for x in r]
        slh_ns += [ta for ta, _ in ss]
    t_slh = statistics.median(slh_ns)
    T_B_ns = H_SLH * t_slh
    odd = range(1, SAMPLES, 2)
    sig_wu = {lab: cs(fx[lab]['sig_min']) + fx[lab]['sig_min'] for lab in fx}
    assert sig_wu[SLH] == 7859, sig_wu[SLH]

    slh_charge = max(sig_wu[SLH], FROZEN[SLH])
    rows, admissible = {}, {}
    pc_fz, pc_all = {SLH: slh_charge}, {SLH: slh_charge}
    for lab, r in rho.items():
        rmax = max(r)
        floor = c23(rmax)
        if lab in FROZEN:
            admissible[lab] = FROZEN[lab] >= floor
            pc_fz[lab] = max(sig_wu[lab], FROZEN[lab])
            pc_all[lab] = pc_fz[lab]
        else:
            pc_all[lab] = max(sig_wu[lab], floor)
        rows[lab] = {'mechanism': names[lab], 'fixtures': fx[lab],
                     'rho_p50': round(float(q(r, 0.5)), 5), 'rho_p90': round(float(q(r, 0.9)), 5),
                     'rho_max': round(float(rmax), 5), 'c23_wu': floor,
                     'c23_no_margin_wu': c23(rmax, Fraction(0)), 'frozen_wu': FROZEN.get(lab),
                     'attacker_charge_wu': pc_all[lab],
                     'median_ns_per_check': round(statistics.median([tc for _, tc in samples[lab]]), 1),
                     'slh_median_ns_per_check_same_run': round(statistics.median([ta for ta, _ in samples[lab]]), 1)}
    assert all(admissible.values()), (admissible, rows)

    headroom, worst = {}, {}
    for lab in pc_fz:
        if lab == SLH:
            continue
        n = BLOCK_WU // pc_fz[lab]
        cand = [(Fraction(6 * H_SLH * SCALE, 5 * n * ns_int[lab][i]), i) for i in odd]
        headroom[lab], worst[lab] = min(cand)
        assert headroom[lab] > 1 + MU, (lab, float(headroom[lab]))

    z_fz, z_all, z_a = {}, {}, {}
    for i in odd:
        ns = {lab: ns_int[lab][i] for lab in ns_int}
        ns[SLH] = SCALE
        key = 's%02d' % i
        z_fz[key] = mix_check(pc_fz, {k: ns[k] for k in pc_fz}, 6 * H_SLH * SCALE)
        z_all[key] = mix_check(pc_all, {k: ns[k] for k in pc_all}, 6 * H_SLH * SCALE)
        z_a[key] = mix_check(pc_fz, {k: ns[k] for k in pc_fz}, 6 * H_ML * ns[ML])
    assert all(v == 'unsat' for v in z_fz.values()), z_fz
    assert all(v == 'unsat' for v in z_all.values()), z_all

    boundary = {}
    for lab, h in headroom.items():
        i = worst[lab]
        base = {k: (SCALE if k == SLH else ns_int[k][i]) * 1000 for k in pc_fz}
        res = {}
        for f in (Fraction(99, 100), Fraction(101, 100)):
            ns2 = dict(base)
            ns2[lab] = int(Fraction(base[lab]) * h * f)
            res[str(float(f))] = mix_check(pc_fz, ns2, 6 * H_SLH * SCALE * 1000)
        assert res['0.99'] == 'unsat' and res['1.01'] == 'sat', (lab, res)
        boundary[lab] = res

    xcheck = {}
    for lab in ('Falcon-padded-512', 'Falcon-512'):
        v = F1B_P90_VS_ML[lab] / F1B_P90_VS_ML[SLH]
        xcheck[lab] = {'t1347_implied_rho_p90': round(float(v), 5), 't1347_implied_c23_wu': c23(v),
                       't1347_implied_headroom': round(float(BUDGET / ((BLOCK_WU // FROZEN[lab]) * v)), 3),
                       'r624_native_rho_p90': rows[lab]['rho_p90'], 'frozen_wu': FROZEN[lab]}
    v_ml = 1 / F1B_P90_VS_ML[SLH]
    xcheck[ML] = {'t1347_implied_rho': round(float(v_ml), 5), 't1347_implied_c23_wu': c23(v_ml),
                  'r624_native_rho_p90': rows[ML]['rho_p90'], 'frozen_wu': FROZEN[ML]}

    absolute = {}
    for lab in pc_all:
        n = BLOCK_WU // pc_all[lab]
        r = Fraction(1) if lab == SLH else max(rho[lab])
        absolute[lab] = {'charge_wu': pc_all[lab], 'rule': 'frozen' if lab in pc_fz else 'C23 candidate (v0.9 row)',
                         'checks_per_block': n, 'block_vs_T_B_at_rho_max': round(float(n * r / H_SLH), 4)}

    n_unsat = lambda d: sum(1 for x in d.values() if x == 'unsat')
    n_sat = lambda d: sum(1 for x in d.values() if x == 'sat')
    out = {
        'spec': 'SIT-BIP-0002 R6.24: native SLH-anchored check of the frozen table; v0.8 pricing freeze',
        'status': 'PASS',
        'harness': {'file': os.path.relpath(F1B, REPO),
                    'sha256': hashlib.sha256(open(F1B, 'rb').read()).hexdigest(),
                    'baseline': slh, 'liboqs': oqs_lib, 'preload': preload, 'pinned_cpu': cpu,
                    'samples': SAMPLES, 'holdout': list(odd), 'slh_fixtures': SLH_FIX, 'slh_reps': SLH_REPS},
        'budget': {'H_SLH': H_SLH, 'bound': '1.2 * T_B', 'T_B_ms_native': round(T_B_ns / 1e6, 3),
                   'slh_ns_per_check_native': round(t_slh, 1), 'margin_mu': str(MU)},
        'rows': rows,
        'frozen_admissible': admissible,
        'frozen_headroom_native': {k: round(float(v), 3) for k, v in headroom.items()},
        'frozen_headroom_worst_sample': worst,
        'z3_holdout_frozen_anchor_B': z_fz,
        'z3_holdout_frozen_plus_c23_rows_anchor_B': z_all,
        'z3_holdout_frozen_anchor_A_mldsa_retired': z_a,
        'z3_boundary': boundary,
        'z3_counts': {'frozen_B_unsat': n_unsat(z_fz), 'all_B_unsat': n_unsat(z_all),
                      'anchor_A_sat': n_sat(z_a), 'cases': len(z_fz)},
        't1347_f1b_crosscheck': xcheck,
        'absolute_worst_block': absolute,
        'skipped': skipped,
        'freeze': {'sit_bip_0002_v08_pricing': 'R6.20 wire + frozen 3256/1446/6721 WU + R6.23 single SLH anchor',
                   'loop_turns': ['R6.21 T1330', 'R6.22 T1341', 'R6.23 T1350', 'R6.24'],
                   'deferred_v09': ['R6.22 lower floors pending T-R623-XARCH', 'MAYO-1/2 and SQIsign rows',
                                    'anchor C (libsecp256k1 BIP-342 ceiling)']},
        'scope': ('x86 RunPod, one pinned core, native dlopen loop from Red-Team F1b, distinct key per check, '
                  'SLH-DSA interleaved as baseline in every run; per-run SLH baselines are normalised per sample. '
                  'No ARM64 / RISC-V data; mu = 1/4 stands until T-R623-XARCH. Consensus bytes unchanged.'),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    c = out['z3_counts']
    hr = ', '.join('%s %.2fx' % (k, float(v)) for k, v in sorted(headroom.items()))
    rm = ', '.join('%s %.4f' % (k, rows[k]['rho_max']) for k in sorted(rows))
    print('PASS: R6.24 native anchor B (SLH baseline, F1b harness) T_B=%.2f ms; rho_max %s; frozen admissible %s; '
          'native headroom %s; Z3 frozen holdout unsat %d/%d; frozen+C23 unsat %d/%d; retired anchor A sat %d/%d; '
          'boundary 0.99 unsat / 1.01 sat for %d rows; T1347-implied Falcon-padded C23 %d WU vs 1446; '
          'SIT-BIP-0002 pricing frozen for v0.8'
          % (T_B_ns / 1e6, rm, ','.join(sorted(k for k, v in admissible.items() if v)), hr,
             c['frozen_B_unsat'], c['cases'], c['all_B_unsat'], c['cases'], c['anchor_A_sat'], c['cases'],
             len(boundary), xcheck['Falcon-padded-512']['t1347_implied_c23_wu']))


if __name__ == '__main__':
    main()

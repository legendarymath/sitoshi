#!/usr/bin/env python3
'''SIT-BIP-0002 R6.25: answer Red-Team R622-F1 (F1a anchor count, F1b CPU-feature rho) on the frozen v0.8 table.

F1a (Turn 1351): R6.22-R6.24 bound a block by 1.2 x the CPU of 496 honest SLH-DSA-128s spends, but an
SLH-DSA reference input weighs 8,094 WU, so only floor(4,000,000 / 8,094) = 494 fit (492 first-use).
Anchoring on 496 lets a block reach 1.2 x 496/494 = 1.2049 x the heaviest honest block.

F1b (Turn 1351): every rho = t(candidate)/t(SLH) came from one x86 profile. SLH-DSA is SHA-256 bound, so
rho moves when SHA / AES acceleration is absent.

Rule (R6.25, zero consensus bytes changed):
  R6.25.1 H := floor(4,000,000 / W_ref(SLH-DSA-128s)) = floor(4,000,000 / 8,094) = 494, derived, never typed.
          Block bound: verify CPU <= 1.2 * H * t_SLH. Replaces 496 in R6.22-R6.24.
  R6.25.2 Row k is admissible iff E_k = max(witness WU of the smallest valid signature, row_k) >=
          C25_k = ceil(4,000,000 * rho*_k * (1 + mu_k) / (1.2 * H)), with rho*_k the maximum over every
          sample in every CPU-feature profile; mu = 1/4 for k != anchor, mu = 0 for the anchor (rho == 1).
  R6.25.3 v0.8 table unchanged: 3,256 / 1,446 / 6,721 WU. The SLH-DSA row is admissible only through its
          witness: 6,721 < C25 = 6,748, but every SLH-DSA check carries >= 7,859 WU of signature.

Method: Red-Team's unmodified F1b native loop (build / fixtures / preload / run) and Red-Team R622-F1's
unmodified OPENSSL_ia32cap profiles and mask controls, SLH-DSA as the in-process baseline, one pinned core,
distinct key per check, two rounds over the profiles in opposite order. Z3 checks every frozen mix.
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
import z3  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
RT = os.path.join(REPO, 'implementation', 'redteam')
F1B = os.path.join(RT, 'sit_bip_0002_r621_f1b_native_rotating_repair_audit.py')
R622 = os.path.join(RT, 'sit_bip_0002_r622_f1_cpu_feature_rho_audit.py')

BLOCK_WU = 4_000_000
W_SLH_REF, W_SLH_FIRST = 8094, 8127
H = BLOCK_WU // W_SLH_REF
H_OLD = 496
CAP = Fraction(6, 5)
MU = Fraction(1, 4)
SCALE = 10 ** 6
SAMPLES, ROUNDS = 13, 2
SLH = 'SLH-DSA-SHA2-128s'
SLH_NAMES = ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']
SLH_FIX, SLH_REPS = 12, 2
FROZEN = {'ML-DSA-44': 3256, 'Falcon-512': 1446, 'Falcon-padded-512': 1446, SLH: 6721}
CANDS = {'ML-DSA-44': (['ML-DSA-44'], 256, 2),
         'Falcon-512': (['Falcon-512'], 256, 1),
         'Falcon-padded-512': (['Falcon-padded-512'], 256, 1)}


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def c25(rho, mu, h=H):
    return math.ceil(Fraction(BLOCK_WU) * rho * (1 + mu) / (CAP * h))


def clean(out):
    return (out is not None and out['pre'] is not None and out['pre'][0] == 0
            and out['pre'][1] == out['pre'][2] and out['timed_bad'] == 0 and len(out['samples']) == SAMPLES)


def q(xs, p):
    s = sorted(xs)
    return s[max(0, math.ceil(p * len(s)) - 1)]


def mix_check(charges, rho_s, h):
    # Violation: a mix fits 4,000,000 WU yet 5 * sum(n * rho) > 6 * h (CPU in SLH-check units, scaled).
    s = z3.Solver()
    keys = sorted(charges)
    n = {k: z3.Int('n%d' % i) for i, k in enumerate(keys)}
    for v in n.values():
        s.add(v >= 0)
    s.add(z3.Sum([n[k] * int(charges[k]) for k in keys]) <= BLOCK_WU)
    s.add(5 * z3.Sum([n[k] * int(rho_s[k]) for k in keys]) > 6 * h * SCALE)
    return str(s.check())


def main():
    assert H == 494 and BLOCK_WU // W_SLH_FIRST == 492
    assert c25(Fraction(1), Fraction(0), H_OLD) == FROZEN[SLH] == 6721
    c_anchor = c25(Fraction(1), Fraction(0))
    assert c_anchor == 6748, c_anchor
    f1b = load(F1B, 'r621_f1b_harness')
    r622 = load(R622, 'r622_f1_profiles')
    profiles = r622.PROFILES
    tmp = tempfile.mkdtemp(prefix='r625_')
    binp = f1b.build(tmp)
    lib = f1b.liboqs_path()
    preload = f1b.preload_list()
    base = dict(os.environ, R621_PRELOAD=':'.join(preload))
    base.pop('OPENSSL_ia32cap', None)
    slh = f1b.resolve(SLH_NAMES)
    assert slh, 'SLH-DSA-SHA2-128s not enabled'
    slh_file = os.path.join(tmp, 'slh.bin')
    fx = {SLH: f1b.make_fixtures(slh, SLH_FIX, slh_file)}
    names, files = {}, {}
    for lab, (cand, nfix, _) in CANDS.items():
        alg = f1b.resolve(cand)
        assert alg, 'required frozen mechanism missing: ' + lab
        names[lab] = alg
        files[lab] = os.path.join(tmp, lab + '.bin')
        fx[lab] = f1b.make_fixtures(alg, nfix, files[lab])
    cpus = sorted(os.sched_getaffinity(0))
    cpu = cpus[len(cpus) // 2]
    os.sched_setaffinity(0, {cpu})

    samples = {p: {l: [] for l in names} for p in profiles}
    controls = {p: [] for p in profiles}
    for rnd in range(ROUNDS):
        order = list(profiles) if rnd % 2 == 0 else list(profiles)[::-1]
        for prof in order:
            env = r622.env_for(base, profiles[prof])
            controls[prof].append(r622.control(env))
            for lab in names:
                args = ['oqs', lib, slh, slh_file, names[lab], files[lab],
                        str(SAMPLES), str(SLH_REPS), str(CANDS[lab][2])]
                out, rc, err = f1b.run(binp, args, env)
                if not clean(out):
                    raise RuntimeError('native run failed %s/%s rc=%s pre=%r err=%s' % (
                        prof, lab, rc, out and out['pre'], (err or '')[-200:]))
                samples[prof][lab].extend(out['samples'])

    sig_wu = {l: cs(fx[l]['sig_min']) + fx[l]['sig_min'] for l in fx}
    assert sig_wu[SLH] == 7859, sig_wu[SLH]
    eff = {l: max(sig_wu[l], FROZEN[l]) for l in FROZEN}

    rho = {p: {l: [Fraction(math.ceil(c / a * SCALE), SCALE) for a, c in samples[p][l]] for l in names}
           for p in profiles}
    rho_star = {l: max(max(rho[p][l]) for p in profiles) for l in names}
    argmax = {l: max(profiles, key=lambda p: max(rho[p][l])) for l in names}

    rows, admissible = {}, {}
    for l in names:
        floor = c25(rho_star[l], MU)
        admissible[l] = eff[l] >= floor
        n = BLOCK_WU // eff[l]
        rows[l] = {'mechanism': names[l], 'frozen_wu': FROZEN[l], 'witness_wu_min': sig_wu[l],
                   'effective_wu': eff[l], 'rho_star': float(rho_star[l]), 'rho_star_profile': argmax[l],
                   'c25_wu': floor, 'c25_no_margin_wu': c25(rho_star[l], Fraction(0)),
                   'checks_per_block': n,
                   'headroom_vs_1p2H': round(float(CAP * H / (n * rho_star[l])), 3),
                   'per_profile': {p: {'rho_p50': float(q(rho[p][l], 0.5)), 'rho_p90': float(q(rho[p][l], 0.9)),
                                       'rho_max': float(max(rho[p][l])),
                                       'slh_ns_median': round(statistics.median(a for a, _ in samples[p][l]), 1),
                                       'cand_ns_median': round(statistics.median(c for _, c in samples[p][l]), 1)}
                                   for p in profiles}}
    admissible[SLH] = eff[SLH] >= c_anchor
    rows[SLH] = {'frozen_wu': FROZEN[SLH], 'witness_wu_min': sig_wu[SLH], 'effective_wu': eff[SLH],
                 'c25_anchor_wu': c_anchor, 'row_alone_admissible': FROZEN[SLH] >= c_anchor,
                 'checks_per_block': BLOCK_WU // eff[SLH],
                 'block_vs_1p2H': round((BLOCK_WU // eff[SLH]) / (1.2 * H), 4)}
    assert all(admissible.values()), (admissible, rows)
    assert all(rows[l]['headroom_vs_1p2H'] > float(1 + MU) for l in names), rows

    def rs(src):
        d = {l: math.ceil(src[l] * SCALE) for l in src}
        d[SLH] = SCALE
        return d

    z_prof = {p: mix_check(eff, rs({l: max(rho[p][l]) for l in names}), H) for p in profiles}
    z_star = mix_check(eff, rs(rho_star), H)
    assert all(v == 'unsat' for v in z_prof.values()) and z_star == 'unsat', (z_prof, z_star)

    # F1a regression: a check as slow as one SLH-DSA verify, charged only the 6,721 WU row.
    probe = dict(eff, PROBE=FROZEN[SLH])
    probe_rho = dict(rs(rho_star), PROBE=SCALE)
    f1a = {'H_old': H_OLD, 'H_new': H, 'max_first_use': BLOCK_WU // W_SLH_FIRST,
           'old_effective_cap': round(float(CAP * H_OLD / H), 4),
           'probe_rho1_at_6721_H496': mix_check(probe, probe_rho, H_OLD),
           'probe_rho1_at_6721_H494': mix_check(probe, probe_rho, H),
           'probe_checks_per_block': BLOCK_WU // FROZEN[SLH]}
    assert f1a['probe_rho1_at_6721_H496'] == 'unsat' and f1a['probe_rho1_at_6721_H494'] == 'sat', f1a

    boundary = {}
    for l in names:
        n = BLOCK_WU // eff[l]
        h = CAP * H / (n * rho_star[l])
        res = {}
        for f in (Fraction(99, 100), Fraction(101, 100)):
            src = dict(rho_star)
            src[l] = rho_star[l] * h * f
            res[str(float(f))] = mix_check(eff, rs(src), H)
        assert res['0.99'] == 'unsat' and res['1.01'] == 'sat', (l, res)
        boundary[l] = res

    def ctrl(p, key):
        v = [c[key] for c in controls[p] if c.get(key)]
        return statistics.median(v) if v else None

    mask = {}
    for p in profiles:
        if p == 'default':
            continue
        mask[p] = {}
        for key in ('openssl_sha256_kBps', 'openssl_aes128ctr_kBps', 'hashlib_sha256_MBps'):
            a, b = ctrl('default', key), ctrl(p, key)
            mask[p][key + '_default_over_profile'] = round(a / b, 3) if a and b else None
    slh_all = [a for l in names for a, _ in samples['default'][l]]
    t_slh = statistics.median(slh_all)

    out = {
        'spec': 'SIT-BIP-0002 R6.25: H derived as 494; frozen rows re-timed natively under 4 CPU-feature profiles',
        'status': 'PASS',
        'answers': 'Red-Team R622-F1 (F1a anchor count, F1b CPU-feature rho)',
        'harness': {'f1b': os.path.relpath(F1B, REPO), 'f1b_sha256': hashlib.sha256(open(F1B, 'rb').read()).hexdigest(),
                    'profiles_from': os.path.relpath(R622, REPO),
                    'r622_sha256': hashlib.sha256(open(R622, 'rb').read()).hexdigest(),
                    'liboqs': lib, 'baseline': slh, 'pinned_cpu': cpu, 'samples_per_run': SAMPLES,
                    'rounds': ROUNDS, 'profiles': profiles,
                    'liboqs_openssl': r622.liboqs_openssl_imports(lib)},
        'budget': {'H': H, 'bound_slh_checks': float(CAP * H), 'T_B_ms_default': round(H * t_slh / 1e6, 3),
                   'slh_ns_per_check_default': round(t_slh, 1), 'mu': str(MU)},
        'f1a': f1a,
        'rows': rows,
        'admissible': admissible,
        'z3_per_profile_rho_max': z_prof,
        'z3_rho_star': z_star,
        'z3_boundary': boundary,
        'mask_effect': mask,
        'freeze': {'v08': 'R6.20 wire + 3256/1446/6721 WU (charged as max(witness, row)) + H=494 SLH anchor',
                   'loop_turns': ['R6.21 T1330', 'R6.22 T1341', 'R6.23 T1350', 'R6.24 T1355', 'R6.25'],
                   'deferred_v09': ['lower floors pending T-R623-XARCH / T-R622-XARCH ARM64, Apple, RISC-V',
                                    'MAYO / SQIsign rows', 'anchor C (libsecp256k1)']},
        'scope': ('x86 RunPod, one pinned core, native dlopen loop, distinct key per check; CPU features masked '
                  'only via OpenSSL dispatch (liboqs internal SHA/AVX2 dispatch not masked); no ARM64/RISC-V; '
                  'consensus bytes unchanged.'),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    print('PASS: R6.25 H=%d (old 496 cap %.4fx); SLH anchor floor %d WU vs effective %d (row 6721 alone: %s); '
          'rho* %s; headroom %s; Z3 unsat in %d/%d profiles and rho*; F1a probe H496 %s / H494 %s; boundary '
          '0.99 unsat / 1.01 sat for %d rows; T_B %.2f ms; SIT-BIP-0002 v0.8 pricing frozen'
          % (H, f1a['old_effective_cap'], c_anchor, eff[SLH], rows[SLH]['row_alone_admissible'],
             ', '.join('%s %.4f (%s)' % (l, float(rho_star[l]), argmax[l]) for l in sorted(names)),
             ', '.join('%s %.2fx' % (l, rows[l]['headroom_vs_1p2H']) for l in sorted(names)),
             sum(v == 'unsat' for v in z_prof.values()), len(z_prof),
             f1a['probe_rho1_at_6721_H496'], f1a['probe_rho1_at_6721_H494'], len(boundary), H * t_slh / 1e6))


if __name__ == '__main__':
    main()

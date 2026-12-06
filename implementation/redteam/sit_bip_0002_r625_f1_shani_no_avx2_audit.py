#!/usr/bin/env python3
'''Red-Team R625-F1: does SIT-BIP-0002 R6.25's frozen v0.8 table survive a consumer CPU with SHA-NI but no AVX2?

R6.25 (Turn 1358) prices every PQ check against SLH-DSA-SHA2-128s: a block may cost at most 1.2 x H SLH verifies,
H = floor(4,000,000 / 8,094) = 494, and row k is admissible iff its effective charge E_k = max(witness WU, row_k)
is >= C25_k = ceil(4,000,000 * rho*_k * 1.25 / 592.8). Its rho* came from one x86 host under four OPENSSL_ia32cap
masks, and its own scope line says liboqs's internal AVX2 dispatch was never masked. That matters because the
anchor and the candidates use different hardware: SLH-DSA is SHA-256 bound (SHA-NI), while Falcon and ML-DSA
verification are NTT and SHAKE code whose fast paths in liboqs are AVX2. A CPU with SHA-NI but no AVX2 -- Intel
Goldmont / Goldmont Plus / Tremont (Celeron J4105, J4125, N4020, N5105, Pentium Silver), common in low-cost node
boxes -- keeps the anchor fast and slows the candidates, which raises rho.

Breakpoints with the frozen table (E = 1,446 WU for both Falcon rows, 3,256 WU for ML-DSA-44):
  Falcon: 2,766 checks/block; R6.25.2 margin fails above rho = 592.8/(1.25*2,766) = 0.1715 and the 1.2x cap
          itself breaks above rho = 592.8/2,766 = 0.2143. R6.25 measured rho* = 0.1026 (Falcon-512).
  ML-DSA: 1,228 checks/block; margin fails above 0.3862, cap above 0.4827. R6.25 rho* = 0.0372.

Method: build liboqs from source with OQS_DIST_BUILD=OFF three times -- OQS_OPT_TARGET=auto (control),
goldmont-plus (SHA-NI + AES-NI, no AVX/AVX2) and generic (portable C) -- matching the installed library's OpenSSL
use. Run Red-Team's unmodified R621-F1b native loop against each build on one pinned core, with SLH-DSA as the
in-process baseline, a distinct key per check, and every fixture verified and rejected after a one-bit change
before timing. The goldmont-plus profile also masks AVX/AVX2/AVX-512/BMI from OpenSSL; generic also masks SHA and
AES-NI. Z3 checks every frozen-table mix per profile, then derives repaired rows from rho* over all profiles.
Scope: x86 emulation of the instruction set only (not Goldmont's narrower pipeline or caches); consensus unchanged.
'''
import glob
import importlib.util
import json
import math
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
import warnings
from fractions import Fraction

warnings.filterwarnings('ignore')
import z3  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
F1B = os.path.join(HERE, 'sit_bip_0002_r621_f1b_native_rotating_repair_audit.py')
R622 = os.path.join(HERE, 'sit_bip_0002_r622_f1_cpu_feature_rho_audit.py')
URL = 'https://github.com/open-quantum-safe/liboqs.git'

BLOCK_WU = 4_000_000
W_SLH_REF = 8094
H = BLOCK_WU // W_SLH_REF
CAP = Fraction(6, 5)
MU = Fraction(1, 4)
SCALE = 10 ** 6
SLH = 'SLH-DSA-SHA2-128s'
SLH_NAMES = ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']
SLH_FIX, SLH_REPS = 12, 2
SAMPLES, ROUNDS = 13, 2
FROZEN = {'ML-DSA-44': 3256, 'Falcon-512': 1446, 'Falcon-padded-512': 1446, SLH: 6721}
R625_RHO_STAR = {'ML-DSA-44': 0.0372, 'Falcon-512': 0.1026, 'Falcon-padded-512': 0.0878}
CANDS = {'ML-DSA-44': (['ML-DSA-44'], 256, 2),
         'Falcon-512': (['Falcon-512'], 256, 1),
         'Falcon-padded-512': (['Falcon-padded-512'], 256, 1)}
# OpenSSL capability masks. Word 1 = CPUID.1 EDX | ECX<<32: AES-NI bit 57, AVX bit 60.
# Word 2 = CPUID.7 EBX | ECX<<32: BMI1 3, AVX2 5, BMI2 8, AVX512F/DQ/IFMA 16/17/21, SHA 29, AVX512BW/VL 30/31;
# ECX: VBMI 1, VBMI2 6, VAES 9, VPCLMULQDQ 10, VNNI 11, BITALG 12, VPOPCNTDQ 14.
MASK_SHANI_NO_AVX2 = '~0x1000000000000000:~0x5E42C0230128'
MASK_NO_ACCEL = '~0x1200000000000000:~0x5E42E0230128'
BUILDS = [('native', 'auto'), ('goldmont_plus', 'goldmont-plus'), ('generic', 'generic')]
PROFILES = [('sys_default', 'system', None),
            ('native_build', 'native', None),
            ('shani_no_avx2', 'goldmont_plus', MASK_SHANI_NO_AVX2),
            ('no_accel', 'generic', MASK_NO_ACCEL)]
ATTACK = ('shani_no_avx2', 'no_accel')
MINIMAL = ';'.join(['SIG_ml_dsa_44', 'SIG_falcon_512', 'SIG_falcon_padded_512',
                    'SIG_slh_dsa_pure_sha2_128s', 'SIG_slh_dsa_sha2_128s'])
HEAVY_OFF = ['OQS_ENABLE_KEM_BIKE', 'OQS_ENABLE_KEM_FRODOKEM', 'OQS_ENABLE_KEM_NTRUPRIME',
             'OQS_ENABLE_KEM_CLASSIC_MCELIECE', 'OQS_ENABLE_KEM_HQC', 'OQS_ENABLE_KEM_KYBER', 'OQS_ENABLE_KEM_NTRU',
             'OQS_ENABLE_SIG_MAYO', 'OQS_ENABLE_SIG_CROSS', 'OQS_ENABLE_SIG_UOV', 'OQS_ENABLE_SIG_SNOVA',
             'OQS_ENABLE_SIG_SQISIGN', 'OQS_ENABLE_SIG_FAEST', 'OQS_ENABLE_SIG_SDITH', 'OQS_ENABLE_SIG_MQOM',
             'OQS_ENABLE_SIG_STFL_XMSS', 'OQS_ENABLE_SIG_STFL_LMS']
CHECK = ('import ctypes,sys,json;l=ctypes.CDLL(sys.argv[1]);f=l.OQS_SIG_alg_is_enabled;'
         'f.argtypes=[ctypes.c_char_p];f.restype=ctypes.c_int;'
         'print(json.dumps({n: bool(f(n.encode())) for n in sys.argv[2:]}))')
ALL_NAMES = SLH_NAMES + [n for c in CANDS.values() for n in c[0]]


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def c25(rho, mu):
    return math.ceil(Fraction(BLOCK_WU) * rho * (1 + mu) / (CAP * H))


def tail(s, n=300):
    return (s or '')[-n:]


def q(xs, p):
    s = sorted(xs)
    return s[max(0, math.ceil(p * len(s)) - 1)]


def source(log):
    root = '/workspace/sitoshi/tools' if os.access('/workspace/sitoshi/tools', os.W_OK) else tempfile.gettempdir()
    cache = os.path.join(root, 'liboqs-r625-src')
    for d in (os.environ.get('LIBOQS_SRC'), '/workspace/sitoshi/tools/liboqs', '/workspace/liboqs', '/root/liboqs',
              '/opt/liboqs', '/usr/local/src/liboqs', cache):
        if d and os.path.isfile(os.path.join(d, 'CMakeLists.txt')) and os.path.isdir(os.path.join(d, 'src', 'sig')):
            return d, 'existing'
    if not shutil.which('git'):
        log.append('git not on PATH')
        return None, None
    shutil.rmtree(cache, ignore_errors=True)
    try:
        p = subprocess.run(['git', 'clone', '--depth', '1', URL, cache], capture_output=True, text=True, timeout=300)
    except (OSError, subprocess.SubprocessError) as e:
        log.append('clone error: %r' % (e,))
        return None, None
    if p.returncode != 0:
        log.append('clone: ' + tail(p.stderr))
        return None, None
    return cache, 'cloned'


def src_meta(src, how):
    meta = {'path': src, 'how': how, 'git_head': None, 'version_line': None}
    try:
        p = subprocess.run(['git', '-C', src, 'rev-parse', 'HEAD'], capture_output=True, text=True, timeout=30)
        meta['git_head'] = p.stdout.strip() or None
    except (OSError, subprocess.SubprocessError):
        pass
    try:
        for line in open(os.path.join(src, 'CMakeLists.txt')):
            if 'OQS_VERSION_TEXT' in line and 'set(' in line:
                meta['version_line'] = line.strip()
                break
    except OSError:
        pass
    return meta


def enabled(lib):
    try:
        p = subprocess.run([sys.executable, '-c', CHECK, lib] + ALL_NAMES, capture_output=True, text=True, timeout=60)
        return json.loads(p.stdout.strip().splitlines()[-1])
    except Exception as e:  # noqa: BLE001
        return {'_error': repr(e)}


def pick(en, names):
    for n in names:
        if en.get(n) is True:
            return n
    return None


def config_defines(bdir):
    out = []
    keys = ('ml_dsa_44', 'falcon_512', 'falcon_padded_512', 'slh_dsa_pure_sha2_128s')
    for path in glob.glob(os.path.join(bdir, 'include', 'oqs', 'oqsconfig.h')):
        for line in open(path):
            f = line.split()
            if len(f) >= 2 and f[0] == '#define':
                k = f[1]
                if k.startswith('OQS_USE_') or k in ('OQS_DIST_BUILD', 'OQS_OPT_TARGET') or any(s in k for s in keys):
                    out.append(' '.join(f[1:3]))
    return sorted(set(out))


def build(src, label, target, use_ssl, root, log):
    bdir = os.path.join(root, 'build_' + label + ('_ssl' if use_ssl else ''))
    jobs = str(max(4, min(32, os.cpu_count() or 8)))
    for minimal in (True, False):
        shutil.rmtree(bdir, ignore_errors=True)
        cfg = ['cmake', '-S', src, '-B', bdir, '-DCMAKE_BUILD_TYPE=Release', '-DBUILD_SHARED_LIBS=ON',
               '-DOQS_BUILD_ONLY_LIB=ON', '-DOQS_DIST_BUILD=OFF', '-DOQS_OPT_TARGET=' + target,
               '-DOQS_USE_OPENSSL=' + ('ON' if use_ssl else 'OFF')]
        cfg += ['-DOQS_MINIMAL_BUILD=' + MINIMAL] if minimal else ['-D%s=OFF' % k for k in HEAVY_OFF]
        t0 = time.time()
        try:
            p = subprocess.run(cfg, capture_output=True, text=True, timeout=300)
            if p.returncode != 0:
                log.append('%s cmake(minimal=%s, ssl=%s): %s' % (label, minimal, use_ssl, tail(p.stderr)))
                continue
            p = subprocess.run(['cmake', '--build', bdir, '-j', jobs], capture_output=True, text=True, timeout=1200)
        except (OSError, subprocess.SubprocessError) as e:
            log.append('%s build error: %r' % (label, e))
            continue
        if p.returncode != 0:
            log.append('%s make(minimal=%s): %s' % (label, minimal, tail(p.stderr or p.stdout)))
            continue
        libs = sorted(glob.glob(os.path.join(bdir, 'lib', 'liboqs.so*')))
        if not libs:
            log.append('%s: no liboqs.so produced' % label)
            continue
        lib = os.path.realpath(libs[0])
        en = enabled(lib)
        names = {l: pick(en, c[0]) for l, c in CANDS.items()}
        names[SLH] = pick(en, SLH_NAMES)
        if not all(names.values()):
            log.append('%s(minimal=%s): missing %s' % (label, minimal, [k for k, v in names.items() if not v]))
            continue
        defs = config_defines(bdir)
        return {'lib': lib, 'target': target, 'openssl': use_ssl, 'minimal_build': minimal, 'names': names,
                'build_s': round(time.time() - t0, 1), 'defines': defs,
                'avx2_defines': [d for d in defs if 'avx2' in d.lower()]}
    return None


def scaled(rho):
    d = {l: math.ceil(rho[l] * SCALE) for l in rho}
    d[SLH] = SCALE
    return d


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
    assert H == 494 and c25(Fraction(1), Fraction(0)) == 6748
    assert BLOCK_WU // 1446 == 2766 and BLOCK_WU // 3256 == 1228
    t_start = time.time()
    f1b = load(F1B, 'r621_f1b_harness')
    r622 = load(R622, 'r622_f1_profiles')
    model, flags = r622.cpu_info()
    tmp = tempfile.mkdtemp(prefix='r625f1_')
    binp = f1b.build(tmp)
    sys_lib = f1b.liboqs_path()
    preload = f1b.preload_list()
    base = dict(os.environ, R621_PRELOAD=':'.join(preload))
    base.pop('OPENSSL_ia32cap', None)
    ssl_info = r622.liboqs_openssl_imports(sys_lib)
    use_ssl = bool(ssl_info.get('evp_undefined_count')) or bool(ssl_info.get('ldd_libcrypto'))
    log = []
    sys_names = {l: f1b.resolve(c[0]) for l, c in CANDS.items()}
    sys_names[SLH] = f1b.resolve(SLH_NAMES)
    assert all(sys_names.values()), sys_names
    builds = {'system': {'lib': sys_lib, 'names': sys_names, 'openssl': use_ssl, 'origin': 'installed liboqs'}}
    src, how = source(log)
    meta = src_meta(src, how) if src else None
    if src:
        for label, target in BUILDS:
            if label == 'goldmont_plus' and not flags.get('sha_ni'):
                log.append('host lacks sha_ni: goldmont-plus profile skipped (would fault on SHA-NI paths)')
                continue
            b = build(src, label, target, use_ssl, tmp, log)
            if b is None and use_ssl:
                b = build(src, label, target, False, tmp, log)
            if b:
                builds[label] = b
    invalid = {k: builds[k]['avx2_defines'] for k in ('goldmont_plus', 'generic')
               if k in builds and builds[k]['avx2_defines']}

    slh_file = os.path.join(tmp, 'slh.bin')
    fx = {SLH: f1b.make_fixtures(sys_names[SLH], SLH_FIX, slh_file)}
    files = {}
    for l, (_, nfix, _) in CANDS.items():
        files[l] = os.path.join(tmp, l + '.bin')
        fx[l] = f1b.make_fixtures(sys_names[l], nfix, files[l])
    cpus = sorted(os.sched_getaffinity(0))
    cpu = cpus[len(cpus) // 2]
    os.sched_setaffinity(0, {cpu})

    active = [(p, b, m) for p, b, m in PROFILES if b in builds and b not in invalid]
    samples = {p: {l: [] for l in CANDS} for p, _, _ in active}
    failures = []
    for rnd in range(ROUNDS):
        order = active if rnd % 2 == 0 else active[::-1]
        for prof, bkey, mask in order:
            b = builds[bkey]
            env = r622.env_for(base, mask)
            for l in CANDS:
                args = ['oqs', b['lib'], b['names'][SLH], slh_file, b['names'][l], files[l],
                        str(SAMPLES), str(SLH_REPS), str(CANDS[l][2])]
                out, rc, err = f1b.run(binp, args, env)
                ok = (out is not None and out['pre'] is not None and out['pre'][0] == 0
                      and out['pre'][1] == out['pre'][2] and out['timed_bad'] == 0
                      and len(out['samples']) == SAMPLES)
                if not ok:
                    failures.append({'profile': prof, 'label': l, 'round': rnd, 'rc': rc, 'err': err,
                                     'pre': out and out['pre'], 'timed_bad': out and out['timed_bad']})
                    continue
                samples[prof][l].extend(out['samples'])

    sig_wu = {l: fx[l]['sig_min'] + cs(fx[l]['sig_min']) for l in fx}
    eff = {l: max(sig_wu[l], FROZEN[l]) for l in FROZEN}
    complete = [p for p, _, _ in active if all(len(samples[p][l]) == SAMPLES * ROUNDS for l in CANDS)]
    rows, rho_max, z3_frozen, slh_med = {}, {}, {}, {}
    for p in complete:
        rows[p], rho_max[p] = {}, {}
        slh_med[p] = statistics.median(a for l in CANDS for a, _ in samples[p][l])
        for l in CANDS:
            rs = [Fraction(math.ceil(c / a * SCALE), SCALE) for a, c in samples[p][l]]
            rmax = max(rs)
            rho_max[p][l] = rmax
            n = BLOCK_WU // eff[l]
            head = CAP * H / (n * rmax)
            rows[p][l] = {'rho_p50': float(q(rs, 0.5)), 'rho_p90': float(q(rs, 0.9)), 'rho_max': float(rmax),
                          'slh_ns_median': round(statistics.median(a for a, _ in samples[p][l]), 1),
                          'cand_ns_median': round(statistics.median(c for _, c in samples[p][l]), 1),
                          'effective_wu': eff[l], 'checks_per_block': n,
                          'block_vs_1p2H_at_rho_max': round(float(n * rmax / (CAP * H)), 4),
                          'headroom': round(float(head), 3), 'r625_admissible': bool(head >= 1 + MU),
                          'c25_wu': c25(rmax, MU),
                          'rho_max_over_r625_rho_star': round(float(rmax) / R625_RHO_STAR[l], 3)}
        z3_frozen[p] = mix_check(eff, scaled(rho_max[p]), H)

    base_p = 'sys_default' if 'sys_default' in complete else None
    slowdown = {}
    if base_p:
        for p in complete:
            slowdown[p] = {'slh_vs_sys': round(slh_med[p] / slh_med[base_p], 3),
                           'cand_vs_sys': {l: round(rows[p][l]['cand_ns_median'] / rows[base_p][l]['cand_ns_median'], 3)
                                           for l in CANDS}}
    repaired, z3_repaired = {}, {}
    if complete:
        for l in CANDS:
            worst = max(complete, key=lambda p, l=l: rho_max[p][l])
            r = rho_max[worst][l]
            c = c25(r, MU)
            row = max(FROZEN[l], c)
            repaired[l] = {'rho_star_all_profiles': float(r), 'profile': worst, 'c25_wu': c, 'row_wu': row,
                           'effective_wu': max(sig_wu[l], row), 'delta_vs_frozen_wu': row - FROZEN[l]}
        reff = dict(eff)
        reff.update({l: v['effective_wu'] for l, v in repaired.items()})
        z3_repaired = {p: mix_check(reff, scaled(rho_max[p]), H) for p in complete}
    integrity = ['repaired table not unsat in ' + p for p, v in z3_repaired.items() if v != 'unsat']
    margin = sorted('%s/%s' % (p, l) for p in complete for l in CANDS if not rows[p][l]['r625_admissible'])
    cap_broken = sorted(p for p, v in z3_frozen.items() if v == 'sat')
    attack_done = [p for p in ATTACK if p in complete]
    status = 'PASS' if base_p and attack_done and not integrity else 'FAIL'
    verdict = ('CONFIRMED' if (margin or cap_broken) else 'NOT_REPRODUCED') if status == 'PASS' else 'INCONCLUSIVE'
    report = {'audit': 'R625-F1', 'target': 'specs/drafts/sit_bip_0002_r6_25_h494_profile_max_rho.py',
              'question': 'Does the frozen 3,256 / 1,446 / 6,721 WU table keep blocks within 1.2 x H SLH verifies '
                          'on a SHA-NI-without-AVX2 CPU?',
              'cpu_model': model, 'cpu_flags': flags, 'pinned_cpu': cpu,
              'installed_liboqs': sys_lib, 'installed_liboqs_openssl': ssl_info, 'source': meta,
              'builds': builds, 'invalid_builds': invalid, 'build_log': log,
              'profiles': {p: {'build': b, 'openssl_mask': m} for p, b, m in PROFILES},
              'profiles_complete': complete, 'samples_per_run': SAMPLES, 'rounds': ROUNDS,
              'breakpoints': {'falcon_margin_rho': round(float(CAP * H / ((1 + MU) * 2766)), 4),
                              'falcon_cap_rho': round(float(CAP * H / 2766), 4),
                              'mldsa_margin_rho': round(float(CAP * H / ((1 + MU) * 1228)), 4),
                              'mldsa_cap_rho': round(float(CAP * H / 1228), 4)},
              'witness_wu_min': sig_wu, 'effective_wu_frozen': eff, 'rows': rows, 'slowdown_vs_installed': slowdown,
              'z3_frozen_table_per_profile': z3_frozen, 'r625_margin_failures': margin,
              'r625_cap_broken_profiles': cap_broken, 'repair': repaired, 'z3_repaired_table': z3_repaired,
              'failures': failures, 'integrity': integrity, 'verdict': verdict,
              'wall_s': round(time.time() - t_start, 1),
              'scope': ('x86 RunPod, one pinned core, native dlopen loop, distinct key per check, SLH-DSA in-process '
                        'baseline; Goldmont emulated by -march=goldmont-plus liboqs build plus OpenSSL AVX masks '
                        '(instruction set only, not microarchitecture); no ARM64/RISC-V; consensus unchanged.'),
              'status': status}
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    if status != 'PASS':
        why = ([] if base_p else ['installed-lib profile incomplete']) + \
              ([] if attack_done else ['no attack profile measured (build log: %s)' % ' | '.join(log[-4:])]) + integrity
        print('FAIL: R625-F1 ' + '; '.join(why))
        sys.exit(1)
    print('PASS: R625-F1 %s; host %s sha_ni=%s avx2=%s; profiles %s; rho_max %s; headroom %s; R6.25.2 margin '
          'failures: %s; 1.2x cap broken (Z3 sat): %s; repaired rows (rho* all profiles, mu=1/4): %s; repaired '
          'table Z3 unsat %d/%d' % (
              verdict, model, flags.get('sha_ni'), flags.get('avx2'), ','.join(complete),
              '; '.join('%s: %s' % (p, ', '.join('%s %.4f' % (l, float(rho_max[p][l])) for l in CANDS))
                        for p in complete),
              '; '.join('%s: %s' % (p, ', '.join('%s %.2fx' % (l, rows[p][l]['headroom']) for l in CANDS))
                        for p in complete),
              ','.join(margin) or 'none', ','.join(cap_broken) or 'none',
              ', '.join('%s %d WU (+%d)' % (l, v['row_wu'], v['delta_vs_frozen_wu']) for l, v in repaired.items()),
              sum(v == 'unsat' for v in z3_repaired.values()), len(z3_repaired)))


if __name__ == '__main__':
    main()

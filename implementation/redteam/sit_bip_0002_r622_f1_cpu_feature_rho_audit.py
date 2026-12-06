#!/usr/bin/env python3
'''Red-Team R622-F1: does SIT-BIP-0002 R6.22's single x86 rho table survive CPU-feature changes?

R6.22 (Turn 1341) charges each PQ check C22 = ceil(4,000,000 * rho / (1.2 * 496)), where rho is the
verify time relative to SLH-DSA-SHA2-128s on one x86 host. Its budget is 1.2 x the CPU of 496 honest
SLH-DSA spends. Two attacks:

F1a (arithmetic): an SLH-DSA reference input weighs 8,094 WU and a first-use input 8,127 WU, so at most
494 (reference) or 492 (first use) honest SLH-DSA spends fit in 4,000,000 WU. Anchoring on 496 lets a
block reach 1.2 x 496/494 = 1.2049 x the heaviest honest block.

F1b (hardware): rho is a ratio of two different primitives. SLH-DSA is SHA-256 bound; MAYO expands its
public key with AES-128-CTR; ML-DSA and Falcon use SHAKE and NTT arithmetic. On a CPU where SHA-256 is
relatively fast or AES relatively slow, rho changes and the frozen C22 rows may stop bounding the block.
We emulate such CPUs on the RunPod by masking SHA extensions and AES-NI from OpenSSL with
OPENSSL_ia32cap in fresh processes, then re-time every scheme against SLH-DSA in the same process. Only
code that dispatches through OpenSSL can move; the report says which rows moved and records whether
liboqs imports OpenSSL EVP symbols at all.

Method: Turn 1347's native C loop (reused unchanged from R621-F1b), one pinned core, distinct key per
check, SLH-DSA and candidate passes alternating order every sample, every fixture verified and rejected
after a one-bit message change before timing; two rounds over the profiles in opposite order.
Consensus unchanged; x86 only; ARM64/RISC-V left to the T-R622-XARCH bounty.
'''
import importlib.util
import json
import math
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import z3

HERE = Path(__file__).resolve().parent
F1B = HERE / 'sit_bip_0002_r621_f1b_native_rotating_repair_audit.py'
BLOCK_WU = 4_000_000
CAP = Fraction(6, 5)
H_R622 = 496
W_SLH_REF, W_SLH_FIRST, SLH_SIG = 8094, 8127, 7856
H_HONEST = BLOCK_WU // W_SLH_REF
C22_T1341 = {'ML-DSA-44': 278, 'Falcon-512': 602, 'Falcon-padded-512': 576, 'MAYO-1': 655, 'MAYO-2': 336}
RHO_T1341 = {'ML-DSA-44': 0.0413, 'Falcon-512': 0.0896, 'Falcon-padded-512': 0.0857, 'MAYO-1': 0.0974,
             'MAYO-2': 0.0499}
CANDS = {
    'ML-DSA-44': (['ML-DSA-44'], 64, 8),
    'Falcon-padded-512': (['Falcon-padded-512'], 64, 4),
    'Falcon-512': (['Falcon-512'], 64, 4),
    'MAYO-1': (['MAYO-1', 'MAYO_1'], 64, 4),
    'MAYO-2': (['MAYO-2', 'MAYO_2'], 64, 6),
}
SLH_NAMES = ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']
SLH_N, SLH_REPS = 12, 2
REQUIRED = ('ML-DSA-44', 'Falcon-padded-512')
SAMPLES = 17
ROUNDS = 2
# OpenSSL x86 capability masks. Word 1 bit 57 = AES-NI (CPUID.1:ECX.25); word 2 bit 29 = SHA (CPUID.7:EBX.29).
# ':~0x0' keeps the extended word intact (omitting ':' would zero it).
PROFILES = {
    'default': None,
    'no_sha_ext': ':~0x20000000',
    'no_aes_ni': '~0x200000000000000:~0x0',
    'no_sha_no_aes': '~0x200000000000000:~0x20000000',
}
MOVE = 0.10
HASH_SNIPPET = ('import hashlib,time;b=bytes(1<<20);t=time.perf_counter();'
                '[hashlib.sha256(b).digest() for _ in range(48)];print(48/(time.perf_counter()-t))')


def load_f1b():
    spec = importlib.util.spec_from_file_location('r621_f1b_helper', F1B)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def c22(rho, h):
    return math.ceil(Fraction(BLOCK_WU) * rho / (CAP * h))


def env_for(base, mask):
    e = dict(base)
    e.pop('OPENSSL_ia32cap', None)
    if mask is not None:
        e['OPENSSL_ia32cap'] = mask
    return e


def openssl_speed(args, env):
    exe = shutil.which('openssl')
    if not exe:
        return None
    try:
        p = subprocess.run([exe, 'speed', '-seconds', '1', '-bytes', '16384'] + args,
                           capture_output=True, text=True, timeout=60, env=env)
    except (OSError, subprocess.SubprocessError):
        return None
    lines = [l for l in p.stdout.splitlines() if l.strip()]
    if p.returncode != 0 or not lines:
        return None
    try:
        return float(lines[-1].split()[-1].rstrip('k'))
    except ValueError:
        return None


def hashlib_speed(env):
    try:
        p = subprocess.run([sys.executable, '-c', HASH_SNIPPET], capture_output=True, text=True,
                           timeout=60, env=env)
        return round(float(p.stdout.strip().splitlines()[-1]), 1)
    except (OSError, subprocess.SubprocessError, ValueError, IndexError):
        return None


def control(env):
    return {'openssl_sha256_kBps': openssl_speed(['-evp', 'sha256'], env),
            'openssl_aes128ctr_kBps': openssl_speed(['-evp', 'aes-128-ctr'], env),
            'hashlib_sha256_MBps': hashlib_speed(env)}


def liboqs_openssl_imports(path):
    info = {'ldd_libcrypto': None, 'evp_undefined_count': None, 'evp_undefined': None}
    try:
        p = subprocess.run(['ldd', path], capture_output=True, text=True, timeout=30)
        info['ldd_libcrypto'] = 'libcrypto' in p.stdout
    except (OSError, subprocess.SubprocessError):
        pass
    try:
        p = subprocess.run(['nm', '-D', '--undefined-only', path], capture_output=True, text=True, timeout=30)
        syms = sorted({l.split()[-1] for l in p.stdout.splitlines()
                       if l.split() and l.split()[-1].startswith('EVP_')})
        info['evp_undefined_count'] = len(syms)
        info['evp_undefined'] = syms[:40]
    except (OSError, subprocess.SubprocessError):
        pass
    return info


def cpu_info():
    model, flags = None, {}
    try:
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            if line.startswith('model name') and model is None:
                model = line.split(':', 1)[1].strip()
            if line.startswith('flags') and not flags:
                f = set(line.split(':', 1)[1].split())
                flags = {k: (k in f) for k in ('sha_ni', 'aes', 'vaes', 'avx2', 'avx512f')}
    except OSError:
        pass
    return model, flags


def clean(out):
    return (out is not None and out['pre'] is not None and out['pre'][0] == 0
            and out['pre'][1] == out['pre'][2] and out['timed_bad'] == 0 and len(out['samples']) == SAMPLES)


def q(xs, p):
    s = sorted(xs)
    return s[max(0, math.ceil(p * len(s)) - 1)]


def mix_sat(pc, rho, h):
    # Violation: some mix fits 4,000,000 WU yet sum(n * rho) > 1.2 * h (CPU in SLH-check units).
    s = z3.Solver()
    n = {k: z3.Int('n%d' % i) for i, k in enumerate(sorted(pc))}
    scale = 10 ** 6
    for v in n.values():
        s.add(v >= 0)
    s.add(z3.Sum([n[k] * int(pc[k]) for k in n]) <= BLOCK_WU)
    s.add(5 * z3.Sum([n[k] * int(rho[k] * scale) for k in n]) > 6 * h * scale)
    return str(s.check())


def main():
    assert H_HONEST == 494 and BLOCK_WU // W_SLH_FIRST == 492
    assert c22(Fraction(1), H_R622) == 6721
    f1b = load_f1b()
    tmp = tempfile.mkdtemp(prefix='r622f1_')
    binp = f1b.build(tmp)
    lib = f1b.liboqs_path()
    preload = f1b.preload_list()
    base = dict(os.environ, R621_PRELOAD=':'.join(preload))
    base.pop('OPENSSL_ia32cap', None)
    slh = f1b.resolve(SLH_NAMES)
    if slh is None:
        raise RuntimeError('SLH-DSA-SHA2-128s not enabled under any known name')
    slh_file = os.path.join(tmp, 'slh.bin')
    slh_fx = f1b.make_fixtures(slh, SLH_N, slh_file)
    names, files, fx = {}, {}, {}
    for label, (cands, n, _) in CANDS.items():
        alg = f1b.resolve(cands)
        if alg is None:
            continue
        names[label] = alg
        files[label] = os.path.join(tmp, label + '.bin')
        fx[label] = f1b.make_fixtures(alg, n, files[label])
    for label in REQUIRED:
        if label not in names:
            raise RuntimeError('required mechanism missing: ' + label)
    cpus = sorted(os.sched_getaffinity(0))
    cpu = cpus[len(cpus) // 2]
    os.sched_setaffinity(0, {cpu})

    samples = {p: {l: [] for l in names} for p in PROFILES}
    controls = {p: [] for p in PROFILES}
    failures = []
    for rnd in range(ROUNDS):
        order = list(PROFILES) if rnd % 2 == 0 else list(PROFILES)[::-1]
        for prof in order:
            env = env_for(base, PROFILES[prof])
            controls[prof].append(control(env))
            for label in names:
                args = ['oqs', lib, slh, slh_file, names[label], files[label],
                        str(SAMPLES), str(SLH_REPS), str(CANDS[label][2])]
                out, rc, err = f1b.run(binp, args, env)
                if not clean(out):
                    failures.append({'profile': prof, 'label': label, 'round': rnd, 'rc': rc, 'err': err,
                                     'pre': out['pre'] if out else None,
                                     'timed_bad': out['timed_bad'] if out else None})
                    continue
                samples[prof][label].extend(out['samples'])

    sigw = {l: fx[l]['sig_min'] + cs(fx[l]['sig_min']) for l in names}
    pc = {l: max(sigw[l], C22_T1341[l]) for l in names}
    pc_slh = SLH_SIG + cs(SLH_SIG)
    fr90, frmax, rows_all, slh_med, rho_star = {}, {}, {}, {}, {}
    violations = []
    for prof in PROFILES:
        fr90[prof], frmax[prof], rows = {}, {}, {}
        all_a = []
        for l in names:
            s = samples[prof][l]
            if not s:
                continue
            rs = [Fraction(math.ceil(c / a * 10 ** 6), 10 ** 6) for a, c in s]
            all_a += [a for a, _ in s]
            r50, r90, rmx = q(rs, 0.5), q(rs, 0.9), max(rs)
            fr90[prof][l], frmax[prof][l] = r90, rmx
            rho_star[l] = max(rho_star.get(l, Fraction(0)), rmx)
            n = BLOCK_WU // pc[l]
            br, brh = n * r90 / H_R622, n * r90 / H_HONEST
            rows[l] = {'n_samples': len(s),
                       'slh_ns_median': round(statistics.median(a for a, _ in s), 1),
                       'cand_ns_median': round(statistics.median(c for _, c in s), 1),
                       'rho_p50': float(r50), 'rho_p90': float(r90), 'rho_max': float(rmx),
                       'charged_wu_r622': pc[l], 'checks_per_block': n,
                       'block_vs_TB496_p90': round(float(br), 4),
                       'block_vs_honest494_p90': round(float(brh), 4),
                       'violates_r622_p90': bool(br > CAP), 'violates_honest494_p90': bool(brh > CAP)}
            if br > CAP:
                violations.append('%s/%s' % (prof, l))
        slh_med[prof] = statistics.median(all_a) if all_a else None
        rows_all[prof] = rows

    z3_out = {}
    for prof in PROFILES:
        labs = sorted(fr90[prof])
        if not labs:
            continue
        pcs = dict({l: pc[l] for l in labs}, SLH=pc_slh)
        for tag, src in (('p90', fr90[prof]), ('max', frmax[prof])):
            rho = dict({l: src[l] for l in labs}, SLH=Fraction(1))
            z3_out['%s/%s/H496' % (prof, tag)] = mix_sat(pcs, rho, H_R622)
            z3_out['%s/%s/H494' % (prof, tag)] = mix_sat(pcs, rho, H_HONEST)

    moved, sensitivity = [], {}
    base_rows = rows_all.get('default', {})
    for prof in PROFILES:
        if prof == 'default':
            continue
        ent = {'slh_slowdown_vs_default': (round(slh_med[prof] / slh_med['default'], 4)
                                           if slh_med.get(prof) and slh_med.get('default') else None),
               'rho_p50_change': {}}
        for l, r in rows_all[prof].items():
            if l in base_rows:
                d = r['rho_p50'] / base_rows[l]['rho_p50'] - 1
                ent['rho_p50_change'][l] = round(d, 4)
                if abs(d) > MOVE:
                    moved.append('%s/%s' % (prof, l))
        sensitivity[prof] = ent

    def ctrl(prof, key):
        v = [c[key] for c in controls[prof] if c.get(key)]
        return statistics.median(v) if v else None

    mask_eff = {}
    for prof in PROFILES:
        if prof == 'default':
            continue
        e = {}
        for key in ('openssl_sha256_kBps', 'openssl_aes128ctr_kBps', 'hashlib_sha256_MBps'):
            a, b = ctrl('default', key), ctrl(prof, key)
            e[key + '_default_over_profile'] = round(a / b, 3) if a and b else None
        mask_eff[prof] = e
    sha_e = mask_eff['no_sha_ext'].get('openssl_sha256_kBps_default_over_profile') or \
        mask_eff['no_sha_ext'].get('hashlib_sha256_MBps_default_over_profile')
    aes_e = mask_eff['no_aes_ni'].get('openssl_aes128ctr_kBps_default_over_profile')

    repair, integrity = {}, []
    for l in names:
        if l not in rho_star:
            continue
        c = c22(rho_star[l], H_HONEST)
        repair[l] = {'rho_star_max_over_profiles': float(rho_star[l]), 'c22_repaired_wu': c,
                     'c22_t1341_wu': C22_T1341[l], 'charged_repaired_wu': max(sigw[l], c),
                     'charged_t1341_wu': pc[l]}
    rpc = {l: repair[l]['charged_repaired_wu'] for l in repair}
    z3_repair = {}
    for prof in PROFILES:
        labs = sorted(l for l in frmax[prof] if l in rpc)
        if not labs:
            continue
        pcs = dict({l: rpc[l] for l in labs}, SLH=pc_slh)
        rho = dict({l: frmax[prof][l] for l in labs}, SLH=Fraction(1))
        z3_repair[prof] = mix_sat(pcs, rho, H_HONEST)
        if z3_repair[prof] != 'unsat':
            integrity.append('repaired table not unsat in ' + prof)

    cross = {l: {'rho_p50_default_native': base_rows[l]['rho_p50'], 'rho_t1341_calibration': RHO_T1341[l]}
             for l in base_rows}
    f1a = {'H_r622': H_R622, 'max_honest_slh_ref_spends': H_HONEST,
           'max_honest_slh_first_use_spends': BLOCK_WU // W_SLH_FIRST,
           'effective_cap_vs_heaviest_honest_block': round(float(CAP * H_R622 / H_HONEST), 4),
           'fix': 'H = floor(4,000,000 / 8,094) = 494 in the C22 denominator'}
    fatal = [f for f in failures if f['profile'] == 'default' and f['label'] in REQUIRED]
    have_default = all(l in base_rows for l in REQUIRED)
    status = 'PASS' if have_default and not fatal and not integrity else 'FAIL'
    worst = max(((r['block_vs_TB496_p90'], p, l) for p, rows in rows_all.items() for l, r in rows.items()),
                default=(None, None, None))
    model, flags = cpu_info()
    report = {'audit': 'R622-F1', 'target': 'specs/drafts/sit_bip_0002_r6_22_cpu_floor_global_budget.py',
              'liboqs': lib, 'liboqs_openssl': liboqs_openssl_imports(lib), 'preload': preload,
              'cpu_model': model, 'cpu_flags': flags, 'pinned_cpu': cpu,
              'mechanisms': dict(names, SLH=slh), 'slh_fixture': slh_fx,
              'samples_per_run': SAMPLES, 'rounds': ROUNDS, 'profiles': PROFILES,
              'mask_controls_raw': controls, 'mask_effect': mask_eff,
              'f1a_anchor_count': f1a, 'f1b_rows': rows_all, 'f1b_sensitivity': sensitivity,
              'f1b_moved_over_10pct': moved, 'r622_violations_p90': violations,
              'z3_r622_table': z3_out, 'repair': repair, 'z3_repair_H494_max': z3_repair,
              'cross_check_vs_t1341': cross, 'failures': failures, 'integrity': integrity,
              'scope': ('x86 RunPod, one pinned core, native dlopen loop, distinct key per check; CPU features '
                        'emulated only through OpenSSL dispatch (OPENSSL_ia32cap); liboqs internal AVX2/SHA '
                        'dispatch not masked; no ARM64/RISC-V; consensus unchanged.'),
              'status': status}
    print(json.dumps(report, indent=1, default=str))
    if status != 'PASS':
        print('FAIL: ' + '; '.join([('%s/%s rc=%s' % (f['profile'], f['label'], f['rc'])) for f in fatal]
                                   + integrity + ([] if have_default else ['default rows missing'])))
        sys.exit(1)
    print('PASS: R622-F1 F1a anchor H=496 but %d honest SLH refs fit (effective cap %.4fx); F1b worst '
          'block/T_B p90 %s (%s/%s); R6.22 p90 violations: %s; rho moved >10%%: %s; SHA mask effect %s, '
          'AES mask effect %s; repaired C22 (H=494, max over profiles): %s' % (
              H_HONEST, f1a['effective_cap_vs_heaviest_honest_block'], worst[0], worst[1], worst[2],
              ','.join(violations) or 'none', ','.join(moved) or 'none', sha_e, aes_e,
              ', '.join('%s %d' % (l, r['c22_repaired_wu']) for l, r in repair.items())))


if __name__ == '__main__':
    main()

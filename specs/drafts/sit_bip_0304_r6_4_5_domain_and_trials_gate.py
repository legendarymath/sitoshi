#!/usr/bin/env python3
'''SIT-BIP-0304 R6.4.5: domain-checked gate (d) and worst-of-trials reporting (closes Red-Team 0304-R64-F5).

0 consensus bytes. C_FE stays 1,591 WU. C_STAR_PUB 137617/125000, R_MAX 11/10, ALPHA_PUB 3459/5000000 and
RHO_FD1_PUB 1.231660 are unchanged from R6.4. Only the tester-facing judgment of a platform row changes.

Normative text (evidence only, never a validation input):
  R6.4.5a Domain. A value is judged only if it matches the strict grammar
            [+-]?(digits[.digits]|.digits)([eE][+-]?d{1,3})?   or   [+-]?digits/digits
          (<= 64 characters, nonzero denominator).
          D0 every value parses under that grammar and exactly 5 values are given (rejects nan, inf, 1/0, hex, empty)
          D1 r_FE(685) > 0   D2 rho_ref > 0   D3 rho_FD1 > 0   D4 mu_ins >= 0   D5 alpha >= 0
          A domain failure is a FAIL verdict with exit 2. No input produces any other exit code.
  R6.4.5b Trials. A platform submission carries >= 8 paired trials (each trial times stock Falcon and the
          FE-1 / FD-1 / reference path in the same run). D6: at least 8 rows. D1-D3 hold in every trial. The gate
          judges the column-wise maximum (worst) vector, and D4/D5 apply to that worst vector. A single noisy
          negative mu trial is therefore tolerated but can never lower the judged value. Every R6.4 rule has the form
          (nonnegative sum of coordinates) <= constant, so a PASS on the worst vector implies a PASS on every trial.
  R6.4.5c R6.4.1 rests on the exact certificate m d1/1024 + s d2/496 <= dm * 3998982/3333616 < 6/5 dm
          (Red-Team Turn 1687), not on a Z3 call that may return unknown.
  R6.4.5d T-0304D rows judged with the R6.4 --check are void; rejudge them with --check-trials.

Usage: --check R685 MU RHO ALPHA RHO_FD1     one row (D0-D5 plus the six R6.4 rules)
       --check-trials FILE.json              JSON list of >= 8 rows, each 5 decimal/fraction strings
       exit 0 PASS, 2 FAIL; always prints one JSON line.
'''
import hashlib
import importlib.util
import json
import math
import random
import re
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
R64 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_4_gate_d_closure.py'
RT1687 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_r64_f5_check_domain_and_noise_corner_audit.py'

C_STAR_PUB = F(137617, 125000)
R_MAX = F(11, 10)
ALPHA_PUB = F(3459, 5000000)
RHO_FD1_PUB = F(1231660, 10 ** 6)
N_TRIALS_MIN = 8
FIELDS = ('r_fe_685', 'mu_ins', 'rho_ref', 'alpha', 'rho_fd1')
_DEC = re.compile(r'[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]{1,3})?')
_FRAC = re.compile(r'[+-]?[0-9]+/[0-9]+')


def log(m):
    print('[r6.4.5 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(name, path):
    require(Path(path).exists(), 'missing %s' % path)
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def parse(x):
    if not isinstance(x, str):
        return None
    s = x.strip()
    if not s or len(s) > 64 or not (_DEC.fullmatch(s) or _FRAC.fullmatch(s)):
        return None
    try:
        return F(s)
    except (ValueError, ZeroDivisionError, OverflowError):
        return None


def rules(r, mu, rho, a, rfd):
    return {'R5_4a_r_fe_685_le_R_MAX': r <= R_MAX, 'R5_4c_rho_ref_le_R_MAX': rho <= R_MAX,
            'L1_disclosure_plus_insert': r + mu <= C_STAR_PUB, 'L2_reference': rho <= C_STAR_PUB,
            'L3_slope': a <= ALPHA_PUB, 'L4_fd1_ratio': rfd <= RHO_FD1_PUB}


def gate645(args):
    vals = [parse(a) for a in args] if isinstance(args, (list, tuple)) and len(args) == 5 else []
    dom = {'D0_parses_finite': len(vals) == 5 and all(v is not None for v in vals)}
    if not dom['D0_parses_finite']:
        return 'FAIL', dom, {}
    r, mu, rho, a, rfd = vals
    dom.update({'D1_r_fe_685_pos': r > 0, 'D2_rho_ref_pos': rho > 0, 'D3_rho_fd1_pos': rfd > 0,
                'D4_mu_ins_nonneg': mu >= 0, 'D5_alpha_nonneg': a >= 0})
    ch = rules(*vals)
    return ('PASS' if all(dom.values()) and all(ch.values()) else 'FAIL'), dom, ch


def gate_trials(rows):
    shape = isinstance(rows, list) and all(
        isinstance(t, list) and len(t) == 5 and all(isinstance(x, str) for x in t) for t in rows)
    dom = {'D0_trials_shape': shape}
    if not shape:
        return 'FAIL', dom, {}, None
    vals = [[parse(x) for x in t] for t in rows]
    dom['D6_at_least_8_trials'] = len(rows) >= N_TRIALS_MIN
    dom['D0_every_value_parses'] = all(v is not None for t in vals for v in t)
    if not (dom['D6_at_least_8_trials'] and dom['D0_every_value_parses']):
        return 'FAIL', dom, {}, None
    dom['D1_D3_every_trial_ratio_pos'] = all(t[0] > 0 and t[2] > 0 and t[4] > 0 for t in vals)
    worst = [max(t[i] for t in vals) for i in range(5)]
    dom['D4_worst_mu_ins_nonneg'] = worst[1] >= 0
    dom['D5_worst_alpha_nonneg'] = worst[3] >= 0
    ch = rules(*worst)
    return ('PASS' if all(dom.values()) and all(ch.values()) else 'FAIL'), dom, ch, worst


def emit(v, dom, ch, extra=None):
    out = {'gate_d_r6_4_5': v, 'domain': {k: bool(x) for k, x in dom.items()},
           'rules': {k: bool(x) for k, x in ch.items()}, 'C_STAR_PUB': str(C_STAR_PUB), 'R_MAX': str(R_MAX),
           'ALPHA_PUB': str(ALPHA_PUB), 'RHO_FD1_PUB': str(RHO_FD1_PUB)}
    if extra:
        out.update(extra)
    print(json.dumps(out, sort_keys=True))
    sys.exit(0 if v == 'PASS' else 2)


def check_mode(args):
    try:
        v, dom, ch = gate645(list(args))
    except Exception:
        v, dom, ch = 'FAIL', {'D0_parses_finite': False}, {}
    emit(v, dom, ch, {'mode': 'single', 'note': 'R6.4.5b: platform submissions use --check-trials (>= 8 paired trials)'})


def trials_mode(args):
    worst, n = None, 0
    try:
        if len(args) != 1:
            raise ValueError('usage: --check-trials FILE.json')
        rows = json.loads(Path(args[0]).read_text())
        n = len(rows) if isinstance(rows, list) else 0
        v, dom, ch, worst = gate_trials(rows)
    except Exception:
        v, dom, ch = 'FAIL', {'D0_trials_file': False}, {}
    emit(v, dom, ch, {'mode': 'trials', 'n_trials': n,
                      'worst': dict(zip(FIELDS, [str(w) for w in worst])) if worst else None})


def run(path, args, timeout=60):
    p = subprocess.run([sys.executable, '-B', str(path), *args], cwd=str(ROOT), capture_output=True, text=True,
                       timeout=timeout)
    v, d = 'ERROR', None
    if p.returncode in (0, 2):
        try:
            d = json.loads(p.stdout.strip().splitlines()[-1])
            v = next(d[k] for k in d if k.startswith('gate_d'))
        except Exception:
            v = 'UNPARSED'
    return v, p.returncode, d


def main():
    argv = sys.argv[1:]
    if argv[:1] == ['--check']:
        check_mode(argv[1:])
        return
    if argv[:1] == ['--check-trials']:
        trials_mode(argv[1:])
        return
    me = Path(__file__).resolve()
    report = {'spec': 'SIT-BIP-0304 R6.4.5: domain-checked gate (d) + worst-of-8-paired-trials; closes 0304-R64-F5; 0 consensus bytes',
              'source_sha256': sha(me), 'r6_4_sha256': sha(R64), 'turn1687_sha256': sha(RT1687)}

    # Part 0: constants and the R6.4.5c certificate
    M = load('r64_for_r645', R64)
    RT = load('rt1687_for_r645', RT1687)
    pub = (C_STAR_PUB, R_MAX, ALPHA_PUB, RHO_FD1_PUB)
    require((M.C_STAR_PUB, M.R_MAX, M.ALPHA_PUB, M.RHO_FD1_PUB) == pub, 'constants differ from R6.4')
    require((RT.C_PUB, RT.R_MAX, RT.A_PUB, RT.RFD_PUB) == pub, 'constants differ from Turn 1687 rule text')
    lp_max = F(M.ROOM, min(M.ML_WU * M.ML_H, M.SLH_WU * M.SLH_H))
    require(lp_max == F(3998982, 3333616) and lp_max < F(6, 5), 'R6.4.5c certificate vertex %s' % lp_max)
    rng0 = random.Random(1691)
    for _ in range(2000):
        s = rng0.randint(0, M.ROOM // M.SLH_WU)
        m = rng0.randint(0, (M.ROOM - M.SLH_WU * s) // M.ML_WU)
        d1 = F(rng0.randint(-500, 2000), 1000)
        d2 = F(rng0.randint(-500, 2000), 1000)
        dm = max(F(0), d1, d2)
        lhs = m * d1 / M.ML_H + s * d2 / M.SLH_H
        require(lhs <= dm * lp_max, 'certificate fails at %s' % [m, s, d1, d2])
    log('constants match R6.4 and Turn 1687; certificate LP max %s = %.6f < 6/5 (2000 exact samples)'
        % (lp_max, float(lp_max)))
    report['R6_4_5c_certificate'] = {'lp_max': str(lp_max), 'lt_6_5': True, 'exact_samples': 2000,
                                     'replaces': 'R6.4 nonlinear Z3 call that accepted unknown'}

    # Part A: Red-Team F5 domain rows
    rows_dom = [('neg_mu', ['11/10', '-1/500', '1', '0', '1.04']), ('neg_alpha', ['1', '0', '1', '-1', '1.04']),
                ('neg_rho_fd1', ['1', '0', '1', '0', '-5']), ('zero_ratios', ['0', '0', '0', '0', '0']),
                ('nan_mu', ['1', 'nan', '1', '0', '1.04']), ('div0_alpha', ['1', '0', '1', '1/0', '1.04'])]
    partA = []
    for label, args in rows_dom:
        v, rc, _ = run(me, ['--check', *args])
        vr, rcr, _ = run(RT1687, ['--check', *args])
        v4, rc4, _ = run(R64, ['--check', *args])
        require(v == 'FAIL' and rc == 2, '%s: R6.4.5 %s rc %d' % (label, v, rc))
        require(vr == 'FAIL' and rcr == 2, '%s: Turn 1687 check %s rc %d' % (label, vr, rcr))
        _, d, _ = gate645(args)
        partA.append({'row': label, 'args': args, 'r6_4_5': v, 'turn1687': vr, 'r6_4': v4, 'r6_4_rc': rc4,
                      'failed_domain_rules': [k for k, x in d.items() if not x]})
    r64_bad = [x['row'] for x in partA if x['r6_4'] == 'PASS' or x['r6_4_rc'] not in (0, 2)]
    require({'neg_mu', 'nan_mu'} <= set(r64_bad), 'F5 contrast not reproduced on R6.4: %s' % r64_bad)
    log('A: 6 F5 rows FAIL rc 2 (Turn 1687 agrees); R6.4 PASS or non-verdict on %s' % r64_bad)
    report['partA_f5_rows'] = {'rows': partA, 'r6_4_pass_or_crash': r64_bad}

    # Part B: Turn 1687 boundary rows
    e6, e9 = F(1, 10 ** 6), F(1, 10 ** 9)
    rows_in = [
        ('all_at_limits', ['11/10', str(C_STAR_PUB - R_MAX), '11/10', str(ALPHA_PUB), str(RHO_FD1_PUB)], 'PASS'),
        ('mu_over', ['11/10', str(C_STAR_PUB - R_MAX + e6), '1', '0', '1'], 'FAIL'),
        ('r_over', [str(R_MAX + e6), '0', '1', '0', '1'], 'FAIL'),
        ('rho_over', ['1', '0', str(R_MAX + e6), '0', '1'], 'FAIL'),
        ('alpha_over', ['1', '0', '1', str(ALPHA_PUB + e9), '1'], 'FAIL'),
        ('rfd_over', ['1', '0', '1', '0', str(RHO_FD1_PUB + e6)], 'FAIL'),
        ('typical', ['1.05', '0.02', '1.03', '0.0005', '1.04'], 'PASS'),
    ]
    partB = []
    for label, args, want in rows_in:
        v, rc, _ = run(me, ['--check', *args])
        vr, rcr, _ = run(RT1687, ['--check', *args])
        require(v == want and rc == (0 if want == 'PASS' else 2), '%s: R6.4.5 %s rc %d, want %s' % (label, v, rc, want))
        require(vr == want, '%s: Turn 1687 %s, want %s' % (label, vr, want))
        partB.append({'row': label, 'r6_4_5': v, 'turn1687': vr})
    log('B: 7 boundary rows agree with Turn 1687')
    report['partB_boundary_rows'] = partB

    # Part C: hostile strings and argument counts (R6.4.5 only; never crash)
    hostile = ['inf', '-inf', 'nan', 'NaN', '1e999999999', '1e-4000', '', ' ', '0x10', '1/0', '--1', '1/-2',
               '1.2.3', '1_000', 'one']
    partC = []
    for bad in hostile:
        v, rc, _ = run(me, ['--check', '1', bad, '1', '0', '1.04'])
        require(v == 'FAIL' and rc == 2, 'hostile %r: %s rc %d' % (bad, v, rc))
        partC.append(bad)
    for args in (['1', '0', '1', '0'], ['1', '0', '1', '0', '1', '1'], []):
        v, rc, _ = run(me, ['--check', *args])
        require(v == 'FAIL' and rc == 2, 'arg count %d: %s rc %d' % (len(args), v, rc))
    log('C: %d hostile strings + 3 argument counts -> FAIL rc 2, no traceback' % len(partC))
    report['partC_hostile'] = {'strings': partC, 'arg_counts': [4, 6, 0], 'all_fail_rc2': True}

    # Part D: in-process differential against Turn 1687's gate645
    rng = random.Random(16875)
    spec_fields = [(R_MAX, F(-1, 20), F(23, 20), 10 ** 6), (F(0), F(-3, 1000), F(1, 100), 10 ** 6),
                   (F(1), F(-1, 20), F(23, 20), 10 ** 6), (ALPHA_PUB, F(-1, 5000), F(1, 1000), 10 ** 7),
                   (RHO_FD1_PUB, F(-1, 20), F(13, 10), 10 ** 6)]

    def draw(i):
        c, lo, hi, d = spec_fields[i]
        k = rng.random()
        if i == 1 and k < 0.15:
            return str(C_STAR_PUB - R_MAX + F(rng.randint(-3, 3), d))
        if k < 0.3:
            return str(c + F(rng.randint(-3, 3), d))
        n = rng.randint(int(lo * d), int(hi * d))
        if k < 0.65:
            return '%d/%d' % (n, d)
        return ('%.' + str(len(str(d)) - 1) + 'f') % (n / d)

    mism, tally = [], {'PASS': 0, 'FAIL': 0}
    for _ in range(3000):
        args = [draw(i) for i in range(5)]
        a = gate645(args)
        b = RT.gate645(args)
        same = (a[0] == b[0] and [bool(x) for x in a[1].values()] == [bool(x) for x in b[1].values()]
                and [bool(x) for x in a[2].values()] == [bool(x) for x in b[2].values()])
        if not same:
            mism.append(args)
        tally[a[0]] += 1
    require(not mism, 'differential mismatches vs Turn 1687: %s' % mism[:3])
    require(tally['PASS'] >= 50 and tally['FAIL'] >= 50, 'differential coverage too thin: %s' % tally)
    log('D: 3000 random rows, 0 mismatches vs Turn 1687 gate645 (PASS %d / FAIL %d)' % (tally['PASS'], tally['FAIL']))
    report['partD_differential'] = {'rows': 3000, 'mismatches': 0, 'tally': tally, 'seed': 16875}

    # Part E: R6.4.5b trials mode
    def run_trials(obj):
        with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as fh:
            fh.write(obj if isinstance(obj, str) else json.dumps(obj))
            path = fh.name
        try:
            return run(me, ['--check-trials', path])
        finally:
            Path(path).unlink()

    corner_mu = ['0.004', '-0.002', '0.001', '0.003', '0.0025', '0.0005', '0.0035', '0.0035']
    require(sum(F(x) for x in corner_mu) / 8 == F(1, 500), 'corner trial mean != 1/500')
    corner = [['11/10', mu, '1', '0', '1.041531'] for mu in corner_mu]
    tol_r = ['1.05', '1.049', '1.051', '1.05', '1.048', '1.052', '1.05', '1.05']
    tol_mu = ['0.02', '-0.001', '0.03', '0.025', '0.018', '0.022', '0.019', '0.021']
    tolerant = [[r, mu, '1.03', '0.0005', '1.04'] for r, mu in zip(tol_r, tol_mu)]
    v_neg, _, _ = run(R64, ['--check', '11/10', '-1/500', '1', '0', '1.041531'])
    vc, rcc, dc = run_trials(corner)
    require(vc == 'FAIL' and rcc == 2 and dc['worst']['mu_ins'] == '1/250' and not dc['rules']['L1_disclosure_plus_insert'],
            'corner trials not rejected by L1: %s' % dc)
    vt, rct, dt = run_trials(tolerant)
    require(vt == 'PASS' and rct == 0, 'tolerant trials (one negative mu trial) rejected: %s' % dt)
    bad_sets = {'seven_trials': tolerant[:7], 'short_row': tolerant[:7] + [tolerant[7][:4]],
                'numeric_value': tolerant[:7] + [[1.05, '0.02', '1.03', '0.0005', '1.04']],
                'nan_trial': tolerant[:7] + [['nan', '0.02', '1.03', '0.0005', '1.04']],
                'neg_ratio_trial': tolerant[:7] + [['-1', '0.02', '1.03', '0.0005', '1.04']],
                'malformed_json': 'not json {'}
    for label, obj in bad_sets.items():
        vb, rcb, _ = run_trials(obj)
        require(vb == 'FAIL' and rcb == 2, 'trials %s: %s rc %d' % (label, vb, rcb))
    w_true = RT.worst_ratio(M, R_MAX + F(1, 500), M.REC_FD, M.W_ML, M.W_SLH)
    require(w_true > F(6, 5), 'corner true cost unexpectedly safe')
    rng2 = random.Random(1692)
    mono_pass = 0
    for _ in range(500):
        rows = []
        for _ in range(8):
            rows.append(['%d/1000000' % rng2.randint(900000, 1100000), '%d/1000000' % rng2.randint(-2000, 10000),
                         '%d/1000000' % rng2.randint(900000, 1100000), '%d/10000000' % rng2.randint(0, 8000),
                         '%d/1000000' % rng2.randint(1000000, 1250000)])
        v, _, _, _ = gate_trials(rows)
        if v == 'PASS':
            mono_pass += 1
            require(all(all(rules(*[F(x) for x in t]).values()) for t in rows), 'worst-vector PASS but a trial fails')
    require(mono_pass >= 50, 'monotonicity coverage too thin: %d' % mono_pass)
    log('E: R6.4 single-row -1/500 -> %s; trials corner FAIL (worst mu 1/250, L1); tolerant PASS; %d malformed sets FAIL; '
        'true corner worst %.9fx; %d/500 worst-PASS sets imply every trial PASS' % (v_neg, len(bad_sets), float(w_true), mono_pass))
    report['partE_trials'] = {'r6_4_single_row_neg_mu': v_neg, 'corner_trials': {'mu': corner_mu, 'verdict': vc,
                              'worst_mu': dc['worst']['mu_ins']}, 'tolerant_trials_with_negative_mu': vt,
                              'rejected_sets': sorted(bad_sets), 'corner_true_worst_block': round(float(w_true), 9),
                              'monotone_pass_sets': mono_pass}

    # Part F: false-pass probability model (illustrative, not an ARM64 measurement)
    h = C_STAR_PUB - R_MAX
    require(h == F(117, 125000), 'L1 headroom %s' % h)
    sigma = 0.002
    z = (float(h) - 0.002) / sigma
    p1 = 0.5 * (1 + math.erf(z / math.sqrt(2)))
    p8 = p1 ** 8
    require(p8 < 2 ** -8 and p1 > p8, 'model ordering')
    log('F: headroom %s; P(false PASS) single trial %.4f vs worst-of-8 %.2e (Gaussian sigma 0.2%%); median-0 bound 2^-8'
        % (h, p1, p8))
    report['partF_model'] = {'L1_headroom': str(h), 'true_mu': '1/500', 'sigma_assumed': sigma,
                             'p_false_pass_single': round(p1, 6), 'p_false_pass_worst_of_8': p8,
                             'distribution_free_bound': 'P <= 2^-8 if trial = true + noise with median 0',
                             'note': 'Illustrative noise model; ARM64 variance unmeasured'}

    runtime = time.monotonic() - T0
    require(runtime < 170, 'runtime budget exceeded (%.1f s)' % runtime)
    report.update({'status': 'PASS', 'runtime_s': round(runtime, 2), 'responds_to': 'Red-Team Turn 1687 (0304-R64-F5)',
                   'published': {'check_usage': '--check R685 MU RHO ALPHA RHO_FD1',
                                 'trials_usage': '--check-trials FILE.json (>= 8 paired trials)'},
                   'gate_d_ARM64': 'PENDING: rejudge T-0304D with --check-trials',
                   'scope': ('Tester-facing gate only; 0 consensus bytes. Exact rational arithmetic. The noise model in '
                             'part F is illustrative; no ARM64 timing measured.')})
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.4.5 F5 closed: 6 domain rows FAIL rc 2 (R6.4 PASS/crash on %s); 7 boundary rows + 3000 random rows '
          'match Turn 1687; %d hostile strings rejected; trials corner FAIL at worst mu 1/250, tolerant PASS; '
          'worst-of-8 false PASS %.2e vs %.4f single; %.1f s' % (r64_bad, len(partC), p8, p1, runtime))


if __name__ == '__main__':
    main()

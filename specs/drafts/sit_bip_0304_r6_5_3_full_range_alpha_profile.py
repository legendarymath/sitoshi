#!/usr/bin/env python3
'''SIT-BIP-0304 R6.5.3: derive FE-1 alpha from a work profile that reaches ENC_MAX_OP (closes Red-Team 0304-R652-F1).

0 consensus bytes. C_FE = 1,591 WU, ALPHA_PUB, RHO_FD1_PUB and C_STAR_BAND_PUB (R6.5.2) are unchanged. Only what a
gate (d) trial must report, and how the tester derives alpha, change.

Finding addressed. R6.5.2's L1 ceiling counts every above-band operand byte at slope alpha <= ALPHA_PUB, up to
ENC_MAX_OP. R6.5.1-d only required alpha to be measured up to the 685-byte band top, while the block that sets L1 uses
one operand far above it. A decoder that is cheap in band and expensive above the band therefore passes R6.5.2.

Normative text (evidence only, never a validation input):
  R6.5.3-a Work profile. Each trial is {'row': [r_fe_685, mu_ins, rho_ref, alpha, rho_fd1], 'profile': {L: r_FE(L)}}.
           The profile holds every operand length 685..874 (each band top up to 1,779 WU plus one byte) and
           ENC_MAX_OP. Every key lies in [685, ENC_MAX_OP], every value is a positive ratio, and
           profile[685] = r_fe_685. At least 8 trials (R6.4.5). Anything else is RESUBMIT.
  R6.5.3-b Derived alpha. alpha(T) = max(0, over measured L > T of (r(L) - r(T))/(L - T), and over each gap between
           consecutive measured lengths L_i < L_j (L_j - L_i > 1, L_i > T) of (max(r(L_i), r(L_j)) - r(T))/(L_i - T)).
           The self-reported alpha field is ignored. alpha_w(T) is the maximum over trials. L3 uses alpha_w(685).
  R6.5.3-c Bracket assumption. The gap term bounds unmeasured lengths only if decoder work inside a gap does not
           exceed the larger endpoint (implied by non-decreasing work). A per-byte profile has no gaps and needs
           no assumption.
  R6.5.3-d REPRICE. Least C in [1592, 1779] with alpha_w(C - 906) <= ALPHA_PUB and
           floor6(c_band(C, alpha_w(C - 906))) >= max_trials r(C - 906) + mu_w. None -> REJECT.
  R6.5.3-e L1 (C_STAR_BAND_PUB), L2, L4 and R5.4(a)/(c) unchanged. Supersedes R6.5.2 --decide.

Usage: --decide FILE.json  exit 0 ADOPT, 3 REPRICE, 2 REJECT, 4 RESUBMIT.
'''
import hashlib
import importlib.util
import json
import random
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
R652P = DR / 'sit_bip_0304_r6_5_2_above_band_filler_ceiling.py'
R5P = DR / 'sit_bip_0304_r5_per_check_charge_gate.py'
RTP = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_r652_f1_filler_domain_and_independent_band_audit.py'

C_FE, W_FIXED, C_CAP = 1591, 906, 1779
L_TOP0 = C_FE - W_FIXED
L_DENSE_HI = C_CAP - W_FIXED + 1
STAR_BAND_PUB = F(550467, 500000)
L1 = 'L1_disclosure_plus_insert'
EXIT = {'ADOPT': 0, 'REPRICE': 3, 'REJECT': 2, 'RESUBMIT': 4}


def log(m):
    print('[r6.5.3 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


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


def enc_max_op():
    line = next((s for s in R5P.read_text().splitlines() if s.startswith('MIN_OP, ENC_MAX_OP =')), None)
    require(line is not None, 'R5 operand bounds moved')
    return int(line.split('=')[1].split('#')[0].split(',')[1])


def setup():
    Q = load('r652_for_r653', R652P)
    S = Q.setup()
    S['Q'] = Q
    S['enc'] = enc_max_op()
    require(S['star'] == STAR_BAND_PUB, 'C_STAR_BAND_PUB moved: %s' % S['star'])
    require(L_TOP0 == 685 and S['enc'] > L_DENSE_HI, 'operand range moved')
    return S


def parse_profile(prof, parse, enc):
    if not isinstance(prof, dict) or not prof or len(prof) > 8192:
        return None
    out = {}
    for k, v in prof.items():
        if not isinstance(k, str) or not k.isdigit() or len(k) > 6:
            return None
        L = int(k)
        x = parse(v)
        if x is None or x <= 0 or L < L_TOP0 or L > enc:
            return None
        out[L] = x
    if enc not in out or any(L not in out for L in range(L_TOP0, L_DENSE_HI + 1)):
        return None
    return out


def alpha_from(prof, T, keys):
    rT = prof[T]
    a = F(0)
    for i, L in enumerate(keys):
        if L <= T:
            continue
        s = F(prof[L] - rT) / (L - T)
        if s > a:
            a = s
        if i + 1 < len(keys) and keys[i + 1] - L > 1:
            s = F(max(prof[L], prof[keys[i + 1]]) - rT) / (L - T)
            if s > a:
                a = s
    return a


def decide653(trials, S):
    G, Q, enc = S['G'], S['Q'], S['enc']
    apub = S['M'].ALPHA_PUB
    if not (isinstance(trials, list) and all(isinstance(t, dict) and set(t) == {'row', 'profile'} for t in trials)):
        return {'verdict': 'RESUBMIT', 'reason': 'each trial must be an object with exactly row and profile'}
    rows = [t['row'] for t in trials]
    if not all(isinstance(r, list) and len(r) == 5 and all(isinstance(x, str) for x in r) for r in rows):
        return {'verdict': 'RESUBMIT', 'reason': 'row must be 5 strings'}
    v, dom, ch, worst = G.gate_trials([[r[0], r[1], r[2], '0', r[4]] for r in rows])
    if not all(dom.values()):
        return {'verdict': 'RESUBMIT', 'failed_domain': sorted(k for k, x in dom.items() if not x)}
    profs = [parse_profile(t['profile'], G.parse, enc) for t in trials]
    if any(p is None for p in profs):
        return {'verdict': 'RESUBMIT', 'reason': 'profile must hold every length %d..%d and ENC_MAX_OP=%d with positive values'
                % (L_TOP0, L_DENSE_HI, enc)}
    if any(G.parse(r[0]) != p[L_TOP0] for r, p in zip(rows, profs)):
        return {'verdict': 'RESUBMIT', 'reason': 'r_fe_685 differs from the profile value at 685 B'}
    keys = [sorted(p) for p in profs]
    memo = {}

    def a_w(T):
        if T not in memo:
            memo[T] = max(alpha_from(p, T, k) for p, k in zip(profs, keys))
        return memo[T]

    worst = list(worst)
    worst[3] = a_w(L_TOP0)
    ch = G.rules(*worst)
    base = {'alpha_derived_685': str(worst[3]), 'alpha_derived_685_float': float(worst[3]),
            'worst': dict(zip(G.FIELDS, [str(x) for x in worst]))}
    hard = sorted(k for k, x in ch.items() if not x and k != L1)
    if hard:
        return dict(base, verdict='REJECT', failed_rules=hard)
    r, mu = worst[0], worst[1]
    if r + mu <= S['star']:
        return dict(base, verdict='ADOPT', C_FE=C_FE, L1_threshold=str(S['star']))
    bfc = {}
    for C in range(C_FE + 1, C_CAP + 1):
        T = C - W_FIXED
        a = a_w(T)
        if a > apub:
            continue
        if a not in bfc:
            bfc[a] = Q.band_fill(S['best'], S['D'], a)
        cb, _ = Q.c_band(bfc[a], S['LD'], C, S['room'])
        need = max(p[T] for p in profs) + mu
        if Q.floor6(cb) >= need:
            return dict(base, verdict='REPRICE', C_FE_prime=C, band_top_bytes=T, alpha_at_band_top=str(a),
                        need_at_C=str(need), L1_band_threshold_at_C=str(Q.floor6(cb)))
    return dict(base, verdict='REJECT', failed_rules=['L1_no_reprice_with_full_range_alpha'])


def make_trials(S, r, mu, slope, kink=None, slope2=None, grid=64, report_alpha=None, drop=None, top=None, shift685=None):
    enc = S['enc'] if top is None else top
    rows = S['R'].rows8(r, mu, a=(report_alpha or slope))
    Ls = set(range(L_TOP0, L_DENSE_HI + 1)) | set(range(L_DENSE_HI, enc + 1, grid)) | {enc}
    if drop is not None:
        Ls.discard(drop)
    sl = F(slope)
    sl2 = F(slope2) if slope2 is not None else F(0)
    out = []
    for row in rows:
        r0 = F(row[0])
        prof = {}
        for L in sorted(Ls):
            if kink is None or L <= kink:
                x = r0 + sl * (L - L_TOP0)
            else:
                x = r0 + sl * (kink - L_TOP0) + sl2 * (L - kink)
            prof[str(L)] = str(x)
        if shift685 is not None:
            prof[str(L_TOP0)] = str(r0 + F(shift685))
        out.append({'row': list(row), 'profile': prof})
    return out


def bracket_panel(enc):
    tops = (L_TOP0, 780, L_DENSE_HI - 1)
    over, n = F(1), 0
    for seed in range(24):
        rng = random.Random(0x653000 + seed)
        cuts = sorted(rng.sample(range(L_TOP0 + 1, enc), 3))
        slopes = [rng.randint(0, 900) for _ in range(4)]
        v = rng.randint(900000, 1100000)
        full = {}
        for L in range(L_TOP0, enc + 1):
            if L > L_TOP0:
                k = sum(1 for c in cuts if L > c)
                v += rng.randint(0, 2 * slopes[k])
            full[L] = v
        fk = sorted(full)
        for T in tops:
            rT, ex = full[T], F(0)
            for L in range(T + 1, enc + 1):
                s = F(full[L] - rT, L - T)
                if s > ex:
                    ex = s
            require(alpha_from(full, T, fk) == ex, 'per-byte profile != exact chord (seed %d, T %d)' % (seed, T))
            for g in (16, 64, 251):
                Ls = set(range(L_TOP0, L_DENSE_HI + 1)) | set(range(L_DENSE_HI, enc + 1, g)) | {enc}
                sub = {L: full[L] for L in Ls}
                b = alpha_from(sub, T, sorted(sub))
                require(b >= ex, 'bracket below exact chord (seed %d, T %d, grid %d)' % (seed, T, g))
                if ex > 0 and b / ex > over:
                    over = b / ex
                n += 1
    return n, over


def z3_bracket(monotone):
    T, Li, L, Lj = z3.Reals('T Li L Lj')
    rT, rLi, rL, rLj = z3.Reals('rT rLi rL rLj')
    s = z3.Solver()
    s.set('timeout', 30000)
    top = z3.If(rLi >= rLj, rLi, rLj)
    s.add(T < Li, Li < L, L < Lj, rL - rT > 0)
    if monotone:
        s.add(rLi <= rL, rL <= rLj)
    s.add((rL - rT) * (Li - T) > (top - rT) * (L - T))
    return str(s.check())


def kink_witness(S, w_long):
    best, D, LD, room = S['best'], S['D'], S['LD'], S['room']
    wt = W_FIXED + S['enc']
    lim = F(LD, D)
    top, arg = F(0), 0
    for k in range(0, room // wt + 1):
        val = k * w_long + F(int(best[room - k * wt]), D)
        if val > top:
            top, arg = val, k
    return top / lim * F(6, 5), arg, wt


def decide_mode(args):
    try:
        require(len(args) == 1, 'usage: --decide FILE.json')
        trials = json.loads(Path(args[0]).read_text())
        S = setup()
        out = decide653(trials, S)
    except SystemExit:
        raise
    except Exception:
        out = {'verdict': 'RESUBMIT', 'reason': 'unreadable file'}
    out['rule'] = 'SIT-BIP-0304 R6.5.3'
    print(json.dumps(out, sort_keys=True))
    sys.exit(EXIT[out['verdict']])


def main():
    if sys.argv[1:2] == ['--decide']:
        decide_mode(sys.argv[2:])
        return
    require(RTP.exists(), 'Red-Team R652-F1 audit missing')
    S = setup()
    Q, M, R = S['Q'], S['M'], S['R']
    enc = S['enc']
    report = {'spec': 'SIT-BIP-0304 R6.5.3: alpha derived from a work profile to ENC_MAX_OP; 0 consensus bytes',
              'source_sha256': sha(__file__), 'r6_5_2_sha256': sha(R652P), 'redteam_r652_f1_sha256': sha(RTP),
              'ENC_MAX_OP': enc, 'dense_range': [L_TOP0, L_DENSE_HI], 'C_STAR_BAND_PUB': str(S['star']),
              'ALPHA_PUB': str(M.ALPHA_PUB)}
    log('setup: ENC_MAX_OP %d, C_STAR_BAND_PUB %s' % (enc, S['star']))

    # Part A: decision scenarios
    scen = {
        'linear_grid64': (make_trials(S, '1.05', '0.02', '0.0005'), {'ADOPT'}),
        'linear_per_byte': (make_trials(S, '1.05', '0.02', '0.0005', grid=1), {'ADOPT'}),
        'kink_1484_grid64': (make_trials(S, '1.05', '0.02', '0.0005', kink=1484, slope2='0.0009'), {'REJECT'}),
        'kink_1484_per_byte': (make_trials(S, '1.05', '0.02', '0.0005', kink=1484, slope2='0.0009', grid=1), {'REJECT'}),
        'kink_self_report_low': (make_trials(S, '1.05', '0.02', '0.0005', kink=1484, slope2='0.0009',
                                             report_alpha='0.0001'), {'REJECT'}),
        'l1_only_per_byte': (make_trials(S, '1.09', '0.02', '0.0005', grid=1), {'REPRICE'}),
        'missing_byte_700': (make_trials(S, '1.05', '0.02', '0.0005', drop=700), {'RESUBMIT'}),
        'grid_stops_1484': (make_trials(S, '1.05', '0.02', '0.0005', top=1484), {'RESUBMIT'}),
        'r685_mismatch': (make_trials(S, '1.05', '0.02', '0.0005', shift685='0.001'), {'RESUBMIT'}),
        'seven_trials': (make_trials(S, '1.05', '0.02', '0.0005')[:7], {'RESUBMIT'}),
    }
    partA = {}
    for k, (tr, want) in scen.items():
        d = decide653(tr, S)
        require(d['verdict'] in want, '%s: got %s want %s (%s)' % (k, d['verdict'], want, d))
        partA[k] = d
    for k in ('kink_1484_grid64', 'kink_1484_per_byte', 'kink_self_report_low'):
        require('L3_slope' in partA[k]['failed_rules'], '%s not rejected on L3' % k)
    require(F(partA['linear_per_byte']['alpha_derived_685']) == F(1, 2000), 'per-byte linear alpha != 0.0005')
    a64 = F(partA['linear_grid64']['alpha_derived_685'])
    require(F(1, 2000) < a64 <= M.ALPHA_PUB, 'grid-64 bracket alpha out of range: %s' % a64)
    log('A: %s' % {k: v['verdict'] for k, v in partA.items()})

    # Part B: differential against R6.5.2
    kink_rows = [t['row'] for t in scen['kink_1484_grid64'][0]]
    old_kink = Q.decide652(kink_rows, S)
    require(old_kink['verdict'] == 'ADOPT', 'R6.5.2 does not ADOPT the kinked row on in-band alpha: %s' % old_kink)
    old_l1 = Q.decide652(R.rows8('1.09', '0.02'), S)
    require(old_l1['verdict'] == 'REPRICE', 'R6.5.2 l1_only moved: %s' % old_l1)
    require(old_l1['C_FE_prime'] == partA['l1_only_per_byte']['C_FE_prime'],
            'linear per-byte REPRICE %s != R6.5.2 %s' % (partA['l1_only_per_byte']['C_FE_prime'], old_l1['C_FE_prime']))
    log('B: kinked row R6.5.2 ADOPT -> R6.5.3 REJECT (alpha %.7f); linear REPRICE C=%d matches R6.5.2'
        % (partA['kink_1484_grid64']['alpha_derived_685_float'], old_l1['C_FE_prime']))
    report['partB_vs_r6_5_2'] = {'kink_r6_5_2': old_kink['verdict'], 'kink_r6_5_3': partA['kink_1484_grid64']['verdict'],
                                 'l1_only_C_r6_5_2': old_l1['C_FE_prime'],
                                 'l1_only_C_r6_5_3': partA['l1_only_per_byte']['C_FE_prime']}

    # Part C: block-level consequences
    rw, muw = F('1.05') + F(3, 10000), F('0.02') + F(3, 10000)
    ext = F(1, 2000) * (1484 - L_TOP0) + F(9, 10000) * (enc - 1484)
    ratio_k, k_arg, wt = kink_witness(S, rw + muw + ext)
    require(ratio_k > F(6, 5), 'kinked decoder witness does not exceed 1.2x: %s' % float(ratio_k))
    bf5 = Q.band_fill(S['best'], S['D'], F(1, 2000))
    ratio_lin, n_lin = Q.worst_block(S['best'], bf5, S['LD'], S['D'], C_FE, rw + muw, S['room'])
    require(ratio_lin <= F(6, 5), 'linear ADOPT row exceeds 1.2x: %s' % float(ratio_lin))
    log('C: kink witness %d x %d WU -> %.6fx; linear ADOPT row exact worst %.6fx (n=%d)'
        % (k_arg, wt, float(ratio_k), float(ratio_lin), n_lin))
    report['partC_blocks'] = {'kink_witness_disclosures': k_arg, 'kink_item_weight_wu': wt,
                              'kink_witness_ratio': float(ratio_k), 'kink_witness_exact': str(ratio_k),
                              'linear_adopt_worst_ratio': float(ratio_lin), 'linear_adopt_worst_n': n_lin}

    # Part D: bracket bound vs exact chord, and the stated assumption
    nb, over = bracket_panel(enc)
    spike = make_trials(S, '1.05', '0.02', '0.0005')[0]
    full = {L: F(S['G'].parse(spike['row'][0])) + F(1, 2000) * (L - L_TOP0) for L in range(L_TOP0, enc + 1)}
    full[970] += F(1, 2)
    sub = {L: full[L] for L in full if str(L) in spike['profile']}
    ex_sp = alpha_from(full, L_TOP0, sorted(full))
    br_sp = alpha_from(sub, L_TOP0, sorted(sub))
    require(970 not in sub and br_sp < ex_sp, 'spike check malformed')
    zm, zn = z3_bracket(True), z3_bracket(False)
    require(zm == 'unsat' and zn == 'sat', 'z3 bracket lemma: monotone %s, free %s' % (zm, zn))
    log('D: %d bracket cases >= exact chord (max overestimate %.4fx); non-monotone spike evades grid (%.6f < %.6f); z3 %s/%s'
        % (nb, float(over), float(br_sp), float(ex_sp), zm, zn))
    report['partD_bracket'] = {'cases': nb, 'max_overestimate': float(over), 'per_byte_equals_exact': True,
                               'nonmonotone_spike_bracket': float(br_sp), 'nonmonotone_spike_exact': float(ex_sp),
                               'z3_monotone': zm, 'z3_without_monotone': zn}

    # Part E: tester mode
    with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as fh:
        json.dump(scen['kink_1484_grid64'][0], fh)
        path = fh.name
    try:
        p = subprocess.run([sys.executable, '-B', str(Path(__file__).resolve()), '--decide', path],
                           cwd=str(ROOT), capture_output=True, text=True, timeout=300)
    finally:
        Path(path).unlink()
    out = json.loads(p.stdout.strip().splitlines()[-1])
    require(out['verdict'] == 'REJECT' and p.returncode == EXIT['REJECT'], '--decide kink rc %d %s' % (p.returncode, out))
    report['partE_tester_mode'] = {'kink_1484_grid64': {'rc': p.returncode, 'verdict': out['verdict']}}

    report['partA_scenarios'] = {k: {kk: vv for kk, vv in v.items() if kk != 'worst'} for k, v in partA.items()}
    runtime = time.monotonic() - T0
    require(runtime < 400, 'runtime %.1f s' % runtime)
    report.update({'status': 'PASS', 'runtime_s': round(runtime, 2), 'z3_version': z3.get_version_string(),
                   'scope': 'Exact rational knapsack in the R6.4 model (x86 stock weights, rho = RHO_FD1_PUB). Synthetic decoder '
                            'profiles only; no FE-1 decoder timing. The kink witness is a lower bound on the worst block. Gap '
                            'coverage rests on R6.5.3-c; per-byte profiles need no assumption. FE-1 is not in v0.9.'})
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.5.3 | kink@1484 R6.5.2 ADOPT -> R6.5.3 REJECT L3 (alpha %.6f > %.6f) | witness %d x %d WU %.5fx | '
          'grid64 linear alpha %.6f ADOPT | REPRICE C=%d == R6.5.2 | bracket %d cases, max %.3fx | z3 %s/%s | %.1f s'
          % (partA['kink_1484_grid64']['alpha_derived_685_float'], float(M.ALPHA_PUB), k_arg, wt, float(ratio_k),
             float(a64), old_l1['C_FE_prime'], nb, float(over), zm, zn, runtime))


if __name__ == '__main__':
    main()

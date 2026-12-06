#!/usr/bin/env python3
'''SIT-BIP-0304 R6.5.5: raise the FE-1 band-top charge C_FE from 1,591 to 1,602 WU to cover content uplift (answers the Turn 1954 REPRICE).

0 new consensus bytes. K_FE = 3 and the R6.5.4 alpha_env gate are unchanged.

Normative text:
  R6.5.5-a Charge. An FE-1 operand of L bytes (685 <= L <= ENC_MAX_OP = 3,585) is charged
           charge(L) = C_FE + 2 * (L - 685) WU with C_FE = 1,602.
  R6.5.5-b Uplift budget. U_max(C) is the largest per-disclosure band-top uplift u, in Falcon-verify units, such that
           every band-top count n with every extension byte count B the charge admits satisfies
           n * (C_STAR_BAND_PUB + u) + 3 * ALPHA_PUB * B <= 1.2 * 2,306.
  R6.5.5-c Choice. C_FE is the smallest integer with U_max(C_FE) >= 2 x the Turn 1954 worst-encoding uplift
           (bimodal, +123.38 ns at the 34,273.4 ns stock anchor). The factor 2 is pre-registered cross-host headroom.
  R6.5.5-d Gate. ADOPT requires alpha_env <= 10377/5000000 (R6.5.4-c), a fresh median uplift <= U_max/2 and every
           per-pass uplift <= U_max. A larger uplift gives REPRICE; a larger alpha_env gives REJECT.
  The per-byte coverage rule R6.5.3-g and the no-chord-floor rule R6.5.3-h remain in force.

Parts:
  A  exact U_max(C) for C = 1,591..1,610 by enumeration over every n; integer Z3 at U_max, U_max + 1e-9,
     2x Turn 1954 at C = 1,602 and 1,601, and Turn 1954 at 1,591.
  B  fresh same-host rerun of the R6.5.4 five-encoding sweep (all 2,901 lengths, 3 passes); R6.5.5-d evaluated.
'''
import hashlib
import importlib.util
import json
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
R654P = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_5_4_per_byte_surcharge_envelope.py'
C_FE_OLD, C_FE_NEW, HEAD = 1591, 1602, 2
U1954_NS = F('123.38')
ENC = 3585


def log(m):
    print('[r6.5.5 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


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


M = load('r654_for_655', R654P)
ROOM, LIM, STAR, L0 = M.ROOM, M.LIM, M.STAR, M.L_TOP0
ALPHA_G = M.K_FE * M.ALPHA_PUB
ANCHOR = M.T1165_STOCK_NS
U1954 = U1954_NS / ANCHOR
PROBES = (685, 874, 1484, 3585)


def charge(L, C=C_FE_NEW):
    return C + 2 * (L - L0)


def bmax(n, C):
    return min((ROOM - n * C) // 3, n * (ENC - L0))


def u_max(C):
    best, at = None, None
    for n in range(1, ROOM // C + 1):
        v = (LIM - ALPHA_G * bmax(n, C)) / n - STAR
        if best is None or v < best:
            best, at = v, n
    return best, at


def z3_over(C, u):
    n, B = z3.Ints('n B')
    s = z3.Solver()
    s.add(n >= 0, B >= 0, B <= n * (ENC - L0), C * n + 3 * B <= ROOM,
          M.zq(STAR + u) * z3.ToReal(n) + M.zq(ALPHA_G) * z3.ToReal(B) > M.zq(LIM))
    return str(s.check())


def part_a():
    require((M.C_FE, M.K_FE, ROOM) == (C_FE_OLD, 3, 3998982), 'R6.5.4 constants moved')
    require(ALPHA_G == F(10377, 5000000), 'alpha gate moved: %s' % ALPHA_G)
    require(LIM == F(13836, 5), 'LIM moved: %s' % LIM)
    require(STAR == F(550467, 500000), 'C_STAR_BAND_PUB moved')
    table, c1, c2 = {}, None, None
    for C in range(C_FE_OLD, C_FE_OLD + 20):
        u, at = u_max(C)
        table[C] = (u, at)
        if c1 is None and u >= U1954:
            c1 = C
        if c2 is None and u >= HEAD * U1954:
            c2 = C
    require(c2 == C_FE_NEW, 'smallest C with 2x headroom is %s, not %d' % (c2, C_FE_NEW))
    u_new, at_new = table[C_FE_NEW]
    u_prev, _ = table[C_FE_NEW - 1]
    u_old, at_old = table[C_FE_OLD]
    require(u_old >= 0, '1591 overruns at zero uplift')
    require(u_old < U1954, '1591 already covers the Turn 1954 uplift')
    require(u_prev < HEAD * U1954 <= u_new, 'minimality')
    z = {'new_at_umax': z3_over(C_FE_NEW, u_new),
         'new_at_umax_plus_1e-9': z3_over(C_FE_NEW, u_new + F(1, 10 ** 9)),
         'new_at_2x_t1954': z3_over(C_FE_NEW, HEAD * U1954),
         'prev_at_2x_t1954': z3_over(C_FE_NEW - 1, HEAD * U1954),
         'old_at_t1954': z3_over(C_FE_OLD, U1954),
         'old_at_zero': z3_over(C_FE_OLD, F(0))}
    want = {'new_at_umax': 'unsat', 'new_at_umax_plus_1e-9': 'sat', 'new_at_2x_t1954': 'unsat',
            'prev_at_2x_t1954': 'sat', 'old_at_t1954': 'sat', 'old_at_zero': 'unsat'}
    require(z == want, 'z3 %s' % z)
    return {
        'u1954_fu': str(U1954), 'u1954_fu_float': float(U1954),
        'smallest_C_1x': c1, 'smallest_C_2x': c2,
        'u_max_by_C': {str(C): {'fu': float(u), 'ns_at_anchor': float(u * ANCHOR), 'binding_n': at}
                       for C, (u, at) in table.items()},
        'u_max_new_exact': str(u_new), 'u_max_new_ns': float(u_new * ANCHOR), 'binding_n_new': at_new,
        'u_max_old_ns': float(u_old * ANCHOR), 'u_max_prev_ns': float(u_prev * ANCHOR),
        'headroom_new_over_t1954': float(u_new / U1954),
        'charges_new_wu': {str(L): charge(L) for L in PROBES},
        'charges_old_wu': {str(L): charge(L, C_FE_OLD) for L in PROBES},
        'z3': z, 'z3_version': z3.get_version_string(),
    }


def part_b(u_new):
    fe = M.load('fe1_for_655', M.FE1P)
    r653 = M.load('r653_for_655', M.R653P)
    x86 = M.load('x86_for_655', M.X86P)
    rt = M.load('rtf2_for_655', M.RTF2P)
    S = r653.setup()
    require(S['enc'] == ENC, 'ENC_MAX_OP moved: %s' % S['enc'])
    b = M.part_b(S, fe, x86, rt)
    up = b['band_top_uplift']
    anchor = F(str(b['stock_ns']['anchor_used']))
    u_med = F(str(round(up['median_ns'], 3))) / anchor
    u_pass = F(str(max(up['per_pass_ns']))) / anchor
    a_env = F(b['alpha_env_exact'])
    g1 = a_env <= ALPHA_G
    g2a = u_med <= u_new / HEAD
    g2b = u_pass <= u_new
    verdict = 'REJECT' if not g1 else ('ADOPT' if (g2a and g2b) else 'REPRICE')
    return {
        'alpha_env': float(a_env), 'alpha_env_argmax_L': b['alpha_env_argmax_L'], 'alpha_gate': float(ALPHA_G),
        'worst_encoding': up['worst_encoding'], 'uplift_median_ns': up['median_ns'],
        'uplift_per_pass_ns': up['per_pass_ns'], 'uplift_median_fu': float(u_med), 'uplift_max_pass_fu': float(u_pass),
        'budget_half_fu': float(u_new / HEAD), 'budget_fu': float(u_new),
        'stock_ns': b['stock_ns'], 'host': b['host'],
        'slowest_encoding_count_by_length': b['slowest_encoding_count_by_length'],
        'gate': {'G1_alpha_env': bool(g1), 'G2a_median_within_half_budget': bool(g2a), 'G2b_every_pass_within_budget': bool(g2b)},
        'r654_verdict_same_run_at_1591': b['verdict'],
        'verdict': verdict,
        'scope': b['scope'],
    }


def main():
    a = part_a()
    log('A: U_max 1591 %.2f ns | 1601 %.2f ns | 1602 %.2f ns (%.3fx Turn 1954) | min C 1x %d 2x %d | z3 ok' % (
        a['u_max_old_ns'], a['u_max_prev_ns'], a['u_max_new_ns'], a['headroom_new_over_t1954'],
        a['smallest_C_1x'], a['smallest_C_2x']))
    b = part_b(F(a['u_max_new_exact']))
    log('B: alpha_env %.6f | uplift %s %+.2f ns vs half-budget %.2f ns -> %s' % (
        b['alpha_env'], b['worst_encoding'], b['uplift_median_ns'],
        b['budget_half_fu'] * float(ANCHOR), b['verdict']))
    runtime = time.monotonic() - T0
    require(runtime < 280, 'runtime %.1f s' % runtime)
    report = {'spec': 'SIT-BIP-0304 R6.5.5: C_FE = 1,602 WU band-top content reprice; K_FE = 3; 0 consensus bytes',
              'source_sha256': sha(__file__), 'r6_5_4_sha256': sha(R654P),
              'C_FE_old': C_FE_OLD, 'C_FE_new': C_FE_NEW, 'headroom_factor': HEAD,
              'partA_uplift_budget': a, 'partB_fresh_sweep': b,
              'status': 'PASS', 'runtime_s': round(runtime, 2)}
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.5.5 | C_FE %d -> %d | U_max %.2f ns (%.3fx T1954 123.38 ns); 1601 %.2f ns; 1591 %.2f ns | z3 ok | '
          'fresh alpha_env %.6f, uplift %s %+.2f ns -> %s | %.1f s' % (
              C_FE_OLD, C_FE_NEW, a['u_max_new_ns'], a['headroom_new_over_t1954'], a['u_max_prev_ns'],
              a['u_max_old_ns'], b['alpha_env'], b['worst_encoding'], b['uplift_median_ns'], b['verdict'], runtime))


if __name__ == '__main__':
    main()

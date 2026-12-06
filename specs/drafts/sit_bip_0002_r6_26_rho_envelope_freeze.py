#!/usr/bin/env python3
"""SIT-BIP-0002 R6.26 -- rho-envelope freeze of the v0.8 PQ check price table.

Normative content (no consensus bytes change versus R6.25):
  1. The frozen rows are unchanged: ML-DSA-44 3256 WU, Falcon-512 1446 WU,
     Falcon-padded-512 1446 WU, SLH-DSA-SHA2-128s 6721 WU. A check's effective
     charge is max(witness weight, row).
  2. H = floor(4,000,000 / 8,094) = 494 SLH-DSA reference checks. The block
     CPU cap is 1.2*H = 592.8 SLH-equivalent verifications.
  3. rho envelope: for each row, take the worst measured verify-time ratio
     rho = t_check / t_SLH over R6.25's four OpenSSL profiles (Turn 1358) and
     Red-Team R625-F1's four liboqs builds (Turn 1365), including
     SHA-NI without AVX2.
  4. Re-price trigger: rho_trig = min(frozen*CAP/(4e6*1.25), CAP/(1.25*N)),
     where N = floor(4e6/effective). If a reproducible measurement on a
     consumer CPU class exceeds rho_trig, the row is raised to
     C = ceil(4e6*rho*1.25/CAP). Raising a charge only shrinks the set of valid
     blocks, so the change is a soft fork. Rows are never lowered in v0.8.
  5. The pricing loop closes here (turn 6 of 6). Further rho data comes from
     federation bounties and is checked against the triggers.
"""
import json
import math
import sys
from fractions import Fraction as Fr

import z3

BLOCK_WU = 4_000_000
SLH_REF_INPUT_WU = 8_094
H = BLOCK_WU // SLH_REF_INPUT_WU
CAP = Fr(6, 5) * H
MU = Fr(1, 4)

ROWS = {
    'ML-DSA-44': {'frozen_wu': 3256, 'witness_wu_min': 2423},
    'Falcon-512': {'frozen_wu': 1446, 'witness_wu_min': 669},
    'Falcon-padded-512': {'frozen_wu': 1446, 'witness_wu_min': 669},
}
SLH = {'frozen_wu': 6721, 'witness_wu_min': 7859}
PQ = list(ROWS)

# Measured rho (t_check / t_SLH, native loop, one pinned core).
# r625_star = R6.25 per-row maximum over its 4 OpenSSL profiles (Turn 1358).
# The other four profiles are Red-Team R625-F1 builds (Turn 1365).
PROFILES = {
    'r625_star':     {'ML-DSA-44': '0.0372', 'Falcon-512': '0.1026', 'Falcon-padded-512': '0.0878'},
    'sys_default':   {'ML-DSA-44': '0.0373', 'Falcon-512': '0.0878', 'Falcon-padded-512': '0.0875'},
    'native_build':  {'ML-DSA-44': '0.0429', 'Falcon-512': '0.0882', 'Falcon-padded-512': '0.0877'},
    'shani_no_avx2': {'ML-DSA-44': '0.1716', 'Falcon-512': '0.0886', 'Falcon-padded-512': '0.0885'},
    'no_accel':      {'ML-DSA-44': '0.1706', 'Falcon-512': '0.0869', 'Falcon-padded-512': '0.0864'},
}
# Red-Team's published headroom (rho_break / rho), used as a cross-check.
REDTEAM_HEADROOM = {
    'sys_default':   {'ML-DSA-44': 12.96, 'Falcon-512': 2.44, 'Falcon-padded-512': 2.45},
    'native_build':  {'ML-DSA-44': 11.25, 'Falcon-512': 2.43, 'Falcon-padded-512': 2.44},
    'shani_no_avx2': {'ML-DSA-44': 2.81, 'Falcon-512': 2.42, 'Falcon-padded-512': 2.42},
    'no_accel':      {'ML-DSA-44': 2.83, 'Falcon-512': 2.46, 'Falcon-padded-512': 2.48},
}


def eff(row):
    return max(row['frozen_wu'], row['witness_wu_min'])


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def z3_over_cap(rhos):
    """sat iff some integer mix of PQ + SLH checks fits 4e6 WU and exceeds CAP."""
    s = z3.Solver()
    n = {k: z3.Int('n_' + k.replace('-', '_')) for k in PQ}
    n_slh = z3.Int('n_slh')
    for v in list(n.values()) + [n_slh]:
        s.add(v >= 0)
    s.add(z3.Sum([n[k] * eff(ROWS[k]) for k in PQ]) + n_slh * eff(SLH) <= BLOCK_WU)
    cpu = z3.Sum([z3.ToReal(n[k]) * q(rhos[k]) for k in PQ]) + z3.ToReal(n_slh)
    s.add(cpu > q(CAP))
    r = s.check()
    model = None
    if r == z3.sat:
        m = s.model()
        model = {k: m.eval(n[k]).as_long() for k in PQ}
        model['SLH'] = m.eval(n_slh).as_long()
    return str(r), model


def main():
    assert H == 494, H
    assert CAP == Fr(2964, 5)

    rows = {}
    for k in PQ:
        e = eff(ROWS[k])
        N = BLOCK_WU // e
        rb = CAP / N
        rm = CAP / ((1 + MU) * N)
        trig_row = Fr(ROWS[k]['frozen_wu']) * CAP / (BLOCK_WU * (1 + MU))
        trig = min(rm, trig_row)
        env_prof = max(PROFILES, key=lambda p: Fr(PROFILES[p][k]))
        env = Fr(PROFILES[env_prof][k])
        req = math.ceil(BLOCK_WU * env * (1 + MU) / CAP)
        rows[k] = {
            'effective_wu': e, 'checks_per_block': N,
            'rho_break_1p2H': round(float(rb), 6), 'rho_margin_25': round(float(rm), 6),
            'rho_trigger': round(float(trig), 6),
            'rho_envelope': float(env), 'rho_envelope_profile': env_prof,
            'headroom_to_cap': round(float(rb / env), 3),
            'headroom_to_trigger': round(float(trig / env), 3),
            'required_wu_at_envelope_mu25': req,
            'frozen_wu': ROWS[k]['frozen_wu'],
            'margin_ok': env <= trig,
        }
        assert req <= ROWS[k]['frozen_wu'], (k, req)
        assert env <= trig, (k, float(env), float(trig))

    # Red-Team R625-F1 boundary figures for the 1446 WU Falcon row.
    f = rows['Falcon-512']
    assert f['checks_per_block'] == 2766
    assert round(f['rho_break_1p2H'], 4) == 0.2143
    assert round(f['rho_margin_25'], 4) == 0.1715
    assert rows['ML-DSA-44']['checks_per_block'] == 1228

    # SLH anchor caveat carried from R6.25.
    n_slh = BLOCK_WU // eff(SLH)
    slh_floor = math.ceil(BLOCK_WU / CAP)
    assert n_slh == 508 and n_slh < CAP
    assert slh_floor == 6748 and SLH['frozen_wu'] < slh_floor <= eff(SLH)

    # Cross-check Red-Team headroom figures (1% relative tolerance).
    xcheck = {}
    for p, hs in REDTEAM_HEADROOM.items():
        for k, exp in hs.items():
            got = float(Fr(rows[k]['rho_break_1p2H']) / Fr(PROFILES[p][k]))
            assert abs(got - exp) / exp < 0.01, (p, k, got, exp)
            xcheck[p + '/' + k] = round(got, 3)

    z = {}
    for p, rh in PROFILES.items():
        z['profile_' + p] = z3_over_cap({k: Fr(v) for k, v in rh.items()})[0]
    env = {k: Fr(str(rows[k]['rho_envelope'])) for k in PQ}
    z['envelope'] = z3_over_cap(env)[0]
    z['envelope_x1.25_margin'] = z3_over_cap({k: v * (1 + MU) for k, v in env.items()})[0]

    h_min = min(Fr(rows[k]['rho_break_1p2H']) / env[k] for k in PQ)
    z['global_scale_0.99_hmin'] = z3_over_cap({k: v * h_min * Fr(99, 100) for k, v in env.items()})[0]
    hi, hi_model = z3_over_cap({k: v * h_min * Fr(101, 100) for k, v in env.items()})
    z['global_scale_1.01_hmin'] = hi

    per_row = {}
    for k in PQ:
        rb = CAP / rows[k]['checks_per_block']
        lo_r = dict(env); lo_r[k] = rb * Fr(99, 100)
        hi_r = dict(env); hi_r[k] = rb * Fr(101, 100)
        per_row[k] = {'0.99': z3_over_cap(lo_r)[0], '1.01': z3_over_cap(hi_r)[0]}

    ok = all(v == 'unsat' for kk, v in z.items() if kk != 'global_scale_1.01_hmin')
    ok = ok and hi == 'sat'
    ok = ok and all(v['0.99'] == 'unsat' and v['1.01'] == 'sat' for v in per_row.values())

    out = {
        'spec': 'SIT-BIP-0002 R6.26 rho-envelope freeze (pricing loop 6/6)',
        'H': H, 'cap_slh_equiv': float(CAP), 'mu': float(MU),
        'rows': rows,
        'slh_anchor': {'checks_per_block': n_slh, 'block_vs_1p2H': round(n_slh / float(CAP), 3),
                       'floor_wu_rho1': slh_floor, 'frozen_wu': SLH['frozen_wu'],
                       'effective_wu': eff(SLH)},
        'redteam_headroom_recomputed': xcheck,
        'global_h_min': round(float(h_min), 4),
        'z3': z, 'z3_hi_witness_mix': hi_model, 'z3_per_row_boundary': per_row,
        'scope': ('Inputs are x86 measurements from Turns 1358 and 1365; ARM64, Apple Silicon '
                  'and RISC-V are unmeasured and are bounded only by the triggers. '
                  'Consensus bytes are unchanged.'),
        'status': 'PASS' if ok else 'FAIL',
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    if not ok:
        print('FAIL: R6.26 envelope check failed')
        return 1
    print('PASS: R6.26 frozen table holds on 5 x86 profiles (Z3 unsat incl. x1.25 margin); '
          'triggers ML-DSA-44 %.4f, Falcon-512 %.4f, Falcon-padded-512 %.4f; '
          'h_min %.3f; per-row 0.99 unsat / 1.01 sat; pricing loop frozen for v0.8'
          % (rows['ML-DSA-44']['rho_trigger'], rows['Falcon-512']['rho_trigger'],
             rows['Falcon-padded-512']['rho_trigger'], float(h_min)))
    return 0


if __name__ == '__main__':
    sys.exit(main())

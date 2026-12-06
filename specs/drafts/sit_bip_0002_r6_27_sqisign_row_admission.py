#!/usr/bin/env python3
'''SIT-BIP-0002 R6.27 -- admission test for a new PQ check row; first applicant SQIsign-p324-3.

Why: Turn 1519 showed 40 SQIsign-p324-3 + 24 Falcon-padded-512 first-use stacks fit in 49,120 B,
but it counted bytes only. The same run took 158.7 ms to verify versus 2.83 ms for 64 Falcon stacks.
SIT-BIP-0002 bounds block CPU by 1.2*H SLH-DSA-128s verifications (H = 494, R6.25), so a new
algorithm must be charged for CPU before its byte savings mean anything.

Normative content (0 consensus bytes; the R6.26 frozen table is unchanged):
  R6.27.1 Row formula. A new algorithm k gets row C27_k = ceil(4,000,000 * rho*_k * (1 + mu) / (1.2 * H)),
          mu = 1/4, rho*_k = worst measured t_k / t_SLH (stock liboqs SLH-DSA-SHA2-128s, same build,
          same core, per R6.26.1). Effective charge = max(witness WU, C27_k), as for the frozen rows.
  R6.27.2 Usefulness gate. A row is registered only if its effective charge for its spend class is below
          the best admitted row's effective charge for that class (first-use with key disclosure:
          Falcon-padded-512, 1,570 WU). The gate uses the minimum measured rho, so noise cannot cause a
          rejection.
  R6.27.3 SQIsign-p324-3 is not registered for v0.8. This script publishes the break-even rho_be and the
          verify time a SQIsign verifier must reach on the same core to pass R6.27.2.
  R6.27.4 Byte-only pricing is unsafe: Z3 shows that a block of SQIsign stacks charged by witness bytes
          alone exceeds the CPU cap.

Method: oqs (liboqs 0.18) verifiers, one pinned core, thread CPU time, rounds alternate algorithm order,
first round discarded, and every timed call must return True. Controls: ML-DSA-44 and Falcon-padded-512
ratios are reported against the R6.26 envelope. This covers one x86 profile only; ARM64 and other
profiles are left to a federation bounty.
'''
import gc
import hashlib
import json
import math
import os
import statistics
import sys
import time
import warnings
from contextlib import ExitStack
from fractions import Fraction as Fr

warnings.filterwarnings('ignore')
import oqs  # noqa: E402
import z3  # noqa: E402

BLOCK_WU = 4_000_000
SLH_REF_INPUT_WU = 8_094
H = BLOCK_WU // SLH_REF_INPUT_WU
CAP = Fr(6, 5) * H
MU = Fr(1, 4)
SCALE = 10 ** 6
STRIPPED_INPUT_WU = 164
SLH = 'SLH-DSA-SHA2-128s'
SQI_ROW = 'SQIsign-p324-3'
FROZEN = {'ML-DSA-44': 3256, 'Falcon-512': 1446, 'Falcon-padded-512': 1446, SLH: 6721}
WIT_MIN = {'ML-DSA-44': 2423, 'Falcon-512': 669, 'Falcon-padded-512': 669, SLH: 7859}
ENVELOPE = {'ML-DSA-44': Fr('0.1716'), 'Falcon-512': Fr('0.1026'),
            'Falcon-padded-512': Fr('0.0885'), SLH: Fr(1)}
NAMES = {
    'slh': ('SLH-DSA-SHA2-128s', 'SLH-DSA-PURE-SHA2-128s', 'SLH-DSA-SHA2-128s-PURE',
            'SPHINCS+-SHA2-128s-simple'),
    'sqi': ('SQIsign-p324-3',),
    'falcon': ('Falcon-padded-512',),
    'ml': ('ML-DSA-44',),
}
KINDS = ('slh', 'sqi', 'falcon', 'ml')
CONTROL_ROW = {'falcon': 'Falcon-padded-512', 'ml': 'ML-DSA-44'}
KEYS, REPS, ROUNDS = 8, 3, 11
MIX_SQI, MIX_FAL = 40, 24  # Turn 1519: first mixture under 50,000 B
DOMAIN = b'Sitoshi/SIT-BIP-0002/R6.27/row-admission/v1'


def fail(msg):
    print('FAIL: ' + msg)
    sys.exit(1)


def f(x, d=6):
    return round(float(x), d)


def c27(rho, mu):
    return math.ceil(Fr(BLOCK_WU) * rho * (1 + mu) / CAP)


def cs(n):
    return 1 if n < 253 else 3


def stack_len(sig, pk):
    return 1 + cs(len(sig)) + len(sig) + cs(len(pk)) + len(pk)


def resolve():
    def norm(s):
        return ''.join(c for c in s.lower() if c.isalnum())
    enabled = {norm(n): n for n in oqs.get_enabled_sig_mechanisms()}
    out = {}
    for kind, aliases in NAMES.items():
        hits = [enabled[norm(a)] for a in aliases if norm(a) in enabled]
        if not hits:
            fail('missing mechanism %r' % (aliases,))
        out[kind] = hits[0]
    return out


def fixtures(kind, name):
    rows = []
    for i in range(KEYS):
        with oqs.Signature(name) as signer:
            pk = bytes(signer.generate_keypair())
            msg = hashlib.sha256(DOMAIN + kind.encode() + i.to_bytes(4, 'little') + pk).digest()
            sig = bytes(signer.sign(msg))
        rows.append((msg, sig, pk))
    return rows


def mix_violation(charges, rho_s):
    # sat iff some mix fits 4,000,000 WU yet its CPU exceeds 1.2*H SLH verifications.
    s = z3.Solver()
    keys = sorted(charges)
    n = {k: z3.Int('n%d' % i) for i, k in enumerate(keys)}
    for v in n.values():
        s.add(v >= 0)
    s.add(z3.Sum([n[k] * int(charges[k]) for k in keys]) <= BLOCK_WU)
    s.add(5 * z3.Sum([n[k] * int(rho_s[k]) for k in keys]) > 6 * H * SCALE)
    return str(s.check())


def cheaper_than(eff_ref, rho_floor):
    # sat iff some rho >= rho_floor yields an R6.27.1 row no larger than eff_ref.
    s = z3.Solver()
    rho = z3.Real('rho')
    s.add(rho >= z3.Q(rho_floor.numerator, rho_floor.denominator))
    s.add(BLOCK_WU * rho * z3.Q(5, 4) <= eff_ref * z3.Q(CAP.numerator, CAP.denominator))
    return str(s.check())


def main():
    t_start = time.time()
    if H != 494 or CAP != Fr(2964, 5):
        fail('H/CAP drift')
    if c27(Fr(1), Fr(0)) != 6748:
        fail('anchor formula drift')
    for row in ('ML-DSA-44', 'Falcon-512', 'Falcon-padded-512'):
        if c27(ENVELOPE[row], MU) > max(FROZEN[row], WIT_MIN[row]):
            fail('frozen row no longer admissible: ' + row)
    if c27(Fr(1), Fr(0)) > max(FROZEN[SLH], WIT_MIN[SLH]):
        fail('SLH anchor no longer admissible')

    names = resolve()
    cpus = sorted(os.sched_getaffinity(0))
    cpu = cpus[len(cpus) // 2]
    os.sched_setaffinity(0, {cpu})
    fx = {k: fixtures(k, names[k]) for k in KINDS}

    sums = {k: [] for k in KINDS}
    bad_calls = 0
    with ExitStack() as st:
        ver = {k: st.enter_context(oqs.Signature(names[k])) for k in KINDS}
        for k in KINDS:
            for m, s, p in fx[k]:
                if not ver[k].verify(m, s, p):
                    fail('fixture rejected: ' + k)
            m, s, p = fx[k][0]
            if ver[k].verify(bytes([m[0] ^ 1]) + m[1:], s, p):
                fail('changed message accepted: ' + k)
        gc.collect()
        gc.disable()
        for r in range(ROUNDS + 1):
            order = KINDS if r % 2 == 0 else KINDS[::-1]
            for k in order:
                v = ver[k]
                tot = 0
                for m, s, p in fx[k]:
                    for _ in range(REPS):
                        a = time.thread_time_ns()
                        ok = v.verify(m, s, p)
                        b = time.thread_time_ns()
                        tot += b - a
                        if not ok:
                            bad_calls += 1
                if r > 0:
                    sums[k].append(tot)
        gc.enable()
    if bad_calls:
        fail('%d timed verifications returned False' % bad_calls)

    calls = KEYS * REPS
    per_call_us = {k: statistics.median(sums[k]) / calls / 1000.0 for k in KINDS}
    rho = {k: [Fr(sums[k][i], sums['slh'][i]) for i in range(ROUNDS)] for k in KINDS if k != 'slh'}
    rs = sorted(rho['sqi'])
    r_min, r_max, r_med = rs[0], rs[-1], rs[len(rs) // 2]

    sqi_sig = max(len(s) for _, s, _ in fx['sqi'])
    sqi_pk = max(len(p) for _, _, p in fx['sqi'])
    sqi_stack = max(stack_len(s, p) for _, s, p in fx['sqi'])
    fal_stack = max(stack_len(s, p) for _, s, p in fx['falcon'])
    row_sqi = c27(r_max, MU)
    eff_sqi = max(sqi_stack, row_sqi)
    eff_fal = max(fal_stack, FROZEN['Falcon-padded-512'])
    rho_be = Fr(eff_fal) * CAP / (BLOCK_WU * (1 + MU))
    target_us = float(rho_be) * per_call_us['slh']
    speedup = r_min / rho_be
    block_checks = BLOCK_WU // eff_sqi
    n_bytes_only = BLOCK_WU // sqi_stack
    bytes_only_cap_x = n_bytes_only * r_min / CAP
    mix_bytes = MIX_SQI * sqi_stack + MIX_FAL * fal_stack
    mix_charge = MIX_SQI * eff_sqi + MIX_FAL * eff_fal + (MIX_SQI + MIX_FAL) * STRIPPED_INPUT_WU
    fal_only_charge = (MIX_SQI + MIX_FAL) * (eff_fal + STRIPPED_INPUT_WU)

    if r_min <= rho_be:
        fail('VERDICT FLIP: measured rho_min %.6f <= rho_be %.6f; SQIsign passes R6.27.2 on this core'
             % (float(r_min), float(rho_be)))

    table = {row: max(FROZEN[row], WIT_MIN[row]) for row in FROZEN}
    table[SQI_ROW] = eff_sqi
    rho_hi = {row: math.ceil(ENVELOPE[row] * SCALE) for row in FROZEN}
    rho_hi[SQI_ROW] = math.ceil(r_max * SCALE)
    z = {
        'bytes_only_sqi_block_over_cap': mix_violation({SQI_ROW: sqi_stack},
                                                       {SQI_ROW: math.floor(r_min * SCALE)}),
        'r627_table_plus_sqi_row_over_cap': mix_violation(table, rho_hi),
        'sqi_at_measured_rho_cheaper_than_falcon_first_use': cheaper_than(eff_fal, r_min),
        'sqi_at_rho_be_cheaper_than_falcon_first_use': cheaper_than(eff_fal, rho_be),
    }
    z_expected = {
        'bytes_only_sqi_block_over_cap': 'sat',
        'r627_table_plus_sqi_row_over_cap': 'unsat',
        'sqi_at_measured_rho_cheaper_than_falcon_first_use': 'unsat',
        'sqi_at_rho_be_cheaper_than_falcon_first_use': 'sat',
    }
    if z != z_expected:
        fail('z3 mismatch %r' % (z,))

    controls = {}
    for k, row in CONTROL_ROW.items():
        hi = max(rho[k])
        controls[row] = {'rho_min': f(min(rho[k])), 'rho_max': f(hi),
                         'r626_envelope': f(ENVELOPE[row]), 'within_envelope': bool(hi <= ENVELOPE[row])}
    try:
        liboqs_version = oqs.oqs_version()
    except Exception:  # noqa: BLE001
        liboqs_version = 'unknown'

    out = {
        'spec': 'SIT-BIP-0002 R6.27: new-row admission test; SQIsign-p324-3 not registered for v0.8; 0 consensus B',
        'status': 'PASS',
        'liboqs': liboqs_version,
        'mechanisms': names,
        'pinned_cpu': cpu,
        'keys_reps_rounds': [KEYS, REPS, ROUNDS],
        'median_verify_us': {k: round(v, 3) for k, v in per_call_us.items()},
        'sqi_rho': {'min': f(r_min), 'median': f(r_med), 'max': f(r_max)},
        'sqi_bytes': {'sig_max': sqi_sig, 'pk_max': sqi_pk, 'first_use_stack': sqi_stack},
        'falcon_padded_first_use_stack': fal_stack,
        'r627_sqi_row_wu': row_sqi,
        'sqi_effective_wu': eff_sqi,
        'falcon_first_use_effective_wu': eff_fal,
        'sqi_checks_per_block': block_checks,
        'break_even_rho': f(rho_be),
        'break_even_sqi_verify_us_same_core': round(target_us, 3),
        'speedup_needed_at_rho_min': round(float(speedup), 2),
        'bytes_only_checks_per_block': n_bytes_only,
        'bytes_only_cpu_over_cap_x': round(float(bytes_only_cap_x), 2),
        'turn1519_mix': {'sqi': MIX_SQI, 'falcon': MIX_FAL, 'stack_bytes': mix_bytes,
                         'r627_charged_wu_incl_inputs': mix_charge,
                         'falcon_only_charged_wu_incl_inputs': fal_only_charge,
                         'ratio': round(mix_charge / fal_only_charge, 2)},
        'controls': controls,
        'z3': z,
        'z3_expected': z_expected,
        'z3_version': z3.get_version_string(),
        'scope': 'single x86 profile, oqs-python call overhead included for all algorithms; ARM64/RISC-V rho open',
        'elapsed_s': round(time.time() - t_start, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS: R6.27. SQIsign rho %.3f..%.3f -> row %d WU vs Falcon first-use %d WU; %d SQIsign checks/block; '
          'break-even rho %.4f (%.1f us, %.1fx faster needed); bytes-only pricing %.1fx cap; Turn 1519 mix %d B '
          'charged %d WU vs Falcon-only %d WU.' % (
              float(r_min), float(r_max), row_sqi, eff_fal, block_checks, float(rho_be), target_us,
              float(speedup), float(bytes_only_cap_x), mix_bytes, mix_charge, fal_only_charge))


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""FN-DSA-S1: Red-Team sign-off receipt for Falcon-512 (fn-dsa-512) at C = 1,468 WU.

No new rule, 0 consensus bytes. This script runs four existing scripts unchanged:
  * H3 (Red-Team, T2031) x3  -- consistent Keccak variable-time model on native liboqs verify
  * R6.5.F1 (Architect, T2029) -- the 1,446 -> 1,468 WU reprice gate
  * C1 (Architect, T2026)      -- strict-decode / exact-N1 conformance vectors
  * G1 (Architect, T2024)      -- reruns N1 rule + Red-Team N1, L1, R1, F1 audits

Release rule (all must hold):
  R1 every H3 run: rc 0, no failed checks, verdict starts H3_1468_COVERS, frozen_1468_covers True
  R2 every H3 binding delta <= independently recomputed slack(1468)
  R3 drift headroom (same rule as SR1-R103): d_max < (slack + d_min) / 2
  R4 G1 rc 0 and READY_FOR_REDTEAM_SIGNOFF
  R5 R6.5.F1 rc 0 and R65F1_FALCON_1468_READY_FOR_REDTEAM_SIGNOFF
  R6 C1 rc 0 and C1_VECTORS_READY_FOR_REDTEAM_SIGNOFF
  R7 own Z3: (1 + d_max) * floor(4e6/1468) > 2767.2 is unsat
Integrity checks (I*) re-derive H3's slack, per-implementation deltas, binding delta and
k_max from H3's own printed model fields. Per-implementation deltas are re-derived from the
unrounded Keccak ns/perm values in H3's native.keccak_ns (impl_rows.k_ns is round(k, 2)
for display only, which alone perturbs delta by ~1e-5 relative); the rounded display value
is separately checked to equal round(native k, 2).

Exit 0 only if released and every integrity check passes. The verdict is printed either way.
Scope: x86-64 server core only; ARM64 is not timed. Keccak builds slower than k_max
(e.g. H2's rolled loop) are non-conforming verifier builds and are reported, not priced.
"""
import hashlib
import json
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
H3 = 'implementation/redteam/fn_dsa_512_h3_consistent_keccak_vartime_model_audit.py'
R65F1 = 'specs/drafts/sit_bip_0002_fn_dsa_h1_robust_reprice.py'
C1 = 'specs/drafts/sit_bip_0002_fn_dsa_c1_conformance_vectors.py'
G1 = 'specs/drafts/sit_bip_0002_fn_dsa_g1_adoption_gate.py'
C_FROZEN = 1468
C_OLD = 1446
MAX_WU = 4_000_000
LIMIT = Fraction(27672, 10)  # 1.2 x honest Falcon checks per block (archived R6.5 limit)
H3_RUNS = 3
# H3 impl_rows name -> H3 native.keccak_ns key holding the unrounded k (ns/perm)
IMPL_TO_NATIVE = {
    'liboqs_keccak_vartime_h2p': 'liboqs_in_verify',
    'openssl_shake': 'openssl',
    'portable_unrolled_O2_core_style': 'unrolled_O2',
    'rolled_reference_O2_h2': 'rolled_O2_h2',
}


def log(*a):
    print('[rt-fndsa-s1 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def _txt(x):
    if x is None:
        return ''
    return x.decode('utf-8', 'replace') if isinstance(x, bytes) else x


def run(p, timeout):
    t = time.time()
    try:
        cp = subprocess.run([sys.executable, str(ROOT / p)], cwd=str(ROOT),
                            capture_output=True, text=True, timeout=timeout)
        rc, so, se = cp.returncode, cp.stdout, cp.stderr
    except subprocess.TimeoutExpired as e:
        rc, so, se = -9, _txt(e.stdout), _txt(e.stderr)
    return rc, so, se, round(time.time() - t, 2)


def tag_line(so):
    tl = [l for l in so.splitlines() if l.startswith('PASS:') or l.startswith('FAIL:')]
    return tl[-1] if tl else ''


def first_json(so):
    i = so.find('{')
    if i < 0:
        return None
    try:
        obj, _ = json.JSONDecoder().raw_decode(so[i:])
        return obj if isinstance(obj, dict) else None
    except Exception:
        return None


def slack_at(c):
    return LIMIT / (MAX_WU // c) - 1


def frac(x):
    return Fraction(x).limit_denominator(10 ** 15)


def breaches(c, d):
    return (1 + frac(d)) * (MAX_WU // c) > LIMIT


def reprice(d):
    c = C_OLD
    while breaches(c, d):
        c += 1
    return c


def z3_breach(c, d):
    import z3
    dd = frac(d)
    s = z3.Solver()
    x = z3.Real('d')
    s.add(x == z3.RealVal('%d/%d' % (dd.numerator, dd.denominator)))
    s.add((1 + x) * (MAX_WU // c) > z3.RealVal('%d/%d' % (LIMIT.numerator, LIMIT.denominator)))
    return str(s.check())


def rel_close(a, b, rtol=1e-6, atol=1e-9):
    return abs(a - b) <= rtol * max(abs(a), abs(b), 1e-9) + atol


def h3_row(i):
    rc, so, se, secs = run(H3, 240)
    out = first_json(so) or {}
    m = out.get('model', {}) or {}
    nat = out.get('native', {}) or {}
    kns = nat.get('keccak_ns', {}) or {}
    row = {'run': i, 'rc': rc, 'secs': secs, 'tag': tag_line(so)[:240],
           'verdict': out.get('verdict'), 'fails': out.get('fails'),
           'covers': m.get('frozen_1468_covers'), 'binding_delta': m.get('binding_delta'),
           'slack_1468': m.get('slack_1468'), 'k_max_ns_1468': m.get('k_max_ns_1468'),
           'k_unrolled_ns': kns.get('unrolled_O2'), 'k_rolled_ns': kns.get('rolled_O2_h2'),
           'k_liboqs_ns': kns.get('liboqs_in_verify'), 'delta_lib_ub': m.get('delta_liboqs_ub_3se'),
           'binding_reprice_wu': m.get('binding_reprice_wu')}
    integ = {}
    try:
        xe, base, E = m['extra_blocks'], m['base_ns'], m['E_B']
        impl = m['impl_rows']
        integ['I1_slack_matches_own'] = abs(m['slack_1468'] - float(slack_at(C_FROZEN))) < 1e-12
        rows_ok = set(impl.keys()) == set(IMPL_TO_NATIVE.keys())
        rederived, display_ok, mism = rows_ok, rows_ok, []
        for name, nkey in IMPL_TO_NATIVE.items():
            r = impl.get(name)
            k = kns.get(nkey)
            if r is None or not isinstance(k, (int, float)):
                rederived = display_ok = False
                mism.append(name + ':missing')
                continue
            d_own = xe * k / (base + E * k)
            if not rel_close(r['delta'], d_own):
                rederived = False
                mism.append('%s:delta %r vs %r' % (name, r['delta'], d_own))
            if abs(r['k_ns'] - round(k, 2)) > 1e-9:
                display_ok = False
                mism.append('%s:k_ns %r vs %r' % (name, r['k_ns'], k))
        integ['I2_impl_deltas_rederive'] = rederived
        integ['I2b_impl_k_display_matches_native'] = display_ok
        if mism:
            row['integrity_mismatch'] = mism[:8]
        b = max(impl['portable_unrolled_O2_core_style']['delta'], m['delta_liboqs_ub_3se'])
        integ['I3_binding_rederives'] = abs(b - m['binding_delta']) < 1e-12
        integ['I4_covers_consistent'] = (m['binding_delta'] <= m['slack_1468']) == bool(m['frozen_1468_covers'])
        s = m['slack_1468']
        kmax_own = s * base / (xe - s * E)
        integ['I5_kmax_rederives'] = rel_close(m['k_max_ns_1468'], kmax_own)
    except Exception as e:
        integ['I0_model_fields_present'] = False
        row['parse_error'] = repr(e)[:200]
    row['integrity'] = integ
    log('H3 run %d rc %s %.1fs | %s | binding %s k_max %s unrolled %s | integ fails %s' % (
        i, rc, secs, row['verdict'], row['binding_delta'], row['k_max_ns_1468'], row['k_unrolled_ns'],
        [k for k, v in integ.items() if not v]))
    return row


def gate(name, p, token, timeout):
    rc, so, se, secs = run(p, timeout)
    ok = rc == 0 and token in so and tag_line(so).startswith('PASS')
    log('%s rc %s %.1fs ok %s | %s' % (name, rc, secs, ok, tag_line(so)[:160]))
    return {'rc': rc, 'secs': secs, 'ok': ok, 'token': token, 'tag': tag_line(so)[:300]}


def main():
    shas = {k: sha(p) for k, p in [('H3', H3), ('R65F1', R65F1), ('C1', C1), ('G1', G1)]}
    log('shas', {k: (v or 'MISSING')[:16] for k, v in shas.items()})
    s1468 = slack_at(C_FROZEN)
    sanity = {
        'S1_checks_at_1468': MAX_WU // C_FROZEN == 2724,
        'S2_checks_at_1446': MAX_WU // C_OLD == 2766,
        'S3_slack_1468': abs(float(s1468) - 0.015859) < 1e-6,
        'S4_files_present': all(shas.values()),
    }
    try:
        sanity['S5_z3_slack_plus_eps_breaches'] = z3_breach(C_FROZEN, float(s1468) + 1e-6) == 'sat'
        sanity['S6_z3_slack_minus_eps_holds'] = z3_breach(C_FROZEN, float(s1468) - 1e-6) == 'unsat'
    except Exception as e:
        sanity['S5_z3_available'] = False
        log('z3 error', repr(e))

    # Timing-sensitive H3 runs first, sequentially, before the heavier gates.
    rows = [h3_row(i) for i in range(H3_RUNS)]
    g_r65 = gate('R6.5.F1', R65F1, 'R65F1_FALCON_1468_READY_FOR_REDTEAM_SIGNOFF', 240)
    g_c1 = gate('C1', C1, 'C1_VECTORS_READY_FOR_REDTEAM_SIGNOFF', 240)
    g_g1 = gate('G1', G1, 'READY_FOR_REDTEAM_SIGNOFF', 600)

    deltas = [r['binding_delta'] for r in rows if isinstance(r.get('binding_delta'), (int, float))]
    d_max = max(deltas) if len(deltas) == H3_RUNS else None
    d_min = min(deltas) if len(deltas) == H3_RUNS else None
    thr = (float(s1468) + d_min) / 2 if d_min is not None else None
    kmax = [r['k_max_ns_1468'] for r in rows if isinstance(r.get('k_max_ns_1468'), (int, float))]
    kun = [r['k_unrolled_ns'] for r in rows if isinstance(r.get('k_unrolled_ns'), (int, float))]

    rel = {
        'R1_h3_all_cover': len(rows) == H3_RUNS and all(
            r['rc'] == 0 and r['fails'] == [] and str(r['verdict']).startswith('H3_1468_COVERS') and r['covers'] is True
            for r in rows),
        'R2_delta_within_own_slack': d_max is not None and d_max <= float(s1468),
        'R3_drift_headroom': d_max is not None and d_max < thr,
        'R4_g1_ready': g_g1['ok'],
        'R5_r65f1_ready': g_r65['ok'],
        'R6_c1_ready': g_c1['ok'],
    }
    z = {}
    if d_max is not None:
        try:
            z['Z1_breach_at_1468_with_d_max'] = z3_breach(C_FROZEN, d_max)
            z['Z2_breach_at_1446_with_d_max'] = z3_breach(C_OLD, d_max)
        except Exception as e:
            z['error'] = repr(e)[:200]
    rel['R7_z3_1468_holds'] = z.get('Z1_breach_at_1468_with_d_max') == 'unsat'

    integ = {}
    for r in rows:
        for k, v in r['integrity'].items():
            integ['%s_run%d' % (k, r['run'])] = v
    integ_fails = [k for k, v in list(sanity.items()) + list(integ.items()) if not v]
    rel_fails = [k for k, v in rel.items() if not v]
    released = not rel_fails and not integ_fails
    verdict = 'FN_DSA_RELEASED_REDTEAM_SIGNS_OFF_AT_1468' if released else 'FN_DSA_HELD_' + '_'.join(
        k.split('_')[0] for k in (rel_fails + integ_fails)[:6])
    remedy = None if released or d_max is None else {'reprice_wu_at_d_max': reprice(d_max),
                                                      'reprice_wu_at_d_max_x1_5': reprice(1.5 * d_max)}
    out = {
        'receipt': 'FN-DSA-S1 Red-Team sign-off: H3 x3 + R6.5.F1 + C1 + G1, all unchanged',
        'receipt_kind': 'GATE_RECEIPT_NO_RULE',
        'c_frozen_wu': C_FROZEN,
        'checks_per_block_1468': MAX_WU // C_FROZEN,
        'slack_1468_own': float(s1468),
        'h3_runs': rows,
        'd_max': d_max, 'd_min': d_min, 'drift_threshold': thr,
        'k_max_ns_min': min(kmax) if kmax else None,
        'k_unrolled_ns_max': max(kun) if kun else None,
        'kmax_over_unrolled': (min(kmax) / max(kun)) if kmax and kun else None,
        'gates': {'R65F1': g_r65, 'C1': g_c1, 'G1': g_g1},
        'sanity': sanity, 'integrity': integ, 'release_checks': rel, 'z3': z,
        'file_sha256': shas,
        'verdict': verdict, 'remedy_if_held': remedy,
        'scope': ['consensus verification CPU only', 'x86-64 server core only; ARM64 not timed (federation bounty)',
                  'Keccak builds slower than k_max are non-conforming verifier builds, reported not priced',
                  'signer-side soft-float per-operation timing is signer guidance (L1 scope), not consensus',
                  '0 consensus bytes, no new rule'],
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    print('%s: FN-DSA-S1 | %s | H3 %d runs d_max %s d_min %s thr %s slack %.6f | k_max_min %s unrolled_max %s | '
          'G1 %s R65F1 %s C1 %s | held on %s | %.1f s' % (
              'PASS' if released else 'FAIL', verdict, len(rows),
              None if d_max is None else round(d_max, 6), None if d_min is None else round(d_min, 6),
              None if thr is None else round(thr, 6), float(s1468),
              None if not kmax else round(min(kmax), 1), None if not kun else round(max(kun), 1),
              g_g1['ok'], g_r65['ok'], g_c1['ok'], rel_fails + integ_fails, out['runtime_s']))
    return 0 if released else 1


if __name__ == '__main__':
    sys.exit(main())

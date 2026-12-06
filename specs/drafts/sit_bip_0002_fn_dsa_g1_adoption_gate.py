#!/usr/bin/env python3
"""SIT-BIP-0002 FN-DSA G1: adoption gate for Falcon-padded-512 consensus verification.

No new rule. 0 consensus bytes. The gate bundles the evidence already on the board:
  - Architect N1 rule (T2014): exact >=36-bit or saturating norm accumulator.
  - Red-Team N1 audit (T2020): max norm^2 ~ 2^34.32, int32 wrap accepts ~50% junk.
  - Red-Team L1 audit (T2022): rejection-round counts need > 2^64 signatures.
  - Red-Team R1 audit (T2011): no key-dependent signing time on hardware-FPU x86.
  - Red-Team F1 audit: witness re-encoding malleability.
Each script runs unchanged and must exit 0 with no failed checks. The gate also
checks the accumulator bounds independently with exact integers and Z3.

Scope: consensus VERIFICATION of 666-byte Falcon-padded-512 witnesses. L1 does not
cover per-operation soft-float timing on signers, so that stays wallet guidance
(constant-time emulated float, or an integer-only signer) and is not a consensus
requirement. Verdict READY_FOR_REDTEAM_SIGNOFF; status moves only on Red-Team sign-off.
"""
import hashlib, json, os, subprocess, sys, time
from z3 import Int, Solver, Or, And, sat, unsat

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
N, Q, NORM_BOUND = 512, 12289, 34034726
S1_MAX, S2_MAX = (Q - 1) // 2, 2047
RUNS = [
    ('N1_rule', 'specs/drafts/sit_bip_0002_fn_dsa_n1_norm_accumulator_rule.py'),
    ('N1_audit', 'implementation/redteam/fn_dsa_512_n1_accumulator_width_audit.py'),
    ('L1_audit', 'implementation/redteam/fn_dsa_512_l1_sampler_iteration_count_leak_audit.py'),
    ('R1_audit', 'implementation/redteam/fn_dsa_512_r1_keyed_signing_timing_audit.py'),
    ('F1_audit', 'implementation/redteam/fn_dsa_512_f1_witness_reencoding_malleability_audit.py'),
]
T0 = time.time()


def log(m):
    print(f'[fn-dsa-g1 {time.time() - T0:7.2f}s] {m}', file=sys.stderr, flush=True)


def run(rel):
    p = os.path.join(ROOT, rel)
    if not os.path.exists(p):
        return dict(exists=False, rc=None, out='', secs=0.0, sha256=None, err_tail='')
    t = time.time()
    try:
        r = subprocess.run([sys.executable, p], cwd=ROOT, capture_output=True, text=True, timeout=1500)
        rc, out, err = r.returncode, r.stdout, r.stderr
    except subprocess.TimeoutExpired:
        rc, out, err = 'timeout', '', ''
    sha = hashlib.sha256(open(p, 'rb').read()).hexdigest()
    return dict(exists=True, rc=rc, out=out, err_tail=err[-300:], secs=round(time.time() - t, 2), sha256=sha)


def pass_lines(out):
    return [l for l in out.splitlines() if l.startswith('PASS')]


def fail_lines(out):
    return [l for l in out.splitlines() if l.startswith('FAIL')]


def parse_json(out):
    lines = out.splitlines()
    for l in lines:
        s = l.strip()
        if s.startswith('{') and s.endswith('}'):
            try:
                return json.loads(s)
            except Exception:
                pass
    starts = [i for i, l in enumerate(lines) if l.strip() == '{']
    ends = [i for i, l in enumerate(lines) if l.strip() == '}']
    if starts and ends and ends[-1] > starts[0]:
        try:
            return json.loads(chr(10).join(lines[starts[0]:ends[-1] + 1]))
        except Exception:
            pass
    return None


def z3_lemmas():
    out = {}
    a, b = Int('a'), Int('b')
    s = Solver()
    s.add(a >= 0, a <= N * S1_MAX ** 2, b >= 0, b <= N * S2_MAX ** 2, a + b >= 2 ** 35)
    out['Z1_norm_reaches_2^35'] = str(s.check())
    S, k, w = Int('S'), Int('k'), Int('w')
    mx = N * S1_MAX ** 2 + N * S2_MAX ** 2
    s = Solver()
    s.add(S > NORM_BOUND, S <= mx, S == k * 2 ** 32 + w, w >= 0, w < 2 ** 32,
          Or(w <= NORM_BOUND, w >= 2 ** 31))
    out['Z2_int32_signed_wrap_accepts_junk'] = str(s.check())
    s = Solver()
    acc = Int('acc')
    s.add(S > NORM_BOUND, S <= mx, Or(And(S >= 2 ** 32 - 1, acc == 2 ** 32 - 1), And(S < 2 ** 32 - 1, acc == S)),
          acc <= NORM_BOUND)
    out['Z3_saturating_accepts_junk'] = str(s.check())
    s = Solver()
    s.add(S >= 0, S <= mx, S >= 2 ** 63)
    out['Z4_int64_overflow'] = str(s.check())
    return out


Z_EXPECTED = {'Z1_norm_reaches_2^35': 'unsat', 'Z2_int32_signed_wrap_accepts_junk': 'sat',
              'Z3_saturating_accepts_junk': 'unsat', 'Z4_int64_overflow': 'unsat'}


def main():
    res = {}
    for name, rel in RUNS:
        r = run(rel)
        res[name] = r
        pl = pass_lines(r['out'])
        log(f"{name} rc {r['rc']} secs {r['secs']} | {pl[-1][:200] if pl else 'no PASS line'}")
    checks = {}
    r = res['N1_rule']
    j = parse_json(r['out'])
    if j is not None:
        rate = j.get('int32_accept_rate', -1)
        checks['G1_n1_rule_pass'] = (r['rc'] == 0 and j.get('result') == 'PASS' and j.get('fails') == []
                                     and j.get('liboqs_accepts') == 0 and j.get('replay_accepts') == 0
                                     and isinstance(rate, (int, float)) and 0.40 <= rate <= 0.60)
    else:
        checks['G1_n1_rule_pass'] = r['rc'] == 0 and '"result": "PASS"' in r['out']
    r = res['N1_audit']
    pl = pass_lines(r['out'])
    j = parse_json(r['out'])
    ok = r['rc'] == 0 and bool(pl) and 'failed []' in pl[-1]
    if j is not None and 'accept_rates' in j:
        ar = j['accept_rates']
        ok = ok and ar.get('exact') == 0.0 and 0.40 <= ar.get('int32_signed_wrap', -1) <= 0.60
    checks['G2_redteam_n1_pass'] = ok
    r = res['L1_audit']
    pl = pass_lines(r['out'])
    checks['G3_redteam_l1_pass'] = r['rc'] == 0 and bool(pl) and 'failed []' in pl[-1]
    for g, name in (('G4_redteam_r1_rc0', 'R1_audit'), ('G5_redteam_f1_rc0', 'F1_audit')):
        r = res[name]
        checks[g] = r['exists'] and r['rc'] == 0 and not fail_lines(r['out'])
    mx = N * S1_MAX ** 2 + N * S2_MAX ** 2
    z = z3_lemmas()
    checks['G6_bounds_and_z3'] = (mx == 21472739840 and 2 ** 34 <= mx < 2 ** 35 and z == Z_EXPECTED)
    fails = [k for k, v in checks.items() if not v]
    verdict = 'READY_FOR_REDTEAM_SIGNOFF' if not fails else 'HELD'
    report = {
        'spec': 'SIT-BIP-0002 FN-DSA G1 adoption gate', 'consensus_bytes': 0, 'new_rule': False,
        'max_norm_sq': mx, 'max_norm_log2': round(__import__('math').log2(mx), 4), 'z3': z, 'z3_expected': Z_EXPECTED,
        'runs': {k: {'rc': v['rc'], 'secs': v['secs'], 'sha256': v['sha256'],
                     'pass_line': (pass_lines(v['out']) or [''])[-1][:240],
                     'err_tail': v['err_tail'] if v['rc'] != 0 else ''} for k, v in res.items()},
        'checks': checks, 'fails': fails, 'verdict': verdict,
        'scope': ['consensus verification only', 'signer per-op soft-float timing is wallet guidance',
                  'exact >=36-bit or saturating accumulator required (N1)'],
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1))
    tag = 'PASS' if not fails else 'FAIL'
    print(f"{tag}: FN-DSA-G1 | {len(checks) - len(fails)}/{len(checks)} checks | failed {fails} | max norm^2 2^{report['max_norm_log2']} | {verdict} | {report['runtime_s']} s")
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

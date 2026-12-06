#!/usr/bin/env python3
'''SIT-BIP-0304 R6.5.9a: build-matrix disposition of the frozen FE-1 x86 price (0 consensus bytes).

R6.5.9 froze C_FE = 1,602 WU on x86 with pre-registered repricing triggers:
  (i)   a conforming build/host with U = bind + max(0, 2*median slowdown) > U_mix(1,602) = 251.21 ns
  (ii)  a non-x86 result from V2 bounty T-FE1-PORT-01 over that budget
  (iii) a Red-Team equivalence or race counterexample against fe1r_decode_acc
Red-Team then timed the frozen kernel on the builds Core actually ships:
  T1992 (0304-R659-F5): gcc -O2 / -O3 with Core hardening (worst +0.72 ns)
  T1993 (0304-R659-F5b): clang -O2 plain and Core-hardened (about -473 ns, i.e. faster)

R6.5.9a is NOT a revision of the R6.5 price, so the convergence timebox is respected. It does three things:
  a. Reruns F5b live and requires a clean verdict: clang tested, both clang builds present, hardened clang
     canary emitted, 0 writable statics, 0 oracle mismatches on all builds.
  b. Proves with integer Z3 (picoseconds) that bind + worst excess <= 251.21 ns, and reports remaining headroom.
  c. Adds normative clarification R6.5.9-f: C_FE is priced on the SLOWEST conforming build among Core's
     release toolchains (gcc for Linux and mingw-w64 Windows, clang for macOS). A faster toolchain never lowers
     C_FE. The measured clang speedup is therefore recorded but changes no price.
Exit 1 on any trigger, missing clang, or nonconformance (fail closed).
'''
import hashlib
import json
import math
import subprocess
import sys
import time
from pathlib import Path

import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
F5B = ROOT / 'implementation/redteam/sit_bip_0304_r659_f5b_clang_build_closure.py'
F5 = ROOT / 'implementation/redteam/sit_bip_0304_r659_f5_core_hardened_clang_build_audit.py'
R659 = ROOT / 'specs/drafts/sit_bip_0304_r6_5_9_fe1_x86_freeze.py'
C_FE = 1602
BIND_PS = 34975
BUDGET_PS = 251210
REQ_BUILDS = {'gcc-O2-core-hardened', 'gcc-O3-core-hardened', 'clang-O2', 'clang-O2-core-hardened'}
FAILS = []


def log(m):
    print('[r6.5.9a %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def need(c, m):
    if not c:
        FAILS.append(m)
        log('FAIL ' + m)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def finish(extra):
    out = dict(extra)
    out['fails'] = FAILS
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['runtime_s'] = round(time.monotonic() - T0, 2)
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: R6.5.9a | ' + ' ; '.join(FAILS))
        sys.exit(1)


def main():
    for p in (F5B, F5, R659):
        if not p.exists():
            FAILS.append('missing ' + str(p))
    if FAILS:
        finish({})
    manifest = {p.name: sha(p) for p in (F5B, F5, R659)}
    t659 = R659.read_text()
    need('C_FE = 1602' in t659 or '1602' in t659, 'R6.5.9 no longer states C_FE 1602')

    log('running F5b live (clang search may download the ziglang wheel)')
    try:
        p = subprocess.run([sys.executable, str(F5B)], cwd=str(ROOT), capture_output=True, text=True, timeout=1500)
    except subprocess.TimeoutExpired:
        FAILS.append('F5b timed out')
        finish({'manifest': manifest})
    out = p.stdout
    pass_line = next((l for l in out.splitlines() if l.startswith('PASS: 0304-R659-F5b')), '')
    log('F5b rc %d | %s' % (p.returncode, pass_line[:240]))
    if p.returncode != 0 or not pass_line:
        FAILS.append('F5b rc %d: %s' % (p.returncode, (out + p.stderr)[-600:]))
        finish({'manifest': manifest})
    try:
        rep = json.loads(out[out.index('{'):out.rindex('}') + 1])
    except Exception as e:
        FAILS.append('cannot parse F5b summary: %r' % (e,))
        finish({'manifest': manifest})

    verdict = rep.get('verdict', '')
    need(verdict == 'FREEZE_1602_HOLDS_GCC_AND_CLANG_CORE_HARDENED', 'F5b verdict %s' % verdict)
    need(not rep.get('missing_clang_builds'), 'missing clang builds %s' % rep.get('missing_clang_builds'))
    need(rep.get('clang_hardened_canary_present') is True, 'hardened clang emitted no canary')
    cb = rep.get('clang_builds', {})
    for t, b in cb.items():
        need(not b.get('lint_writable'), '%s writable statics %s' % (t, b.get('lint_writable')))
        need(b.get('mismatch') == 0, '%s oracle mismatch %s' % (t, b.get('mismatch')))

    worst = rep.get('overall_worst_excess', {})
    worst_ns = float(worst.get('ns', 1e9))
    exc_ps = int(math.ceil(worst_ns * 1000 - 1e-9))
    u_ns = rep.get('u_bind_ns')
    need(abs(float(rep.get('u_mix_1602_ns', 0)) - 251.21) < 0.01, 'U_mix moved: %s' % rep.get('u_mix_1602_ns'))
    need(int(rep.get('c_required_wu', 0)) == C_FE, 'C_req %s != 1602' % rep.get('c_required_wu'))
    zr5 = rep.get('z3', {})
    need(zr5.get('at_1602') == 'unsat', 'F5 z3 at_1602 = %s' % zr5.get('at_1602'))

    # clang vs priced gcc medians
    clang_rows = rep.get('clang_timing_vs_priced_gcc', {})
    speed = {}
    for t, row in clang_rows.items():
        for k, v in (row or {}).items():
            b, g = float(v['build_median_ns']), float(v['priced_median_ns'])
            speed['%s/%s' % (t, k)] = {'clang_ns': b, 'gcc_priced_ns': g, 'ratio': round(b / g, 4),
                                       'excess_ns': v['excess_ns']}
    need(len(speed) >= 4, 'expected 4 clang timing cells, got %d' % len(speed))
    clang_faster = all(s['ratio'] < 1.0 for s in speed.values())

    # Z3 (integer picoseconds)
    z = {}
    e = z3.Int('e')
    s = z3.Solver(); s.add(e == exc_ps, BIND_PS + e > BUDGET_PS); z['L1_worst_build_overruns_1602'] = str(s.check())
    s = z3.Solver(); s.add(e >= 0, e <= BUDGET_PS - BIND_PS, BIND_PS + e > BUDGET_PS); z['L2_any_excess_in_headroom_overruns'] = str(s.check())
    s = z3.Solver(); s.add(e == BUDGET_PS - BIND_PS + 1, BIND_PS + e > BUDGET_PS); z['L3_headroom_plus_1ps_overruns'] = str(s.check())
    # R6.5.9-f: price = max over conforming builds; a faster build (negative uplift) cannot lower it
    u = z3.IntVector('u', 5)
    price = z3.Int('price')
    s = z3.Solver()
    s.add([x >= 0 for x in u])
    s.add(price >= BIND_PS + u[0], *[price >= BIND_PS + x for x in u[1:]])
    s.add(u[0] == exc_ps, price < BIND_PS + exc_ps)
    z['L4_slowest_build_rule_underprices'] = str(s.check())
    need(z['L1_worst_build_overruns_1602'] == 'unsat', 'L1 sat')
    need(z['L2_any_excess_in_headroom_overruns'] == 'unsat', 'L2 sat')
    need(z['L3_headroom_plus_1ps_overruns'] == 'sat', 'L3 unsat')
    need(z['L4_slowest_build_rule_underprices'] == 'unsat', 'L4 sat')
    remaining_ps = BUDGET_PS - BIND_PS - exc_ps

    triggers = {
        '(i) conforming build over budget': 'NOT_FIRED' if BIND_PS + exc_ps <= BUDGET_PS else 'FIRED',
        '(ii) non-x86 T-FE1-PORT-01': 'PENDING_BOUNTY',
        '(iii) equivalence/race counterexample': 'NOT_FIRED' if verdict.startswith('FREEZE') else 'FIRED',
    }
    need('FIRED' not in triggers.values(), 'trigger fired %s' % triggers)
    log('worst %s %.3f ns | remaining %d ps | clang faster %s | z3 %s' % (worst.get('cell'), worst_ns, remaining_ps,
                                                                       clang_faster, z))
    rule = {
        'R6.5.9-f': ('C_FE is priced on the slowest conforming build among Core release toolchains (gcc for Linux and '
                     'mingw-w64 Windows, clang for macOS), each with Core default hardening. A faster toolchain never '
                     'lowers C_FE; only triggers (i)-(iii) reopen it.'),
        'R6.5.9-g': ('Build-matrix disposition: gcc -O2 (priced), gcc -O2/-O3 hardened, clang -O2 plain/hardened all '
                     'conform; 0 consensus bytes; no change to witness layout, sighash or accept set.'),
    }
    finish({
        'draft': 'SIT-BIP-0304 R6.5.9a build-matrix disposition; 0 consensus bytes; C_FE 1602 unchanged',
        'source_sha256': sha(__file__), 'manifest': manifest,
        'f5b_pass_line': pass_line, 'f5b_verdict': verdict, 'clang': rep.get('clang'),
        'clang_builds': cb, 'clang_vs_priced_gcc': speed, 'clang_faster_all_cells': clang_faster,
        'worst_excess': worst, 'u_bind_ns': u_ns, 'headroom_remaining_ps': remaining_ps,
        'z3': z, 'z3_version': z3.get_version_string(), 'triggers': triggers, 'rule_text': rule,
        'verdict': 'R659_FREEZE_HOLDS_ALL_CORE_TOOLCHAINS_1602',
    })
    print('PASS: R6.5.9a | F5b %s | worst %s %.2f ns | U %s vs 251.21 | headroom %d ps | clang faster %s | '
          'triggers i/iii not fired, ii pending | z3 4 lemmas | %.1f s' % (
              verdict, worst.get('cell'), worst_ns, u_ns, remaining_ps, clang_faster, time.monotonic() - T0))


if __name__ == '__main__':
    main()

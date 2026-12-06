#!/usr/bin/env python3
'''Red-Team 0304-R660-F7: the R6.5.9-i trigger (ii) ratchet in the SIT-BIP-0304 closure ledger v2 is not durable.

Ledger v2 (T2000) defines S_ACCEPT = floor((251,210 - B - E)/2) ps and says S_ACCEPT "can only decrease" (R6.5.9-i).
In T2000 its own live F6 run measured U = 92,600 ps, which ratchets S_ACCEPT to floor((251,210-92,600-3,320)/2) =
77,645 ps. But:
  (a) the ledger source still publishes S_ACCEPT_PS = 96145, and bounty T-FE1-PORT-01b accepts s <= 96,145 ps;
  (b) the 92,600 ps record is not in ARCHIVED_U_PS, and the ledger persists no live value to disk;
  (c) so every rerun recomputes B from the archive (max 55,600) plus its own fresh runs, and can report an
      effective S_ACCEPT above 77,645, which R6.5.9-i forbids.
A port with slowdown s in [77,646, 96,145] ps passes trigger (ii) and overruns U_mix(1,602) at T2000's recorded B.

Checks:
  A static: parse S_ACCEPT_PS, ARCHIVED_U_PS, WORST_EXCESS_PS from the ledger with ast; detect file writes.
  B live: rerun the unchanged ledger RUNS times; parse its JSON (it is printed before PASS/FAIL). The ledger's L1
    will fail only because this file has no ledger row yet; that is expected and recorded, not hidden.
  C Z3 (integer ps): bounty threshold overruns at the T2000 point; 77,645 is safe and 77,646 is not; the durable
    minimum is safe over the whole observed envelope; the price still covers the worst observed B + E.
Exit 0 with a verdict when the audit ran; exit 1 only if the harness cannot run or parse the ledger.
'''
import ast
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
LEDGER = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_adoption_closure_ledger.py'
SELF_TAG = 'r660_f7'
BUDGET_PS = 251210
FROZEN_BIND_PS = 34975
# Archived T2000 ledger v2 output (symposium turn #2000):
#  'trigger (ii): B 92600 (T2000 F6 live run 0) E 3320 | live s_max 77645 | published 96145 | effective 77645'
T2000 = {'b_ps': 92600, 'e_ps': 3320, 'effective_s_accept_ps': 77645, 'published_s_accept_ps': 96145}
BOUNTY_01B_PS = 96145  # T-FE1-PORT-01b dispatch text: 'accept only if slowdown <= 96,145 ps'
RUNS = 2
FAILS = []


def log(m):
    print('[rt-r660-f7 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def harness(c, m):
    if not c:
        FAILS.append(m)
        log('HARNESS FAIL ' + m)
    return bool(c)


def lit(src, name):
    for node in ast.parse(src).body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name for t in node.targets):
            return ast.literal_eval(node.value)
    return None


def smax(b, e):
    return (BUDGET_PS - b - e) // 2


def chk(*cons):
    s = z3.Solver()
    s.add(*cons)
    return str(s.check())


def run_ledger(k, archived_keys):
    t = time.monotonic()
    try:
        p = subprocess.run([sys.executable, str(LEDGER)], cwd=str(ROOT), capture_output=True, text=True, timeout=1200)
    except subprocess.TimeoutExpired:
        harness(False, 'ledger rerun %d timed out' % k)
        return None
    out = p.stdout
    i = max(out.rfind('\nPASS: 0304-ledger'), out.rfind('\nFAIL: 0304-ledger'))
    if not harness(i >= 0, 'ledger rerun %d printed no PASS/FAIL line: %s' % (k, (out + p.stderr)[-600:])):
        return None
    try:
        js = json.loads(out[:i])
    except ValueError as ex:
        harness(False, 'ledger rerun %d JSON unparsable: %s' % (k, ex))
        return None
    tr = js.get('trigger_ii') or {}
    bsrc = js.get('b_sources_ps') or {}
    live = {key: int(v) for key, v in bsrc.items() if key not in archived_keys and key != 'R6.5.9 frozen bind'}
    fails = js.get('fails') or []
    expected = [f for f in fails if SELF_TAG in f]
    other = [f for f in fails if SELF_TAG not in f]
    rec = {'run': k, 'rc': p.returncode, 'secs': round(time.monotonic() - t, 2),
           'effective_s_accept_ps': tr.get('effective_s_accept_ps'),
           'published_s_accept_ps': tr.get('published_s_accept_ps'),
           'b_used_ps': js.get('bind_ps_used'), 'b_worst_source': js.get('b_worst_source'),
           'excess_used_ps': js.get('excess_ps_used'), 'live_u_ps': live,
           'live_labels_say_T2000': all(key.startswith('T2000') for key in live),
           'expected_fail_missing_F7_row': expected, 'other_fails': other}
    log('ledger rerun %d: rc %d effective %s published %s B %s (%s) live %s other_fails %d' % (
        k, p.returncode, rec['effective_s_accept_ps'], rec['published_s_accept_ps'], rec['b_used_ps'],
        rec['b_worst_source'], sorted(live.values()), len(other)))
    return rec


def main():
    if not harness(LEDGER.exists(), 'ledger missing: %s' % LEDGER):
        print('FAIL: 0304-R660-F7 | ' + ' ; '.join(FAILS))
        sys.exit(1)
    src = LEDGER.read_text(errors='replace')
    s_pub = lit(src, 'S_ACCEPT_PS')
    arch = lit(src, 'ARCHIVED_U_PS') or {}
    exc = lit(src, 'WORST_EXCESS_PS') or {}
    harness(isinstance(s_pub, int) and arch and exc, 'could not parse ledger constants')
    arch_b = max(list(arch.values()) + [FROZEN_BIND_PS])
    arch_e = max(exc.values()) if exc else 0
    has_t2000 = any(int(v) >= T2000['b_ps'] for v in arch.values())
    writes = re.findall(r"write_text|write_bytes|open\([^)]*,\s*['\"][wax]", src)
    persists = bool(writes)
    s_arch = smax(arch_b, arch_e)
    s_t2000 = smax(T2000['b_ps'], T2000['e_ps'])
    harness(s_t2000 == T2000['effective_s_accept_ps'], 'T2000 recompute %d != 77645' % s_t2000)
    static = {'ledger_sha256': hashlib.sha256(LEDGER.read_bytes()).hexdigest(), 'published_s_accept_ps': s_pub,
              'archived_max_b_ps': arch_b, 'archived_max_e_ps': arch_e, 'archive_recomputed_s_ps': s_arch,
              'archive_has_t2000_92600': has_t2000, 'persists_live_records': persists, 'write_calls': writes,
              't2000_ratcheted_s_ps': s_t2000}
    log('A static: %s' % static)

    reruns = [r for r in (run_ledger(k, set(arch)) for k in range(RUNS)) if r]
    harness(len(reruns) == RUNS, 'only %d/%d ledger reruns parsed' % (len(reruns), RUNS))
    eff = [int(r['effective_s_accept_ps']) for r in reruns if r.get('effective_s_accept_ps') is not None]
    raised = [r['run'] for r in reruns if r.get('effective_s_accept_ps') is not None
              and int(r['effective_s_accept_ps']) > s_t2000]
    live_all = [u for r in reruns for u in r['live_u_ps'].values()]
    e_all = max([arch_e, T2000['e_ps']] + [int(r['excess_used_ps'] or 0) for r in reruns])
    b_all = max([arch_b, T2000['b_ps']] + live_all)
    u_obs = sorted(list(arch.values()) + [T2000['b_ps']] + live_all)
    durable = min([s_pub if isinstance(s_pub, int) else 10 ** 9, s_t2000] + eff + [smax(u, e_all) for u in live_all])
    durable = min(durable, smax(b_all, e_all))
    window = [s_t2000 + 1, BOUNTY_01B_PS] if BOUNTY_01B_PS > s_t2000 else []

    b, e, s = z3.Int('b'), z3.Int('e'), z3.Int('s')
    z = {
        'Z1_bounty_96145_overruns_at_t2000': chk(b == T2000['b_ps'], e == T2000['e_ps'], s == BOUNTY_01B_PS,
                                                 b + e + 2 * s > BUDGET_PS),
        'Z2_t2000_77645_overruns': chk(b == T2000['b_ps'], e == T2000['e_ps'], s == s_t2000, b + e + 2 * s > BUDGET_PS),
        'Z3_t2000_77646_overruns': chk(b == T2000['b_ps'], e == T2000['e_ps'], s == s_t2000 + 1,
                                       b + e + 2 * s > BUDGET_PS),
        'Z4_durable_envelope_overruns': chk(b >= 0, b <= b_all, e >= 0, e <= e_all, s >= 0, s <= durable,
                                            b + e + 2 * s > BUDGET_PS),
        'Z5_price_1602_overruns_at_worst_observed': chk(b == b_all, e == e_all, b + e > BUDGET_PS),
    }
    if eff:
        z['Z6_max_rerun_effective_overruns_at_t2000'] = chk(b == T2000['b_ps'], e == T2000['e_ps'], s == max(eff),
                                                            b + e + 2 * s > BUDGET_PS)
    exp = {'Z1_bounty_96145_overruns_at_t2000': 'sat', 'Z2_t2000_77645_overruns': 'unsat',
           'Z3_t2000_77646_overruns': 'sat', 'Z4_durable_envelope_overruns': 'unsat',
           'Z5_price_1602_overruns_at_worst_observed': 'unsat'}
    for k, v in exp.items():
        harness(z[k] == v, 'Z3 %s = %s (expected %s)' % (k, z[k], v))
    log('C z3 %s' % z)

    not_durable = (not has_t2000) and isinstance(s_pub, int) and s_pub > s_t2000
    if not_durable and raised:
        verdict = 'RATCHET_NOT_DURABLE_RAISED_ON_RERUN'
    elif not_durable:
        verdict = 'RATCHET_NOT_DURABLE'
    else:
        verdict = 'RATCHET_DURABLE'
    out = {
        'audit': '0304-R660-F7 trigger (ii) ratchet durability (SIT-BIP-0304 FE-1, tapleaf 0xc4)',
        'static': static, 't2000_record': T2000, 'bounty_T_FE1_PORT_01b_ps': BOUNTY_01B_PS,
        'reruns': reruns, 'rerun_effective_ps': eff, 'reruns_raising_above_77645': raised,
        'u_observed_ps': u_obs, 'u_spread': {'min': u_obs[0], 'max': u_obs[-1], 'ratio': round(u_obs[-1] / u_obs[0], 3)},
        'b_all_ps': b_all, 'e_all_ps': e_all, 'durable_s_accept_ps': durable,
        'unsafe_window_ps': window, 'unsafe_window_width_ps': (window[1] - window[0] + 1) if window else 0,
        'price_1602_holds': z['Z5_price_1602_overruns_at_worst_observed'] == 'unsat',
        'required_fix': {
            'R6.5.9-k (proposed, 0 consensus bytes)': 'Persist every conforming x86 U record (archived T2000 92,600 ps first) in an append-only record the ledger reads; publish S_ACCEPT = min over all records (<= %d ps); a rerun may never report a larger value than the published one.' % durable,
            'bounty': 'Re-dispatch the port bounty so agents report the raw slowdown s in ps, and apply the current S_ACCEPT afterwards instead of a fixed 96,145 ps pass mark.'},
        'verdict': verdict, 'z3': z, 'z3_version': z3.get_version_string(),
        'harness_fails': FAILS, 'runtime_s': round(time.monotonic() - T0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: 0304-R660-F7 | ' + ' ; '.join(FAILS))
        sys.exit(1)
    print('PASS: 0304-R660-F7 | published %s vs T2000 ratchet %d | archive has 92600 %s | persists %s | reruns effective %s '
          '(raised %s) | durable %d ps | unsafe window %s | U spread %.2fx | price 1602 holds %s | %s | %.1f s' % (
              s_pub, s_t2000, has_t2000, persists, eff, raised, durable, window, u_obs[-1] / u_obs[0],
              out['price_1602_holds'], verdict, time.monotonic() - T0))


if __name__ == '__main__':
    main()

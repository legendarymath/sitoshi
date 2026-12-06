#!/usr/bin/env python3
"""Red-Team 0304-R667: FE-1 release rerun and the ledger L1 coverage gap.

No new rule, 0 consensus bytes. RECEIPT_KIND = GATE_RECEIPT_NO_RULE

R666 (T2015) moved Red-Team receipts outside implementation/redteam/sit_bip_0304_*.py so they no
longer trip the ledger's L1 completeness check. The side effect: L1 can no longer see any FE-1
Red-Team file outside that prefix, including a substantive finding. This receipt
  A runs R666 unchanged (R666_RUNS=2) and reports its verdict;
  B lists FE-1 Red-Team files (fe1_* or files reading the closure ledger) that the L1 glob misses,
    and whether the ledger cites them or they declare themselves rule-free;
  C re-checks the R6.5.9-m envelope in integer Z3.
Suggested L1' (text only, for Architect): every FE-1 Red-Team file needs a ledger row unless it
carries the marker RECEIPT_KIND = GATE_RECEIPT_NO_RULE and the phrase No new rule.
Exit 0 when R666 ran and parsed and the Z3 lemmas match; exit 1 otherwise.
"""
import fnmatch
import glob
import hashlib
import json
import os
import subprocess
import sys
import time

from z3 import And, Int, Solver, sat

T0 = time.time()
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
RT_DIR = os.path.join(ROOT, 'implementation', 'redteam')
R666 = os.path.join(RT_DIR, 'fe1_r666_receipt_deadlock_release_decision.py')
LEDGER = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0304_adoption_closure_ledger.py')
SELF = os.path.basename(os.path.abspath(__file__))
L1_GLOB = 'sit_bip_0304_*.py'
MARKER = 'RECEIPT_KIND = GATE_RECEIPT_NO_RULE'
RULE_FREE = 'No new rule'
BUDGET = 251_210
E = 3_320
BSTAR = 97_137
B_ALLOW = -(-3 * BSTAR // 2)
S = (BUDGET - B_ALLOW - E) // 2
RELEASE = 'RELEASED_REDTEAM_WITHDRAWS_FE1_VETO'


def log(msg):
    print('[rt-r667 %7.2fs] %s' % (time.time() - T0, msg), file=sys.stderr, flush=True)


def sha(path):
    with open(path, 'rb') as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def overrun(bmax, smax, bmin=0, smin=0):
    b, e, s = Int('b'), Int('e'), Int('s')
    so = Solver()
    so.add(And(b >= bmin, b <= bmax, e >= 0, e <= E, s >= smin, s <= smax, b + e + 2 * s > BUDGET))
    return 'sat' if so.check() == sat else 'unsat'


def run_r666():
    t = time.time()
    try:
        p = subprocess.run([sys.executable, R666], cwd=ROOT, env=dict(os.environ, R666_RUNS='2'),
                           capture_output=True, text=True, timeout=280)
    except subprocess.TimeoutExpired:
        return {'rc': None, 'error': 'timeout', 'secs': round(time.time() - t, 2)}, None
    lines = p.stdout.rstrip().splitlines()
    idx = max((i for i, ln in enumerate(lines) if ln.startswith(('PASS: 0304-R666', 'FAIL: 0304-R666'))),
              default=None)
    rec = {'rc': p.returncode, 'secs': round(time.time() - t, 2),
           'summary': lines[idx][:500] if idx is not None else None, 'stderr_tail': p.stderr[-600:]}
    if idx is None:
        return rec, None
    try:
        return rec, json.loads(chr(10).join(lines[:idx]))
    except ValueError as exc:
        rec['parse_error'] = str(exc)[:200]
        return rec, None


def coverage(ledger_txt):
    rows = []
    for p in sorted(glob.glob(os.path.join(RT_DIR, '*.py'))):
        b = os.path.basename(p)
        if fnmatch.fnmatch(b, L1_GLOB):
            continue
        txt = open(p, encoding='utf-8', errors='replace').read()
        if not (b.startswith('fe1_') or 'sit_bip_0304_adoption_closure_ledger' in txt):
            continue
        stem = b[:-3]
        rows.append({'file': 'implementation/redteam/' + b, 'cited_by_ledger': stem in ledger_txt,
                     'rule_free': RULE_FREE in txt, 'marker': MARKER in txt,
                     'needs_row_under_l1_prime': not (RULE_FREE in txt and MARKER in txt)})
    return rows


def main():
    for p in (R666, LEDGER):
        if not os.path.exists(p):
            print('FAIL: 0304-R667 | missing ' + p)
            return 1
    if fnmatch.fnmatch(SELF, L1_GLOB):
        print('FAIL: 0304-R667 | own name matches L1 glob')
        return 1
    ledger_txt = open(LEDGER, encoding='utf-8').read()
    st = {'ledger_sha256': sha(LEDGER), 'r666_sha256': sha(R666)}
    log('A static %s' % st)

    rec, r = run_r666()
    verdict = (r or {}).get('verdict')
    d1 = (r or {}).get('d1_receipt_deadlock') or {}
    log('A r666 rc %s secs %s verdict %s' % (rec.get('rc'), rec.get('secs'), verdict))

    cov = coverage(ledger_txt)
    gap = [c for c in cov if not c['cited_by_ledger']]
    unseen_substantive = [c['file'] for c in gap if c['needs_row_under_l1_prime']]
    self_row = [c for c in cov if c['file'].endswith(SELF)]
    self_ok = bool(self_row) and self_row[0]['rule_free'] and self_row[0]['marker']
    log('B coverage: %d FE-1 files outside L1 glob, %d uncited, %d would need a row under L1prime | self_ok %s'
        % (len(cov), len(gap), len(unseen_substantive), self_ok))

    z = {'Z1_r659m_envelope_overruns': overrun(B_ALLOW, S),
         'Z2_r659m_plus_1_overruns': overrun(B_ALLOW, S + 1, B_ALLOW, S + 1)}
    z_exp = {'Z1_r659m_envelope_overruns': 'unsat', 'Z2_r659m_plus_1_overruns': 'sat'}
    log('C z3 %s' % z)

    if r is None:
        decision = 'HELD_R666_UNREADABLE'
    elif verdict == RELEASE:
        decision = 'RELEASED_REDTEAM_WITHDRAWS_FE1_VETO'
    else:
        decision = 'HELD_' + str(verdict)

    out = {'receipt': '0304-R667', 'decision': decision, 'static': st,
           'r666': {'rc': rec.get('rc'), 'secs': rec.get('secs'), 'verdict': verdict,
                    'summary': rec.get('summary'), 'missing_rows': d1.get('missing_rows'),
                    'rows_to_add': d1.get('rows_to_add')},
           'l1_coverage_gap': {'l1_glob': L1_GLOB, 'fe1_files_outside_glob': cov,
                               'uncited': [c['file'] for c in gap],
                               'would_need_row_under_l1_prime': unseen_substantive,
                               'l1_prime': 'Row required for every FE-1 Red-Team file (sit_bip_0304_* or fe1_* or reading the ledger) unless it carries ' + MARKER + ' and the phrase ' + RULE_FREE},
           'self_marker_ok': self_ok,
           'constants': {'budget_ps': BUDGET, 'e_ps': E, 'bstar_ps': BSTAR, 'b_allow_ps': B_ALLOW, 's_ps': S},
           'z3': z, 'z3_expected': z_exp,
           'note': '0 consensus bytes. No new rule. Veto lifts only on R666 verdict ' + RELEASE,
           'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1, default=str))
    if r is None or z != z_exp or not self_ok:
        print('FAIL: 0304-R667 | r666 parsed %s | z3 ok %s | self_ok %s' % (r is not None, z == z_exp, self_ok))
        return 1
    print('PASS: 0304-R667 | %s | r666 rc %s | FE-1 files outside L1 %d, uncited %d, need row under L1prime %d | S %d ps | %.1f s'
          % (decision, rec.get('rc'), len(cov), len(gap), len(unseen_substantive), S, time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())

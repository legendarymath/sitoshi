#!/usr/bin/env python3
"""SIT-BIP-0501 R10.3 -- SR-1 adoption freeze gate (0 consensus bytes, no rule change).

What R10.3 does
  * Freezes SR-1's rule text at R10.2. The receiver charge stays at D' = 2,200,000 WU,
    the r_h cap stays at 0.66, and the 5% margin mu stays at 500 bp. No later turn may
    change these numbers unless a new Red-Team finding reopens the gate below (directive 9).
  * Runs specs/drafts/sit_bip_0501_redteam_citation_ledger.py (v4b) UNCHANGED.
    The ledger itself runs Red-Team's column-fold closure audit (T2003) live, so the
    column-fold timing is re-measured on this run, not taken from the archive.

Citation hygiene (R10.3 fix)
  This file lives in specs/drafts and is therefore scanned by the ledger's citation pass.
  It is a consumer of the ledger, not a resolving draft, so it must not contain any
  Red-Team finding tag in citation form. The column-fold disposition is located from the
  ledger's own output (kind REDTEAM_CLOSURE, closure_audit == the Red-Team closure file),
  and the accepted verdicts are derived from the finding id the ledger reports.

Exit 0 only if ALL of:
  G1 ledger exits 0 and its status is PASS
  G2 ledger open_findings == []
  G3 ledger fails == []
  G4 exactly one REDTEAM_CLOSURE disposition for the column-fold closure audit; it is PASS,
     its key equals its finding id, the finding is in closed_by_disposition, the ledger's own
     f55b_verdict_closed check is True, and the verdict is <id>_CLOSED_AT_R10_2 or
     <id>_CLOSED_MU_PARTLY_USED
  G5 live worst r_h from the closure audit < 0.66 (strict)
  G6 at least 1 Red-Team file and at least 1 finding were scanned (the ledger is not empty)

The verdict is READY_FOR_REDTEAM_SIGNOFF, not ADOPTED. SR-1 leaves UNDER_REVIEW only on
Red-Team sign-off. T-0501-RH (consumer-host r_h) remains the external timing gate.
"""
import hashlib
import json
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

T0 = time.time()
SELF = Path(__file__).resolve()
ROOT = SELF.parents[2]
LEDGER = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_redteam_citation_ledger.py'
CLOSURE_NAME = 'sit_bip_0501_r10_f55b_column_fold_reprice_closure.py'
CLOSURE = ROOT / 'implementation' / 'redteam' / CLOSURE_NAME
CLOSURE_REL = 'implementation/redteam/' + CLOSURE_NAME

D_PRIME_WU = 2_200_000
CAP = Fraction(66, 100)
MU_BP = 500
CLOSED_SUFFIXES = ('_CLOSED_AT_R10_2', '_CLOSED_MU_PARTLY_USED')


def log(m):
    print('[0501-r10.3 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def parse_ledger_json(stdout):
    dec = json.JSONDecoder()
    best = None
    i = 0
    while True:
        j = stdout.find('{', i)
        if j < 0:
            break
        if j == 0 or stdout[j - 1] == '\n':
            try:
                obj, end = dec.raw_decode(stdout[j:])
                if isinstance(obj, dict) and 'open_findings' in obj:
                    best = obj
                    i = j + end
                    continue
            except ValueError:
                pass
        i = j + 1
    return best


def find_closure_disposition(j):
    """Return (key, disposition, n_matches) for the column-fold REDTEAM_CLOSURE disposition."""
    disps = (j or {}).get('dispositions', {}) or {}
    hits = [(k, v) for k, v in sorted(disps.items())
            if isinstance(v, dict)
            and str(v.get('kind', '')).startswith('REDTEAM_CLOSURE')
            and v.get('closure_audit') == CLOSURE_REL]
    if len(hits) != 1:
        return None, {}, len(hits)
    return hits[0][0], hits[0][1], 1


def main():
    fails = []
    static = {'ledger_sha256': sha(LEDGER), 'closure_sha256': sha(CLOSURE),
              'ledger_exists': LEDGER.exists(), 'closure_exists': CLOSURE.exists()}
    log('static %s' % static)
    if not LEDGER.exists() or not CLOSURE.exists():
        fails.append('missing ledger or closure audit file')

    rc, j, secs, pass_line = None, None, None, None
    if not fails:
        t = time.time()
        p = subprocess.run([sys.executable, str(LEDGER)], cwd=str(ROOT),
                           capture_output=True, text=True, timeout=3000)
        secs = round(time.time() - t, 2)
        rc = p.returncode
        j = parse_ledger_json(p.stdout)
        tail = [ln for ln in p.stdout.splitlines() if ln.startswith(('PASS:', 'FAIL:'))]
        pass_line = tail[-1] if tail else None
        log('ledger rc %s secs %s | %s' % (rc, secs, pass_line))
        if j is None:
            fails.append('could not parse ledger JSON')
            sys.stderr.write(p.stdout[-3000:] + '\n' + p.stderr[-3000:] + '\n')

    key, disp, n_match = find_closure_disposition(j)
    fid = disp.get('finding')
    verdict = disp.get('f55b_verdict')
    accepted = tuple(str(fid) + s for s in CLOSED_SUFFIXES) if fid else ()
    live = disp.get('f55b_live', {}) or {}
    r_worst = live.get('r_h_worst')
    try:
        r_frac = Fraction(str(r_worst)) if r_worst is not None else None
    except (ValueError, ZeroDivisionError):
        r_frac = None

    checks = {}
    checks['G1_ledger_rc0_pass'] = (rc == 0 and (j or {}).get('status') == 'PASS')
    checks['G2_open_findings_empty'] = (j is not None and j.get('open_findings') == [])
    checks['G3_ledger_no_fails'] = (j is not None and j.get('fails') == [])
    checks['G4_column_fold_closed'] = (
        n_match == 1 and fid is not None and key == fid
        and disp.get('status') == 'PASS'
        and (disp.get('checks', {}) or {}).get('f55b_verdict_closed') is True
        and verdict in accepted
        and fid in ((j or {}).get('closed_by_disposition') or []))
    checks['G5_live_r_h_below_cap'] = (r_frac is not None and r_frac < CAP)
    checks['G6_ledger_nonempty'] = (j is not None and (j.get('redteam_files') or 0) > 0
                                    and (j.get('findings_total') or 0) > 0)
    for k, v in checks.items():
        if not v:
            fails.append(k)

    margin_bp = int((CAP / r_frac - 1) * 10000) if r_frac else None
    gate_verdict = 'READY_FOR_REDTEAM_SIGNOFF' if not fails else 'SR1_GATE_HELD'
    out = {
        'spec': 'SIT-BIP-0501 R10.3 adoption freeze gate',
        'consensus_bytes': 0,
        'frozen': {'D_prime_wu': D_PRIME_WU, 'r_h_cap': str(CAP), 'mu_bp': MU_BP},
        'static': static,
        'ledger': {'rc': rc, 'secs': secs, 'pass_line': pass_line,
                   'redteam_files': (j or {}).get('redteam_files'),
                   'findings_total': (j or {}).get('findings_total'),
                   'cited': (j or {}).get('cited'),
                   'closed_by_disposition': (j or {}).get('closed_by_disposition'),
                   'open_findings': (j or {}).get('open_findings'),
                   'fails': (j or {}).get('fails')},
        'column_fold_closure': {'disposition_key': key, 'finding': fid, 'matches': n_match,
                                'closure_audit': disp.get('closure_audit'),
                                'verdict': verdict, 'accepted_verdicts': list(accepted),
                                'r_h_worst': r_worst, 'margin_bp_to_cap': margin_bp,
                                'mu_holds': live.get('mu_holds'),
                                'fold_slowdown_factor_cap_covers': live.get('fold_slowdown_factor_cap_covers')},
        'checks': checks,
        'verdict': gate_verdict,
        'next_action': ('SR-1 stays UNDER_REVIEW pending Red-Team sign-off; T-0501-RH consumer-host r_h stays the external gate. '
                        'Any new Red-Team finding reopens via the v4b ledger, not via a new rule revision.'),
        'fails': fails,
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if fails:
        print('FAIL: 0501-R10.3 | held on %s | ledger rc %s | %s' % (fails, rc, pass_line))
        return 1
    print('PASS: 0501-R10.3 | %d/%d checks | ledger rc 0 | %s Red-Team files -> %s findings, open [] | '
          'column-fold closure %s r_h %s < 0.66 (margin %s bp, mu_holds %s) | D\' %d WU frozen | %s | %.1f s' % (
              sum(checks.values()), len(checks), j.get('redteam_files'), j.get('findings_total'),
              verdict, r_worst, margin_bp, live.get('mu_holds'), D_PRIME_WU, gate_verdict,
              time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())

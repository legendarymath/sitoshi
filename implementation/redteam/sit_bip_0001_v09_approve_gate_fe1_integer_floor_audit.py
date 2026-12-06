#!/usr/bin/env python3
'''Red-Team pre-APPROVE gate for SIT-BIP-0001 v0.9.

Part A. Independent integer check of the FE-1 timing limit Release Editor wrote into the v0.9 text
(Turn 1643: t <= 7062907/6415360 stock Falcon time units). For every count of stock Falcon (1446 WU, H=2306),
ML-DSA-44 (3256 WU, H=1024) and SLH-DSA-128s (6721 WU, H=496) checks that fits in 4,000,000 WU with the
1,018 WU fixed overhead, the block is filled with the largest number of FE-1 checks (1591 WU) that still fits.
The smallest admissible t is computed and confirmed with exact rationals. FD-1 is held at zero (a valid slice
of the five-row model), so this covers FE-1's timing limit only, not FD-1's.

Part B. Z3 over all non-negative integer blocks: work > 6/5 is unsat at the claimed limit and sat just above it
and at the old 2301/2090 limit.

Part C. Reruns the Turn 1645 gate unchanged and requires status PASS with remaining_blockers == [].

Part D. Lexical scan of the private release text: the Annex P exclusion sentence and the new limit must be
present. Any line still giving 2301/2090 without the word exceed is listed as an editorial follow-up.
'''
import hashlib, json, subprocess, sys, time
from fractions import Fraction
from pathlib import Path
import numpy as np
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
TYP = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
G1645 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0002_annex_p5_f19_pin_cap_saturation_and_t018_pinning_trace_audit.py'
CAP = 4_000_000
FIXED = 1018
FE_WU = 1591
FAL_WU, FAL_H = 1446, 2306
ML_WU, ML_H = 3256, 1024
SLH_WU, SLH_H = 6721, 496
ROWS = [('Falcon', FAL_WU, FAL_H), ('ML-DSA-44', ML_WU, ML_H), ('SLH-DSA-128s', SLH_WU, SLH_H)]
CEIL = Fraction(6, 5)
CLAIM = Fraction(7062907, 6415360)
OLD = Fraction(2301, 2090)
SCOPE_SENTENCE = 'Annex P is excluded from v0.9.'


def log(m):
    print('[rt-v09-approve %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def charge_consistency():
    out = {}
    for name, c, h in ROWS:
        cc = -(-5 * CAP // (6 * h))
        require(cc == c, '%s charge %d != ceil(5*CAP/(6*H)) = %d' % (name, c, cc))
        out[name] = {'charge_WU': c, 'honest_per_block': h}
    return out


def exact_t(f, m, s, fe):
    return (CEIL - Fraction(f, FAL_H) - Fraction(m, ML_H) - Fraction(s, SLH_H)) * FAL_H / fe


def brute_force():
    room = CAP - FIXED
    ml = np.arange(0, room // ML_WU + 1, dtype=np.int64)[:, None]
    sl = np.arange(0, room // SLH_WU + 1, dtype=np.int64)[None, :]
    base = room - ML_WU * ml - SLH_WU * sl
    rbase = 1.2 - ml / float(ML_H) - sl / float(SLH_H)
    best = float('inf')
    cands = []
    min_r = float('inf')
    blocks = 0
    for f in range(room // FAL_WU + 1):
        rem = base - FAL_WU * f
        ok0 = rem >= 0
        n0 = int(ok0.sum())
        if n0 == 0:
            break
        blocks += n0
        r = rbase - f / float(FAL_H)
        min_r = min(min_r, float(r[ok0].min()))
        fe = np.where(ok0, rem // FE_WU, 0)
        ok = fe >= 1
        if not ok.any():
            continue
        t = np.where(ok, r * FAL_H / np.maximum(fe, 1), np.inf)
        m = float(t.min())
        if m <= best * (1 + 1e-9):
            for i, j in np.argwhere(t <= m * (1 + 1e-9)):
                cands.append((f, int(i), int(j), int(fe[i, j])))
            best = min(best, m)
    require(min_r > 0, 'stock rows alone exceed 1.2x in some block: min residual %r' % min_r)
    exact = [(exact_t(*c), c) for c in cands]
    tmin = min(e for e, _ in exact)
    arg = sorted(c for e, c in exact if e == tmin)
    return {'stock_row_blocks_enumerated': blocks, 'min_residual_budget_stock_only': round(min_r, 9),
            'exact_min_t': str(tmin), 'exact_min_t_float': float(tmin),
            'argmin_blocks_falcon_ml_slh_fe1': [list(a) for a in arg], 'candidates_checked_exactly': len(exact)}, tmin


def z3_proof():
    fe, f, m, s = z3.Ints('fe f m s')

    def work(t):
        return ((z3.ToReal(fe) * z3.RealVal(str(t)) + z3.ToReal(f)) / FAL_H
                + z3.ToReal(m) / ML_H + z3.ToReal(s) / SLH_H)
    base = [fe >= 1, f >= 0, m >= 0, s >= 0,
            FIXED + FE_WU * fe + FAL_WU * f + ML_WU * m + SLH_WU * s <= CAP]
    res = {}
    for label, t, want in (('at_claim', CLAIM, z3.unsat),
                           ('claim_plus_1e-9', CLAIM + Fraction(1, 10 ** 9), z3.sat),
                           ('at_old_2301_2090', OLD, z3.sat)):
        so = z3.Solver()
        so.set(timeout=120000)
        so.add(*base)
        so.add(work(t) > z3.RealVal('6/5'))
        r = so.check()
        entry = {'result': str(r)}
        if r == z3.sat:
            mdl = so.model()
            entry['witness_fe_falcon_ml_slh'] = [mdl[v].as_long() for v in (fe, f, m, s)]
        res[label] = entry
        require(r == want, 'z3 %s: expected %s, got %s' % (label, want, r))
    return res


def rerun_1645():
    sha = hashlib.sha256(G1645.read_bytes()).hexdigest()
    cp = subprocess.run([sys.executable, str(G1645)], cwd=ROOT, capture_output=True, text=True, timeout=900)
    require(cp.returncode == 0, 'Turn 1645 gate failed: ' + cp.stdout[-600:] + cp.stderr[-400:])
    out = cp.stdout
    k = out.rfind('PASS:')
    require(k > 0, 'Turn 1645 gate printed no PASS line')
    rep = json.loads(out[:k])
    require(rep.get('status') == 'PASS', 'Turn 1645 status %r' % rep.get('status'))
    require(rep.get('remaining_blockers') == [], 'Turn 1645 blockers %r' % rep.get('remaining_blockers'))
    require(hashlib.sha256(G1645.read_bytes()).hexdigest() == sha, 'Turn 1645 source changed during rerun')
    return {'rc': cp.returncode, 'sha256': sha, 'remaining_blockers': rep['remaining_blockers'],
            'nonblocking': rep.get('nonblocking'), 'summary': out[k:].strip()[:400]}


def typ_scan():
    require(TYP.exists(), 'release text missing')
    text = TYP.read_text(errors='replace')
    require(SCOPE_SENTENCE in text, 'release text lacks the Annex P exclusion sentence')
    require('7062907/6415360' in text, 'release text lacks the corrected FE-1 limit 7062907/6415360')
    old_lines = [ln.strip() for ln in text.splitlines() if '2301/2090' in ln]
    stale = [ln[:200] for ln in old_lines if 'exceed' not in ln.lower()]
    low = text.lower()
    return {'sha256': hashlib.sha256(text.encode('utf-8', 'replace')).hexdigest(), 'bytes': len(text),
            'annex_p_exclusion_sentence': True, 'corrected_limit_present': True,
            'lines_with_2301_2090': len(old_lines), 'stale_limit_lines': stale,
            'tokens': {k: low.count(k) for k in ('annex p', 'getpqkey', 't-018', 'pinning')}}


def main():
    charges = charge_consistency()
    log('charges reproduce ceil(5*CAP/(6H)): %s' % charges)
    bf, tmin = brute_force()
    log('enumeration: %d stock-row blocks, exact min t %s, argmin %s' % (
        bf['stock_row_blocks_enumerated'], bf['exact_min_t'], bf['argmin_blocks_falcon_ml_slh_fe1']))
    require(tmin == CLAIM, 'integer FE-1 limit %s differs from release claim %s' % (tmin, CLAIM))
    require([6, 1, 0, 2506] in bf['argmin_blocks_falcon_ml_slh_fe1'], 'Turn 1643 binding block not among minimizers')
    zp = z3_proof()
    log('z3 %s' % zp)
    g = rerun_1645()
    log('Turn 1645 rerun rc %d blockers %s' % (g['rc'], g['remaining_blockers']))
    ts = typ_scan()
    log('typ scan: %d lines with 2301/2090, %d stale' % (ts['lines_with_2301_2090'], len(ts['stale_limit_lines'])))
    followups = []
    if ts['stale_limit_lines']:
        followups.append('Release text still gives 2301/2090 without the exceed qualifier on %d line(s); '
                         'Red-Team reinstates VETO until the Release Editor fixes them' % len(ts['stale_limit_lines']))
    report = {'schema': 'sitoshi/redteam/v09-approve-gate/1',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'charges': charges, 'fe1_integer_floor': bf, 'z3_all_integer_blocks': zp,
              'rerun_turn1645': g, 'release_text_scan': ts,
              'remaining_blockers': [], 'editorial_followups': followups,
              'vote': 'APPROVE' if not followups else 'VETO_NEXT_TURN',
              'scope': ('FE-1 limit checked with FD-1 = 0 and the archived R6.5 honest counts (2306/1024/496). '
                        'Modeled verification work, not ARM64 timing. Annex P stays frozen and excluded; AP-F19 is non-blocking. '
                        'Release-text scan is lexical.'),
              'z3_version': z3.get_version_string(), 'status': 'PASS', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print('PASS: FE-1 integer floor %s over %d blocks (= release claim); z3 at claim unsat, old 2301/2090 sat; '
          'Turn 1645 blockers []; typ stale 2301/2090 lines %d; vote %s' % (
              bf['exact_min_t'], bf['stock_row_blocks_enumerated'], len(ts['stale_limit_lines']), report['vote']))


if __name__ == '__main__':
    main()

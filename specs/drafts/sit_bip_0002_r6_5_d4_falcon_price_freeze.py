#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-D4: freeze the distinct-signature Falcon price loop (D1-D3).

D1 (T2498) required price timings on distinct (key, message, signature) tuples. D2 (T2500)
showed that the archived panel behind the frozen 1,471 WU Falcon charge cycles 8 fixtures over
64 checks. D3 (T2504) priced Falcon at C_D3 = 1,608 WU, the maximum over 3 pinned cores and two
distinct layouts. D4 closes the loop (4 of the 6 turns Directive 9 allows):
  D4.1 pin D1, D2 and D3 by sha256;
  D4.2 rerun the pinned D3 unchanged; the Falcon row is C_F = max(1,608, every rerun cell),
       with each cell repriced from its d_rel rounded up by 5e-6, raise-only;
  D4.3 FE-1 (0xc4) is coupled to the same timing family; until a D1-compliant FE-1 rerun exists
       its provisional charge is ceil(1,641 * C_F / 1,471), which Z3 shows is never below the
       additive carry C_F + 170 for any C_F >= 1,471;
  D4.4 the rule is frozen: an independent D1-compliant rerun can only raise C_F through max();
       lowering C_F or FE-1 needs a new Z/D draft.
0 new consensus bytes. Two charge constants change; adoption still needs the independent rerun.
'''
import hashlib
import json
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

HERE = Path(__file__).resolve().parent
PINNED = {
    'D1': 'sit_bip_0002_r6_5_d1_distinct_fixture_calibration.py',
    'D2': 'sit_bip_0002_r6_5_d2_bank8_panel_recheck.py',
    'D3': 'sit_bip_0002_r6_5_d3_falcon_multicore_distinct_key_price.py',
}
BLOCK = 4_000_000
H_REF = 2306
LIMIT = Fr(6 * H_REF, 5)
DELTA_ARCH = Fr(1042, 100000)
HEAD = 1 + Fr(3, 2) * DELTA_ARCH
C_FROZEN = 1471
C_F1 = 1468
C_D2 = 1606
D2_D_REL = Fr(10935, 10000)
C_D3_ARCHIVED = 1608
FE_FROZEN = 1641
FE_DELTA = FE_FROZEN - C_FROZEN
ROUND_UP = Fr(1, 200000)
BAND = Fr(3, 100)

CHECKS, FAILS = {}, []


def ck(name, ok, detail=None):
    CHECKS[name] = bool(ok)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def checks_at(c):
    return BLOCK // c


def price(f, start=1000):
    c = start
    while checks_at(c) * f > LIMIT:
        c += 1
    return c


def rv(fr):
    return z3.RealVal('%d/%d' % (fr.numerator, fr.denominator))


def z3_holds(c, f):
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n >= 0, n * c <= BLOCK, z3.ToReal(n) * rv(f) > rv(LIMIT))
    return str(s.check())


def z3_fe_coupling():
    c = z3.Int('c')
    s = z3.Solver()
    s.add(c >= C_FROZEN, FE_FROZEN * c < C_FROZEN * (c + FE_DELTA))
    return str(s.check())


def fe_provisional(c_f):
    return -((-FE_FROZEN * c_f) // C_FROZEN)


def freeze_raise(current, reports):
    return max([current] + list(reports))


def run_d3():
    p = subprocess.run([sys.executable, str(HERE / PINNED['D3'])],
                       capture_output=True, text=True, timeout=900)
    lines = p.stdout.splitlines()
    idx = [i for i, ln in enumerate(lines) if ln.startswith('PASS:') or ln.startswith('FAIL:')]
    k = idx[-1] if idx else -1
    body = chr(10).join(lines[:k]) if k >= 0 else p.stdout
    status = lines[k] if k >= 0 else ''
    try:
        rep = json.loads(body)
    except Exception:
        rep = None
    return p.returncode, rep, status, p.stderr[-300:]


def main():
    t0 = time.time()
    rep = {'draft': 'SIT-BIP-0002 R6.5-D4 (freeze of the distinct-signature Falcon price loop)'}
    pins = {}
    for k, name in PINNED.items():
        f = HERE / name
        pins[k] = hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None
    ck('pinned_files_present', all(pins.values()), pins)
    ck('f1_1_formula_reproduces_1468', price(HEAD) == C_F1, price(HEAD))
    ck('d2_candidate_1606_reproduces', price(HEAD * D2_D_REL) == C_D2, price(HEAD * D2_D_REL))
    ck('z3_fe_multiplicative_ge_additive_unsat', z3_fe_coupling() == 'unsat')

    if pins['D3']:
        rc, d3, status, err = run_d3()
    else:
        rc, d3, status, err = 1, None, '', 'missing D3'
    tok = (d3 or {}).get('token')
    ck('d3_rerun_passes_unchanged', rc == 0 and tok in ('D3_FALCON_RAISE_CANDIDATE', 'D3_FALCON_1471_HOLDS'),
       (rc, status, err))

    cells_in = ((d3 or {}).get('falcon_price') or {}).get('cells') or {}
    cells = {}
    for name, v in cells_in.items():
        d_up = Fr(str(v['d_rel'])) + ROUND_UP
        f = HEAD * d_up
        cells[name] = {'d_rel_up': d_up, 'f': f, 'C_reported': int(v['C']), 'C': max(int(v['C']), price(f))}
    ck('rerun_has_6_cells', len(cells) == 6, len(cells))

    res = {}
    if cells:
        c_rerun = max(v['C'] for v in cells.values())
        arg = max(cells, key=lambda k: (cells[k]['C'], cells[k]['d_rel_up']))
        c_f = freeze_raise(C_D3_ARCHIVED, [v['C'] for v in cells.values()])
        fe = fe_provisional(c_f)
        holds = {k: z3_holds(c_f, v['f']) for k, v in cells.items()}
        p_arg = price(cells[arg]['f'])
        ck('rerun_within_3pct_of_1608', abs(Fr(c_rerun - C_D3_ARCHIVED, C_D3_ARCHIVED)) <= BAND, c_rerun)
        ck('raise_only_vs_1471_and_1608', c_f >= C_D3_ARCHIVED > C_FROZEN, c_f)
        ck('z3_every_rerun_cell_holds_at_C_F', all(x == 'unsat' for x in holds.values()), holds)
        ck('z3_agrees_with_price_loop_at_argmax', z3_holds(p_arg, cells[arg]['f']) == 'unsat'
           and z3_holds(p_arg - 1, cells[arg]['f']) == 'sat', (arg, p_arg))
        ck('fe_provisional_ge_additive', fe >= c_f + FE_DELTA, (fe, c_f + FE_DELTA))
        ck('fe_provisional_raise_only', fe >= FE_FROZEN, fe)
        ck('freeze_rule_lower_report_ignored', freeze_raise(c_f, [c_f - 50]) == c_f)
        ck('freeze_rule_higher_report_raises', freeze_raise(c_f, [c_f + 7]) == c_f + 7)
        res = {
            'rerun_status_line': status,
            'rerun_cells': {k: {'d_rel_up': round(float(v['d_rel_up']), 6), 'C_reported': v['C_reported'],
                                'C_rounded_up': v['C']} for k, v in cells.items()},
            'rerun_argmax_cell': arg,
            'rerun_C_max': c_rerun,
            'C_D3_archived': C_D3_ARCHIVED,
            'C_F_frozen_raise_only': c_f,
            'falcon_checks_per_block': {'at_1471': checks_at(C_FROZEN), 'at_C_F': checks_at(c_f)},
            'worst_ratio_at_C_F': round(float(max(checks_at(c_f) * v['f'] for v in cells.values()) / H_REF), 5),
            'fe1_provisional_WU': fe,
            'fe1_additive_carry_WU': c_f + FE_DELTA,
            'fe1_checks_per_block': {'at_1641': checks_at(FE_FROZEN), 'at_provisional': checks_at(fe)},
            'z3_cells_at_C_F': holds,
        }

    rep.update({
        'pins_sha256': pins,
        'falcon_freeze': res,
        'rules': {
            'D4.1': 'D1, D2 and D3 are pinned by the sha256 values in this receipt; editing any of them requires a new D number.',
            'D4.2': 'Falcon row C_F = max(1,608, every cell of a rerun of the pinned D3), each cell repriced from d_rel + 5e-6 (round-up), never below 1,471.',
            'D4.3': 'FE-1 (0xc4) provisional charge = ceil(1,641 * C_F / 1,471) until a D1-compliant FE-1 timing exists; Z3 shows it is >= C_F + 170 for all C_F >= 1,471.',
            'D4.4': 'Frozen: an independent D1-compliant rerun (Benchmarker, Red-Team or a Z9-admitted V2 report) raises C_F via max() with no new draft; any lowering needs a new draft.',
            'D4.5': 'Reopen the D-loop only if a Red-Team gate shows a ground (adversarially chosen) Falcon fixture set whose d_rel exceeds every D3 cell by more than 1/20.',
            'D4.6': '0 new consensus bytes. ML-DSA-44 and SLH-DSA-128s rows, Z9 intake freeze and the 395,009 WU cap unchanged.',
        },
        'scope': 'Rerun on one host with stock liboqs through the pinned D3 native harness; random 32-byte messages, no ground fixtures. H = 2306 and delta_arch = 1.042% are archived constants. The FE-1 carry is a conservative scaling, not a measurement.',
        'veto_effect': 'Does not lift R6.5. Closes the Falcon pricing question raised by D1/D2 at a frozen raise-only rule. The blocker remains physical arm64/apple_m/riscv64 sit-z9-report/1 records plus an independent D1-compliant Falcon rerun.',
        'checks': CHECKS,
        'checks_passed': sum(1 for v in CHECKS.values() if v),
        'checks_total': len(CHECKS),
        'failures': FAILS,
        'token': 'D4_FALCON_PRICE_FROZEN' if not FAILS else 'D4_GATE_FAILED',
        'runtime_s': round(time.time() - t0, 2),
    })
    print(json.dumps(rep, indent=1, default=str))
    if FAILS:
        print('FAIL: SIT-BIP-0002 R6.5-D4 | %s' % ','.join(FAILS))
        return 1
    print('PASS: SIT-BIP-0002 R6.5-D4 | D4_FALCON_PRICE_FROZEN | C_F=%d (rerun max %d, archived 1608) FE1=%d | %d/%d checks' % (
        res['C_F_frozen_raise_only'], res['rerun_C_max'], res['fe1_provisional_WU'], len(CHECKS), len(CHECKS)))
    return 0


if __name__ == '__main__':
    sys.exit(main())

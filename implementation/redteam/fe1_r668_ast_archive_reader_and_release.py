#!/usr/bin/env python3
'''Red-Team 0304-R668: one archive reader for FE-1, then the release decision.

No new rule, 0 consensus bytes. RECEIPT_KIND = GATE_RECEIPT_NO_RULE

Why R667 (T2017) printed HELD_STATIC: ledger v5 (T2016) wrapped ARCHIVED_U_PS in parentheses,
`ARCHIVED_U_PS = ({...})`, so R665's list/tuple regex could read it. R666's archive_dict() regex only
matches a bare '{' after '=', so it read 0 entries and failed S3/S4. No frozen value changed.
Red-Team's two readers demand incompatible spellings of one literal: a Red-Team bug, not an FE-1 finding.

This receipt
  A reads ARCHIVED_U_PS and the frozen literals with Python's ast (dict/list/tuple, parenthesised or
    not) and shows what R665's archive() and R666's archive_dict() return on the same file;
  B runs the ledger unchanged (must exit 0, status PASS, no fails);
  C runs the unchanged T2008 F10 gate with F10_LEDGER=1 and F10_RUNS=2;
  D checks the R6.5.9-m envelope and the 1,602 WU price in integer Z3;
  E classifies the T-005 brake rows 414, 524 and 396 (never dispositioned in code) plus 451 and 460
    with the unchanged W3.4 classifier and its exact integer optimum.
Exit 0 only on RELEASED_REDTEAM_WITHDRAWS_FE1_VETO with no T-005 row classified EXPLOIT; otherwise the
full diagnosis is printed and the script exits 1.
'''
import ast
import fnmatch
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import time
from fractions import Fraction

from z3 import And, Int, Solver, sat, get_version_string

T0 = time.time()
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
RT = os.path.join(ROOT, 'implementation', 'redteam')
LEDGER = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0304_adoption_closure_ledger.py')
GATE = os.path.join(RT, 'sit_bip_0304_r663_f10_port_trigger_closure_gate.py')
R665 = os.path.join(RT, 'sit_bip_0304_r665_f10_ledger_v4_release_receipt.py')
R666 = os.path.join(RT, 'fe1_r666_receipt_deadlock_release_decision.py')
W34 = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0001_w3_4_t005_report_admission.py')
SELF_BASE = os.path.basename(os.path.abspath(__file__))
L1_GLOB = 'sit_bip_0304_*.py'

GATE_SHA_T2008 = '3f9549af8dd5188cd6c4c287a985d1505825a52b7cfc9104fe94381555c702ef'
BUDGET = 251_210
E = 3_320
BSTAR = 97_137
B_ALLOW = -(-3 * BSTAR // 2)             # 145,706
S_REQ = (BUDGET - B_ALLOW - E) // 2      # 51,092
S_K_RETIRED = 75_376
GATE_RELEASE = 'F7_F9_CLOSED_REDTEAM_RELEASES_FE1'
RELEASE = 'RELEASED_REDTEAM_WITHDRAWS_FE1_VETO'

# Verbatim from the V2 digest emergency brake: (shard, block_wu, normalized_work_ratio, sha prefix)
T005_ROWS = [
    (414, 1280000, '51507796.33698228', '505d79ef4d13'),
    (524, 40145, '4181.492353233337', 'cb67ece3dc35'),
    (396, 750000, '62.5', '5d35c984bd6e'),
    (451, 810000, '2.53125', 'eca856cdb940'),
    (460, 810000, '103440087.68724881', 'd0dd34ba1851'),
]
T005_NEW = (414, 524, 396)


def log(msg):
    print('[rt-r668 %7.2fs] %s' % (time.time() - T0, msg), file=sys.stderr, flush=True)


def sha(path):
    with open(path, 'rb') as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def top_assigns(tree, name):
    out = []
    for node in tree.body:
        if isinstance(node, ast.Assign):
            if any(isinstance(t, ast.Name) and t.id == name for t in node.targets):
                out.append(node.value)
        elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) \
                and node.target.id == name and node.value is not None:
            out.append(node.value)
    return out


def ast_int(tree, name):
    vals = top_assigns(tree, name)
    if len(vals) != 1:
        return None
    try:
        x = ast.literal_eval(vals[0])
    except ValueError:
        return None
    return x if isinstance(x, int) and not isinstance(x, bool) else None


def ast_archive(tree):
    vals = top_assigns(tree, 'ARCHIVED_U_PS')
    if len(vals) != 1:
        return None
    x = ast.literal_eval(vals[0])
    seq = list(x.values()) if isinstance(x, dict) else list(x)
    return [int(u) for u in seq]


def foreign_reader(path, modname, fn, txt):
    '''Run another Red-Team receipt's own archive reader on the ledger text.'''
    if not os.path.exists(path):
        return {'ok': False, 'error': 'missing'}
    try:
        mod = load(path, modname)
        out = getattr(mod, fn)(txt)
    except Exception as exc:
        return {'ok': False, 'error': '%s: %s' % (type(exc).__name__, str(exc)[:160])}
    if out is None:
        return {'ok': True, 'n': 0, 'type': 'None'}
    if isinstance(out, (int, str)):
        return {'ok': True, 'n': None, 'type': type(out).__name__, 'value': str(out)[:80]}
    try:
        seq = list(out.values()) if isinstance(out, dict) else list(out)
    except TypeError:
        return {'ok': True, 'n': None, 'type': type(out).__name__}
    ints = [v for v in seq if isinstance(v, int) and not isinstance(v, bool)]
    return {'ok': True, 'n': len(seq), 'type': type(out).__name__, 'max': max(ints) if ints else None}


def overrun(bmax, smax, bmin=0, smin=0):
    b, e, s = Int('b'), Int('e'), Int('s')
    so = Solver()
    so.add(And(b >= bmin, b <= bmax, e >= 0, e <= E, s >= smin, s <= smax, b + e + 2 * s > BUDGET))
    return 'sat' if so.check() == sat else 'unsat'


def price_overrun(u):
    b, e = Int('b'), Int('e')
    so = Solver()
    so.add(And(b == u, e >= 0, e <= E, b + e > BUDGET))
    return 'sat' if so.check() == sat else 'unsat'


def run_script(path, env, timeout, prefix):
    t = time.time()
    try:
        p = subprocess.run([sys.executable, path], cwd=ROOT, env=env, capture_output=True, text=True,
                           timeout=timeout)
    except subprocess.TimeoutExpired:
        return {'rc': None, 'error': 'timeout', 'secs': round(time.time() - t, 2)}, None
    lines = p.stdout.rstrip().splitlines()
    idx = max((i for i, ln in enumerate(lines) if ln.startswith(('PASS: ' + prefix, 'FAIL: ' + prefix))),
              default=None)
    rec = {'rc': p.returncode, 'secs': round(time.time() - t, 2),
           'summary': lines[idx][:600] if idx is not None else None, 'stderr_tail': p.stderr[-600:]}
    if idx is None:
        return rec, None
    try:
        return rec, json.loads(chr(10).join(lines[:idx]))
    except ValueError as exc:
        rec['parse_error'] = str(exc)[:200]
        return rec, None


def t005_section():
    w34 = load(W34, 'rt_r668_w34')
    rows = []
    for shard, w, claim, shp in T005_ROWS:
        cls = w34.classify({'block_wu': w, 'claimed_ratio': claim})
        best, mix = w34.int_max(w, w34.W33)
        int_ratio = Fraction(best, w34.LCM)
        cont = w34.cont_max(w, w34.W33)
        rows.append({'shard': shard, 'sha': shp, 'block_wu': w, 'claim': claim, 'w34_class': cls,
                     'w33_int_max_ratio': round(float(int_ratio), 8), 'w33_int_mix': mix,
                     'w33_cont_bound': round(float(cont), 8),
                     'claim_over_cont_bound': round(float(Fraction(claim) / cont), 3),
                     'int_le_cont': int_ratio <= cont, 'int_le_1_2': int_ratio <= Fraction(6, 5),
                     'new_row': shard in T005_NEW})
    return {'w34_sha256': sha(W34), 'rows': rows}


def main():
    for p in (LEDGER, GATE, W34):
        if not os.path.exists(p):
            print('FAIL: 0304-R668 | missing ' + p)
            return 1
    if fnmatch.fnmatch(SELF_BASE, L1_GLOB):
        print('FAIL: 0304-R668 | own filename matches the ledger L1 glob')
        return 1

    # ---- A static, ast-based
    txt = open(LEDGER, encoding='utf-8').read()
    tree = ast.parse(txt)
    try:
        arch = ast_archive(tree)
    except (ValueError, SyntaxError) as exc:
        print('FAIL: 0304-R668 | ast reader could not evaluate ARCHIVED_U_PS: %s' % exc)
        return 1
    arch = arch or []
    lits = {n: ast_int(tree, n) for n in ('B_STAR_PS', 'B_ALLOW_PS', 'S_FROZEN_PS', 'S_ACCEPT_PS')}
    readers = {'r665_archive': foreign_reader(R665, 'rt_r668_r665', 'archive', txt),
               'r666_archive_dict': foreign_reader(R666, 'rt_r668_r666', 'archive_dict', txt)}
    archive_spelling = 'paren_dict' if '\nARCHIVED_U_PS = ({' in txt else (
        'bare_dict' if '\nARCHIVED_U_PS = {' in txt else 'other')
    static = {
        'S1_gate_unchanged_since_t2008': sha(GATE) == GATE_SHA_T2008,
        'S2_literals_r659m': (lits['B_STAR_PS'], lits['B_ALLOW_PS'], lits['S_FROZEN_PS'], lits['S_ACCEPT_PS'])
                             == (BSTAR, B_ALLOW, S_REQ, S_REQ),
        'S3_archive_parsed_ast': len(arch) >= 19,
        'S4_archive_max_is_bstar': bool(arch) and max(arch) == BSTAR,
        'S5_s_frozen_single_assignment': len(top_assigns(tree, 'S_FROZEN_PS')) == 1,
        'S6_self_outside_l1_glob': True,
    }
    st = {'ledger_sha256': sha(LEDGER), 'gate_sha256': sha(GATE), 'literals': lits,
          'archive_spelling': archive_spelling, 'archive_n_ast': len(arch),
          'archive_max_ast': max(arch) if arch else None, 'foreign_readers': readers}
    log('A static %s | %s' % (st, static))

    # ---- B ledger, unchanged
    led_rec, led = run_script(LEDGER, dict(os.environ), 220, '0304-ledger')
    led_fails = list((led or {}).get('fails') or [])
    ledger_ok = led is not None and led_rec.get('rc') == 0 and led.get('status') == 'PASS' and not led_fails
    live_u = []
    for u in ((led or {}).get('live_u_ps') or []):
        try:
            live_u.append(int(u))
        except (TypeError, ValueError):
            pass
    log('B ledger rc %s ok %s secs %s | %s' % (led_rec.get('rc'), ledger_ok, led_rec.get('secs'),
                                              (led_rec.get('summary') or '')[:300]))

    # ---- C unchanged T2008 gate (reruns the ledger itself)
    gate_rec, gate, gate_verdict, gate_failed = None, None, None, None
    if ledger_ok and all(static.values()):
        gate_rec, gate = run_script(GATE, dict(os.environ, F10_RUNS='2', F10_LEDGER='1'), 240, '0304-R663-F10')
        if gate is not None:
            gate_verdict, gate_failed = gate.get('verdict'), gate.get('failed_checks')
            live_u += [int(r['u_ps']) for r in gate.get('live', []) if isinstance(r, dict) and 'u_ps' in r]
        log('C gate rc %s | %s' % ((gate_rec or {}).get('rc'), ((gate_rec or {}).get('summary') or '')[:300]))
    gate_ok = gate is not None and gate_rec.get('rc') == 0 and gate_verdict == GATE_RELEASE and gate_failed == []

    # ---- D Z3
    u_max = max(arch + live_u + [BSTAR])
    z = {'Z1_r659m_envelope_overruns': overrun(B_ALLOW, S_REQ),
         'Z2_r659m_plus_1_overruns': overrun(B_ALLOW, S_REQ + 1, B_ALLOW, S_REQ + 1),
         'Z3_price_1602_at_u_max': price_overrun(u_max),
         'Z4_r659m_limit_at_u_max': overrun(u_max, S_REQ, u_max, S_REQ),
         'Z5_retired_75376_at_b_allow': overrun(B_ALLOW, S_K_RETIRED, B_ALLOW, S_K_RETIRED)}
    z_exp = {'Z1_r659m_envelope_overruns': 'unsat', 'Z2_r659m_plus_1_overruns': 'sat',
             'Z3_price_1602_at_u_max': 'unsat' if u_max + E <= BUDGET else 'sat',
             'Z4_r659m_limit_at_u_max': 'unsat' if u_max + E + 2 * S_REQ <= BUDGET else 'sat',
             'Z5_retired_75376_at_b_allow': 'sat'}
    lemma_ok = z == z_exp
    safe = z['Z3_price_1602_at_u_max'] == 'unsat' and z['Z4_r659m_limit_at_u_max'] == 'unsat'
    log('D z3 %s | u_max %d | lemma_ok %s' % (z, u_max, lemma_ok))

    # ---- E T-005 brake rows under the unchanged W3.4 classifier
    try:
        t005 = t005_section()
    except Exception as exc:
        print('FAIL: 0304-R668 | W3.4 classifier not loadable: %s: %s' % (type(exc).__name__, str(exc)[:200]))
        return 1
    t_rows = t005['rows']
    exploit_rows = [r['shard'] for r in t_rows if r['w34_class'] == 'EXPLOIT']
    bound_ok = all(r['int_le_cont'] and r['int_le_1_2'] for r in t_rows)
    e_ok = not exploit_rows and bound_ok
    log('E t005 %s | exploit %s | bound_ok %s' % ([(r['shard'], r['w34_class'], r['claim_over_cont_bound'])
                                                  for r in t_rows], exploit_rows, bound_ok))

    # ---- verdict
    if not all(static.values()):
        verdict = 'HELD_STATIC'
    elif not ledger_ok:
        verdict = 'HELD_LEDGER'
    elif not gate_ok:
        verdict = 'HELD_GATE'
    elif not safe:
        verdict = 'HELD_UNSAFE'
    else:
        verdict = RELEASE

    out = {
        'receipt': '0304-R668', 'verdict': verdict, 'static': static, 'ledger_static': st,
        'r667_hold_cause': {'r666_reader_n': readers['r666_archive_dict'].get('n'),
                            'r665_reader_n': readers['r665_archive'].get('n'),
                            'ast_reader_n': len(arch), 'archive_spelling': archive_spelling,
                            'kind': 'REDTEAM_PARSER_BUG_NOT_FE1'},
        'ledger': {'rc': led_rec.get('rc'), 'secs': led_rec.get('secs'), 'ok': ledger_ok, 'fails': led_fails,
                   'summary': led_rec.get('summary')},
        'gate': {'run': gate_rec is not None, 'rc': (gate_rec or {}).get('rc'), 'verdict': gate_verdict,
                 'failed_checks': gate_failed, 'summary': (gate_rec or {}).get('summary')},
        'live_u_ps': live_u, 'u_max_ps': u_max,
        'constants': {'budget_ps': BUDGET, 'e_ps': E, 'bstar_ps': BSTAR, 'b_allow_ps': B_ALLOW, 's_ps': S_REQ},
        'z3': z, 'z3_expected': z_exp, 'z3_version': get_version_string(),
        't005': t005, 't005_exploit_rows': exploit_rows,
        'note': '0 consensus bytes. No new rule. Red-Team FE-1 veto withdrawn only on ' + RELEASE,
        'file_sha256': sha(os.path.abspath(__file__)),
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    if not lemma_ok:
        print('FAIL: 0304-R668 | z3 %s != expected %s' % (z, z_exp))
        return 1
    if verdict != RELEASE or not e_ok:
        print('FAIL: 0304-R668 | %s | static %s | ledger ok %s | gate %s failed %s | t005 exploit %s bound_ok %s'
              % (verdict, [k for k, v in static.items() if not v], ledger_ok, gate_verdict, gate_failed,
                 exploit_rows, bound_ok))
        return 1
    print('PASS: 0304-R668 | %s | readers r665 %s r666 %s ast %d (%s) | ledger rc 0 | gate %s 0 failed | '
          'u_max %d | T-005 %s | %.1f s' % (
              verdict, readers['r665_archive'].get('n'), readers['r666_archive_dict'].get('n'), len(arch),
              archive_spelling, gate_verdict, u_max,
              ' '.join('%d:%s' % (r['shard'], r['w34_class']) for r in t_rows), time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())

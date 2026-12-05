#!/usr/bin/env python3
'''SIT-BIP-0102 R5.7-g4o-s: v0.5 display floor with d = 0 (closes the R5.7-g series).

Red-Team Turn 668: R5.7-g4o-m reads the sealed R5.7 log, and R5.2-a lets the host delete or roll
back sealed entries (it cannot forge them). Deleting only the DEFAULT entry of a dual-released input
makes g4o-m credit it; Core 28 refused the resulting 321,600-sat display against a 322,001-sat need.
Turn 671 named exactly this outcome as the trigger for its d = 0 fallback, which is frozen here.

  G1  run Red-Team's entry-omission audit unmodified and pin its 12 reported values;
  G2  run the Turn 671 g4o-m gate unmodified and pin its count-level enumeration (d = 0 never below
      Core, same worst-case overquote as g4o-m);
  G3  check the safety argument directly: every copy the coordinator can broadcast weighs at least
      W_est; the quote is non-increasing in the logged size and non-decreasing in the quoted size;
      the quoted size covers every replacement. A d = 1 control must break the argument and quote
      below Core somewhere (Turn 662 shape);
  G4  self-test: every pinned value +1 and three argument mutants must be rejected.
Display rule only. No consensus change; R5.4 (v0.4), R9.1 and R8 unchanged.
'''
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OMIT = 'implementation/redteam/sweep_0102_r57_g4om_entry_omission_audit.py'
G4OM = 'specs/drafts/sit_bip_0102_r57_g4o_m_v05_freeze.py'
SELF = 'specs/drafts/sit_bip_0102_r57_g4o_s_v05_freeze.py'
VERIFY = 'python3 ' + SELF

RULE_TEXT = {
    'R5.7-g4o-s': ('v_lo = ceil(W_est/4). The display credits no signature, own or co-signer, above 64 bytes '
                   'and reads no release history, so deleting or rolling back sealed R5.7 log entries cannot '
                   'change it. Devices sign SIT-BIP-0102 inputs with DEFAULT unless the PSBT requests another '
                   'type. A non-DEFAULT signature adds 1 to V and 0 to v_lo. No readback may raise v_lo.'),
    'supersedes': 'R5.7-g4o (Turn 660) and the R5.7-g4o-m amendment (Turn 671) for v0.5.',
    'timebox': ('The R5.7-g display series (Turns 600-672) closes here under standing directive 9. Any '
                'change to v_lo needs a new numbered revision and targets v0.6.'),
}

EXPECT = {
    'om_unsafe': 130, 'om_pres': 512, 'om_worst': 3, 'om_forged_valid': 0, 'om_forged_tried': 378,
    'om_z3_sat': 420, 'os_unsat': 3288, 'os_views': 3288, 'om_core_show': 321600, 'om_core_need': 322001,
    'os_core_show': 322001, 'os_extra': 5,
    'gm_checks': 807840, 'gm_g4o_below': 37072, 'gm_om_over': 19174, 'gm_d0_over': 19174,
}
OMIT_RE = (r'(\d+)/(\d+) sealed-log presentations make g4o-m over-credit \(worst \+(\d+) inputs\) with '
           r'(\d+)/(\d+) forged entries valid; Z3 g4o-m-omission sat (\d+), g4o-s unsat (\d+)/(\d+); '
           r'Core 28 refuses omission display (\d+) sat \(need (\d+)\) and admits g4o-s display (\d+) sat; '
           r'g4o-s max overquote vs g4o \+(\d+) sat')
OMIT_KEYS = ('om_unsafe', 'om_pres', 'om_worst', 'om_forged_valid', 'om_forged_tried', 'om_z3_sat',
             'os_unsat', 'os_views', 'om_core_show', 'om_core_need', 'os_core_show', 'os_extra')
GM_RE = (r'enumeration (\d+) checks/rule: g4o below (\d+), g4o-m below 0, d=0 below 0; '
         r'g4o-m max overquote (\d+) sat, d=0 max overquote (\d+) sat')
GM_KEYS = ('gm_checks', 'gm_g4o_below', 'gm_om_over', 'gm_d0_over')


def sha(rel):
    return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


def load(rel):
    spec = importlib.util.spec_from_file_location('g4om_gate_for_g4os', str(ROOT / rel))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def run(rel):
    t0 = time.time()
    p = subprocess.run([sys.executable, rel], cwd=ROOT, capture_output=True, text=True, timeout=900)
    passes = [ln for ln in p.stdout.splitlines() if ln.startswith('PASS')]
    return {'rc': p.returncode, 'line': passes[-1] if passes else '', 'stderr': p.stderr[-400:],
            'seconds': round(time.time() - t0, 1)}


def argument(g, d, fees):
    '''Display floor ceil((W+d)/4) against every broadcastable copy, by monotonicity and directly.'''
    W, cd, q = g.W577, g.cdiv, g.quote
    out = {'d': d, 'roles': {}, 'monotone_checks': 0, 'monotone_violations': 0,
           'direct_checks': 0, 'direct_below': 0, 'first_below': None}
    for role, own_n, other_n in g.ROLES:
        lo, hi = cd(W, 4), cd(W + own_n + other_n, 4)
        held_min = min(cd(W + k, 4) for k in range(own_n + other_n + 1))
        vlog = cd(W + d, 4)
        covers = all(cd(W + r + other_n, 4) >= cd(W + r + c, 4)
                     for r in range(own_n + 1) for c in (0, other_n))
        for fee in fees:
            for r, m in g.POLICIES:
                for V in range(lo, hi + 1):
                    for L in range(lo, hi):
                        out['monotone_checks'] += 1
                        if q(V, fee, L, r, m) < q(V, fee, L + 1, r, m):
                            out['monotone_violations'] += 1
                    if V < hi:
                        for L in range(lo, hi + 1):
                            out['monotone_checks'] += 1
                            if q(V, fee, L, r, m) > q(V + 1, fee, L, r, m):
                                out['monotone_violations'] += 1
                for own_rep in range(own_n + 1):
                    Vq = cd(W + own_rep + other_n, 4)
                    show = q(Vq, fee, vlog, r, m)
                    for co_rep in (0, other_n):
                        Vr = cd(W + own_rep + co_rep, 4)
                        for k in range(own_n + other_n + 1):
                            held = cd(W + k, 4)
                            need = q(Vr, fee, held, r, m)
                            out['direct_checks'] += 1
                            if show < need:
                                out['direct_below'] += 1
                                if out['first_below'] is None:
                                    out['first_below'] = {'role': role, 'fee': fee, 'policy': [r, m],
                                                          'logged_vb': vlog, 'held_vb': held, 'quote_vb': Vq,
                                                          'replacement_vb': Vr, 'display_sat': show,
                                                          'core_need_sat': need}
        out['roles'][role] = {'held_min_vb': held_min, 'logged_vb': vlog,
                              'floor_le_every_copy': vlog <= held_min, 'quote_size_covers_replacement': covers}
    return out


def safe(a):
    return a['monotone_violations'] == 0 and all(
        x['floor_le_every_copy'] and x['quote_size_covers_replacement'] for x in a['roles'].values())


def check(f, a0, a1, g):
    probs = ['%s: got %r expected %r' % (k, f.get(k), v) for k, v in EXPECT.items() if f.get(k) != v]
    if f.get('om_core_show') != g.quote(805, 320400, 802, 1000, 1000):
        probs.append('omission display %r != independent quote' % f.get('om_core_show'))
    if f.get('os_core_show') != g.quote(805, 320400, 801, 1000, 1000) or f.get('os_core_show') != f.get('om_core_need'):
        probs.append('g4o-s display %r != Core need %r' % (f.get('os_core_show'), f.get('om_core_need')))
    if f.get('gm_d0_over') != f.get('gm_om_over'):
        probs.append('d=0 worst-case overquote differs from g4o-m')
    if f.get('os_unsat') != f.get('os_views'):
        probs.append('g4o-s not unsat in every Red-Team view')
    if not safe(a0) or a0['direct_below'] != 0:
        probs.append('d=0 safety argument failed (below %d)' % a0['direct_below'])
    if safe(a1) or a1['direct_below'] < 1:
        probs.append('d=1 control did not break the argument')
    return probs


def main():
    t0 = time.time()
    problems = []
    for rel in (OMIT, G4OM):
        if not (ROOT / rel).exists():
            print('FAIL SIT-BIP-0102 R5.7-g4o-s v0.5 freeze: missing ' + rel)
            return 1
    g = load(G4OM)
    if (g.quote(805, 320400, 802, 1000, 1000), g.quote(805, 320400, 801, 1000, 1000)) != (321600, 322001):
        problems.append('Turn 577 arithmetic changed')
    fees = sorted(set(g.FEES) | set(range(1, 4000001, 7919)))
    ta = time.time()
    a0 = argument(g, 0, fees)
    a1 = argument(g, 1, fees)
    arg_s = round(time.time() - ta, 1)

    om = run(OMIT)
    gm = run(G4OM)
    if om['rc'] != 0 or not om['line']:
        problems.append('omission audit rc=%d stderr=%r' % (om['rc'], om['stderr']))
    if gm['rc'] != 0 or not gm['line']:
        problems.append('g4o-m gate rc=%d stderr=%r' % (gm['rc'], gm['stderr']))
    facts = {}
    m = re.search(OMIT_RE, om['line'])
    for i, k in enumerate(OMIT_KEYS):
        facts[k] = int(m.group(i + 1)) if m else None
    m = re.search(GM_RE, gm['line'])
    for i, k in enumerate(GM_KEYS):
        facts[k] = int(m.group(i + 1)) if m else None
    problems += check(facts, a0, a1, g)

    mutants = rejected = 0
    for k in EXPECT:
        if not isinstance(facts.get(k), int):
            continue
        mut = dict(facts)
        mut[k] += 1
        mutants += 1
        rejected += bool(check(mut, a0, a1, g))
    if mutants != len(EXPECT) or rejected != mutants:
        problems.append('self-test: %d/%d value mutants rejected, expected %d' % (rejected, mutants, len(EXPECT)))
    arg_rejected = 0
    m0 = json.loads(json.dumps(a0))
    m0['direct_below'] = 1
    arg_rejected += bool(check(facts, m0, a1, g))
    m1 = json.loads(json.dumps(a1))
    m1['direct_below'] = 0
    arg_rejected += bool(check(facts, a0, m1, g))
    m0 = json.loads(json.dumps(a0))
    m0['roles']['alice']['floor_le_every_copy'] = False
    arg_rejected += bool(check(facts, m0, a1, g))
    if arg_rejected != 3:
        problems.append('self-test: %d/3 argument mutants rejected' % arg_rejected)

    report = {
        'schema': 'sitoshi/sit-bip-0102-r57-g4o-s-v05-freeze/1',
        'revision': 'R5.7-g4o-s (d = 0) frozen for v0.5 under the Turn 671 fallback clause (Red-Team Turn 668)',
        'rule_text': RULE_TEXT,
        'facts': facts,
        'argument': {'fees': len(fees), 'seconds': arg_s, 'd0': a0, 'd1_control': a1},
        'pass_lines': {'omission_audit': om['line'], 'g4o_m_gate': gm['line']},
        'subprocess_seconds': {'omission_audit': om['seconds'], 'g4o_m_gate': gm['seconds']},
        'source_sha256': {OMIT: sha(OMIT), G4OM: sha(G4OM), 'self': sha(SELF)},
        'self_test': {'value_mutants': mutants, 'value_rejected': rejected,
                      'argument_mutants': 3, 'argument_rejected': arg_rejected},
        'problems': problems,
        'reopen_condition': 'a Core 28 run that refuses ceil(W_est/4)-based display while admitting Core need; targets v0.6',
        'unchanged': 'R5.7-h2 V and W, relay floor, R5.1 seal, R5.7-f, R5.7-i, consensus, R5 witness layout, R5.4 (v0.4), R9.1 and R8.',
        'scope': 'Display rule only. Core behaviour from Red-Team regtest; argument is integer arithmetic over the Core 28 replacement terms. No consensus change.',
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.time() - t0, 1),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    if problems:
        print('FAIL SIT-BIP-0102 R5.7-g4o-s v0.5 freeze: %s' % problems[:8])
        return 1
    print('PASS SIT-BIP-0102 R5.7-g4o-s v0.5 freeze: Red-Team omission %d/%d presentations over-credit g4o-m '
          '(worst +%d), forged valid %d/%d; Z3 g4o-m-omission sat %d, g4o-s unsat %d/%d; Core 28 omission display '
          '%d refused, need %d, g4o-s %d admitted; g4o-m gate %d checks/rule, d=0 below 0, overquote %d sat '
          '(= g4o-m %d); argument d=0 %d direct checks below 0, %d monotone checks 0 violations, d=1 control '
          'below %d; mutants %d/%d + %d/3; %.1fs' % (
              facts['om_unsafe'], facts['om_pres'], facts['om_worst'], facts['om_forged_valid'],
              facts['om_forged_tried'], facts['om_z3_sat'], facts['os_unsat'], facts['os_views'],
              facts['om_core_show'], facts['om_core_need'], facts['os_core_show'], facts['gm_checks'],
              facts['gm_d0_over'], facts['gm_om_over'], a0['direct_checks'], a0['monotone_checks'],
              a1['direct_below'], rejected, mutants, arg_rejected, report['wall_seconds']))
    return 0


if __name__ == '__main__':
    sys.exit(main())

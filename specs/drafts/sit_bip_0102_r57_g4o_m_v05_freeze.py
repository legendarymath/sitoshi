#!/usr/bin/env python3
'''SIT-BIP-0102 R5.7-g4o-m: v0.5 display floor that survives dual DEFAULT/ALL releases.

Red-Team Turn 662: a coordinator can ask the device to sign one input twice over the same txid,
first DEFAULT and then ALL. R5.7-g4o credits the ALL release (+1 WU), but the coordinator can
broadcast the DEFAULT copy. Turn 577 shape: g4o logs 802 vB, Core holds 801 vB, display 321,600 sat
against a 322,001-sat Core need. Turn 660's freeze named exactly this as its reopen condition.

This gate:
  G1  runs Red-Team's dual-release audit unmodified (Core 28 regtest + Z3 over 408 histories) and
      pins its reported values;
  G2  runs the Turn 660 g4o freeze unmodified so the single-release evidence stays green;
  G3  independently enumerates per-input release states {DEFAULT only, non-DEFAULT only, both or
      log missing} for both roles, every held copy the coordinator can broadcast, own replacement
      widths 0..n, co-signer replacement DEFAULT/ALL, 10 prior fees and 3 relay policies. Display
      and Core-need arithmetic depend only on the count of inputs in each state, so the enumeration
      runs over count triples. g4o-m and the d = 0 fallback must never quote below Core; g4o as
      written must (reproducing Turn 662); g4o-m must equal g4o whenever no input was released twice;
  G4  checker self-test: every pinned value +1 and two tally mutants must be rejected.
Display rule only. No consensus change; R5.4 (v0.4), R9.1 and R8 unchanged.
'''
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DUAL = 'implementation/redteam/sweep_0102_r57_g4o_dual_release_audit.py'
FREEZE = 'specs/drafts/sit_bip_0102_r57_g4o_v05_freeze.py'
VERIFY = 'python3 specs/drafts/sit_bip_0102_r57_g4o_m_v05_freeze.py'
W577, ALICE_N, BOB_N = 3204, 3, 10
ROLES = (('alice', ALICE_N, BOB_N), ('bob', BOB_N, ALICE_N))
FEES = (1, 999, 3218, 100000, 257921, 320400, 322001, 801000, 1234567, 4000000)
POLICIES = ((1000, 1000), (1000, 5000), (2000, 1000))
RULES = ('g4o_as_written', 'g4o_m', 'd0')

RULE_TEXT = {
    'R5.7-g4o-m': ('v_lo = ceil((W_est + d)/4). An own input adds 1 to d only if the device has released at '
                   'least one signature for it over this txid and every such signature used a hash type other '
                   'than DEFAULT. The device appends each release (input, hash type) to the sealed R5.7 log '
                   'before exporting the signature; an input with any DEFAULT release, or with a missing or '
                   'rolled-back log entry, adds 0. Co-signer inputs add 0 to v_lo and 1 to V. No readback may '
                   'raise v_lo.'),
    'fallback': ('If any later Core 28 run refuses a g4o-m display while admitting Core need, v0.5 devices '
                 'use d = 0 (v_lo = ceil(W_est/4)), which no broadcast copy can undercut. The R5.7-g series '
                 'then closes; further refinements target v0.6.'),
}

EXPECT = {
    'rt_held': 801, 'rt_g4o_log': 802, 'rt_rep': 805, 'rt_g4o_show': 321600, 'rt_need': 322001,
    'rt_g4om_show': 322001, 'rt_hist': 408, 'rt_g4o_sat': 99, 'rt_g4om_unsat': 408, 'rt_g4om_total': 408,
    'rt_single': 4, 'rt_prior': 320400, 'fz_g4o': 322001, 'fz_mut_k': 24, 'fz_mut_n': 24,
}
DUAL_RE = (r'Core holds (\d+) vB, g4o logs (\d+) vB; replacement (\d+) vB: g4o display (\d+) refused, '
           r'Core need (\d+) admitted \(need-1 refused\), g4o-m (\d+) admitted; Z3 (\d+) histories: '
           r'g4o sat (\d+), g4o-m unsat (\d+)/(\d+); single-release identical (\d+)')
DUAL_KEYS = ('rt_held', 'rt_g4o_log', 'rt_rep', 'rt_g4o_show', 'rt_need', 'rt_g4om_show', 'rt_hist',
             'rt_g4o_sat', 'rt_g4om_unsat', 'rt_g4om_total', 'rt_single')


def cdiv(a, b):
    return -(-a // b)


def quote(V, fee, vlog, r, m):
    '''Replacement minimum: relay floor, BIP125 rules 3+4, strict sat/kvB rate, exact rate.'''
    return max(cdiv(m * V, 1000), fee + cdiv(r * V, 1000),
               cdiv((fee * 1000 // vlog + 1) * V, 1000), fee * V // vlog + 1)


def sha(rel):
    return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


def run(rel):
    t0 = time.time()
    p = subprocess.run([sys.executable, rel], cwd=ROOT, capture_output=True, text=True, timeout=300)
    passes = [ln for ln in p.stdout.splitlines() if ln.startswith('PASS')]
    return {'rc': p.returncode, 'line': passes[-1] if passes else '', 'stdout': p.stdout,
            'stderr': p.stderr[-400:], 'seconds': round(time.time() - t0, 1)}


def dual_json(stdout):
    i = stdout.rfind('\nPASS')
    try:
        return json.loads(stdout[:i] if i >= 0 else stdout)
    except ValueError:
        return None


def enumerate_releases():
    out = {}
    for role, own_n, other_n in ROLES:
        st = {k: {'checks': 0, 'below': 0, 'max_overquote_sat': 0, 'first_below': None} for k in RULES}
        triples = single = single_equal = 0
        for a in range(own_n + 1):              # inputs released only non-DEFAULT
            for both in range(own_n - a + 1):  # inputs released DEFAULT and non-DEFAULT, or log missing
                triples += 1
                credit = {'g4o_as_written': a + both, 'g4o_m': a, 'd0': 0}
                if both == 0:
                    single += 1
                    single_equal += credit['g4o_as_written'] == credit['g4o_m']
                vlog = {k: cdiv(W577 + c, 4) for k, c in credit.items()}
                for x in range(both + 1):            # dual inputs broadcast with the non-DEFAULT witness
                    for c in range(other_n + 1):     # co-signer inputs broadcast non-DEFAULT
                        held = cdiv(W577 + a + x + c, 4)
                        for own_rep in range(own_n + 1):
                            Vq = cdiv(W577 + own_rep + other_n, 4)
                            for co_rep in (0, other_n):
                                Vr = cdiv(W577 + own_rep + co_rep, 4)
                                for fee in FEES:
                                    for r, m in POLICIES:
                                        need = quote(Vr, fee, held, r, m)
                                        for k in RULES:
                                            s = st[k]
                                            s['checks'] += 1
                                            show = quote(Vq, fee, vlog[k], r, m)
                                            if show < need:
                                                s['below'] += 1
                                                if s['first_below'] is None:
                                                    s['first_below'] = {
                                                        'nondefault_only': a, 'dual_or_unlogged': both,
                                                        'dual_broadcast_nondefault': x, 'cosigner_nondefault': c,
                                                        'own_rep': own_rep, 'co_rep': co_rep, 'fee': fee,
                                                        'policy': [r, m], 'logged_vb': vlog[k], 'held_vb': held,
                                                        'quote_vb': Vq, 'replacement_vb': Vr,
                                                        'display_sat': show, 'core_need_sat': need}
                                            elif k != 'g4o_as_written' and show - need > s['max_overquote_sat']:
                                                s['max_overquote_sat'] = show - need
        out[role] = {'count_triples': triples, 'single_release_triples': single,
                     'single_release_equal': single_equal, 'rules': st}
    return out


def check(f, brute):
    probs = ['%s: got %r expected %r' % (k, f.get(k), v) for k, v in EXPECT.items() if f.get(k) != v]
    for a, b in (('ind_g4o_show', 'rt_g4o_show'), ('ind_need', 'rt_need'), ('ind_g4om_show', 'rt_g4om_show')):
        if f.get(a) is None or f.get(a) != f.get(b):
            probs.append('cross %s=%r != %s=%r' % (a, f.get(a), b, f.get(b)))
    for role, res in brute.items():
        rs = res['rules']
        if rs['g4o_m']['below'] != 0:
            probs.append('%s: g4o-m quotes below Core in %d cases' % (role, rs['g4o_m']['below']))
        if rs['d0']['below'] != 0:
            probs.append('%s: d=0 fallback quotes below Core in %d cases' % (role, rs['d0']['below']))
        if res['single_release_equal'] != res['single_release_triples']:
            probs.append('%s: g4o-m differs from g4o on single-release histories' % role)
    if sum(res['rules']['g4o_as_written']['below'] for res in brute.values()) < 1:
        probs.append('g4o-as-written gap (Turn 662) not reproduced by enumeration')
    return probs


def main():
    t0 = time.time()
    problems = []
    for rel in (DUAL, FREEZE):
        if not (ROOT / rel).exists():
            print('FAIL SIT-BIP-0102 R5.7-g4o-m v0.5 freeze: missing ' + rel)
            return 1
    b = (quote(805, 320400, 802, 1000, 1000), quote(805, 320400, 801, 1000, 1000))
    if b != (321600, 322001):
        problems.append('Turn 577 arithmetic %r' % (b,))
    if not any(w in RULE_TEXT['R5.7-g4o-m'].lower() for w in ('every signature', 'released', 'each release')):
        problems.append('g4o-m text does not name the release history')

    tb = time.time()
    brute = enumerate_releases()
    brute_s = round(time.time() - tb, 1)

    dual = run(DUAL)
    fz = run(FREEZE)
    if dual['rc'] != 0 or not dual['line']:
        problems.append('dual-release audit rc=%d stderr=%r' % (dual['rc'], dual['stderr']))
    if fz['rc'] != 0 or not fz['line']:
        problems.append('g4o freeze rc=%d stderr=%r' % (fz['rc'], fz['stderr']))

    facts = {}
    m = re.search(DUAL_RE, dual['line'])
    for i, k in enumerate(DUAL_KEYS):
        facts[k] = int(m.group(i + 1)) if m else None
    m = re.search(r'g4o (\d+) admitted', fz['line'])
    facts['fz_g4o'] = int(m.group(1)) if m else None
    m = re.search(r'mutants (\d+)/(\d+) rejected', fz['line'])
    facts['fz_mut_k'], facts['fz_mut_n'] = (int(m.group(1)), int(m.group(2))) if m else (None, None)
    dj = dual_json(dual['stdout']) or {}
    reg = dj.get('regtest', {}) if isinstance(dj, dict) else {}
    facts['rt_prior'] = reg.get('prior_fee_sat')
    if all(isinstance(facts.get(k), int) for k in ('rt_prior', 'rt_rep', 'rt_g4o_log', 'rt_held')):
        facts['ind_g4o_show'] = quote(facts['rt_rep'], facts['rt_prior'], facts['rt_g4o_log'], 1000, 1000)
        facts['ind_need'] = quote(facts['rt_rep'], facts['rt_prior'], facts['rt_held'], 1000, 1000)
        facts['ind_g4om_show'] = quote(facts['rt_rep'], facts['rt_prior'], facts['rt_held'], 1000, 1000)
    problems += check(facts, brute)

    mutants = rejected = 0
    for k in EXPECT:
        if facts.get(k) is None:
            continue
        mut = dict(facts)
        mut[k] += 1
        mutants += 1
        rejected += bool(check(mut, brute))
    if mutants != len(EXPECT) or rejected != mutants:
        problems.append('self-test: %d/%d value mutants rejected, expected %d' % (rejected, mutants, len(EXPECT)))
    tally_rejected = 0
    bm = json.loads(json.dumps(brute))
    bm['alice']['rules']['g4o_m']['below'] = 1
    tally_rejected += bool(check(facts, bm))
    bm = json.loads(json.dumps(brute))
    for res in bm.values():
        res['rules']['g4o_as_written']['below'] = 0
    tally_rejected += bool(check(facts, bm))
    if tally_rejected != 2:
        problems.append('self-test: %d/2 tally mutants rejected' % tally_rejected)

    per_rule = sum(res['rules']['g4o_m']['checks'] for res in brute.values())
    g4o_below = sum(res['rules']['g4o_as_written']['below'] for res in brute.values())
    om_over = max(res['rules']['g4o_m']['max_overquote_sat'] for res in brute.values())
    d0_over = max(res['rules']['d0']['max_overquote_sat'] for res in brute.values())
    report = {
        'schema': 'sitoshi/sit-bip-0102-r57-g4o-m-v05-freeze/1',
        'revision': 'R5.7-g4o-m amends frozen R5.7-g4o under its Turn 660 reopen condition (Red-Team Turn 662)',
        'rule_text': RULE_TEXT,
        'facts': facts,
        'redteam_g4o_text_named_history': dj.get('g4o_rule_text_names_release_history') if isinstance(dj, dict) else None,
        'enumeration': {'checks_per_rule': per_rule, 'fees': list(FEES), 'policies': [list(p) for p in POLICIES],
                        'seconds': brute_s, 'roles': brute},
        'pass_lines': {'dual_release_audit': dual['line'], 'g4o_freeze': fz['line']},
        'subprocess_seconds': {'dual_release_audit': dual['seconds'], 'g4o_freeze': fz['seconds']},
        'source_sha256': {DUAL: sha(DUAL), FREEZE: sha(FREEZE), 'self': sha('specs/drafts/sit_bip_0102_r57_g4o_m_v05_freeze.py')},
        'self_test': {'value_mutants': mutants, 'value_rejected': rejected, 'tally_mutants': 2,
                      'tally_rejected': tally_rejected},
        'problems': problems,
        'unchanged': 'R5.7-h2 V and W, relay floor, R5.1 seal, R5.7-f, R5.7-i, consensus, R5 witness layout, R5.4 (v0.4), R9.1 and R8.',
        'scope': 'Display rule only. Core behaviour from Red-Team regtest; enumeration is integer arithmetic over the Core 28 replacement terms. No consensus change.',
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.time() - t0, 1),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    if problems:
        print('FAIL SIT-BIP-0102 R5.7-g4o-m v0.5 freeze: %s' % problems[:8])
        return 1
    print('PASS SIT-BIP-0102 R5.7-g4o-m v0.5 freeze: Core 28 held %d vB, g4o logged %d vB; g4o %d refused, need %d admitted, '
          'g4o-m %d admitted; Red-Team Z3 g4o sat %d, g4o-m unsat %d/%d; enumeration %d checks/rule: g4o below %d, '
          'g4o-m below 0, d=0 below 0; g4o-m max overquote %d sat, d=0 max overquote %d sat; g4o freeze mutants %d/%d; '
          'self-test %d/%d + 2/2; %.1fs' % (
              facts['rt_held'], facts['rt_g4o_log'], facts['rt_g4o_show'], facts['rt_need'], facts['rt_g4om_show'],
              facts['rt_g4o_sat'], facts['rt_g4om_unsat'], facts['rt_g4om_total'], per_rule, g4o_below,
              om_over, d0_over, facts['fz_mut_k'], facts['fz_mut_n'], rejected, mutants, report['wall_seconds']))
    return 0


if __name__ == '__main__':
    sys.exit(main())

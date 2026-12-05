#!/usr/bin/env python3
'''SIT-BIP-0102 R5.7-g4o-sigma: v0.5 fee display sized the way Core 28 sizes relay and RBF.

Red-Team Turn 675: g4o-s bounds both sizes by weight, but Core 28 uses
vsize = ceil(max(weight, bytespersigop * sigop_cost) / 4). One 1-of-1 bare-multisig payee output has
sigop cost 80, so at the default 20 bytes per sigop it adds 1,600 WU of size. Core refused g4o-s in 8 of
16 cases (worst: 3,553 sat shown, 4,800 needed). Turn 677 (Benchmarker) measured the same signed sweep at
200, 400 and 800 vB on nodes set to 10, 20 and 40 bytes per sigop, so a fixed factor of 20 is right only
for default-policy peers. This is the g4o-s reopen condition; only the S term changes.

R5.7-g4o-sigma: the display declares an interval [b_min, b_max] of peer -bytespersigop values (default
[20, 20]). v_lo = ceil(max(W_est, b_min*S_p)/4) and V = ceil(max(W_q, b_max*S_r)/4). With S = 0 it is
g4o-s exactly. It is safe for every peer inside the interval because Core's size is non-decreasing in b,
and the replacement need is non-increasing in the prior size and non-decreasing in the replacement size.

  G1  run Red-Team's Core 28 sigop audit unmodified, pin its 15 reported values and recompute the worst
      row from the Core 28 replacement formula;
  G2  pin the Turn 677 cross-node vsizes, show they identify sigop cost 80 for one bare-multisig output,
      and show [20, 20] underquotes the 40-byte node while [20, 40] does not;
  G3  enumerate weights, sigop costs, signature headroom, peer settings 0..80 and prior feerates: every
      interval rule is safe inside its interval, [20, 20] fails outside it, g4o-s fails at 20, the scope
      fallback (quote only when b_max*S <= W_est) is safe, and [20, 20] equals g4o-s whenever
      20*S <= W_est; check monotonicity directly and show why NONE/SINGLE/ANYONECANPAY are out of scope;
  G4  self-test: every pinned value +1 and five argument mutants must be rejected.
Display rule only. No consensus change; R5.4 (v0.4), R9.1 and R8 unchanged.
'''
import copy
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RT = 'implementation/redteam/sweep_0102_r57_g4os_sigop_vsize_audit.py'
SELF = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py'
VERIFY = 'python3 ' + SELF
CORE = '/Satoshi:28.0.0/'

RULE_TEXT = {
    'R5.7-g4o-sigma': ('Let S be the Core 28 legacy sigop cost of a transaction: 4 x (1 per OP_CHECKSIG or '
                       'OP_CHECKSIGVERIFY, 20 per OP_CHECKMULTISIG or OP_CHECKMULTISIGVERIFY, counted without '
                       'key-count lookahead) summed over its output scriptPubKeys. The display declares an '
                       'interval [b_min, b_max] of peer -bytespersigop values, default [20, 20]. '
                       'v_lo = ceil(max(W_est, b_min*S_p)/4), where S_p is taken from the outputs the device '
                       'signed for the prior txid (0 if unavailable), and V = ceil(max(W_q, b_max*S_r)/4) for '
                       'the replacement. All other g4o-s terms are unchanged; with S = 0 the display equals '
                       'g4o-s. The quote is labelled valid for relay peers whose -bytespersigop lies in the '
                       'interval.'),
    'scope': ('No quote is shown unless every input spends a witness v1 or later output (Core 28 counts no '
              'sigops for them) and every device signature for the txid is DEFAULT or ALL. Under NONE, SINGLE '
              'or ANYONECANPAY a coordinator can add sigop-bearing inputs or outputs after signing.'),
    'fallback': ('If a Core 28 run refuses a g4o-sigma display while admitting Core need for a peer inside the '
                 'declared interval, v0.5 devices quote only when b_max*S <= W_est (where g4o-sigma equals '
                 'g4o-s) and show no quote otherwise.'),
    'supersedes': 'R5.7-g4o-s (Turn 673) for v0.5, under its own reopen condition (Red-Team Turn 675).',
}

EXPECT = {
    'rt_refused': 8, 'rt_cases': 16, 'rt_worst_inputs': 2, 'rt_worst_bare': 4, 'rt_core_vb': 1600,
    'rt_weight_vb': 353, 'rt_display': 3553, 'rt_need': 4800, 'rt_short': 1247, 'rt_sigma_ok': 16,
    'rt_sigma_cases': 16, 'rt_sigma_over': 0, 'rt_acc_refused': 8, 'rt_grid_points': 587517,
    'rt_grid_g4os_under': 361008,
}
RT_RE = (r'PASS Red-Team g4o-s sigop vsize: (\S+); g4o-s refused in (\d+)/(\d+) Core cases \(worst (\d+) '
         r'inputs, (\d+) bare-multisig: core (\d+) vB vs weight (\d+) vB, display (\d+) sat, need (\d+) sat, '
         r'short (\d+)\); g4o-s-sigma admitted (\d+)/(\d+), max overquote (\d+) sat; accurate-count mutant '
         r'refused (\d+); grid (\d+) points: g4o-s under (\d+), sigma under 0')

# Turn 677 (Benchmarker): mempool vsize of identical signed sweeps at -bytespersigop 10, 20, 40.
T677_BETAS = (10, 20, 40)
T677 = {
    ('p2tr-1', 'DEFAULT'): (111, 111, 111), ('p2tr-1', 'ALL'): (112, 112, 112),
    ('p2pkh-1', 'DEFAULT'): (102, 102, 102), ('p2pkh-1', 'ALL'): (103, 103, 103),
    ('bare-1', 'DEFAULT'): (200, 400, 800), ('bare-1', 'ALL'): (200, 400, 800),
    ('bare-8', 'DEFAULT'): (517, 517, 800), ('bare-8', 'ALL'): (519, 519, 800),
}
RULES = (('g4o-s', 0, 0, True), ('sigma[20,20]', 20, 20, True), ('sigma[20,20] S_p unknown', 20, 20, False),
         ('sigma[10,40]', 10, 40, True), ('sigma[0,80]', 0, 80, True))
NODE_BETAS = (0, 5, 10, 15, 20, 25, 30, 40, 80)
RATES = (1, 2, 3, 7, 25, 100, 1000)


def sha(rel):
    return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


def cdiv(a, b):
    return -(-a // b)


def need(F, v, V):
    '''Core 28 single-conflict replacement at 1,000 sat/kvB min relay and incremental relay fee.'''
    q = (1000 * F) // v
    return max(V, F + V, cdiv((q + 1) * V, 1000))


def vs(w, beta, S):
    return cdiv(max(w, beta * S), 4)


def display(F, w_est, w_q, s_p, s_r, bmin, bmax):
    return need(F, vs(w_est, bmin, s_p), vs(w_q, bmax, s_r))


def feasible(row, S):
    cands = {1}
    for v in row:
        cands.update(range(4 * v - 3, 4 * v + 1))
    return sorted(W for W in cands if all(vs(W, b, S) == v for b, v in zip(T677_BETAS, row)))


def t677():
    out = {'S_sets': {}, 'control': {}}
    for (shape, mode), row in T677.items():
        out['S_sets']['%s/%s' % (shape, mode)] = [S for S in range(0, 401, 4) if feasible(row, S)]
    w_est = min(feasible(T677[('bare-8', 'DEFAULT')], 80))
    w_q = max(feasible(T677[('bare-8', 'ALL')], 80))
    vn, Vn = vs(w_est, 40, 80), vs(w_q, 40, 80)
    for name, a, b in (('sigma[20,20]', 20, 20), ('sigma[20,40]', 20, 40)):
        below = 0
        for r in RATES:
            F = r * vn
            if display(F, w_est, w_q, 80, 80, a, b) < need(F, vn, Vn):
                below += 1
        out['control'][name] = below
    out.update({'bare8_w_est': w_est, 'bare8_w_q': w_q, 'node40_vb': [vn, Vn], 'rates': len(RATES)})
    return out


def grid():
    t = {name: {'inside': 0, 'inside_below': 0, 'outside': 0, 'outside_below': 0,
                'below_by_beta': {b: 0 for b in NODE_BETAS}, 'max_over_beta20': 0} for name, _, _, _ in RULES}
    fb = {'quoted': 0, 'withheld': 0, 'below': 0}
    eq = {'checked': 0, 'differs': 0}
    pts = 0
    for W in range(400, 4001, 97):
        for S in range(0, 401, 16):
            for h in (0, 1, 13):
                w_est, w_q = W, W + h
                fits = 20 * S <= w_est
                for Wp in sorted({W, W + h}):
                    for Wr in sorted({W, W + h}):
                        for beta in NODE_BETAS:
                            vn, Vn = vs(Wp, beta, S), vs(Wr, beta, S)
                            for r in RATES:
                                F = r * vn
                                core = need(F, vn, Vn)
                                pts += 1
                                for name, a, b, sp in RULES:
                                    d = display(F, w_est, w_q, S if sp else 0, S, a, b)
                                    rec = t[name]
                                    side = 'inside' if a <= beta <= b else 'outside'
                                    rec[side] += 1
                                    if d < core:
                                        rec[side + '_below'] += 1
                                        rec['below_by_beta'][beta] += 1
                                    elif beta == 20:
                                        rec['max_over_beta20'] = max(rec['max_over_beta20'], d - core)
                                if beta <= 20:
                                    if fits:
                                        fb['quoted'] += 1
                                        if need(F, cdiv(w_est, 4), cdiv(w_q, 4)) < core:
                                            fb['below'] += 1
                                    else:
                                        fb['withheld'] += 1
                                if beta == 20 and fits:
                                    eq['checked'] += 1
                                    if display(F, w_est, w_q, S, S, 20, 20) != display(F, w_est, w_q, S, S, 0, 0):
                                        eq['differs'] += 1
    return {'points': pts, 'rules': t, 'fallback': fb, 'equal_when_sigops_fit': eq}


def monotone():
    checks = viol = 0
    for F in (1, 353, 3200, 40000, 800000, 4000000):
        for v in range(50, 1700, 23):
            for V in range(50, 1700, 23):
                x = need(F, v, V)
                checks += 2
                if need(F, v + 1, V) > x:
                    viol += 1
                if need(F, v, V + 1) < x:
                    viol += 1
    return {'checks': checks, 'violations': viol}


def hashtype_control():
    '''Device signed with NONE; coordinator appends one 1-of-1 bare-multisig output (184 WU, S += 80).'''
    cases = below = worst = 0
    for W in range(400, 4001, 97):
        for r in RATES:
            vn = vs(W + 184, 20, 80)
            F = r * vn
            core = need(F, vn, vn)
            d = display(F, W, W, 0, 0, 20, 20)
            cases += 1
            if d < core:
                below += 1
                worst = max(worst, core - d)
    return {'cases': cases, 'below': below, 'worst_short_sat': worst}


def check(f, g, b, mono, ht):
    probs = ['%s: got %r expected %r' % (k, f.get(k), v) for k, v in EXPECT.items() if f.get(k) != v]
    if f.get('rt_core') != CORE:
        probs.append('Red-Team node %r is not %s' % (f.get('rt_core'), CORE))
    if all(isinstance(f.get(k), int) for k in EXPECT):
        F = f['rt_need'] - f['rt_core_vb']
        wt = f['rt_weight_vb']
        if f['rt_display'] != need(F, wt, wt):
            probs.append('worst g4o-s display != Core formula at weight size')
        if f['rt_need'] != need(F, f['rt_core_vb'], f['rt_core_vb']):
            probs.append('worst Core need != Core formula at sigop size')
        if f['rt_short'] != f['rt_need'] - f['rt_display']:
            probs.append('worst shortfall inconsistent')
        S = 4 * f['rt_worst_bare'] * 20
        if vs(4 * wt, 20, S) != f['rt_core_vb'] or display(F, 4 * wt, 4 * wt, S, S, 20, 20) != f['rt_need']:
            probs.append('sigma[20,20] does not reproduce the worst Core need')
    else:
        probs.append('Red-Team facts incomplete')
    for key, sets in b['S_sets'].items():
        if key.startswith('bare-') and sets != [80]:
            probs.append('Turn 677 %s does not identify sigop cost 80: %r' % (key, sets))
    if 0 not in b['S_sets']['p2tr-1/DEFAULT'] or 4 not in b['S_sets']['p2pkh-1/DEFAULT']:
        probs.append('Turn 677 p2tr/p2pkh rows inconsistent with S = 0 / 4')
    if b['control']['sigma[20,20]'] < 1:
        probs.append('[20,20] did not underquote the 40-byte node')
    if b['control']['sigma[20,40]'] != 0:
        probs.append('[20,40] underquoted the 40-byte node')
    for name, rec in g['rules'].items():
        if rec['inside_below'] != 0:
            probs.append('%s below Core inside its interval (%d)' % (name, rec['inside_below']))
    s = g['rules']['sigma[20,20]']
    if s['outside_below'] < 1 or s['below_by_beta'][40] < 1:
        probs.append('[20,20] control did not fail outside its interval')
    if g['rules']['g4o-s']['below_by_beta'][20] < 1:
        probs.append('g4o-s did not reproduce the Turn 675 gap at 20 bytes per sigop')
    fb = g['fallback']
    if fb['below'] != 0 or fb['quoted'] < 1 or fb['withheld'] < 1:
        probs.append('scope fallback unsafe or vacuous: %r' % fb)
    eq = g['equal_when_sigops_fit']
    if eq['differs'] != 0 or eq['checked'] < 1:
        probs.append('[20,20] differs from g4o-s on sigop-free sweeps: %r' % eq)
    if mono['violations'] != 0 or mono['checks'] < 1:
        probs.append('Core need not monotone: %r' % mono)
    if ht['below'] < 1:
        probs.append('hashtype control did not show the post-signing sigop gap')
    return probs


def main():
    t0 = time.time()
    problems = []
    if not (ROOT / RT).exists():
        print('FAIL SIT-BIP-0102 R5.7-g4o-sigma v0.5 freeze: missing ' + RT)
        return 1
    ta = time.time()
    b = t677()
    g = grid()
    mono = monotone()
    ht = hashtype_control()
    model_s = round(time.time() - ta, 1)

    tr = time.time()
    p = subprocess.run([sys.executable, RT], cwd=ROOT, capture_output=True, text=True, timeout=900)
    rt_s = round(time.time() - tr, 1)
    passes = [ln for ln in p.stdout.splitlines() if ln.startswith('PASS')]
    line = passes[-1] if passes else ''
    if p.returncode != 0 or not line:
        problems.append('Red-Team audit rc=%d stderr=%r tail=%r' % (p.returncode, p.stderr[-300:], p.stdout[-300:]))
    facts = {}
    m = re.search(RT_RE, line)
    facts['rt_core'] = m.group(1) if m else None
    for i, k in enumerate(EXPECT):
        facts[k] = int(m.group(i + 2)) if m else None
    problems += check(facts, g, b, mono, ht)

    mutants = rejected = 0
    for k in EXPECT:
        if not isinstance(facts.get(k), int):
            continue
        mut = dict(facts)
        mut[k] += 1
        mutants += 1
        rejected += bool(check(mut, g, b, mono, ht))
    if mutants != len(EXPECT) or rejected != mutants:
        problems.append('self-test: %d/%d value mutants rejected, expected %d' % (rejected, mutants, len(EXPECT)))
    arg = 0
    g2 = copy.deepcopy(g)
    g2['rules']['sigma[20,20]']['inside_below'] = 1
    arg += bool(check(facts, g2, b, mono, ht))
    g2 = copy.deepcopy(g)
    g2['rules']['sigma[20,20]']['outside_below'] = 0
    arg += bool(check(facts, g2, b, mono, ht))
    g2 = copy.deepcopy(g)
    g2['fallback']['below'] = 1
    arg += bool(check(facts, g2, b, mono, ht))
    ht2 = dict(ht)
    ht2['below'] = 0
    arg += bool(check(facts, g, b, mono, ht2))
    b2 = copy.deepcopy(b)
    b2['control']['sigma[20,40]'] = 1
    arg += bool(check(facts, g, b2, mono, ht))
    if arg != 5:
        problems.append('self-test: %d/5 argument mutants rejected' % arg)

    r = g['rules']
    report = {
        'schema': 'sitoshi/sit-bip-0102-r57-g4o-sigma-v05-freeze/1',
        'revision': 'R5.7-g4o-sigma replaces R5.7-g4o-s for v0.5 under its reopen condition (Red-Team Turn 675, Benchmarker Turn 677)',
        'rule_text': RULE_TEXT,
        'facts': facts,
        'turn677': b,
        'grid': g,
        'monotone': mono,
        'hashtype_control': ht,
        'pass_line_redteam': line,
        'seconds': {'model': model_s, 'redteam_audit': rt_s},
        'source_sha256': {RT: sha(RT), 'self': sha(SELF)},
        'self_test': {'value_mutants': mutants, 'value_rejected': rejected, 'argument_mutants': 5,
                      'argument_rejected': arg},
        'problems': problems,
        'reopen_condition': 'a Core 28 run that refuses a g4o-sigma display while admitting Core need for a peer inside the declared interval',
        'unchanged': 'R5.7-h2 W, relay floor, R5.1 seal, R5.7-f, R5.7-i, consensus, R5 witness layout, R5.4 (v0.4), R9.1 and R8.',
        'scope': 'Display rule only. Core behaviour from Red-Team and Benchmarker regtest; enumeration is integer arithmetic over the Core 28 size and replacement terms. No consensus change.',
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.time() - t0, 1),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    if problems:
        print('FAIL SIT-BIP-0102 R5.7-g4o-sigma v0.5 freeze: %s' % problems[:8])
        return 1
    s = r['sigma[20,20]']
    print('PASS SIT-BIP-0102 R5.7-g4o-sigma v0.5 freeze: Red-Team %s g4o-s refused %d/%d (worst %d shown, %d '
          'needed), sigma admitted %d/%d; Turn 677 bare-multisig sigop cost 80, [20,20] below on the 40-byte node '
          'in %d/%d rates, [20,40] 0; grid %d points: inside-interval below 0 for all %d rules, [20,20] outside '
          'below %d (b=10: %d, b=40: %d), g4o-s below at b=20 %d, fallback below 0 (%d quoted, %d withheld), '
          '[20,20] = g4o-s in %d sigop-free checks; max overquote at b=20: [20,20] %d, [10,40] %d, [0,80] %d sat; '
          'hashtype control below %d/%d (worst %d sat); monotone %d checks 0 violations; mutants %d/%d + %d/5; '
          '%.1fs' % (
              facts['rt_core'], facts['rt_refused'], facts['rt_cases'], facts['rt_display'], facts['rt_need'],
              facts['rt_sigma_ok'], facts['rt_sigma_cases'], b['control']['sigma[20,20]'], b['rates'],
              g['points'], len(RULES), s['outside_below'], s['below_by_beta'][10], s['below_by_beta'][40],
              r['g4o-s']['below_by_beta'][20], g['fallback']['quoted'], g['fallback']['withheld'],
              g['equal_when_sigops_fit']['checked'], s['max_over_beta20'], r['sigma[10,40]']['max_over_beta20'],
              r['sigma[0,80]']['max_over_beta20'], ht['below'], ht['cases'], ht['worst_short_sat'],
              mono['checks'], rejected, mutants, arg, report['wall_seconds']))
    return 0


if __name__ == '__main__':
    sys.exit(main())

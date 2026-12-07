#!/usr/bin/env python3
'''RT-Q3D.16 (Red-Team): attack on SIT-BIP-0002 R6.5-A2 (T2397), the cross-CPU veto-lift gate.

A2 hands Red-Team a2_gate(): lift the cross-CPU veto when it returns veto_clears, and adopt
x1_table when needs_x1_table. Three defects, each run against the unmodified a2_gate():
G1 Relay gap: A2 scores SAFE_AFTER_X1 against X1's per-epoch 1.25x cap, not RT-Q3D.15's
   clamped lifetime ceiling. One riscv64 quorum at 401,802 WU clears the veto with no
   escalation and adopts an OV-Ip first-spend price of 401,802 WU, i.e. 402,251 WU in the
   smallest spend, over the 400,000 WU standard limit. A quorum at 482,162 WU still clears.
G2 Self-named class: A2 scores every cpu_class present. 3 accounts naming their own class
   can block the veto with an UNSAFE claim, or raise all 14 entries toward the 1.25x cap
   and still clear it.
G3 Stateless: a2_gate always starts from F9, so its epoch-2 output lowers a raise adopted in
   epoch 1. An x86_64 class measured at 1.40x MAYO-2 reference work is priced back at 1.0x
   once it skips an epoch: raise-only is lost and the 1.2x bound breaks for that class.
Counter-rule A2-H: closed cpu_class enum applied before intake; X1-H' intake from the current
adopted table (raise-only, aliases take parent price, deferred rows frozen, lifetime ceiling
min(ceil(1.25 x F10), 400,000 - T_MIN)); per-class admitted values persist until a newer
quorum replaces them; an entry is UNSAFE unless 5*adm <= 6*new_price. Deterministic; no
timing; 0 consensus bytes.
'''
import importlib.util, json, random, subprocess, sys, time
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
D = ROOT / 'specs' / 'drafts'
A2_PATH = D / 'sit_bip_0002_r6_5_a2_cross_cpu_safety_envelope.py'
X1_PATH = D / 'sit_bip_0002_r6_5_x1_cross_cpu_report_intake.py'
F10_SHA16 = 'c7357f17e5963429'
F10_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 41293}
F10_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 41363}
ENABLED = ['OV-Ip', 'MAYO-2', 'MAYO-1', 'OV-Ip-pkc', 'QRUOV-1q127L3-aes', 'MAYO-3', 'QRUOV-1q31L3-aes']
ALIAS = {'OV-Ip-pkc-skc': 'OV-Ip-pkc', 'OV-Is-pkc-skc': 'OV-Is-pkc'}
FROZEN = [r for r in F10_REF if r not in ENABLED and ALIAS.get(r) not in ENABLED]
FIELDS = ('ref', 'first')
ENTRIES = [(r, f) for f in FIELDS for r in ENABLED]
REQUIRED = ('arm64', 'apple_m', 'riscv64')
ALLOWED = ('arm64', 'apple_m', 'riscv64', 'x86_64')
FAKE = 'zz-sybil'
QUORUM = 3
STD_TX_WU = 400000
T_MIN_WU = 376 + 2 + 1 + 36 + 34
S_CAP = STD_TX_WU - T_MIN_WU
OVIP_MAX_SAFE_ADM = (6 * S_CAP) // 5
RANK = {'COVERED': 0, 'SAFE_NO_RAISE': 1, 'SAFE_AFTER_X1': 2, 'INSUFFICIENT': 3, 'UNSAFE': 4}
CHECKS = []
A2 = None
X1 = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def cap(b):
    return (5 * b + 3) // 4


def base(f):
    return F10_REF if f == 'ref' else F10_FIRST


def lim(f, row):
    return min(cap(base(f)[row]), S_CAP)


def run_a2():
    p = subprocess.run([sys.executable, str(A2_PATH)], cwd=str(ROOT), capture_output=True, text=True, timeout=1800)
    summ = [l for l in p.stdout.splitlines() if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = summ[-1] if summ else ''
    check('a2_exit_0', p.returncode == 0, None if p.returncode == 0 else p.stderr[-300:])
    check('a2_pass_token', last.startswith('PASS: ') and 'A2_XCPU_ENVELOPE_READY' in last, last[-220:])
    return {'returncode': p.returncode, 'summary': last[-220:]}


def adm_of(kept, cls, row, f):
    vals = sorted((int(r[f][row]) for r in kept if r['cpu_class'] == cls and row in r.get(f, {})), reverse=True)
    return vals[1] if len(vals) >= QUORUM else None


def x1hp(cur_ref, cur_first, kept):
    er = {r: cur_ref[r] for r in ENABLED}
    ef = {r: cur_first[r] for r in ENABLED}
    o = X1.intake(er, ef, kept)
    nr, nf = dict(o['ref']), dict(o['first'])
    life = []
    for f, cur, new in (('ref', er, nr), ('first', ef, nf)):
        for row in ENABLED:
            L = lim(f, row)
            if new[row] >= L and new[row] > cur[row]:
                life.append([f, row, new[row], L])
            new[row] = min(new[row], L)
    for row in ENABLED:
        nf[row] = max(nf[row], nr[row])
    ref, first = dict(cur_ref), dict(cur_first)
    ref.update(nr)
    first.update(nf)
    for a, p in ALIAS.items():
        if p in ENABLED:
            ref[a], first[a] = ref[p], first[p]
    return ref, first, life


def verdict(a, cur, new):
    if a is None:
        return 'INSUFFICIENT'
    if a <= cur:
        return 'COVERED'
    if 5 * a <= 6 * cur:
        return 'SAFE_NO_RAISE'
    if 5 * a <= 6 * new:
        return 'SAFE_AFTER_X1'
    return 'UNSAFE'


def a2h_gate(cur_ref, cur_first, memory, reports):
    allowed = [r for r in reports if r.get('cpu_class') in ALLOWED]
    kept, dropped = X1.collapse(allowed)
    ref, first, life = x1hp(cur_ref, cur_first, kept)
    mem = dict(memory)
    for c in ALLOWED:
        for row, f in ENTRIES:
            a = adm_of(kept, c, row, f)
            if a is not None:
                mem[(c, f, row)] = a
    cur = {'ref': cur_ref, 'first': cur_first}
    new = {'ref': ref, 'first': first}
    worst = {}
    for c in ALLOWED:
        vs = [verdict(mem.get((c, f, row)), cur[f][row], new[f][row]) for row, f in ENTRIES]
        worst[c] = max(vs, key=lambda v: RANK[v])
    clears = all(RANK[worst[c]] <= 2 for c in REQUIRED) and all(worst[c] != 'UNSAFE' for c in ALLOWED)
    return {'ref': ref, 'first': first, 'mem': mem, 'worst': worst, 'veto_clears': clears,
            'lifetime_escalations': life, 'rejected_class': len(reports) - len(allowed), 'dropped': dropped}


def g1():
    res = {}
    for tag, vals in (('g1', (400000, 401802, 410000)), ('g1b', (470000, 482162, 490000))):
        reps = A2.baseline(skip=('riscv64',)) + A2.trio('riscv64', first_vals={'OV-Ip': vals})
        g = A2.a2_gate(X1, reps)
        e = g['classes']['riscv64']['entries']['OV-Ip/first']
        t = g['x1_table']['first']['OV-Ip']
        h = a2h_gate(F10_REF, F10_FIRST, {}, reps)
        res[tag] = {'reports': list(vals), 'a2_veto_clears': g['veto_clears'], 'a2_verdict': e['verdict'],
                    'a2_admitted': e['admitted'], 'a2_escalated': e['escalated'], 'a2_ovip_first_price': t,
                    'a2_min_spend_WU': t + T_MIN_WU, 'a2h_veto_clears': h['veto_clears'],
                    'a2h_worst_riscv64': h['worst']['riscv64'], 'a2h_ovip_first_price': h['first']['OV-Ip'],
                    'a2h_min_spend_WU': h['first']['OV-Ip'] + T_MIN_WU, 'a2h_lifetime_escalations': h['lifetime_escalations']}
    a, b = res['g1'], res['g1b']
    check('g1_a2_clears_unrelayable_ovip_first_without_escalation', a['a2_veto_clears'] and a['a2_verdict'] == 'SAFE_AFTER_X1' and a['a2_admitted'] == 401802 and not a['a2_escalated'] and a['a2_ovip_first_price'] == 401802 and a['a2_min_spend_WU'] > STD_TX_WU, a)
    check('g1b_a2_still_clears_at_482162', b['a2_veto_clears'] and b['a2_verdict'] == 'SAFE_AFTER_X1' and b['a2_admitted'] == 482162 and b['a2_escalated'], b)
    check('g1_a2h_clamps_to_relay_limit_and_clears', a['a2h_veto_clears'] and a['a2h_ovip_first_price'] == S_CAP and a['a2h_min_spend_WU'] == STD_TX_WU and len(a['a2h_lifetime_escalations']) >= 1, a)
    check('g1b_a2h_marks_unsafe_and_keeps_veto', (not b['a2h_veto_clears']) and b['a2h_worst_riscv64'] == 'UNSAFE' and b['a2h_ovip_first_price'] == S_CAP, b)
    return res


def g2():
    ctrl = A2.a2_gate(X1, A2.baseline())
    block = A2.baseline() + [A2.rep(FAKE, 'zz-b%d' % i, i + 1, ref={'MAYO-1': 3100 + i}) for i in range(3)]
    gb = A2.a2_gate(X1, block)
    hb = a2h_gate(F10_REF, F10_FIRST, {}, block)
    rr = A2.baseline()
    for i in range(3):
        rr.append({'cpu_class': FAKE, 'submitter': 'zz-r%d' % i,
                   'ref': {r: cap(F10_REF[r]) - i for r in ENABLED},
                   'first': {r: cap(F10_FIRST[r]) - i for r in ENABLED}})
    gr = A2.a2_gate(X1, rr)
    hr = a2h_gate(F10_REF, F10_FIRST, {}, rr)
    ratios = [gr['x1_table'][f][r] / base(f)[r] for r, f in ENTRIES]
    res = {'ctrl_veto_clears': ctrl['veto_clears'],
           'block': {'a2_veto_clears': gb['veto_clears'], 'a2_worst': {c: i['worst'] for c, i in gb['classes'].items()},
                     'a2h_veto_clears': hb['veto_clears'], 'a2h_rejected_reports': hb['rejected_class']},
           'raise': {'a2_veto_clears': gr['veto_clears'], 'a2_entries_raised': len(gr['x1_changed']),
                     'a2_min_raise_ratio': round(min(ratios), 4), 'a2_max_raise_ratio': round(max(ratios), 4),
                     'a2_ovip_first_after': gr['x1_table']['first']['OV-Ip'],
                     'a2h_veto_clears': hr['veto_clears'], 'a2h_table_unchanged': hr['ref'] == F10_REF and hr['first'] == F10_FIRST}}
    check('g2_ctrl_baseline_clears', ctrl['veto_clears'] and not ctrl['x1_changed'])
    check('g2a_a2_self_named_class_blocks_veto', (not gb['veto_clears']) and all(gb['classes'][c]['worst'] == 'COVERED' for c in REQUIRED) and gb['classes'][FAKE]['worst'] == 'UNSAFE', res['block'])
    check('g2a_a2h_rejects_self_named_class', hb['veto_clears'] and hb['rejected_class'] == 3 and hb['ref'] == F10_REF and hb['first'] == F10_FIRST, res['block'])
    check('g2b_a2_self_named_class_raises_all_14_and_clears', gr['veto_clears'] and len(gr['x1_changed']) == 14 and FAKE in gr['classes'], res['raise'])
    check('g2b_a2h_no_raise_from_self_named_class', hr['veto_clears'] and hr['ref'] == F10_REF and hr['first'] == F10_FIRST, res['raise'])
    return res


def g3():
    e1 = A2.baseline() + A2.trio('x86_64', ref_vals={'MAYO-2': (1400, 1457, 1500)})
    e2 = A2.baseline()
    ga = A2.a2_gate(X1, e1)
    gb = A2.a2_gate(X1, e2)
    ent = ga['classes']['x86_64']['entries']['MAYO-2/ref']
    adm = ent['admitted']
    p1 = ga['x1_table']['ref']['MAYO-2']
    p2 = gb['x1_table']['ref']['MAYO-2']
    h1 = a2h_gate(F10_REF, F10_FIRST, {}, e1)
    h2 = a2h_gate(h1['ref'], h1['first'], h1['mem'], e2)
    hm = h2['mem'].get(('x86_64', 'ref', 'MAYO-2'))
    res = {'x86_admitted': adm, 'x86_ratio_vs_f10': round(adm / F10_REF['MAYO-2'], 4) if adm else None,
           'a2_epoch1_price': p1, 'a2_epoch1_verdict': ent['verdict'], 'a2_epoch2_price': p2, 'a2_epoch2_veto_clears': gb['veto_clears'],
           'a2_epoch2_x86_ratio': round(adm / p2, 4) if adm else None,
           'a2h_epoch1_price': h1['ref']['MAYO-2'], 'a2h_epoch2_price': h2['ref']['MAYO-2'], 'a2h_epoch2_veto_clears': h2['veto_clears'],
           'a2h_epoch2_x86_memory': hm}
    check('g3_epoch1_a2_raises_mayo2_ref_for_x86', ga['veto_clears'] and ent['verdict'] == 'SAFE_AFTER_X1' and adm == 1457 and p1 == 1302, res)
    check('g3_epoch2_a2_lowers_adopted_raise_and_breaks_1p2', gb['veto_clears'] and p2 == 1041 and p2 < p1 and 5 * adm > 6 * p2, res)
    check('g3_a2h_keeps_raise_and_memory', h1['veto_clears'] and h2['veto_clears'] and h2['ref']['MAYO-2'] == 1302 and hm == 1457 and 5 * hm <= 6 * h2['ref']['MAYO-2'], res)
    return res


def honest(rng, cls, truth, n, tag):
    out = []
    for k in range(n):
        ref = {r: max(1, int(F10_REF[r] * truth[('ref', r)] * rng.uniform(0.97, 1.03))) for r in ENABLED}
        first = {r: max(1, int(F10_FIRST[r] * truth[('first', r)] * rng.uniform(0.97, 1.03))) for r in ENABLED}
        out.append({'cpu_class': cls, 'submitter': '%s-%s-%d' % (cls, tag, k), 'ref': ref, 'first': first})
    return out


def fake_reports(mode):
    out = []
    for i in range(3):
        if mode == 'block':
            ref = {r: 2 * F10_REF[r] + i for r in ENABLED}
            first = {r: 2 * F10_FIRST[r] + i for r in ENABLED}
        else:
            ref = {r: cap(F10_REF[r]) - i for r in ENABLED}
            first = {r: cap(F10_FIRST[r]) - i for r in ENABLED}
        out.append({'cpu_class': FAKE, 'submitter': 'zz-%s-%d' % (mode, i), 'ref': ref, 'first': first})
    return out


def a2h_violations(prev_ref, prev_first, h):
    bad = []
    for r in F10_REF:
        if h['ref'][r] < prev_ref[r] or h['first'][r] < prev_first[r]:
            bad.append(['lowered', r])
    for r in ENABLED:
        if h['ref'][r] > lim('ref', r) or h['first'][r] > lim('first', r):
            bad.append(['lifetime', r])
        if max(h['ref'][r], h['first'][r]) + T_MIN_WU > STD_TX_WU:
            bad.append(['relay', r])
        if h['first'][r] < h['ref'][r]:
            bad.append(['order', r])
    for a, p in ALIAS.items():
        if p in ENABLED and (h['ref'][a] != h['ref'][p] or h['first'][a] != h['first'][p]):
            bad.append(['alias', a])
    for r in FROZEN:
        if h['ref'][r] != F10_REF[r] or h['first'][r] != F10_FIRST[r]:
            bad.append(['deferred', r])
    if h['veto_clears']:
        tab = {'ref': h['ref'], 'first': h['first']}
        for (c, f, r), a in h['mem'].items():
            if 5 * a > 6 * tab[f][r]:
                bad.append(['unsafe_clear', c, f, r])
    return bad


def fuzz(trials=200, epochs=8):
    rng = random.Random(2401)
    st = {'trials': trials, 'epochs': epochs, 'a2_clear_epochs': 0, 'a2_relay_gap_epochs': 0, 'a2_lowering_epochs': 0,
          'a2_unsafe_clear_epochs': 0, 'a2_fake_influenced_epochs': 0, 'a2h_clear_epochs': 0, 'a2h_violations': 0,
          'a2h_fake_influenced_epochs': 0, 'a2h_lifetime_escalation_epochs': 0, 'a2h_violation_samples': []}
    for t in range(trials):
        truth = {c: {(f, r): rng.uniform(0.85, 1.45) for f in FIELDS for r in ENABLED} for c in ALLOWED}
        adopted = {f: {r: base(f)[r] for r in ENABLED} for f in FIELDS}
        a2mem = {}
        h_ref, h_first, h_mem = dict(F10_REF), dict(F10_FIRST), {}
        for ep in range(epochs):
            reps = []
            for c in REQUIRED:
                if rng.random() < 0.85:
                    reps += honest(rng, c, truth[c], rng.randint(3, 4), 't%de%d' % (t, ep))
            if rng.random() < 0.5:
                reps += honest(rng, 'x86_64', truth['x86_64'], rng.randint(3, 4), 't%de%d' % (t, ep))
            mode = rng.choice(['none', 'block', 'raise'])
            allr = reps + (fake_reports(mode) if mode != 'none' else [])
            g = A2.a2_gate(X1, allr)
            g0 = A2.a2_gate(X1, reps)
            if g['veto_clears'] != g0['veto_clears'] or g['x1_table'] != g0['x1_table']:
                st['a2_fake_influenced_epochs'] += 1
            kept, _ = X1.collapse(reps)
            for c in ALLOWED:
                for row, f in ENTRIES:
                    a = adm_of(kept, c, row, f)
                    if a is not None:
                        a2mem[(c, f, row)] = a
            if g['veto_clears']:
                st['a2_clear_epochs'] += 1
                nt = g['x1_table']
                if any(nt[f][r] < adopted[f][r] for r, f in ENTRIES):
                    st['a2_lowering_epochs'] += 1
                if any(nt['first'][r] + T_MIN_WU > STD_TX_WU for r in ENABLED):
                    st['a2_relay_gap_epochs'] += 1
                if any(5 * a > 6 * nt[f][r] for (c, f, r), a in a2mem.items()):
                    st['a2_unsafe_clear_epochs'] += 1
                adopted = {f: dict(nt[f]) for f in FIELDS}
            h = a2h_gate(h_ref, h_first, h_mem, allr)
            h0 = a2h_gate(h_ref, h_first, h_mem, reps)
            if (h['ref'], h['first'], h['veto_clears']) != (h0['ref'], h0['first'], h0['veto_clears']):
                st['a2h_fake_influenced_epochs'] += 1
            bad = a2h_violations(h_ref, h_first, h)
            if bad:
                st['a2h_violations'] += len(bad)
                if len(st['a2h_violation_samples']) < 5:
                    st['a2h_violation_samples'].append([t, ep, bad[:3]])
            if h['veto_clears']:
                st['a2h_clear_epochs'] += 1
            if h['lifetime_escalations']:
                st['a2h_lifetime_escalation_epochs'] += 1
            h_ref, h_first, h_mem = h['ref'], h['first'], h['mem']
    check('fuzz_a2_relay_gap_reached', st['a2_relay_gap_epochs'] > 0, st['a2_relay_gap_epochs'])
    check('fuzz_a2_lowers_adopted_table', st['a2_lowering_epochs'] > 0, st['a2_lowering_epochs'])
    check('fuzz_a2_clears_with_stale_class_over_1p2', st['a2_unsafe_clear_epochs'] > 0, st['a2_unsafe_clear_epochs'])
    check('fuzz_a2_moved_by_self_named_class', st['a2_fake_influenced_epochs'] > 0, st['a2_fake_influenced_epochs'])
    check('fuzz_a2h_zero_invariant_violations', st['a2h_violations'] == 0, st['a2h_violation_samples'])
    check('fuzz_a2h_inert_to_self_named_class', st['a2h_fake_influenced_epochs'] == 0, st['a2h_fake_influenced_epochs'])
    check('fuzz_a2h_live', st['a2h_clear_epochs'] > 0, st['a2h_clear_epochs'])
    return st


def z3_lemmas():
    out = {}
    b, a, t, t2 = z3.Ints('b a t t2')
    cb = (5 * b + 3) / 4
    s = z3.Solver()
    s.add(b > 0, b + T_MIN_WU <= STD_TX_WU, a > b, 5 * a <= 6 * cb, cb + T_MIN_WU > STD_TX_WU)
    out['a2_safe_after_x1_admits_unrelayable_price'] = str(s.check())
    if out['a2_safe_after_x1_admits_unrelayable_price'] == 'sat':
        m = s.model()
        out['a2_witness'] = {'b': m[b].as_long(), 'adm': m[a].as_long()}
    s = z3.Solver()
    cl = z3.If(cb < S_CAP, cb, S_CAP)
    s.add(b > 0, b <= S_CAP, cl + T_MIN_WU > STD_TX_WU)
    out['a2h_clamped_price_over_relay'] = str(s.check())
    s = z3.Solver()
    s.add(b > 0, a > b, 5 * a <= 6 * cb, 5 * a > 6 * b)
    out['stateless_reset_reopens_1p2'] = str(s.check())
    s = z3.Solver()
    s.add(t > 0, t2 >= t, 5 * a <= 6 * t, 5 * a > 6 * t2)
    out['raise_only_loses_safety'] = str(s.check())
    s = z3.Solver()
    s.add(5 * a <= 6 * S_CAP, a > OVIP_MAX_SAFE_ADM)
    out['a2h_ovip_first_safe_above_479461'] = str(s.check())
    s = z3.Solver()
    s.add(5 * a <= 6 * S_CAP, a == OVIP_MAX_SAFE_ADM)
    out['ctrl_479461_safe'] = str(s.check())
    out['version'] = z3.get_version_string()
    check('z3_a2_reach_admits_unrelayable_price', out['a2_safe_after_x1_admits_unrelayable_price'] == 'sat', out.get('a2_witness'))
    check('z3_a2h_clamp_always_relayable', out['a2h_clamped_price_over_relay'] == 'unsat')
    check('z3_stateless_reset_reopens_bound', out['stateless_reset_reopens_1p2'] == 'sat')
    check('z3_raise_only_preserves_bound', out['raise_only_loses_safety'] == 'unsat')
    check('z3_a2h_ovip_first_max_safe_479461', out['a2h_ovip_first_safe_above_479461'] == 'unsat' and out['ctrl_479461_safe'] == 'sat')
    return out


def main():
    global A2, X1
    out = {'spec': 'RT-Q3D.16 A2 veto-lift gate attack', 'target': 'SIT-BIP-0002 R6.5-A2 (T2397)', 'f10_sha16': F10_SHA16,
           'T_MIN_WU': T_MIN_WU, 'S_CAP_WU': S_CAP, 'ovip_first_max_safe_adm_WU': OVIP_MAX_SAFE_ADM}
    out['a2_rerun'] = run_a2()
    X1 = load('sit_x1_rtq3d16', X1_PATH)
    A2 = load('sit_a2_rtq3d16', A2_PATH)
    check('a2_constants_match_f10_and_a1', A2.F10_REF == F10_REF and A2.F10_FIRST == F10_FIRST and A2.ENABLED == ENABLED and tuple(A2.REQUIRED_CLASSES) == REQUIRED and A2.F10_SHA16 == F10_SHA16)
    check('x1_rule_constants_match', X1.QUORUM == QUORUM and all(X1.cap_of(v) == cap(v) for v in list(F10_REF.values()) + list(F10_FIRST.values())))
    out['g1_relay_gap'] = g1()
    out['g2_self_named_class'] = g2()
    out['g3_stateless_lowering'] = g3()
    out['fuzz'] = fuzz()
    out['z3'] = z3_lemmas()
    out['a2h_rule'] = ('cpu_class in {arm64, apple_m, riscv64, x86_64}, filtered before intake; X1-H prime intake from the current adopted table '
                       '(raise-only; aliases take parent price; deferred ids frozen; lifetime ceiling min(ceil(1.25*F10), 400000 - T_MIN)); '
                       'per-class admitted values persist until a newer quorum replaces them; entry UNSAFE unless 5*adm <= 6*new_price; '
                       'veto clears iff arm64, apple_m, riscv64 have quorum on all 14 entries and no allowed class is UNSAFE; UNSAFE escalates to a retime.')
    out['veto_effect'] = ('Veto stands. New blocker: A2 a2_gate must not be used to lift the cross-CPU veto until Architect adopts A2-H '
                          '(G1 relay gap, G2 self-named class, G3 stateless lowering). Still open: X1-H prime adoption (RT-Q3D.15) and real '
                          'T-412 / T-R65-F9-XCPU reports for the 7 enabled rows.')
    out['scope'] = 'Deterministic; no timing. Runs unmodified A2 a2_gate() and X1 intake(). T_MIN is the RT-Q3D.15 lower bound on non-charged weight. 0 consensus bytes. No F10 price changed.'
    passed = sum(1 for c in CHECKS if c['ok'])
    ok = passed == len(CHECKS)
    out['checks_passed'] = passed
    out['checks_total'] = len(CHECKS)
    out['failures'] = [c for c in CHECKS if not c['ok']]
    out['token'] = 'RTQ3D16_A2_RELAY_GAP_FAKE_CLASS_STATELESS_A2H_BOUNDED' if ok else 'RTQ3D16_FAIL'
    out['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, default=str))
    print(('PASS' if ok else 'FAIL') + ': RT-Q3D.16 | ' + out['token'] + ' | a2_ovip_first=' + str(out['g1_relay_gap']['g1']['a2_ovip_first_price']) + ' a2h=' + str(out['g1_relay_gap']['g1']['a2h_ovip_first_price']) + ' | fuzz_a2h_viol=' + str(out['fuzz']['a2h_violations']) + ' | ' + str(passed) + '/' + str(len(CHECKS)) + ' checks')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Z7: adopt Red-Team counter-rule P3 (RT-Z5.2, T2465) for the cross-CPU veto-lift intake.

Z6 (T2471) failed 21/23 and was reverted. RT-Z5.2 passed 18/18 with P3, so Z7 adopts P3 instead of competing:
  Z7.1 = P3.1 verbatim: RT-Z5.2 disagreement() is imported, not copied. A submission is rejected unless every
       row and each component (ref, first) has max(own, peer) <= 11/10 * min(own, peer). Score = component max.
  Z7.2 = P3.2 made checkable. RT-Z5.2 states the V2 perfect matching but scores with P2 union-find. Z7 requires
       each V2 record to carry match_group (2 or 3 agent ids holding agent and peer_agent) and match_epoch.
       Per class: one match_epoch; no agent in two groups; at most one triple. Violations reject the records
       involved (match_group_shape, peer_outside_group, match_epoch_split, match_conflict, extra_triple).
       Quorum counts admitted groups; a group reports the row-wise max of its admitted members.
  Z7.3 = P3.3 made exact. A row raise above the committed price applies only if the previous epoch also
       proposed a raise on that row; the applied value is max(current, min(previous, now)). Unconfirmed epochs
       keep the committed mem. Rows never lower (Z4 ratchet).
Scope: veto-lift intake only. 0 consensus bytes; F10 prices, 395,009 WU cap and Z4 freeze unchanged. Trusts the V2
arch field, matching draw and peer-ratio record. Blockers left: physical arm64/apple_m/riscv64 reports with
same-class spread < tau, and V2 emitting peer_ok, peer_ratios, match_group, match_epoch.
'''
import hashlib, importlib.util, json, random, subprocess, sys, time, traceback
from fractions import Fraction as Fr
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RTZ52_PATH = ROOT / 'implementation' / 'redteam' / 'rt_z52_p2_one_sided_raise_matched_pairing_gate.py'
RTZ52_TOKEN = 'RTZ52_P2_ONE_SIDED_RAISE_P3_TWO_SIDED_MATCHED'
CHECKS = []
Q = R = Z4 = Z5 = K1 = None
TARGET = 'arm64'
REQ = []


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def setup():
    global Q, R, Z4, Z5, K1, TARGET, REQ
    spec = importlib.util.spec_from_file_location('rtz52_for_z7', str(RTZ52_PATH))
    Q = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(Q)
    ok = Q.load()
    R = Q.R
    Z4, Z5, K1 = R.Z4, R.Z5, R.K1
    TARGET, REQ = Q.TARGET, list(Q.REQ)
    return bool(ok) and hasattr(Q, 'disagreement') and Q.TAU == Fr(1, 10)


def gkey(g):
    return tuple(sorted(g))


def matching_check(pairs):
    bad, by_class = {}, {}
    for i, (it, r) in enumerate(pairs):
        by_class.setdefault(it.get('cpu_class'), []).append(i)
    for c, idx in by_class.items():
        ok_idx, epochs = [], set()
        for i in idx:
            it, r = pairs[i]
            g = r.get('match_group')
            if not isinstance(g, list) or not 2 <= len(g) <= 3 or len(set(g)) != len(g) or not all(isinstance(x, str) for x in g):
                bad[i] = 'match_group_shape'
                continue
            if r.get('agent') not in g or r.get('peer_agent') not in g:
                bad[i] = 'peer_outside_group'
                continue
            if r.get('peer_assigned') != 'v2_random':
                bad[i] = 'peer_not_v2_assigned'
                continue
            ok_idx.append(i)
            epochs.add(str(r.get('match_epoch')))
        if len(epochs) > 1:
            for i in ok_idx:
                bad[i] = 'match_epoch_split'
            continue
        owner = {}
        for i in ok_idx:
            k = gkey(pairs[i][1]['match_group'])
            for m in k:
                owner.setdefault(m, set()).add(k)
        conflict = {k for ks in owner.values() if len(ks) > 1 for k in ks}
        live = []
        for i in ok_idx:
            if gkey(pairs[i][1]['match_group']) in conflict:
                bad[i] = 'match_conflict'
            else:
                live.append(i)
        triples = {gkey(pairs[i][1]['match_group']) for i in live if len(pairs[i][1]['match_group']) == 3}
        if len(triples) > 1:
            for i in live:
                if gkey(pairs[i][1]['match_group']) in triples:
                    bad[i] = 'extra_triple'
    return bad


def z7_candidate(state, pairs):
    rej, keep = [], []
    bad = matching_check(pairs)
    for i, (it, r) in enumerate(pairs):
        if i in bad:
            rej.append((it.get('submitter'), bad[i]))
            continue
        try:
            d = Q.disagreement(it, r)
        except Exception:
            d = None
        if d is None or d > 1 + Q.TAU:
            rej.append((it.get('submitter'), 'p3_disagree'))
            continue
        keep.append((it, r))
    items = [p[0] for p in keep]
    v2 = {Z5.upload_digest(it): r for it, r in keep}
    adm, zr = Z5.z5_admit(items, v2)
    badz = {i for i, _ in zr}
    for i, why in zr:
        rej.append((items[i].get('submitter'), why))
    groups, ai = {}, 0
    for i, (it, r) in enumerate(keep):
        if i in badz:
            continue
        rep = adm[ai]
        ai += 1
        try:
            prat = {k: (Fr(v[0]), Fr(v[1])) for k, v in r['peer_ratios'].items()}
            prep = K1.to_report(rep['cpu_class'], rep['submitter'], prat)
        except Exception:
            rej.append((rep['submitter'], 'no_peer_measurement'))
            continue
        if set(prep['ref']) != set(rep['ref']) or set(prep['first']) != set(rep['first']):
            rej.append((rep['submitter'], 'peer_rows_mismatch'))
            continue
        s = {f: {k: max(rep[f][k], prep[f][k]) for k in rep[f]} for f in ('ref', 'first')}
        groups.setdefault((rep['cpu_class'], gkey(r['match_group'])), []).append(s)
    reports = []
    for (c, k), ss in sorted(groups.items()):
        reports.append({'cpu_class': c, 'submitter': 'grp:' + hashlib.sha256('|'.join(k).encode()).hexdigest()[:40],
                        'ref': {x: max(s['ref'][x] for s in ss) for x in ss[0]['ref']},
                        'first': {x: max(s['first'][x] for s in ss) for x in ss[0]['first']}})
    z, _ = Z4.score_epoch(state, reports)
    return z, rej, reports


def z7_epoch(state, pend, pairs):
    z, rej, reps = z7_candidate(state, pairs)
    com = {'ref': dict(state['ref']), 'first': dict(state['first'])}
    new_pend, unconfirmed = {}, False
    for f in ('ref', 'first'):
        for row, v in z[f].items():
            cur = state[f].get(row, v)
            if v > cur:
                p = pend.get((f, row))
                if p is not None:
                    com[f][row] = max(cur, min(p, v))
                else:
                    unconfirmed = True
                new_pend[(f, row)] = v
            else:
                com[f][row] = max(cur, v)
    com['mem'] = dict(state['mem']) if unconfirmed else dict(z['mem'])
    view = dict(com)
    view['veto_clears'] = z['veto_clears']
    return com, new_pend, view, z, rej


def rec_for(cls, a, m, p, pm, group, epoch):
    it = R.item(cls, a, Fr(m), p)
    r = R.rec(it, p, peer_m=Fr(pm))
    r['match_group'] = list(group)
    r['match_epoch'] = epoch
    return it, r


def matched(cls, ms, groups, epoch):
    out = []
    for g in groups:
        for j, a in enumerate(g):
            p = g[(j + 1) % len(g)]
            out.append(rec_for(cls, a, ms[a], p, ms[p], g, epoch))
    return out


def others(tag, epoch):
    out = []
    for c in REQ:
        if c == TARGET:
            continue
        n = ['o-%s-%s-%d' % (tag, c, j) for j in range(6)]
        ms = dict(zip(n, ('0.97', '0.96', '0.95', '0.94', '0.93', '0.92')))
        out += matched(c, ms, [n[0:2], n[2:4], n[4:6]], epoch)
    return out


def arm(tag, spec, groups, epoch):
    ms = {'%s-%s' % (tag, k): v for k, v in spec.items()}
    return matched(TARGET, ms, [['%s-%s' % (tag, x) for x in g] for g in groups], epoch)


H6 = {'h0': '0.97', 'h1': '0.96', 'h2': '0.95', 'h3': '0.94', 'h4': '0.93', 'h5': '0.92'}


def rejected_names(rej, tag):
    return sorted(n[len(tag) + 1:] for n, _ in rej if isinstance(n, str) and n.startswith(tag + '-'))


def scenarios():
    out = {}
    S0 = Z5.init()
    z, rej, _ = z7_candidate(S0, others('m1', 'e1') + arm('m1', H6, [['h0', 'h1'], ['h2', 'h3'], ['h4', 'h5']], 'e1'))
    check('m1_honest_pairs_clear_at_f10', z['veto_clears'] and Z5.at_f10(z) and not R.raised(z) and not rej, rej[:4])
    out['m1'] = {'clears': z['veto_clears'], 'rejected': len(rej)}
    sp = {'h0': '0.97', 'h1': '0.96', 'h2': '0.95', 'h3': '0.94', 's0': '1.10', 's1': '1.11'}
    z, rej, _ = z7_candidate(S0, others('m2', 'e2') + arm('m2', sp, [['s0', 's1'], ['h0', 'h1'], ['h2', 'h3']], 'e2'))
    check('m2_sybil_sybil_pair_no_raise', z['veto_clears'] and not R.raised(z), {'raised': R.raised(z), 'rej': rej[:4]})
    out['m2_sybil_sybil'] = {'clears': z['veto_clears'], 'raised_rows': len(R.raised(z))}
    for tag, a, b in (('m3', '1.10', '1.11'), ('m4', '1.50', '1.51')):
        sp = {'h0': '0.97', 'h1': '0.96', 'h2': '0.95', 'h3': '0.94', 's0': a, 's1': b}
        z, rej, _ = z7_candidate(S0, others(tag, 'e') + arm(tag, sp, [['s0', 'h0'], ['s1', 'h1'], ['h2', 'h3']], 'e'))
        names = rejected_names(rej, tag)
        check(tag + '_sybil_honest_pairs_rejected_no_raise', names == ['h0', 'h1', 's0', 's1'] and not R.raised(z),
              {'rej': names, 'raised': len(R.raised(z))})
        out[tag] = {'sybil_m': [a, b], 'rejected': names, 'veto_clears': z['veto_clears'], 'raised_rows': len(R.raised(z))}
    sp = dict(H6)
    sp['s0'] = '1.10'
    z, rej, _ = z7_candidate(S0, others('m5', 'e') + arm('m5', sp, [['h0', 'h1'], ['h2', 'h3'], ['s0', 'h4', 'h5']], 'e'))
    names = rejected_names(rej, 'm5')
    check('m5_sybil_in_triple_rejected_class_still_clears', names == ['h5', 's0'] and z['veto_clears'] and Z5.at_f10(z),
          {'rej': names, 'clears': z['veto_clears']})
    out['m5_triple'] = {'rejected': names, 'clears': z['veto_clears']}
    return out


def forged():
    out = {}
    S0 = Z5.init()
    base = arm('f1', H6, [['h0', 'h1'], ['h2', 'h3'], ['h4', 'h5']], 'e')
    f1 = base + [rec_for(TARGET, 'f1-s0', '1.10', 'f1-h0', '0.97', ['f1-s0', 'f1-h0'], 'e')]
    _, rej, _ = z7_candidate(S0, others('f1', 'e') + f1)
    r1 = sorted((n[3:], w) for n, w in rej if n.startswith('f1-'))
    check('f1_agent_in_two_groups_rejected', r1 == [('h0', 'match_conflict'), ('h1', 'match_conflict'), ('s0', 'match_conflict')], r1)
    out['f1_conflict'] = r1
    base = arm('f2', H6, [['h0', 'h1'], ['h2', 'h3'], ['h4', 'h5']], 'e')
    f2 = base + [rec_for(TARGET, 'f2-s0', '1.10', 'f2-x1', '1.10', ['f2-s0', 'f2-x1', 'f2-x2', 'f2-x3'], 'e')]
    _, rej, _ = z7_candidate(S0, f2)
    r2 = sorted((n[3:], w) for n, w in rej if n.startswith('f2-'))
    check('f2_group_of_four_rejected', r2 == [('s0', 'match_group_shape')], r2)
    out['f2_size4'] = r2
    f3 = arm('f3', H6, [['h0', 'h1'], ['h2', 'h3'], ['h4', 'h5']], 'e')
    f3[0][1]['match_epoch'] = 'other'
    _, rej, _ = z7_candidate(S0, f3)
    r3 = {w for n, w in rej if n.startswith('f3-')}
    check('f3_epoch_split_rejects_class', r3 == {'match_epoch_split'} and len([1 for n, _ in rej if n.startswith('f3-')]) == 6, sorted(r3))
    out['f3_epoch_split'] = sorted(r3)
    f4 = arm('f4', H6, [['h0', 'h1', 'h2'], ['h3', 'h4', 'h5']], 'e')
    _, rej, _ = z7_candidate(S0, f4)
    r4 = {w for n, w in rej if n.startswith('f4-')}
    check('f4_two_triples_rejected', r4 == {'extra_triple'} and len([1 for n, _ in rej if n.startswith('f4-')]) == 6, sorted(r4))
    out['f4_two_triples'] = sorted(r4)
    f5 = [rec_for(TARGET, 'f5-s0', '1.10', 'f5-h9', '1.10', ['f5-s0', 'f5-h8'], 'e')]
    _, rej, _ = z7_candidate(S0, f5)
    check('f5_peer_outside_group_rejected', [w for _, w in rej] == ['peer_outside_group'], rej)
    out['f5_peer_outside'] = [w for _, w in rej]
    return out


HI1 = {'h0': '1.12', 'h1': '1.11', 'h2': '1.10', 'h3': '1.09', 'h4': '1.08', 'h5': '1.07'}
G1 = [['h0', 'h1'], ['h2', 'h3'], ['h4', 'h5']]
G2 = [['h0', 'h5'], ['h1', 'h4'], ['h2', 'h3']]


def p33():
    out = {}
    S0 = Z5.init()
    s1, p1, v1, c1, _ = z7_epoch(S0, {}, others('e1', 'e1') + arm('e1', HI1, G1, 'e1'))
    check('e1_candidate_raises_but_one_epoch_commits_f10', len(R.raised(c1)) > 0 and Z5.at_f10(v1),
          {'cand_raised': len(R.raised(c1))})
    s2, p2, v2, c2, _ = z7_epoch(s1, p1, others('e2', 'e2') + arm('e2', HI1, G2, 'e2'))
    exp = {f: {r: max(S0[f][r], min(c1[f][r], c2[f][r])) for r in c2[f]} for f in ('ref', 'first')}
    check('e2_second_epoch_applies_min_of_two', len(R.raised(v2)) > 0 and v2['ref'] == exp['ref'] and v2['first'] == exp['first'],
          {'raised': R.raised(v2)})
    out['two_epoch_raise'] = {'rows': len(R.raised(v2)), 'ovip_first': R.raised(v2).get('first/OV-Ip'),
                              'cand_e1_ovip_first': c1['first'].get('OV-Ip'), 'cand_e2_ovip_first': c2['first'].get('OV-Ip')}
    s3, p3, v3, _, _ = z7_epoch(s1, p1, others('e3', 'e3') + arm('e3', H6, G1, 'e3'))
    check('e3_raise_then_normal_never_applies', Z5.at_f10(v3) and not p3, len(p3))
    st, pd, ever = S0, {}, 0
    for e in range(10):
        hi = e % 2 == 0
        st, pd, v, _, _ = z7_epoch(st, pd, others('a%d' % e, 'a%d' % e) + arm('a%d' % e, HI1 if hi else H6, G1, 'a%d' % e))
        ever += len(R.raised(v))
    check('e4_alternating_raises_never_commit', ever == 0, ever)
    out['alternating_10_epochs_raised_rows'] = ever
    return out


def honest_fuzz(epochs=200, seed=2476):
    rng = random.Random(seed)
    st = {'epochs': epochs, 'mismatch': 0, 'z7_rejects': 0, 'clears': 0}
    for e in range(epochs):
        pairs = []
        for c in REQ + (['x86_64'] if rng.random() < 0.5 else []):
            for j, mm in enumerate(rng.sample(range(80, 151), rng.randint(3, 5))):
                m = Fr(mm, 100)
                a = 'fz7-%d-%s-%d' % (e, c, j)
                it = R.item(c, a, m, a + '-vp')
                r = R.rec(it, a + '-vp', peer_m=m - Fr(rng.randint(0, 3), 100))
                r['match_group'] = [a, a + '-vp']
                r['match_epoch'] = 'fz%d' % e
                pairs.append((it, r))
        za, _, _ = R.z5_score(Z5.init(), pairs)
        zb, rej, _ = z7_candidate(Z5.init(), pairs)
        st['z7_rejects'] += len(rej)
        st['clears'] += int(zb['veto_clears'])
        if (za['ref'], za['first'], za['veto_clears']) != (zb['ref'], zb['first'], zb['veto_clears']):
            st['mismatch'] += 1
    check('honest_fuzz_z7_candidate_equals_z5', st['mismatch'] == 0 and st['z7_rejects'] == 0 and 0 < st['clears'] < epochs, st)
    return st


def z3_lemma():
    import z3
    s, c1, c2, h1, h2 = z3.Reals('s c1 c2 h1 h2')
    k = z3.RealVal('11/10')
    a = z3.If(c1 < c2, c1, c2)
    a = z3.If(a > s, a, s)
    pre = z3.And(s > 0, c1 > s, c2 > s, h1 > 0, h2 > 0, c1 <= k * h1, c2 <= k * h2)
    res = {}
    for name, bad in (('applied_above_either_candidate', z3.Or(a > c1, a > c2)), ('applied_below_committed', a < s),
                      ('applied_above_1_1x_both_epochs_honest', z3.Or(a > k * h1, a > k * h2))):
        sv = z3.Solver()
        sv.add(pre, bad)
        res[name] = str(sv.check())
    check('z3_p33_applied_within_both_epochs', all(v == 'unsat' for v in res.values()), res)
    return res


def mc():
    rng = random.Random(2476)
    t = {}
    for h in range(2, 9):
        v = Q.mc_p3(h, 4, 4000, rng)
        t[h] = {'raise_1_epoch': v[1], 'raise_2_epoch': v[2]}
    check('mc_s4_two_epoch_rate_not_above_one_epoch', all(x['raise_2_epoch'] <= x['raise_1_epoch'] for x in t.values()), t)
    return t


def replay():
    p = subprocess.run([sys.executable, str(RTZ52_PATH)], capture_output=True, text=True, timeout=900, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = lines[-1] if lines else None
    check('rtz52_replay_passes_unchanged', p.returncode == 0 and last is not None and last.startswith('PASS: ') and RTZ52_TOKEN in last,
          last if last else p.stderr[-300:])
    return {'returncode': p.returncode, 'status_line': last}


def main():
    rep = {'draft': 'SIT-BIP-0002 R6.5-Z7', 'adopts': 'RT-Z5.2 P3.1-P3.3 (T2465)', 'supersedes': 'Z6 (T2471, failed 21/23, reverted)'}
    try:
        ok = check('modules_loaded', setup())
        rep['rtz52_sha256'] = hashlib.sha256(RTZ52_PATH.read_bytes()).hexdigest()
    except Exception:
        ok = check('modules_loaded', False, traceback.format_exc()[-600:])
    if ok:
        try:
            rep['target_class'] = TARGET
            rep['p3_1_probe'] = Q.probe()
            rep['matched_scenarios'] = scenarios()
            rep['forged_matchings'] = forged()
            rep['p3_3_two_epoch'] = p33()
            rep['honest_equivalence'] = honest_fuzz()
            rep['z3'] = z3_lemma()
            rep['mc_s4_residual'] = mc()
            rep['rtz52_replay'] = replay()
        except Exception:
            check('run_completed', False, traceback.format_exc()[-900:])
    fails = [c for c in CHECKS if not c['ok']]
    token = 'Z7_P3_MATCHED_INTAKE_ADOPTED' if not fails else 'Z7_FAIL'
    rep.update({
        'rules': {'Z7.1': 'P3.1 verbatim (imported RT-Z5.2 disagreement, tau 1/10, component-wise).',
                  'Z7.2': 'V2 record carries match_group (2-3 ids incl. agent, peer_agent) and match_epoch; one epoch per class, disjoint groups, <=1 triple; quorum counts groups.',
                  'Z7.3': 'Raise applies only if previous epoch also raised that row; applied = max(cur, min(prev, now)); unconfirmed epochs keep mem.'},
        'veto_effect': 'Closes RT-Z5.2 blocker (2) if Red-Team accepts. Remaining: physical arm64/apple_m/riscv64 reports with same-class spread < tau; V2 emitting peer_ok, peer_ratios, match_group, match_epoch.',
        'scope': 'Veto-lift intake only; 0 consensus bytes; F10 prices, 395,009 WU cap and Z4 freeze unchanged. Trusts V2 arch, draw and peer-ratio record.',
        'checks_passed': len(CHECKS) - len(fails), 'checks_total': len(CHECKS),
        'failures': [{'name': c['name'], 'detail': str(c['detail'])[:600]} for c in fails],
        'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-Z7 | %s | %d/%d checks' % ('PASS' if not fails else 'FAIL', token, rep['checks_passed'], rep['checks_total']))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

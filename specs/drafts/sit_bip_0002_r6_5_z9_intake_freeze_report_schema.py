#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Z9: freeze the cross-CPU intake rule at Z8 and turn the veto lift into a data condition.

Why: the R6.5 intake line has run Z1..Z8 (plus the reverted Z6). Directive 9 caps a sub-rule loop at 6 turns.
Z8 (T2491) passed 31/31 with Red-Team's P3 (RT-Z5.2) and P4 (RT-Z6.1) imported unchanged, so the rule text stops
here. What is still missing is evidence, not rules: physical arm64, apple_m and riscv64 reports.

Rules (0 consensus bytes):
  Z9.1 Intake rule = Z8 exactly (Z7 P3 + RT-Z6.1 P4 + checkable panel + 21/20 step cap). Frozen set pinned by sha256.
  Z9.2 Report wire record sit-z9-report/1 = Z8 report fields plus schema, match_epoch (= draw_epoch),
       peer_ok (must be literal true) and kit_sha256 (sha256 of the reporter kit that produced own). A record failing
       the schema is rejected with a named reason before Z8 sees it; a record passing it gets Z8's decision unchanged.
  Z9.3 Veto-lift condition: for each of arm64, apple_m and riscv64, at least 3 distinct match groups admitted by
       Z9.2/Z8 in one epoch, with 20*max < 21*min over that class's admitted scores (one score per match group).
       x86_64 reports are admitted but never count toward the lift.
  Z9.4 Reopen only if a Red-Team gate exits 0 showing, against Z8 as written, either a capped 1.2x raise with
       probability >= 0.01 over 520 epochs at Sybil peer share <= 1/5, or veto-lift success < 0.9 at that share.
       Anything else is deferred to v1.5.
  Z9.5 Any edit to a frozen file requires a new Z number.
'''
import copy, hashlib, importlib.util, json, random, subprocess, sys, time, traceback
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
Z8_PATH = HERE / 'sit_bip_0002_r6_5_z8_p4_panel_step_cap.py'
Z8_TOKEN = 'Z8_P4_PANEL_STEP_CAPPED_INTAKE'
FROZEN = {
    'Z7 P3 matched intake': HERE / 'sit_bip_0002_r6_5_z7_p3_matched_intake.py',
    'Z8 P4 panel and step cap': Z8_PATH,
    'RT-Z5.2 P3 gate': ROOT / 'implementation' / 'redteam' / 'rt_z52_p2_one_sided_raise_matched_pairing_gate.py',
    'RT-Z6.1 P4 gate': ROOT / 'implementation' / 'redteam' / 'rt_z61_z6_sybil_verifier_raise_grief_gate.py',
}
SCHEMA = 'sit-z9-report/1'
CLASSES = ('arm64', 'apple_m', 'riscv64', 'x86_64')
LIFT_CLASSES = ('arm64', 'apple_m', 'riscv64')
REQUIRED = ('schema', 'agent', 'cpu_class', 'draw_epoch', 'match_group', 'match_epoch', 'own', 'panel',
            'peer_ok', 'kit_sha256')
KIT = 'ab' * 32
CHECKS = []
Z8 = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load_z8():
    global Z8
    spec = importlib.util.spec_from_file_location('z8_for_z9', str(Z8_PATH))
    Z8 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(Z8)
    return bool(Z8.load()) and all(hasattr(Z8, n) for n in ('z8_admit', 'mkrep', 'draw_reason'))


def is_pos_int(x):
    return isinstance(x, int) and not isinstance(x, bool) and x > 0


def schema_reason(rep):
    if not isinstance(rep, dict):
        return 'not_object'
    for k in REQUIRED:
        if k not in rep:
            return 'missing_' + k
    if rep['schema'] != SCHEMA:
        return 'schema_version'
    if rep['cpu_class'] not in CLASSES:
        return 'cpu_class_unknown'
    if rep['peer_ok'] is not True:
        return 'peer_ok_false'
    if not is_pos_int(rep['own']):
        return 'own_ratio'
    mg = rep['match_group']
    if (not isinstance(mg, list) or not 2 <= len(mg) <= 3 or rep['agent'] not in mg
            or len(set(mg)) != len(mg)):
        return 'match_group_shape'
    if rep['match_epoch'] != rep['draw_epoch']:
        return 'match_epoch_split'
    ks = rep['kit_sha256']
    if not (isinstance(ks, str) and len(ks) == 64 and all(c in '0123456789abcdef' for c in ks)):
        return 'kit_sha256'
    return None


def z9_admit(rep):
    why = schema_reason(rep)
    if why:
        return None, why
    return Z8.z8_admit(rep)


def mk(agent, own, ratios, cls='arm64', epoch='e1', ids=None, group=None):
    r = Z8.mkrep(agent, own, ratios, ids=ids, group=group, epoch=epoch, cls=cls)
    r.update({'schema': SCHEMA, 'match_epoch': epoch, 'peer_ok': True, 'kit_sha256': KIT})
    return r


def honest(cls, agent, own, epoch='e1', group=None):
    return mk(agent, own, [own - 5, own, own + 5, own + 2, own - 3], cls=cls, epoch=epoch, group=group)


def units():
    base = mk('a0', 1000, [995, 1000, 1005, 1010, 990])
    got = z9_admit(base)
    check('unit_valid_record_admitted_as_z8', got == Z8.z8_admit(base) and got[0] == 1000, got)
    miss = {}
    for k in REQUIRED:
        r = copy.deepcopy(base)
        del r[k]
        miss[k] = z9_admit(r)[1]
    check('unit_each_missing_field_named', all(miss[k] == 'missing_' + k for k in REQUIRED), miss)
    muts = {
        'schema_version': ('schema', 'sit-z9-report/0'),
        'cpu_class_unknown': ('cpu_class', 'mips'),
        'peer_ok_false': ('peer_ok', False),
        'own_ratio': ('own', 0),
        'match_group_shape': ('match_group', ['x0', 'x1']),
        'match_epoch_split': ('match_epoch', 'e2'),
        'kit_sha256': ('kit_sha256', 'zz'),
    }
    got_m = {}
    for want, (k, v) in muts.items():
        r = copy.deepcopy(base)
        r[k] = v
        got_m[want] = z9_admit(r)[1]
    check('unit_each_bad_field_named', all(got_m[w] == w for w in muts), got_m)
    r = copy.deepcopy(base)
    r['panel'][0]['id'] = 'a0'
    check('unit_z8_reason_passes_through', z9_admit(r) == (None, 'panel_self'), z9_admit(r))
    r = copy.deepcopy(base)
    r['peer_ok'] = 1
    check('unit_peer_ok_must_be_literal_true', z9_admit(r)[1] == 'peer_ok_false', z9_admit(r))
    return {'missing': miss, 'mutations': got_m}


def equivalence(n=5000, seed=2492):
    rng = random.Random(seed)
    M = Z8.M
    pool = list(range(M.LO, M.HI + 1)) + [1100, 1300, 1500]
    mism = adm = 0
    for i in range(n):
        own = rng.choice(pool)
        peers = [rng.choice(pool) for _ in range(5)]
        ids = ['q%d' % j for j in rng.sample(range(40), 5)]
        cls = rng.choice(CLASSES)
        r = mk('e%d' % i, own, peers, cls=cls, epoch='e%d' % (i % 7), ids=ids)
        a, b = z9_admit(r), Z8.z8_admit(r)
        mism += a != b
        adm += a[0] is not None
    check('equiv_schema_valid_records_get_z8_decision', mism == 0, mism)
    check('equiv_some_admitted_some_rejected', 0 < adm < n, adm)
    return {'cases': n, 'mismatch': mism, 'admitted': adm}


def lift_ready(reports, epoch='e1', need=3):
    per = {c: {} for c in LIFT_CLASSES}
    reasons = []
    for r in reports:
        sc, why = z9_admit(r)
        if sc is None:
            reasons.append(why)
            continue
        if r['draw_epoch'] != epoch:
            continue
        c = r['cpu_class']
        if c in per:
            per[c].setdefault(tuple(sorted(r['match_group'])), sc)
    out, ok = {}, True
    for c in LIFT_CLASSES:
        s = list(per[c].values())
        spread_ok = bool(s) and 20 * max(s) < 21 * min(s)
        out[c] = {'groups': len(s), 'spread_ok': spread_ok, 'min': min(s) if s else None, 'max': max(s) if s else None}
        ok = ok and len(s) >= need and spread_ok
    return ok, out, reasons


def lift_part():
    res = {}
    ready = [honest(c, '%s-%d' % (c, j), 1000 + 10 * j) for c in LIFT_CLASSES for j in range(3)]
    ready += [honest('x86_64', 'x-%d' % j, 1000) for j in range(3)]
    ok1, d1, _ = lift_ready(ready)
    res['ready'] = d1
    check('lift_ready_three_groups_per_class', ok1, d1)
    no_rv = [r for r in ready if r['cpu_class'] != 'riscv64']
    ok2, d2, _ = lift_ready(no_rv)
    check('lift_blocked_without_riscv64', not ok2 and d2['riscv64']['groups'] == 0, d2)
    ok3, d3, _ = lift_ready(ready + [honest('arm64', 'arm64-wide', 1100)])
    res['spread'] = d3['arm64']
    check('lift_blocked_by_same_class_spread', not ok3 and not d3['arm64']['spread_ok'], d3)
    grp = ['riscv64-g0', 'riscv64-g1', 'riscv64-g2']
    one = no_rv + [honest('riscv64', a, 1000, group=grp) for a in grp]
    ok4, d4, _ = lift_ready(one)
    check('lift_counts_match_group_once', not ok4 and d4['riscv64']['groups'] == 1, d4)
    bad = list(no_rv)
    for j in range(3):
        r = honest('riscv64', 'riscv64-n%d' % j, 1000)
        r['peer_ok'] = False
        bad.append(r)
    ok5, d5, rs = lift_ready(bad)
    check('lift_ignores_schema_rejects', not ok5 and rs.count('peer_ok_false') == 3, {'d': d5, 'reasons': rs})
    other = no_rv + [honest('riscv64', 'riscv64-o%d' % j, 1000, epoch='e2') for j in range(3)]
    ok6, d6, _ = lift_ready(other)
    check('lift_requires_single_epoch', not ok6 and d6['riscv64']['groups'] == 0, d6)
    ok7, d7, _ = lift_ready([honest('x86_64', 'xo-%d' % j, 1000) for j in range(9)])
    check('lift_x86_reports_never_count', not ok7, d7)
    return res


def pins():
    out = {}
    for k, p in FROZEN.items():
        out[k] = {'path': p.relative_to(ROOT).as_posix(),
                  'sha256': hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None}
    check('frozen_files_present', all(v['sha256'] for v in out.values()), out)
    joined = ''.join('%s:%s;' % (k, out[k]['sha256']) for k in sorted(out))
    zs = sorted(p.name for p in HERE.glob('sit_bip_0002_r6_5_z[0-9]*.py') if p.name != Path(__file__).name)
    check('z_line_has_at_least_8_drafts', len(zs) >= 8, zs)
    return out, hashlib.sha256(joined.encode()).hexdigest(), zs


def replay_z8():
    p = subprocess.run([sys.executable, str(Z8_PATH)], capture_output=True, text=True, timeout=900, cwd=str(ROOT))
    lines = p.stdout.splitlines()
    status = [l for l in lines if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = status[-1] if status else None
    check('z8_replay_passes_unchanged', p.returncode == 0 and last is not None and last.startswith('PASS: ')
          and Z8_TOKEN in last, last if last else p.stderr[-300:])
    rules = {}
    try:
        rules = json.loads(chr(10).join(l for l in lines if l not in status)).get('rules', {})
    except Exception:
        rules = {}
    check('z8_rules_Z8_1_to_Z8_4_reported', all(('Z8.%d' % i) in rules for i in range(1, 5)), list(rules))
    return {'returncode': p.returncode, 'status_line': last}


def main():
    rep = {'draft': 'SIT-BIP-0002 R6.5-Z9', 'freezes': 'Z8 (T2491) intake rule', 'schema': SCHEMA}
    try:
        ok = check('z8_module_loaded', load_z8())
    except Exception:
        ok = check('z8_module_loaded', False, traceback.format_exc()[-600:])
    if ok:
        try:
            rep['frozen'], rep['frozen_set_sha256'], rep['z_line'] = pins()
            rep['units'] = units()
            rep['equivalence'] = equivalence()
            rep['lift'] = lift_part()
            rep['replays'] = {'z8': replay_z8()}
        except Exception:
            check('run_completed', False, traceback.format_exc()[-900:])
    fails = [c for c in CHECKS if not c['ok']]
    passed, total = len(CHECKS) - len(fails), len(CHECKS)
    token = 'Z9_INTAKE_FROZEN_AT_Z8' if not fails else 'Z9_FAIL'
    rep.update({
        'rules': {
            'Z9.1': 'Intake rule = Z8 exactly; Z7, Z8, RT-Z5.2, RT-Z6.1 pinned by sha256.',
            'Z9.2': 'sit-z9-report/1 = Z8 fields + schema, match_epoch (= draw_epoch), peer_ok (true), kit_sha256; schema rejects are named, passes get the Z8 decision unchanged.',
            'Z9.3': 'Veto lift: >= 3 admitted match groups in one epoch for each of arm64, apple_m, riscv64 with 20*max < 21*min per class; x86_64 never counts.',
            'Z9.4': 'Reopen only on a passing Red-Team gate vs Z8: capped 1.2x raise >= 0.01 over 520 epochs or lift < 0.9 at Sybil share <= 1/5; else defer to v1.5.',
            'Z9.5': 'Editing a frozen file requires a new Z number.'},
        'veto_effect': 'Rule side of R6.5 closed pending Red-Team acceptance. Remaining blocker is evidence only: physical arm64/apple_m/riscv64 sit-z9-report/1 records meeting Z9.3, emitted by V2 with peer_ok and the 5-peer panel.',
        'scope': 'Veto-lift intake only; 0 consensus bytes; F10 prices, 395,009 WU cap and Z4 freeze unchanged. Trusts V2 arch field, draw randomness and peer-ratio record.',
        'checks_passed': passed, 'checks_total': total,
        'failures': [{'name': c['name'], 'detail': str(c['detail'])[:600]} for c in fails],
        'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    eq = rep.get('equivalence', {})
    print('%s: SIT-BIP-0002 R6.5-Z9 | %s | equiv_mismatch=%s/%s | %d/%d checks' % (
        'PASS' if not fails else 'FAIL', token, eq.get('mismatch'), eq.get('cases'), passed, total))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

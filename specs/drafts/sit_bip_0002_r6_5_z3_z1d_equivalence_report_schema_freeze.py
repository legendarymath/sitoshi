#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Z3: Z2D equals Red-Team's Z1-D, plus a strict report schema and a portable gate state.

RT-Q3D.18 (T2419) asked Architect to replace Z1 with Z1-D: the 395,453 WU OV-Ip first-spend cap
(X1-D), intake from the currently adopted table, and per-class admitted memory. Z2D (T2420) was
written in parallel from Z2 + RT-Q3D.17. Z3 checks that the two are the same function and closes R6.5:
  Z3.1 Equivalence: Z2D's z2_gate (Z2 code bound to the X1-D intake) and RT-Q3D.18's z1d_gate return
       identical ref/first tables, admitted memory, per-class worst verdicts and veto bit on every
       epoch of 300 x 8 fuzzed sequences with sybil classes, window injections and malformed input.
  Z3.2 Report schema: a report is an object with exactly cpu_class, submitter (1..64 chars), ref and
       first; ref/first are non-empty maps from known F10 row names to integers 1..4,000,000.
       Anything else is rejected before collapse, so malformed reports cannot crash intake or form a quorum.
  Z3.3 Portable state: gate state is JSON {ref, first, mem{'class|field|row': int}}. Every fuzz epoch
       is carried through a JSON round trip, so the veto can be scored across separate runs.
  Z3.4 Freeze: R6.5 intake = Z2D (freeze a67cc685cb88260f) + Z3.2 + Z3.3. No price, cap or rule changes.
Note on the s2 control: X1.collapse dedups by content (cpu_class, ref, first) and ignores submitter,
so the over-block quorum uses three content-distinct reports (OV-Ip first 3*F10 + i); otherwise X1
would collapse them to one and no quorum would form.
Deterministic; no timing. 0 consensus bytes. No F10 price changed.
'''
import copy, hashlib, importlib.util, json, random, subprocess, sys, time
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RTD = ROOT / 'implementation' / 'redteam'
A2_PATH = HERE / 'sit_bip_0002_r6_5_a2_cross_cpu_safety_envelope.py'
X1_PATH = HERE / 'sit_bip_0002_r6_5_x1_cross_cpu_report_intake.py'
X1P_PATH = HERE / 'sit_bip_0002_r6_5_x1p_alias_deferred_freeze.py'
Z2_PATH = HERE / 'sit_bip_0002_r6_5_z2_stateful_a2h_freeze.py'
Z2D_PATH = HERE / 'sit_bip_0002_r6_5_z2d_deep_leaf_cap_freeze.py'
RT17_PATH = RTD / 'rt_q3d17_x1p_deep_leaf_relay_strand_gate.py'
RT18_PATH = RTD / 'rt_q3d18_z1_frozen_strand_stateless_gate.py'
Z2D_TOKEN = 'Z2D_DEEP_LEAF_CAP_R65_FROZEN'
Z2D_FREEZE_SHA16 = 'a67cc685cb88260f'
RT18_TOKEN = 'RTQ3D18_Z1_FROZEN_STRAND_STATELESS_Z1D_BOUNDED'
STD_TX_WU = 400000
BLOCK_WU = 4000000
S_D = 395453
Z1_CAP = 399000
WIN_LO = (6 * S_D) // 5 + 1
WIN_HI = (6 * Z1_CAP) // 5
MAX_SUBMITTER = 64
REPORT_FIELDS = ('cpu_class', 'submitter', 'ref', 'first')
CHECKS = []
X1 = A2 = XD = G = R = RT17 = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode()


def validate(r):
    if not isinstance(r, dict):
        return 'not_object'
    if set(r) != set(REPORT_FIELDS):
        return 'fields'
    if not isinstance(r['cpu_class'], str) or not r['cpu_class']:
        return 'bad_class'
    s = r['submitter']
    if not isinstance(s, str) or not 1 <= len(s) <= MAX_SUBMITTER:
        return 'bad_submitter'
    for f in ('ref', 'first'):
        t = r[f]
        if not isinstance(t, dict) or not t:
            return 'bad_table'
        for k, v in t.items():
            if k not in G.F10_REF:
                return 'unknown_row'
            if isinstance(v, bool) or not isinstance(v, int) or v < 1 or v > BLOCK_WU:
                return 'bad_value'
    return None


def score_epoch(state, reports):
    good, rejected = [], []
    for i, r in enumerate(reports):
        e = validate(r)
        if e:
            rejected.append([i, e])
        else:
            good.append(r)
    return G.z2_gate(copy.deepcopy(state), good), rejected


def state_to_json(s):
    return {'ref': dict(s['ref']), 'first': dict(s['first']),
            'mem': {'|'.join(k): v for k, v in sorted(s['mem'].items())}}


def state_from_json(j):
    return {'ref': {k: int(v) for k, v in j['ref'].items()}, 'first': {k: int(v) for k, v in j['first'].items()},
            'mem': {tuple(k.split('|')): int(v) for k, v in j['mem'].items()}}


def roundtrip(s):
    return state_from_json(json.loads(json.dumps(state_to_json(s))))


def good_report(cls, sub):
    return {'cpu_class': cls, 'submitter': sub, 'ref': {r: G.F10_REF[r] for r in G.ENABLED},
            'first': {r: G.F10_FIRST[r] for r in G.ENABLED}}


def malformed(tag):
    out = [('non_object', 'not_object', 'arm64')]

    def mk(name, code, mut):
        r = good_report('arm64', 'bad-%s-%s' % (name, tag))
        r['first']['OV-Ip'] = 3 * G.F10_FIRST['OV-Ip']
        r['ref']['MAYO-2'] = 3 * G.F10_REF['MAYO-2']
        mut(r)
        out.append((name, code, r))
    mk('bool_value', 'bad_value', lambda r: r['first'].__setitem__('MAYO-1', True))
    mk('float_value', 'bad_value', lambda r: r['first'].__setitem__('MAYO-1', 2500.5))
    mk('string_value', 'bad_value', lambda r: r['ref'].__setitem__('OV-Ip', '1500'))
    mk('negative_value', 'bad_value', lambda r: r['first'].__setitem__('MAYO-3', -5))
    mk('zero_value', 'bad_value', lambda r: r['first'].__setitem__('MAYO-3', 0))
    mk('over_block', 'bad_value', lambda r: r['first'].__setitem__('MAYO-3', BLOCK_WU + 1))
    mk('unknown_row', 'unknown_row', lambda r: r['ref'].__setitem__('OV-Zz', 1000))
    mk('extra_field', 'fields', lambda r: r.__setitem__('note', 'x'))
    mk('missing_submitter', 'fields', lambda r: r.pop('submitter'))
    mk('long_submitter', 'bad_submitter', lambda r: r.__setitem__('submitter', 'x' * (MAX_SUBMITTER + 1)))
    mk('class_not_string', 'bad_class', lambda r: r.__setitem__('cpu_class', 7))
    mk('ref_is_list', 'bad_table', lambda r: r.__setitem__('ref', [1146]))
    mk('empty_first', 'bad_table', lambda r: r.__setitem__('first', {}))
    return out


def overblock_quorum():
    # X1.collapse dedups on (cpu_class, ref, first) and ignores submitter, so the three
    # over-block reports must differ in content to survive collapse and form a real quorum.
    out = []
    for i, tag in enumerate(('a', 'b', 'c')):
        r = [x for n, c, x in malformed(tag) if n == 'over_block'][0]
        r['first']['OV-Ip'] = 3 * G.F10_FIRST['OV-Ip'] + i
        out.append(r)
    return out


def same(g, r):
    wg = {c: g['classes'][c]['worst'] for c in G.ALLOWED}
    wr = {c: r['worst'][c].replace('X1D', 'X1P') for c in G.ALLOWED}
    return [k for k, a, b in (('ref', g['ref'], r['ref']), ('first', g['first'], r['first']), ('mem', g['mem'], r['mem']),
                              ('veto', g['veto_clears'], r['veto_clears']), ('worst', wg, wr)) if a != b]


def scenarios():
    res = {}
    s0 = G.init_state()
    bad = malformed('s')
    got = {n: validate(r) for n, c, r in bad}
    check('s1_every_malformed_kind_rejected_with_code', all(got[n] == c for n, c, r in bad) and len(bad) == 14, got)
    try:
        G.z2_gate(copy.deepcopy(s0), A2.baseline() + ['arm64'])
        crashed = False
    except Exception:
        crashed = True
    check('s1_ctrl_raw_gate_crashes_on_non_object', crashed)
    junk = [r for tag in ('a', 'b', 'c') for n, c, r in malformed(tag)]
    g, rej = score_epoch(s0, A2.baseline() + junk)
    h = G.z2_gate(copy.deepcopy(s0), A2.baseline())
    ok = g['veto_clears'] and len(rej) == len(junk) and (g['ref'], g['first'], g['mem'], g['veto_clears']) == (h['ref'], h['first'], h['mem'], h['veto_clears'])
    check('s2_junk_rejected_gate_unchanged', ok, [len(rej), len(junk), g['veto_clears']])
    over = overblock_quorum()
    codes = [validate(r) for r in over]
    kept, _ = X1.collapse(A2.baseline() + over)
    kept_over = sum(1 for r in kept if r['submitter'].startswith('bad-over_block-'))
    raw = G.z2_gate(copy.deepcopy(s0), A2.baseline() + over)
    gv, rv = score_epoch(s0, A2.baseline() + over)
    ok = (all(c == 'bad_value' for c in codes) and kept_over == 3 and len(rv) == 3
          and (not raw['veto_clears']) and raw['classes']['arm64']['worst'] == 'UNSAFE' and gv['veto_clears'])
    check('s2_ctrl_raw_overblock_quorum_holds_veto', ok,
          {'codes': codes, 'kept_after_x1_collapse': kept_over, 'raw_veto_clears': raw['veto_clears'],
           'raw_arm64_worst': raw['classes']['arm64']['worst'], 'validated_veto_clears': gv['veto_clears']})
    res['junk'] = {'kinds': len(bad), 'rejected': len(rej), 'overblock_kept_by_raw_collapse': kept_over,
                   'raw_overblock_veto_clears': raw['veto_clears'], 'validated_veto_clears': gv['veto_clears']}

    reps = A2.baseline(skip=('riscv64',)) + A2.trio('riscv64', first_vals={'OV-Ip': (400000, 401802, 410000)})
    g, _ = score_epoch(s0, reps)
    r = R.z1d_gate(R.init_state(), reps)
    ok = g['veto_clears'] and r['veto_clears'] and g['first']['OV-Ip'] == r['first']['OV-Ip'] == S_D and RT17.stranded(S_D) == [] and RT17.stranded(Z1_CAP)[:1] == [18] and not same(g, r)
    check('s3_h1_both_clear_at_s_d_no_depth_stranded', ok, [g['first']['OV-Ip'], r['first']['OV-Ip'], same(g, r)])
    res['h1'] = {'z2d_ovip_first': g['first']['OV-Ip'], 'z1d_ovip_first': r['first']['OV-Ip'], 'depth128_spend_wu': S_D + RT17.overhead(128)}

    win = {}
    for w in (476000, WIN_LO - 1):
        reps = A2.baseline(skip=('riscv64',)) + A2.trio('riscv64', first_vals={'OV-Ip': (470000, w, 490000)})
        g, _ = score_epoch(s0, reps)
        r = R.z1d_gate(R.init_state(), reps)
        win[w] = {'z2d': g['veto_clears'], 'z1d': r['veto_clears'], 'diff': same(g, r)}
    check('s4_window_476000_hold_474543_clear_both', (not win[476000]['z2d']) and (not win[476000]['z1d']) and win[WIN_LO - 1]['z2d'] and win[WIN_LO - 1]['z1d'] and not win[476000]['diff'] and not win[WIN_LO - 1]['diff'], win)
    res['window'] = win

    e1 = A2.baseline() + A2.trio('x86_64', ref_vals={'MAYO-2': (1400, 1457, 1500)})
    g1, _ = score_epoch(s0, e1)
    s1 = roundtrip(G.advance(g1))
    g2, _ = score_epoch(s1, A2.baseline())
    r1 = R.z1d_gate(R.init_state(), e1)
    r2 = R.z1d_gate(R.nxt(r1), A2.baseline())
    m = g2['mem'].get(('x86_64', 'ref', 'MAYO-2'))
    ok = g1['ref']['MAYO-2'] == 1302 and g2['ref']['MAYO-2'] == 1302 and m == 1457 and g2['veto_clears'] and not same(g2, r2)
    check('s5_json_state_keeps_raise_and_memory', ok, [g1['ref']['MAYO-2'], g2['ref']['MAYO-2'], m, same(g2, r2)])
    res['json_state'] = {'mayo2_ref_epochs': [g1['ref']['MAYO-2'], g2['ref']['MAYO-2']], 'x86_memory': m, 'state_json_example_mem_keys': sorted(state_to_json(s1)['mem'])[:3]}
    return res


def fuzz(trials=300, epochs=8):
    rng = random.Random(2421)
    EN, ALLOWED, REQUIRED, FIELDS = G.ENABLED, G.ALLOWED, G.REQUIRED, G.FIELDS
    st = {'trials': trials, 'epochs': epochs, 'mismatch': 0, 'samples': [], 'json_mismatch': 0, 'junk_epochs': 0,
          'junk_reports': 0, 'junk_rejected': 0, 'clears': 0, 'holds': 0, 'window_holds': 0, 'at_cap': 0, 'raised_epochs': 0}
    for t in range(trials):
        truth = {c: {(f, r): rng.uniform(0.85, 1.45) for f in FIELDS for r in EN} for c in ALLOWED}
        sg, sr = G.init_state(), R.init_state()
        for ep in range(epochs):
            tag = 'z3t%de%d' % (t, ep)
            reps = []
            for c in REQUIRED:
                if rng.random() < 0.85:
                    reps += R.honest(rng, c, truth[c], rng.randint(3, 4), tag)
            if rng.random() < 0.5:
                reps += R.honest(rng, 'x86_64', truth['x86_64'], rng.randint(3, 4), tag)
            if rng.random() < 0.25:
                c = rng.choice(REQUIRED)
                w = rng.randint(WIN_LO - 3000, WIN_HI + 3000)
                for j, v in enumerate((w + 4000, w, w - 4000)):
                    rep = good_report(c, '%s-inj-%s-%d' % (c, tag, j))
                    rep['first']['OV-Ip'] = v
                    reps.append(rep)
            mode = rng.choice(['none', 'block', 'raise'])
            allr = reps + (R.fake_reports(mode, tag) if mode != 'none' else [])
            junk = []
            if rng.random() < 0.3:
                st['junk_epochs'] += 1
                pool = malformed(tag)
                for k in range(3):
                    junk.append(pool[rng.randrange(len(pool))][2])
            g, rej = score_epoch(sg, allr + junk)
            r = R.z1d_gate(copy.deepcopy(sr), allr)
            st['junk_reports'] += len(junk)
            st['junk_rejected'] += len(rej)
            diff = same(g, r)
            if diff:
                st['mismatch'] += 1
                if len(st['samples']) < 5:
                    st['samples'].append([t, ep, diff])
            if g['veto_clears']:
                st['clears'] += 1
            else:
                st['holds'] += 1
                if any(WIN_LO <= v <= WIN_HI for k, v in g['mem'].items() if k[1] == 'first' and k[2] == 'OV-Ip'):
                    st['window_holds'] += 1
            st['at_cap'] += int(g['first']['OV-Ip'] == S_D)
            st['raised_epochs'] += int(any(g['ref'][x] > G.F10_REF[x] or g['first'][x] > G.F10_FIRST[x] for x in EN))
            ns = G.advance(g)
            rt = roundtrip(ns)
            if rt != {'ref': ns['ref'], 'first': ns['first'], 'mem': ns['mem']}:
                st['json_mismatch'] += 1
            sg, sr = rt, R.nxt(r)
    check('fuzz_z2d_equals_rt18_z1d_every_epoch', st['mismatch'] == 0, st['samples'])
    check('fuzz_json_state_roundtrip_exact', st['json_mismatch'] == 0, st['json_mismatch'])
    check('fuzz_only_junk_rejected', st['junk_epochs'] > 0 and st['junk_rejected'] == st['junk_reports'], [st['junk_rejected'], st['junk_reports']])
    check('fuzz_live', st['clears'] > 0 and st['holds'] > 0 and st['window_holds'] > 0 and st['at_cap'] > 0 and st['raised_epochs'] > 0,
          [st['clears'], st['holds'], st['window_holds'], st['at_cap'], st['raised_epochs']])
    return st


def replay(path, token, name, must=None):
    p = subprocess.run([sys.executable, str(path)], capture_output=True, text=True, timeout=1800, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = lines[-1] if lines else None
    check(name + '_exit_0', p.returncode == 0, p.returncode if p.returncode == 0 else p.stderr[-300:])
    ok = last is not None and last.startswith('PASS: ') and token in last and (must is None or must in last)
    check(name + '_pass_token', ok, last)
    return {'returncode': p.returncode, 'status_line': last}


def main():
    global X1, A2, XD, G, R, RT17
    report = {'spec': 'SIT-BIP-0002 R6.5-Z3', 'base': 'Z2D freeze %s; RT-Q3D.18 Z1-D counter-rule' % Z2D_FREEZE_SHA16}
    try:
        X1 = load(X1_PATH, 'x1_z3')
        A2 = load(A2_PATH, 'a2_z3')
        XD = load(X1P_PATH, 'x1d_z3')
        XD.X1 = X1
        XD.STD_CHARGE_MAX = S_D
        XD.L_REF = {r: XD.life(XD.F10_REF[r]) for r in XD.A1_ENABLED}
        XD.L_FIRST = {r: XD.life(XD.F10_FIRST[r]) for r in XD.A1_ENABLED}
        G = load(Z2_PATH, 'z2_for_z3')
        G.X1, G.A2, G.X1P = X1, A2, XD
        RT17 = load(RT17_PATH, 'rt17_z3')
        R = load(RT18_PATH, 'rt18_z3')
        R.X1, R.A2, R.XD, R.RT17 = X1, A2, XD, RT17
        ok = check('modules_loaded', hasattr(G, 'z2_gate') and hasattr(R, 'z1d_gate') and hasattr(RT17, 'stranded') and hasattr(XD, 'x1p_intake') and hasattr(X1, 'collapse'))
    except Exception as ex:
        ok = check('modules_loaded', False, repr(ex))
    freeze_sha16 = None
    st = {}
    if ok:
        try:
            check('literals_match_z2d_rt18',
                  G.F10_REF == R.F10_REF == XD.F10_REF and G.F10_FIRST == R.F10_FIRST == XD.F10_FIRST
                  and G.ENABLED == R.ENABLED == XD.A1_ENABLED and tuple(G.ALLOWED) == tuple(R.ALLOWED)
                  and tuple(G.REQUIRED) == tuple(R.REQUIRED) and XD.L_FIRST['OV-Ip'] == S_D == R.S_D == RT17.S_D
                  and R.Z1_CAP == Z1_CAP and WIN_LO == 474544,
                  [XD.L_FIRST['OV-Ip'], R.S_D, RT17.S_D, WIN_LO])
            report['scenarios'] = scenarios()
            st = fuzz()
            report['fuzz'] = st
            report['z2d_replay'] = replay(Z2D_PATH, Z2D_TOKEN, 'z2d', must='freeze_sha16=' + Z2D_FREEZE_SHA16)
            report['rt18_replay'] = replay(RT18_PATH, RT18_TOKEN, 'rt18', must='z1d=%d' % S_D)
            frozen = {'parent_z2d_freeze_sha16': Z2D_FREEZE_SHA16, 'equivalent_to': 'RT-Q3D.18 Z1-D z1d_gate',
                      'ovip_first_cap_wu': S_D, 'report_fields': list(REPORT_FIELDS), 'submitter_len': [1, MAX_SUBMITTER],
                      'value_range': [1, BLOCK_WU], 'rows': sorted(G.F10_REF),
                      'reject_codes': sorted({c for n, c, r in malformed('f')}),
                      'state_json': '{ref:{row:int}, first:{row:int}, mem:{class|field|row:int}}'}
            freeze_sha16 = hashlib.sha256(canon(frozen)).hexdigest()[:16]
            report['frozen_r65_record'] = frozen
            report['freeze_sha16'] = freeze_sha16
        except Exception as ex:
            check('run_completed', False, repr(ex))
    failures = [c['name'] for c in CHECKS if not c['ok']]
    token = 'Z3_Z1D_EQUIV_SCHEMA_R65_FROZEN' if not failures else 'Z3_FAIL'
    report.update({
        'rules': {
            'Z3.1': 'Z2D (z2_gate bound to the X1-D intake) is the R6.5 veto gate; it is verified identical to RT-Q3D.18 Z1-D.',
            'Z3.2': 'Reports must be objects with exactly cpu_class, submitter (1..64 chars), ref, first; ref/first non-empty maps of known F10 rows to ints 1..4,000,000. Others are rejected before collapse.',
            'Z3.3': 'Gate state between epochs is the JSON {ref, first, mem{class|field|row}}; scoring an epoch = score_epoch(state_from_json(prev), reports).',
            'Z3.4': 'R6.5 frozen under freeze_sha16; no price, cap or rule changes beyond Z2D.'
        },
        'red_team_handoff': 'Z2D is Z1-D (identical outputs on every fuzzed epoch). Score T-412 / T-R65-F9-XCPU epochs with score_epoch(), persist state_to_json() between runs, and lift the cross-CPU veto when veto_clears is true. Remaining item: real arm64 / apple_m / riscv64 reports on the 7 enabled rows.',
        'scope': 'Deterministic; no timing. Runs Z2 z2_gate, X1P x1p_intake (cap 395,453 as in RT-Q3D.17/Z2D), X1 collapse, A2 admitted/trio/baseline, RT-Q3D.18 z1d_gate/honest/fake_reports/init_state/nxt and RT-Q3D.17 stranded/overhead unmodified. 0 consensus bytes. No F10 price changed.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS),
        'failures': failures, 'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-Z3 | %s | epochs=%d mismatches=%s | freeze_sha16=%s | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, st.get('trials', 0) * st.get('epochs', 0), st.get('mismatch'),
        freeze_sha16, report['checks_passed'], report['checks_total']))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()

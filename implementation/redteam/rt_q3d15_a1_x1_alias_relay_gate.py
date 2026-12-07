#!/usr/bin/env python3
'''RT-Q3D.15 (Red-Team): A1 verifier set x X1 cross-CPU intake, and a correction to X1-H.

Targets: SIT-BIP-0002 R6.5-A1 (T2390), R6.5-X1 (T2377), Red-Team X1-H (RT-Q3D.14, T2392).

F0 A1 accepted: rerun A1 unmodified and recompute its dominance rule independently from
   A1's own liboqs sizes, with each row grouped at its true NIST level (QRUOV-*L3 = 3).
   A1's JSON object is located by its own header and decoded with raw_decode, so stdout
   bytes emitted before it (e.g. liboqs import/auto-install output) cannot break parsing;
   nothing but whitespace may follow the object before the PASS line.
F1 Alias split: X1 intake() keys prices by the 12 F10 rows. Three reports inside one
   honest class raise OV-Ip-pkc-skc without OV-Ip-pkc, breaking A1.1's precondition that
   merged ids carry equal prices. X1 also moves deferred rows (q31-SHAKE).
F2 X1-H relay gap: X1-H's lifetime ceiling ceil(1.25 x F10) lets OV-Ip first spend reach
   401,802 WU. With T_MIN = 449 WU of non-charged weight in the smallest 1-in-1-out tapleaf
   spend, that is 402,251 WU > 400,000 WU MAX_STANDARD_TX_WEIGHT.
Counter-rule X1-H': closed cpu_class enum; intake keyed by A1 verifier id (aliases take the
parent price, deferred ids and their aliases accept no reports); lifetime ceiling
L = min(ceil(1.25 x F10), 400,000 - T_MIN); reaching L escalates; any raise beyond L needs a
new frozen table activated by soft fork. Deterministic; no timing; 0 consensus bytes.
'''
import importlib.util, json, random, subprocess, sys, time
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
D = ROOT / 'specs' / 'drafts'
X1_PATH = D / 'sit_bip_0002_r6_5_x1_cross_cpu_report_intake.py'
A1_PATH = D / 'sit_bip_0002_r6_5_a1_verifier_set_reduction.py'
RT14_PATH = HERE / 'rt_q3d14_x1_sybil_ratchet_gate.py'
F10_SHA16 = 'c7357f17e5963429'
F10_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 41293}
F10_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 41363}
ROWS = list(F10_REF)
EXP_ENABLED = ['OV-Ip', 'MAYO-2', 'MAYO-1', 'OV-Ip-pkc', 'QRUOV-1q127L3-aes', 'MAYO-3', 'QRUOV-1q31L3-aes']
EXP_ALIAS = {'OV-Ip-pkc-skc': 'OV-Ip-pkc', 'OV-Is-pkc-skc': 'OV-Is-pkc'}
EXP_DEFERRED = ['OV-Is', 'OV-Is-pkc', 'OV-Is-pkc-skc', 'QRUOV-1q31L3-shake']
FROZEN_ROWS = [r for r in ROWS if r not in EXP_ENABLED and EXP_ALIAS.get(r) not in EXP_ENABLED]
SHAKE = 'QRUOV-1q31L3-shake'
BLOCK_WU = 4000000
STD_TX_WU = 400000
# Non-charged weight of the smallest 1-in-1-out tapleaf PQ spend: 94 stripped bytes x4 = 376,
# segwit marker+flag 2, witness stack count 1, leaf-script item 1+35, control-block item 1+33.
T_MIN_WU = 376 + 2 + 1 + 36 + 34
S_CAP = STD_TX_WU - T_MIN_WU
B_STAR = (4 * S_CAP) // 5
ALLOWED = ('arm64', 'apple_m', 'riscv64', 'x86_64')
FAKE = 'zz-sybil'
# A1 prints json.dumps(out, indent=1); its object always opens with this header.
A1_HEAD = '{' + chr(10) + ' ' + chr(34) + 'draft' + chr(34) + ':'
CHECKS = []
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


def lim(field, row):
    base = F10_REF if field == 'ref' else F10_FIRST
    return min(cap(base[row]), S_CAP)


# ---------------------------------------------------------------- F0: A1 rerun + recompute
def parse_a1_json(out, k):
    head = out[:k]
    i = head.find(A1_HEAD)
    if i < 0:
        raise ValueError('A1 JSON object header not found in stdout (%d bytes before PASS line)' % len(head))
    obj, end = json.JSONDecoder().raw_decode(head, i)
    tail = head[end:].strip()
    if tail:
        raise ValueError('unexpected %d bytes between A1 JSON and PASS line' % len(tail))
    if not isinstance(obj, dict):
        raise ValueError('A1 JSON is not an object')
    return obj, i


def run_a1():
    p = subprocess.run([sys.executable, str(A1_PATH)], cwd=str(ROOT), capture_output=True, text=True, timeout=900)
    out = p.stdout
    check('a1_exit_0', p.returncode == 0, p.returncode)
    k = out.rfind('PASS: SIT-BIP-0002 R6.5-A1')
    if not check('a1_pass_line_present', k >= 0):
        return None, None
    try:
        j, noise = parse_a1_json(out, k)
    except Exception as ex:
        check('a1_json_parsed', False, repr(ex))
        return None, None
    check('a1_json_parsed', True, {'stdout_prefix_bytes_before_json': noise})
    check('a1_token', j.get('token') == 'A1_VERIFIER_SET_REDUCED', j.get('token'))
    check('a1_on_f10_sha16', j.get('f10_sha16') == F10_SHA16, j.get('f10_sha16'))
    check('a1_enabled_set_is_expected_7', set(j.get('enabled_verifiers', [])) == set(EXP_ENABLED), j.get('enabled_verifiers'))
    check('a1_alias_map_expected', j.get('alias_of') == EXP_ALIAS, j.get('alias_of'))
    check('a1_deferred_set_expected', sorted(j.get('deferred_ids', [])) == sorted(EXP_DEFERRED), j.get('deferred_ids'))
    return j, noise


def fam(r):
    if r.startswith('OV-'):
        return 'UOV'
    return 'MAYO' if r.startswith('MAYO') else 'QRUOV'


def lvl(r):
    return 3 if ('L3' in r or r == 'MAYO-3') else 1


def recompute_dominance(sizes):
    C = {}
    for r in ROWS:
        s = sizes.get(r) if sizes else None
        if not s:
            continue
        wf = int(s['pk_B']) + int(s['sig_B'])
        wr = int(s['sig_B'])
        C[r] = {'max': (max(wf, F10_FIRST[r]), max(wr, F10_REF[r])), 'add': (wf + F10_FIRST[r], wr + F10_REF[r])}

    def dom(x, y):
        for m in ('max', 'add'):
            cx, cy = C[x][m], C[y][m]
            if not (cx[0] <= cy[0] and cx[1] <= cy[1] and cx != cy):
                return False
        return True
    prim = [r for r in ROWS if r not in EXP_ALIAS and r in C]
    dominated = {}
    for y in prim:
        for x in prim:
            if x != y and fam(x) == fam(y) and lvl(x) == lvl(y) and dom(x, y):
                dominated.setdefault(y, []).append(x)
    enabled = [r for r in prim if r not in dominated]
    cross = {}
    for r in enabled:
        hits = [x for x in enabled if fam(x) != fam(r) and lvl(x) == lvl(r) and dom(x, r)]
        if hits:
            cross[r] = hits
    check('f0_independent_dominance_matches_a1_enabled', set(enabled) == set(EXP_ENABLED), enabled)
    check('f0_independent_dominance_defers_expected_primaries', set(dominated) == {'OV-Is', 'OV-Is-pkc', SHAKE}, sorted(dominated))
    return {'enabled': enabled, 'dominated_by': dominated, 'cross_class_same_true_level': cross}


# ---------------------------------------------------------------- X1-H' reference intake
def x1hp_intake(cur_ref, cur_first, reports):
    kept = [r for r in reports if r.get('cpu_class') in ALLOWED]
    er = {r: cur_ref[r] for r in EXP_ENABLED}
    ef = {r: cur_first[r] for r in EXP_ENABLED}
    o = X1.intake(er, ef, kept)
    life = []
    for field, cur in (('ref', er), ('first', ef)):
        for row in EXP_ENABLED:
            L = lim(field, row)
            if o[field][row] >= L and o[field][row] > cur[row]:
                life.append([field, row, o[field][row], L])
            o[field][row] = min(o[field][row], L)
    for row in EXP_ENABLED:
        o['first'][row] = max(o['first'][row], o['ref'][row])
    ref, first = dict(cur_ref), dict(cur_first)
    ref.update(o['ref'])
    first.update(o['first'])
    for a, p in EXP_ALIAS.items():
        if p in EXP_ENABLED:
            ref[a], first[a] = ref[p], first[p]
    return {'ref': ref, 'first': first, 'escalated_ref': o['escalated_ref'], 'escalated_first': o['escalated_first'],
            'escalated_lifetime': life, 'rejected_class': len(reports) - len(kept)}


def invariants_ok(prev_ref, prev_first, ref, first):
    bad = []
    for r in EXP_ENABLED:
        if not (prev_ref[r] <= ref[r] <= lim('ref', r)):
            bad.append(['ref', r])
        if not (prev_first[r] <= first[r] <= lim('first', r) and first[r] >= ref[r]):
            bad.append(['first', r])
        if max(ref[r], first[r]) + T_MIN_WU > STD_TX_WU:
            bad.append(['relay', r])
    for a, p in EXP_ALIAS.items():
        if p in EXP_ENABLED and (ref[a] != ref[p] or first[a] != first[p]):
            bad.append(['alias', a])
    for r in FROZEN_ROWS:
        if ref[r] != F10_REF[r] or first[r] != F10_FIRST[r]:
            bad.append(['deferred', r])
    return bad


# ---------------------------------------------------------------- F1: alias split / deferred drift
def bumped(row, field, base_add, cls, tag):
    reps = []
    for i in range(3):
        rf, ff = dict(F10_REF), dict(F10_FIRST)
        tgt = rf if field == 'ref' else ff
        tgt[row] = tgt[row] + base_add + i
        reps.append({'cpu_class': cls, 'submitter': '%s-%d' % (tag, i), 'ref': rf, 'first': ff})
    return reps


def f1_alias_and_deferred():
    res = {}
    reps = bumped('OV-Ip-pkc-skc', 'ref', 100, 'arm64', 'alias')
    o = X1.intake(F10_REF, F10_FIRST, reps)
    pair = [o['ref']['OV-Ip-pkc'], o['ref']['OV-Ip-pkc-skc']]
    check('f1_x1_splits_merged_alias_prices', pair[0] != pair[1], pair)
    check('f1_split_is_silent_no_escalation', not o['escalated_ref'] and not o['escalated_first'])
    res['x1_alias_pair_ref_after_one_epoch'] = pair
    h = x1hp_intake(F10_REF, F10_FIRST, reps)
    check('f1_x1hp_alias_tracks_parent', h['ref']['OV-Ip-pkc-skc'] == h['ref']['OV-Ip-pkc'] == F10_REF['OV-Ip-pkc'], [h['ref']['OV-Ip-pkc'], h['ref']['OV-Ip-pkc-skc']])
    reps2 = bumped(SHAKE, 'first', 50, 'x86_64', 'defer')
    o2 = X1.intake(F10_REF, F10_FIRST, reps2)
    check('f1b_x1_moves_deferred_shake_row', o2['first'][SHAKE] > F10_FIRST[SHAKE], [F10_FIRST[SHAKE], o2['first'][SHAKE]])
    res['x1_deferred_shake_first_after_one_epoch'] = [F10_FIRST[SHAKE], o2['first'][SHAKE]]
    h2 = x1hp_intake(F10_REF, F10_FIRST, reps2)
    check('f1b_x1hp_freezes_deferred_row', h2['first'][SHAKE] == F10_FIRST[SHAKE] and h2['ref'][SHAKE] == F10_REF[SHAKE])
    hon = []
    for i, v in enumerate((1145, 1146, 1150)):
        rf = dict(F10_REF)
        rf['MAYO-2'] = v
        hon.append({'cpu_class': 'arm64', 'submitter': 'h%d' % i, 'ref': rf, 'first': dict(F10_FIRST)})
    h3 = x1hp_intake(F10_REF, F10_FIRST, hon)
    check('f1c_x1hp_admits_honest_quorum_raise', h3['ref']['MAYO-2'] == 1146 and not h3['escalated_lifetime'], h3['ref']['MAYO-2'])
    return res


# ---------------------------------------------------------------- ratchet attacks
def sybils(cls, cur_ref, cur_first, tag):
    reps = []
    for i in range(3):
        ref = {r: cap(cur_ref[r]) for r in ROWS}
        first = {r: cap(cur_first[r]) for r in ROWS}
        ref[ROWS[i]] -= 1
        reps.append({'cpu_class': cls, 'submitter': '%s-%s-%d' % (tag, cls, i), 'ref': ref, 'first': first})
    return reps


def attack(fn, cls, epochs, track_invariants=False):
    ref, first = dict(F10_REF), dict(F10_FIRST)
    std_e = {r: None for r in EXP_ENABLED}
    dead_e = {r: None for r in EXP_ENABLED}
    esc_x1 = esc_life = 0
    viol = []
    for e in range(1, epochs + 1):
        o = fn(ref, first, sybils(cls, ref, first, 'e%d' % e))
        esc_x1 += len(o['escalated_ref']) + len(o['escalated_first'])
        esc_life += len(o.get('escalated_lifetime', []))
        if track_invariants:
            viol += invariants_ok(ref, first, o['ref'], o['first'])
        ref, first = o['ref'], o['first']
        for r in EXP_ENABLED:
            w = max(ref[r], first[r]) + T_MIN_WU
            if std_e[r] is None and w > STD_TX_WU:
                std_e[r] = e
            if dead_e[r] is None and w > BLOCK_WU:
                dead_e[r] = e
    return {'final_ref': ref, 'final_first': first, 'std_epoch': std_e, 'dead_epoch': dead_e,
            'esc_x1': esc_x1, 'esc_life': esc_life, 'violations': viol[:10], 'n_violations': len(viol)}


def f2_x1h_relay_gap():
    res = {}
    try:
        rt14 = load('rtq3d14_under_review', RT14_PATH)
        rt14.X1 = X1
        ah = rt14.attack(rt14.x1h_intake, ('riscv64',), 30)
        v = ah['final_first']['OV-Ip']
    except Exception as ex:
        check('f2_rt14_x1h_loaded', False, repr(ex))
        return res
    check('f2_rt14_x1h_loaded', True)
    check('f2_x1h_ovip_first_saturates_at_401802', v == cap(F10_FIRST['OV-Ip']) == 401802, v)
    check('f2_x1h_minimal_ovip_first_spend_over_relay_limit', v + T_MIN_WU > STD_TX_WU, v + T_MIN_WU)
    res['x1h_ovip_first_final'] = v
    res['x1h_ovip_min_tx_wu'] = v + T_MIN_WU
    return res


def fuzz(trials=150, epochs=25):
    rng = random.Random(2393)
    pool = list(ALLOWED) + ['zz-a', 'zz-b']
    viol = 0
    x1_alias_split = x1_relay_break = esc_trials = 0
    for t in range(trials):
        hr, hf = dict(F10_REF), dict(F10_FIRST)
        xr, xf = dict(F10_REF), dict(F10_FIRST)
        split = relay = esc = False
        for e in range(epochs):
            plan = []
            for c in rng.sample(pool, rng.randint(1, 3)):
                for k in range(rng.randint(0, 4)):
                    plan.append(('h', c, k, {r: rng.uniform(0.95, 1.08) for r in ROWS}, {r: rng.uniform(0.95, 1.08) for r in ROWS}))
                for k in range(rng.randint(0, 4)):
                    plan.append(('s', c, k, {r: rng.uniform(1.0, 3.0) for r in ROWS}, {r: rng.uniform(1.0, 3.0) for r in ROWS}))

            def inst(cr, cf):
                reps = []
                for kind, c, k, mr, mf in plan:
                    br = F10_REF if kind == 'h' else cr
                    bf = F10_FIRST if kind == 'h' else cf
                    reps.append({'cpu_class': c, 'submitter': '%s-%s-%d-%d' % (kind, c, k, e),
                                 'ref': {r: max(1, int(br[r] * mr[r])) for r in ROWS},
                                 'first': {r: max(1, int(bf[r] * mf[r])) for r in ROWS}})
                return reps
            oh = x1hp_intake(hr, hf, inst(hr, hf))
            ox = X1.intake(xr, xf, inst(xr, xf))
            viol += len(invariants_ok(hr, hf, oh['ref'], oh['first']))
            esc = esc or bool(oh['escalated_lifetime'])
            hr, hf, xr, xf = oh['ref'], oh['first'], ox['ref'], ox['first']
            if any(xr[a] != xr[p] or xf[a] != xf[p] for a, p in EXP_ALIAS.items()):
                split = True
            if any(max(xr[r], xf[r]) + T_MIN_WU > STD_TX_WU for r in EXP_ENABLED):
                relay = True
        x1_alias_split += split
        x1_relay_break += relay
        esc_trials += esc
    check('fuzz_x1hp_all_invariants_hold', viol == 0, viol)
    check('fuzz_x1_alias_split_observed', x1_alias_split > 0, x1_alias_split)
    check('fuzz_x1_enabled_row_over_relay_observed', x1_relay_break > 0, x1_relay_break)
    check('fuzz_x1hp_lifetime_escalation_exercised', esc_trials > 0, esc_trials)
    return {'trials': trials, 'epochs': epochs, 'x1hp_invariant_violations': viol,
            'x1_trials_alias_split': x1_alias_split, 'x1_trials_enabled_row_over_relay': x1_relay_break,
            'x1hp_trials_with_lifetime_escalation': esc_trials}


def z3_lemmas():
    out = {}
    b = z3.Int('b')
    cb = (5 * b + 3) / 4
    lb = z3.If(cb < S_CAP, cb, S_CAP)
    s = z3.Solver()
    s.add(b >= 1, lb + T_MIN_WU > STD_TX_WU)
    out['x1hp_ceiling_plus_tmin_over_relay'] = str(s.check())
    s = z3.Solver()
    s.add(b == F10_FIRST['OV-Ip'], cb + T_MIN_WU > STD_TX_WU)
    out['x1h_ovip_ceiling_plus_tmin_over_relay'] = str(s.check())
    s = z3.Solver()
    s.add(b >= 1, b <= B_STAR, cb > S_CAP)
    out['b_le_bstar_and_cap_over_s'] = str(s.check())
    s = z3.Solver()
    s.add(b == B_STAR + 1, cb > S_CAP)
    out['ctrl_bstar_plus_1_cap_over_s'] = str(s.check())
    r, f = z3.Ints('r f')
    cr = (5 * r + 3) / 4
    cf = (5 * f + 3) / 4
    lr = z3.If(cr < S_CAP, cr, S_CAP)
    lf = z3.If(cf < S_CAP, cf, S_CAP)
    s = z3.Solver()
    s.add(r >= 1, f >= r, lf < lr)
    out['first_ceiling_below_ref_ceiling'] = str(s.check())
    check('z3_x1hp_ceiling_never_over_relay', out['x1hp_ceiling_plus_tmin_over_relay'] == 'unsat')
    check('z3_x1h_ovip_ceiling_over_relay', out['x1h_ovip_ceiling_plus_tmin_over_relay'] == 'sat')
    check('z3_clamp_inactive_up_to_bstar', out['b_le_bstar_and_cap_over_s'] == 'unsat')
    check('z3_ctrl_clamp_active_at_bstar_plus_1', out['ctrl_bstar_plus_1_cap_over_s'] == 'sat')
    check('z3_first_ceiling_ge_ref_ceiling', out['first_ceiling_below_ref_ceiling'] == 'unsat')
    out['version'] = z3.get_version_string()
    return out


def main():
    global X1
    report = {'gate': 'RT-Q3D.15', 'targets': 'SIT-BIP-0002 R6.5-A1 (T2390), R6.5-X1 (T2377) intake() unmodified, RT-Q3D.14 X1-H (T2392); base F10 sha16 %s' % F10_SHA16,
              'constants': {'T_MIN_WU': T_MIN_WU, 'S_CAP_WU': S_CAP, 'B_STAR_WU': B_STAR, 'STD_TX_WU': STD_TX_WU, 'BLOCK_WU': BLOCK_WU}}
    try:
        X1 = load('x1_intake_under_test', X1_PATH)
        ok = check('x1_module_loaded', hasattr(X1, 'intake') and hasattr(X1, 'cap_of'))
    except Exception as ex:
        ok = check('x1_module_loaded', False, repr(ex))
    if ok:
        check('constants_t_min_s_cap_b_star', T_MIN_WU == 449 and S_CAP == 399551 and B_STAR == 319640 and cap(B_STAR) <= S_CAP < cap(B_STAR + 1) and all(X1.cap_of(v) == cap(v) for v in (1, 1041, 319640, 321441)))
        j, noise = run_a1()
        f0 = recompute_dominance(j.get('sizes') if j else None)
        report['f0'] = {'a1_token': j.get('token') if j else None,
                        'a1_enabled': j.get('enabled_verifiers') if j else None,
                        'a1_alias_of': j.get('alias_of') if j else None,
                        'a1_deferred': j.get('deferred_ids') if j else None,
                        'a1_stdout_prefix_bytes_before_json': noise,
                        'independent': f0,
                        'level_note': 'QRUOV-*L3 grouped at NIST level 3 (A1 GROUP tags them 1); within-family dominance is unchanged because all QRUOV rows share one level either way'}
        report['f1'] = f1_alias_and_deferred()
        report['f2'] = f2_x1h_relay_gap()
        ax = attack(X1.intake, FAKE, 60)
        all_dead = all(v is not None for v in ax['dead_epoch'].values())
        check('x1_ovip_first_over_relay_in_epoch_1', ax['std_epoch']['OV-Ip'] == 1, ax['std_epoch']['OV-Ip'])
        check('x1_every_enabled_row_dead_within_60_epochs', all_dead, ax['dead_epoch'])
        check('x1_attack_zero_escalations', ax['esc_x1'] == 0, ax['esc_x1'])
        report['x1_attack_enabled_rows'] = {'std_epoch': ax['std_epoch'], 'dead_epoch': ax['dead_epoch'],
                                            'earliest_dead_epoch': min(ax['dead_epoch'].values()) if all_dead else None,
                                            'escalations': ax['esc_x1']}
        ah = attack(x1hp_intake, 'riscv64', 60, track_invariants=True)
        sat = all(ah['final_ref'][r] == lim('ref', r) and ah['final_first'][r] == lim('first', r) for r in EXP_ENABLED)
        check('x1hp_attack_saturates_at_clamped_ceiling', sat and ah['final_first']['OV-Ip'] == S_CAP, ah['final_first']['OV-Ip'])
        check('x1hp_attack_invariants_hold', ah['n_violations'] == 0, ah['violations'])
        check('x1hp_no_enabled_row_over_relay', all(v is None for v in ah['std_epoch'].values()), ah['std_epoch'])
        check('x1hp_ceiling_hits_escalated_every_epoch', ah['esc_life'] == 60 * 2 * len(EXP_ENABLED), ah['esc_life'])
        ahf = attack(x1hp_intake, FAKE, 10)
        check('x1hp_fake_class_attack_no_change', ahf['final_ref'] == F10_REF and ahf['final_first'] == F10_FIRST)
        ceil_first = {r: lim('first', r) for r in EXP_ENABLED}
        ceil_ref = {r: lim('ref', r) for r in EXP_ENABLED}
        report['x1hp'] = {
            'rule': 'cpu_class in {arm64, apple_m, riscv64, x86_64}; intake keyed by A1 verifier id; aliases take parent price; deferred ids accept no reports; row <= min(ceil(1.25*F10), 400000 - T_MIN) for life; reaching it escalates; beyond needs a new frozen table by soft fork',
            'ceilings_first': ceil_first, 'ceilings_ref': ceil_ref,
            'ovip_first_headroom': round((ceil_first['OV-Ip'] - F10_FIRST['OV-Ip']) / F10_FIRST['OV-Ip'], 3),
            'ovip_first_spends_per_block': {'f10': BLOCK_WU // F10_FIRST['OV-Ip'], 'x1hp_worst': BLOCK_WU // ceil_first['OV-Ip']},
            'lifetime_escalations_in_60_epoch_attack': ah['esc_life']}
        report['z3'] = z3_lemmas()
        report['fuzz'] = fuzz()
    failures = [c['name'] for c in CHECKS if not c['ok']]
    token = 'RTQ3D15_A1_ACCEPTED_X1_ALIAS_SPLIT_X1H_RELAY_GAP_X1HP_BOUNDED' if not failures else 'RTQ3D15_FAIL'
    report.update({
        'veto_effect': 'A1 7-verifier set accepted (independent recompute). Veto stands on: (1) X1 sybil ratchet plus alias split and deferred-row drift until Architect adopts X1-H prime (supersedes X1-H, whose OV-Ip ceiling breaks relay); (2) cross-CPU timing reports (T-412, T-R65-F9-XCPU), now needed only for the 7 enabled rows.',
        'scope': 'Deterministic; no timing. Runs unmodified A1, X1 intake() and RT-Q3D.14 x1h_intake(). T_MIN is a stated lower bound on non-charged weight of a 1-in-1-out tapleaf spend; a larger real overhead only tightens the clamp. Charge model per R6.5 floor debit (max(wire, floor)). 0 consensus bytes.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS),
        'failures': failures, 'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, sort_keys=False, default=str))
    print('%s: RT-Q3D.15 | %s | S_CAP=%d T_MIN=%d B_STAR=%d | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, S_CAP, T_MIN_WU, B_STAR, report['checks_passed'], report['checks_total']))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()

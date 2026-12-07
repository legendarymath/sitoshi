#!/usr/bin/env python3
'''RT-Q3D.22 (Red-Team): credit SIT-BIP-0002 R6.5-Z4, then attack the remaining veto-lift item (report provenance).

Part 1 (credit). Z4 (T2438) claims to adopt RT-Q3D.21 Z2D-F with no changes. This gate checks that claim
independently: constants, lifetime ceilings, the RT-Q3D.21 record sha16, and an independent
fuzz (new seed 2439) comparing Z4.score_epoch with the raw Z2D-F z2_gate. It also replays Z4's own token and
freeze. Red-Team pre-committed that RT-Q3D.21 was its last shape-based cap objection; nothing here is one.

Part 2 (attack). Z4 says: lift the cross-CPU veto when veto_clears is true. A Z3.2 report contains only
{cpu_class, submitter, ref, first}; submitter is free text and K1 exposes --cpu-class. So:
  A1 one x86 host relabels its own K1 ratios as arm64 / apple_m / riscv64 under 3 made-up submitters per
     class. Z4 accepts every report and clears the veto with tables still at F10, while a real
     riscv64 at 1.4x would raise a price or hold the veto.
  A2 K1's built-in gate is bound to Z3's 395,453 WU cap, so it shows reporters a verdict that differs from Z4
     for stored OV-Ip first values 474,011..474,543.

Counter-rule P1 (provenance-bound intake; Red-Team veto-lift policy, 0 consensus bytes, no price change):
  P1.1 every report carries a receipt; the report must pass Z4.validate.
  P1.2 receipt.k1_sha256 must equal the sha256 of the K1 source being scored.
  P1.3 ref/first must recompute exactly as K1.to_report(cpu_class, submitter, receipt.ratios).
  P1.4 attestation.agent == submitter; attestation.arch (V2 sandbox arch) must map to cpu_class.
  P1.5 attestation.peer_agent must differ from agent and peer_arch must map to the same cpu_class.
  P1.6 an agent identity counts in at most one (cpu_class) per epoch, once.
  P1.7 Red-Team lifts the veto only if Z4.score_epoch on P1-admitted reports clears.
Limits (stated, not hidden): P1 binds reports to V2 sandbox identities and an independent same-arch peer
re-run. It does not remotely attest silicon. A ring that controls several federation identities and both
real hardware and peers is outside P1. Deterministic; no timing.
'''
import copy, hashlib, importlib.util, json, random, subprocess, sys, time, traceback
from fractions import Fraction as Fr
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
Z4_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_z4_z2df_fee_envelope_freeze.py'
K1_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_k1_cross_cpu_reporter_kit.py'
Z4_TOKEN = 'Z4_Z2DF_FEE_ENVELOPE_R65_FROZEN'
Z4_FREEZE = '535d800c00b75bd4'
RT21_REC = '4ee9c6a804dec2e1'
CAP_F = 395009
S_D = 395453
WIN_LO, WIN_HI = 474011, 474543
FIELDS4 = ('cpu_class', 'submitter', 'ref', 'first')
ARCH_MAP = {'linux-aarch64': 'arm64', 'linux-arm64': 'arm64', 'darwin-arm64': 'apple_m',
            'linux-riscv64': 'riscv64', 'linux-x86_64': 'x86_64'}
ARCH_OF = {'arm64': 'linux-aarch64', 'apple_m': 'darwin-arm64', 'riscv64': 'linux-riscv64', 'x86_64': 'linux-x86_64'}
CHECKS = []
Z4 = K1 = None
K1_SHA = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def setup():
    global Z4, K1, K1_SHA
    Z4 = load(Z4_PATH, 'z4_rt22')
    ok = Z4.setup()
    K1 = load(K1_PATH, 'k1_rt22')
    K1_SHA = hashlib.sha256(K1_PATH.read_bytes()).hexdigest()
    return bool(ok) and hasattr(K1, 'to_report') and hasattr(K1, 'load_gate')


def bare(r):
    return {k: copy.deepcopy(r[k]) for k in FIELDS4}


def f10_tables():
    return dict(Z4.G.F10_REF), dict(Z4.G.F10_FIRST)


def ratios_at(m):
    out = {}
    for row in K1.ENABLED:
        ph = K1.phi(row)
        rd = Fr(K1.F10_REF[row]) / (K1.FA_W * ph) * m
        rs = Fr(K1.F10_FIRST[row]) / (K1.FA_W * ph) * m
        out[row] = (rd, rs)
    return out


def make_item(cls, agent, m, arch=None, peer=None, peer_arch=None, k1sha=None):
    rat = ratios_at(m)
    rep = K1.to_report(cls, agent, rat)
    rec = {'k1_sha256': k1sha or K1_SHA,
           'ratios': {r: [str(a), str(b)] for r, (a, b) in rat.items()},
           'attestation': {'agent': agent, 'arch': arch or ARCH_OF[cls],
                           'peer_agent': peer if peer is not None else agent + '-peer',
                           'peer_arch': peer_arch or arch or ARCH_OF[cls]}}
    rep['receipt'] = rec
    return rep


def p1_admit(items):
    admitted, rej, seen = [], [], {}
    for i, it in enumerate(items):
        rep = bare(it)
        if Z4.validate(rep) is not None:
            rej.append((i, 'schema'))
            continue
        rc = it.get('receipt')
        if not isinstance(rc, dict):
            rej.append((i, 'no_receipt'))
            continue
        if rc.get('k1_sha256') != K1_SHA:
            rej.append((i, 'k1_source_mismatch'))
            continue
        try:
            rat = {r: (Fr(v[0]), Fr(v[1])) for r, v in rc['ratios'].items()}
            want = K1.to_report(rep['cpu_class'], rep['submitter'], rat)
        except Exception:
            rej.append((i, 'recompute_mismatch'))
            continue
        if want['ref'] != rep['ref'] or want['first'] != rep['first']:
            rej.append((i, 'recompute_mismatch'))
            continue
        at = rc.get('attestation') or {}
        if at.get('agent') != rep['submitter']:
            rej.append((i, 'identity_mismatch'))
            continue
        if ARCH_MAP.get(at.get('arch')) != rep['cpu_class']:
            rej.append((i, 'arch_mismatch'))
            continue
        if not at.get('peer_agent') or at.get('peer_agent') == at.get('agent'):
            rej.append((i, 'self_peer'))
            continue
        if ARCH_MAP.get(at.get('peer_arch')) != rep['cpu_class']:
            rej.append((i, 'peer_arch_mismatch'))
            continue
        prev = seen.get(at['agent'])
        if prev is not None:
            rej.append((i, 'multi_class_identity' if prev != rep['cpu_class'] else 'duplicate_identity'))
            continue
        seen[at['agent']] = rep['cpu_class']
        admitted.append(rep)
    return admitted, rej


def credit():
    out = {}
    rr = Z4.RT21.record()
    check('z4_cap_and_constants_equal_rt21_z2df', Z4.CAP_F == CAP_F == Z4.RT21.CAP_E and Z4.S_D == S_D
          and Z4.WIN_LO == WIN_LO and Z4.WIN_HI == WIN_HI, [Z4.CAP_F, Z4.RT21.CAP_E])
    check('z4_ceilings_equal_rt21_xe', Z4.XF.L_REF == Z4.RT21.XE.L_REF and Z4.XF.L_FIRST == Z4.RT21.XE.L_FIRST)
    check('rt21_record_sha16_unchanged', rr['z2df_record_sha16'] == RT21_REC, rr['z2df_record_sha16'])
    rng = random.Random(2439)
    EN, ALLOWED, REQUIRED, FIELDS = list(Z4.G.ENABLED), tuple(Z4.G.ALLOWED), tuple(Z4.G.REQUIRED), Z4.G.FIELDS
    st = {'trials': 120, 'epochs': 6, 'mismatch': 0, 'samples': [], 'rejected_honest': 0, 'clears': 0}

    def key(z):
        return (z['ref'], z['first'], z['mem'], z['veto_clears'])
    for t in range(st['trials']):
        truth = {k: {(f, r): rng.uniform(0.85, 1.45) for f in FIELDS for r in EN} for k in ALLOWED}
        sf, se = Z4.G.init_state(), Z4.G.init_state()
        for ep in range(st['epochs']):
            tag = 'rt22t%de%d' % (t, ep)
            reps = []
            for k in REQUIRED:
                if rng.random() < 0.85:
                    reps += Z4.RT16.honest(rng, k, truth[k], rng.randint(3, 4), tag)
            if rng.random() < 0.5:
                reps += Z4.RT16.honest(rng, 'x86_64', truth['x86_64'], rng.randint(3, 4), tag)
            f, rej = Z4.score_epoch(Z4.roundtrip(sf), reps)
            st['rejected_honest'] += len(rej)
            ridx = {i for i, _ in rej}
            good = [r for i, r in enumerate(reps) if i not in ridx]
            e = Z4.RT21.GE.z2_gate(copy.deepcopy(se), good)
            if key(f) != key(e):
                st['mismatch'] += 1
                if len(st['samples']) < 3:
                    st['samples'].append([t, ep])
            st['clears'] += int(f['veto_clears'])
            sf, se = Z4.snap(f), Z4.snap(e)
    check('fuzz_z4_equals_raw_z2df_gate_720_epochs', st['mismatch'] == 0, st['samples'])
    check('fuzz_live_and_honest_reports_accepted', st['clears'] > 0 and st['rejected_honest'] == 0, [st['clears'], st['rejected_honest']])
    out['fuzz'] = st
    out['rt21_record_sha16'] = rr['z2df_record_sha16']
    return out


def attack_relabel():
    out = {}
    q = max(3, int(Z4.G.QUORUM))
    REQ = list(Z4.G.REQUIRED)
    forged = []
    for ci, cls in enumerate(REQ):
        for j in range(q):
            m = Fr(97 - j, 100)
            forged.append(make_item(cls, 'x86box-as-%s-%d' % (cls, j), m, arch='linux-x86_64', peer='x86box-as-%s-%d' % (cls, j), peer_arch='linux-x86_64'))
    fb = [bare(r) for r in forged]
    z, rej = Z4.score_epoch(Z4.G.init_state(), fb)
    fr, ff = f10_tables()
    out['forged'] = {'reports': len(fb), 'classes': REQ, 'rejected': len(rej), 'veto_clears': z['veto_clears'],
                     'tables_at_f10': z['ref'] == fr and z['first'] == ff}
    check('a1_x86_relabel_accepted_by_z4_validate', all(Z4.validate(r) is None for r in fb) and rej == [], rej)
    check('a1_x86_relabel_clears_veto_at_f10', z['veto_clears'] and z['ref'] == fr and z['first'] == ff)
    true_set = [r for r in fb if r['cpu_class'] != 'riscv64']
    if 'riscv64' in REQ:
        for j in range(q):
            true_set.append(bare(make_item('riscv64', 'real-riscv-%d' % j, Fr(140 + j, 100))))
    zt, rt = Z4.score_epoch(Z4.G.init_state(), true_set)
    differs = (not zt['veto_clears']) or zt['ref'] != fr or zt['first'] != ff
    out['true_riscv64_1_4x'] = {'veto_clears': zt['veto_clears'], 'raised': {f + '/' + r: [b[r], zt[f][r]] for f, b in (('ref', fr), ('first', ff)) for r in b if zt[f][r] != b[r]}}
    check('a1_ctrl_true_slow_riscv64_raises_or_holds', 'riscv64' in REQ and differs and rt == [], out['true_riscv64_1_4x'])
    return out, forged


def attack_k1_stale_gate():
    out = {}
    src = K1_PATH.read_text(encoding='utf-8')
    check('a2_k1_binds_z3_freeze_and_395453', K1.Z3_FREEZE_SHA16 == '775a4bf35c3daacf' and '395453' in src and '395009' not in src)
    KZ, KG, KXD = K1.load_gate()
    check('a2_k1_gate_ovip_first_ceiling_is_stale', KXD.L_FIRST['OV-Ip'] == S_D and Z4.XF.L_FIRST['OV-Ip'] == CAP_F, [KXD.L_FIRST['OV-Ip'], Z4.XF.L_FIRST['OV-Ip']])
    res = {}
    for tag, w in (('lo', WIN_LO), ('mid', 474200), ('hi', WIN_HI), ('ctrl_below', WIN_LO - 1)):
        reps = Z4.A2.baseline(skip=('riscv64',)) + Z4.A2.trio('riscv64', first_vals={'OV-Ip': (470000, w, 490000)})
        kz, _ = KZ.score_epoch(KG.init_state(), copy.deepcopy(reps))
        zz, _ = Z4.score_epoch(Z4.G.init_state(), copy.deepcopy(reps))
        res[tag] = {'adm': w, 'k1_clears': kz['veto_clears'], 'z4_clears': zz['veto_clears']}
    check('a2_k1_shows_clear_where_z4_holds', all(res[k]['k1_clears'] and not res[k]['z4_clears'] for k in ('lo', 'mid', 'hi')), res)
    check('a2_ctrl_agree_below_window', res['ctrl_below']['k1_clears'] and res['ctrl_below']['z4_clears'], res['ctrl_below'])
    out['window'] = res
    return out


def p1_tests(forged):
    out = {}
    q = max(3, int(Z4.G.QUORUM))
    REQ = list(Z4.G.REQUIRED)
    a, rej = p1_admit(forged)
    out['t1_x86_relabel'] = {'admitted': len(a), 'codes': sorted({c for _, c in rej})}
    check('p1_t1_x86_relabel_rejected_arch', len(a) == 0 and all(c == 'arch_mismatch' for _, c in rej) and len(rej) == len(forged), out['t1_x86_relabel'])
    z0, _ = Z4.score_epoch(Z4.G.init_state(), a)
    check('p1_t1_veto_held_after_intake', not z0['veto_clears'])
    lied = [make_item(c, 'liar-%s-%d' % (c, j), Fr(97 - j, 100), peer='liar-%s-%d' % (c, j)) for c in REQ for j in range(q)]
    a, rej = p1_admit(lied)
    check('p1_t2_spoofed_arch_self_peer_rejected', len(a) == 0 and all(c == 'self_peer' for _, c in rej), sorted({c for _, c in rej}))
    a, rej = p1_admit(Z4.A2.baseline())
    check('p1_t3_handtyped_baseline_rejected_no_receipt', len(a) == 0 and rej and all(c == 'no_receipt' for _, c in rej), sorted({c for _, c in rej}))
    good = [make_item(c, 'v2-%s-%d' % (c, j), Fr(97 - j, 100), peer='v2-%s-peer-%d' % (c, j)) for c in REQ for j in range(q)]
    tam = copy.deepcopy(good[0])
    tam['first']['OV-Ip'] = tam['first']['OV-Ip'] - 1
    a, rej = p1_admit([tam])
    check('p1_t4_tampered_value_rejected_recompute', not a and rej == [(0, 'recompute_mismatch')], rej)
    if len(REQ) >= 2:
        dup = copy.deepcopy(good[0])
        other = REQ[1]
        dup2 = make_item(other, good[0]['submitter'], Fr(93, 100), peer='p-x')
        a, rej = p1_admit([dup, dup2])
        check('p1_t5_one_identity_one_class', len(a) == 1 and rej == [(1, 'multi_class_identity')], rej)
    stale = make_item(REQ[0], 'v2-stale', Fr(97, 100), peer='v2-stale-peer', k1sha='0' * 64)
    a, rej = p1_admit([stale])
    check('p1_t6_stale_k1_source_rejected', not a and rej == [(0, 'k1_source_mismatch')], rej)
    a, rej = p1_admit(good)
    za, ra = Z4.score_epoch(Z4.G.init_state(), a)
    zb, rb = Z4.score_epoch(Z4.G.init_state(), [bare(r) for r in good])
    check('p1_t7_attested_set_admitted_and_clears', len(a) == len(good) and not rej and za['veto_clears'] and ra == [], [len(a), rej])
    check('p1_scoring_identical_to_z4_on_admitted', (za['ref'], za['first'], za['mem'], za['veto_clears']) == (zb['ref'], zb['first'], zb['mem'], zb['veto_clears']))
    out['attested'] = {'admitted': len(a), 'veto_clears': za['veto_clears']}
    return out


def z3_lemmas():
    out = {}
    F, v, m = z3.Ints('F v m')
    s = z3.Solver()
    s.add(F >= 1, F <= 4000000, m >= 1, m <= 100, 100 * v >= F * m, 100 * (v - 1) < F * m, v > F)
    out['scaled_value_exceeds_f10'] = str(s.check())
    a = z3.Int('a')
    s2 = z3.Solver()
    s2.add(5 * a > 6 * CAP_F, 5 * a <= 6 * S_D)
    out['k1_z4_disagreement_window_nonempty'] = str(s2.check())
    s3 = z3.Solver()
    s3.add(5 * a > 6 * CAP_F, 5 * a <= 6 * S_D, z3.Or(a < WIN_LO, a > WIN_HI))
    out['window_outside_474011_474543'] = str(s3.check())
    check('z3_forger_scale_le_1_never_exceeds_f10', out['scaled_value_exceeds_f10'] == 'unsat')
    check('z3_k1_z4_window_exact', out['k1_z4_disagreement_window_nonempty'] == 'sat' and out['window_outside_474011_474543'] == 'unsat')
    out['version'] = z3.get_version_string()
    return out


def replay():
    p = subprocess.run([sys.executable, str(Z4_PATH)], capture_output=True, text=True, timeout=1800, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = lines[-1] if lines else None
    check('z4_replay_exit_0', p.returncode == 0, p.returncode if p.returncode == 0 else p.stderr[-300:])
    check('z4_replay_token_and_freeze', last is not None and last.startswith('PASS: ') and Z4_TOKEN in last and ('freeze_sha16=' + Z4_FREEZE) in last, last)
    return {'returncode': p.returncode, 'status_line': last}


def main():
    rep = {'gate': 'RT-Q3D.22', 'target': 'SIT-BIP-0002 R6.5-Z4 (T2438) + K1 reporter kit (T2434)',
           'constants': {'CAP_F': CAP_F, 'S_D': S_D, 'WIN': [WIN_LO, WIN_HI], 'RT21_REC': RT21_REC, 'Z4_FREEZE': Z4_FREEZE}}
    try:
        ok = check('modules_loaded', setup())
    except Exception:
        ok = check('modules_loaded', False, traceback.format_exc()[-600:])
    if ok:
        try:
            rep['k1_sha256'] = K1_SHA
            rep['credit_z4'] = credit()
            a1, forged = attack_relabel()
            rep['a1_relabel_forgery'] = a1
            rep['a2_k1_stale_gate'] = attack_k1_stale_gate()
            rep['p1_intake'] = p1_tests(forged)
            rep['z3'] = z3_lemmas()
            rep['z4_replay'] = replay()
        except Exception:
            check('run_completed', False, traceback.format_exc()[-800:])
    fails = [c for c in CHECKS if not c['ok']]
    token = 'RTQ3D22_Z4_CREDITED_RELABEL_FORGERY_P1_INTAKE' if not fails else 'RTQ3D22_FAIL'
    rep.update({
        'p1_rule': 'Red-Team lifts the R6.5 cross-CPU veto only when Z4.score_epoch clears on reports admitted by P1.1-P1.6: Z4-valid; receipt k1_sha256 = sha256(K1 source); ref/first recompute exactly via K1.to_report from receipt ratios; attestation.agent = submitter; V2 sandbox arch maps to cpu_class; distinct peer agent re-ran on the same arch; one class per agent identity per epoch.',
        'veto_effect': 'Veto stands. Z4 credited as RT-Q3D.21 Z2D-F verbatim (no further shape-based cap objection). Blockers: (1) no real arm64/apple_m/riscv64 reports; (2) unauthenticated Z3.2 reports let one x86 host clear the veto by relabeling; Red-Team will only score P1-admitted reports; (3) K1 must rebind its gate to Z4 (cap 395,009) so reporters see Z4 verdicts.',
        'scope': 'Deterministic; no timing. Loads Z4 (setup only), RT-Q3D.21 GE/record/XE via Z4, RT-Q3D.16 honest, A2 baseline/trio, K1 to_report/phi/load_gate unmodified. P1 is veto-lift intake policy: 0 consensus bytes, no F10 price or cap changed.',
        'checks_passed': len(CHECKS) - len(fails), 'checks_total': len(CHECKS),
        'failures': [{'name': c['name'], 'detail': str(c['detail'])[:400]} for c in fails],
        'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    f = rep.get('credit_z4', {}).get('fuzz', {})
    a1 = rep.get('a1_relabel_forgery', {}).get('forged', {})
    print('%s: RT-Q3D.22 | %s | z4_vs_z2df mismatches=%s/%s | x86_relabel_clears=%s | p1_admits_forged=0 | %d/%d checks' % (
        'PASS' if not fails else 'FAIL', token, f.get('mismatch'), f.get('trials', 0) * f.get('epochs', 0), a1.get('veto_clears'),
        rep['checks_passed'], rep['checks_total']))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

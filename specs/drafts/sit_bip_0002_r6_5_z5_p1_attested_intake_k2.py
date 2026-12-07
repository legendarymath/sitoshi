#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Z5 + K2: provenance-bound veto intake, and a reporter kit whose output can pass it.

RT-Q3D.22 (T2443) credited Z4 and left three blockers: (1) no real arm64/apple_m/riscv64 reports,
(2) unauthenticated Z3.2 reports let one x86 host clear the veto by relabeling, (3) K1's built-in gate
still uses Z3's 395,453 WU cap. Red-Team proposed intake rule P1. Z5 adopts P1 and closes two gaps
found while implementing it:
  G1 P1 reads attestation {agent, arch, peer_agent, peer_arch} from the receipt, which the reporter writes.
     A forger who types arch=linux-riscv64 and an invented peer name passes P1.1-P1.6 and clears the veto.
  G2 P1.3 needs exact ratios, but K1 prints them rounded to 4 decimals and writes only the bare report to
     --out. Honest K1 output fails P1.3 whenever rounding moves a ceil(), so honest reporters could not
     lift the veto.
Rules (veto-lift intake policy; 0 consensus bytes; no F10 price or cap changed; Z4 freeze untouched):
  Z5.1 A submission is a Z3.2 report plus receipt {k1_sha256, ratios}; ratios are exact rationals
       (n/d strings). Any attestation the reporter writes is ignored.
  Z5.2 Provenance comes only from the V2 federation record keyed by the upload digest
       sha256(canonical {cpu_class, submitter, ref, first, receipt.k1_sha256, receipt.ratios}). The record
       must be BENCHMARK_OK; agent = submitter; arch maps to cpu_class; peer_ok with a peer agent distinct
       from agent whose arch maps to the same class.
  Z5.3 P1.2 (K1 source hash), P1.3 (exact recompute via K1.to_report) and P1.6 (one class per agent)
       verbatim; admitted reports go to Z4.score_epoch unchanged. Z5 = RT-Q3D.22 p1_admit run on the
       federation-joined record.
  Z5.4 K2 (this file, --report) measures with K1's own code, refuses class overrides, emits exact
       ratios and shows Z4 (395,009 WU) verdicts. K1 stays byte-identical, so the P1.2 hash and the
       RT-Q3D.22 replay are unchanged.
Limits: Z5 trusts the V2 sandbox arch field and its peer re-run flag. It does not attest silicon.
Self-test: deterministic checks plus one live K2 measurement on this host (skip with --no-live).
Reporters: python3 <this file> --report --submitter <V2 agent id> --out k2_report.json
'''
import argparse, copy, hashlib, importlib.util, json, os, random, secrets, sys, tempfile, time, traceback, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RT22_PATH = ROOT / 'implementation' / 'redteam' / 'rt_q3d22_z4_relabel_forgery_provenance_gate.py'
Z4_FREEZE = '535d800c00b75bd4'
CAP_F, S_D = 395009, 395453
WIN_LO, WIN_HI = 474011, 474543
V2_OK = 'BENCHMARK_OK'
CHECKS = []
RT22 = Z4 = K1 = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def setup():
    global RT22, Z4, K1
    RT22 = load(RT22_PATH, 'rt22_for_z5')
    ok = RT22.setup()
    Z4, K1 = RT22.Z4, RT22.K1
    return bool(ok) and hasattr(RT22, 'p1_admit') and hasattr(RT22, 'make_item') and hasattr(K1, 'paired')


def init():
    return Z4.G.init_state()


def key(z):
    return (z['ref'], z['first'], z['mem'], z['veto_clears'])


def at_f10(z):
    return z['ref'] == dict(Z4.G.F10_REF) and z['first'] == dict(Z4.G.F10_FIRST)


def upload_digest(item):
    rc = item.get('receipt') if isinstance(item.get('receipt'), dict) else {}
    body = {k: item.get(k) for k in RT22.FIELDS4}
    body['receipt'] = {'k1_sha256': rc.get('k1_sha256'), 'ratios': rc.get('ratios')}
    return hashlib.sha256(json.dumps(body, sort_keys=True, separators=(',', ':'), default=str).encode()).hexdigest()


def k2_item(cls, sub, ratios):
    rep = K1.to_report(cls, sub, ratios)
    rep['receipt'] = {'k1_sha256': RT22.K1_SHA,
                      'ratios': {r: [str(Fr(a)), str(Fr(b))] for r, (a, b) in ratios.items()}}
    return rep


def v2_record(agent, cls, peer=None, arch=None, peer_arch=None, peer_ok=True, status=V2_OK):
    a = arch or RT22.ARCH_OF[cls]
    return {'status': status, 'agent': agent, 'arch': a, 'peer_ok': peer_ok,
            'peer_agent': peer if peer is not None else agent + '-peer', 'peer_arch': peer_arch or a}


def z5_admit(items, v2):
    admitted, rej, seen = [], [], {}
    for i, it in enumerate(items):
        try:
            rep = RT22.bare(it)
        except Exception:
            rej.append((i, 'schema'))
            continue
        if Z4.validate(rep) is not None:
            rej.append((i, 'schema'))
            continue
        rc = it.get('receipt')
        if not isinstance(rc, dict):
            rej.append((i, 'no_receipt'))
            continue
        if rc.get('k1_sha256') != RT22.K1_SHA:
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
        rec = v2.get(upload_digest(it))
        if not isinstance(rec, dict) or rec.get('status') != V2_OK:
            rej.append((i, 'no_v2_record'))
            continue
        if rec.get('agent') != rep['submitter']:
            rej.append((i, 'identity_mismatch'))
            continue
        if RT22.ARCH_MAP.get(rec.get('arch')) != rep['cpu_class']:
            rej.append((i, 'arch_mismatch'))
            continue
        if rec.get('peer_ok') is not True:
            rej.append((i, 'peer_not_verified'))
            continue
        if not rec.get('peer_agent') or rec.get('peer_agent') == rec.get('agent'):
            rej.append((i, 'self_peer'))
            continue
        if RT22.ARCH_MAP.get(rec.get('peer_arch')) != rep['cpu_class']:
            rej.append((i, 'peer_arch_mismatch'))
            continue
        prev = seen.get(rec['agent'])
        if prev is not None:
            rej.append((i, 'multi_class_identity' if prev != rep['cpu_class'] else 'duplicate_identity'))
            continue
        seen[rec['agent']] = rep['cpu_class']
        admitted.append(rep)
    return admitted, rej


def join(item, rec):
    it = copy.deepcopy(item)
    if isinstance(it.get('receipt'), dict) and isinstance(rec, dict):
        it['receipt']['attestation'] = {k: rec.get(k) for k in ('agent', 'arch', 'peer_agent', 'peer_arch')}
    return it


def fuzz(epochs=500, seed=2448):
    rng = random.Random(seed)
    ALL = list(Z4.G.ALLOWED)
    st = {'epochs': epochs, 'items': 0, 'mismatch': 0, 'admitted': 0, 'codes': {}, 'clears': 0,
          'admitted_despite_riscv64_claim': 0, 'samples': []}
    for e in range(epochs):
        items, v2 = [], {}
        for _ in range(rng.randint(3, 14)):
            cls = rng.choice(ALL)
            agent = 'e%d-a%d' % (e, rng.randint(0, 9))
            it = RT22.make_item(cls, agent, Fr(rng.randint(80, 150), 100), arch='linux-riscv64',
                                peer=agent + '-claimed', peer_arch='linux-riscv64')
            rec = v2_record(agent, cls)
            u = rng.random()
            if u < 0.08:
                rec['arch'] = 'linux-x86_64'
            elif u < 0.14:
                rec['peer_agent'] = agent
            elif u < 0.20:
                rec['peer_arch'] = RT22.ARCH_OF[rng.choice(ALL)]
            elif u < 0.25:
                rec['agent'] = agent + '-other'
            elif u < 0.30:
                it['receipt']['k1_sha256'] = '0' * 64
            elif u < 0.35:
                row = rng.choice(sorted(it['first']))
                it['first'][row] += 1
            elif u < 0.39:
                del it['receipt']
            items.append(it)
            if 'receipt' in it:
                v2[upload_digest(it)] = rec
        joined = [join(it, v2.get(upload_digest(it))) for it in items]
        a1, r1 = RT22.p1_admit(joined)
        a2, r2 = z5_admit(items, v2)
        st['items'] += len(items)
        if a1 != a2 or r1 != r2:
            st['mismatch'] += 1
            if len(st['samples']) < 3:
                st['samples'].append([e, r1[:4], r2[:4]])
        st['admitted'] += len(a2)
        st['admitted_despite_riscv64_claim'] += sum(1 for r in a2 if r['cpu_class'] != 'riscv64')
        for _, c in r2:
            st['codes'][c] = st['codes'].get(c, 0) + 1
        if a2:
            z, _ = Z4.score_epoch(init(), a2)
            st['clears'] += int(z['veto_clears'])
    need = ('no_receipt', 'k1_source_mismatch', 'recompute_mismatch', 'identity_mismatch', 'arch_mismatch',
            'self_peer', 'peer_arch_mismatch', 'multi_class_identity')
    check('z5_equals_rt22_p1_on_joined_records', st['mismatch'] == 0, st['samples'])
    check('fuzz_exercises_every_p1_reject_code', all(c in st['codes'] for c in need), st['codes'])
    check('reporter_written_attestation_ignored', st['admitted_despite_riscv64_claim'] > 0, st['admitted_despite_riscv64_claim'])
    return st


def attack_self_attest():
    out = {}
    q = max(3, int(Z4.G.QUORUM))
    REQ = list(Z4.G.REQUIRED)
    forged = [RT22.make_item(c, 'x86box-%s-%d' % (c, j), Fr(97 - j, 100), arch=RT22.ARCH_OF[c],
                             peer='ghost-%s-%d' % (c, j), peer_arch=RT22.ARCH_OF[c]) for c in REQ for j in range(q)]
    ap, rp = RT22.p1_admit(forged)
    zp, _ = Z4.score_epoch(init(), ap)
    out['p1_reference'] = {'forged': len(forged), 'admitted': len(ap), 'veto_clears': zp['veto_clears'], 'at_f10': at_f10(zp)}
    check('g1_p1_admits_self_attested_x86_forgery', len(ap) == len(forged) and not rp and zp['veto_clears'] and at_f10(zp), out['p1_reference'])
    true_v2 = {upload_digest(it): v2_record(it['submitter'], 'x86_64', peer='peer-' + it['submitter']) for it in forged}
    a1, r1 = z5_admit(forged, true_v2)
    check('z5_rejects_forgery_on_v2_arch', not a1 and len(r1) == len(forged) and all(c == 'arch_mismatch' for _, c in r1), r1[:3])
    a2, r2 = z5_admit(forged, {})
    check('z5_rejects_unuploaded_forgery', not a2 and len(r2) == len(forged) and all(c == 'no_v2_record' for _, c in r2), r2[:3])
    z0, _ = Z4.score_epoch(init(), a1)
    check('veto_held_after_z5_intake', not z0['veto_clears'])
    it = forged[0]
    c = it['cpu_class']
    d = upload_digest(it)
    check('z5_rejects_failed_v2_record', z5_admit([it], {d: v2_record(it['submitter'], c, status='FAILED')})[1] == [(0, 'no_v2_record')])
    check('z5_rejects_unverified_peer', z5_admit([it], {d: v2_record(it['submitter'], c, peer_ok=False)})[1] == [(0, 'peer_not_verified')])
    other = RT22.make_item(c, it['submitter'], Fr(90, 100))
    good_rec = {d: v2_record(it['submitter'], c)}
    check('z5_record_bound_to_upload_digest', z5_admit([other], good_rec)[1] == [(0, 'no_v2_record')] and len(z5_admit([it], good_rec)[0]) == 1)
    out['z5'] = {'with_true_v2_arch': sorted({x for _, x in r1}), 'without_upload': sorted({x for _, x in r2}), 'admitted': 0}
    return out


def honest():
    q = max(3, int(Z4.G.QUORUM))
    REQ = list(Z4.G.REQUIRED)
    good = [RT22.make_item(c, 'v2-%s-%d' % (c, j), Fr(97 - j, 100), peer='v2-%s-peer-%d' % (c, j)) for c in REQ for j in range(q)]
    v2 = {upload_digest(it): v2_record(it['submitter'], it['cpu_class'], peer=it['receipt']['attestation']['peer_agent']) for it in good}
    a, rj = z5_admit(good, v2)
    za, _ = Z4.score_epoch(init(), a)
    ap, rp = RT22.p1_admit(good)
    zp, _ = Z4.score_epoch(init(), ap)
    check('honest_attested_set_admitted_and_clears', len(a) == len(good) and not rj and za['veto_clears'], [len(a), rj])
    check('honest_scoring_identical_to_rt22_p1', a == ap and key(za) == key(zp))
    k2 = [k2_item(c, 'k2-%s-%d' % (c, j), RT22.ratios_at(Fr(97 - j, 100))) for c in REQ for j in range(q)]
    v2k = {upload_digest(it): v2_record(it['submitter'], it['cpu_class']) for it in k2}
    ak, rk = z5_admit(k2, v2k)
    zk, _ = Z4.score_epoch(init(), ak)
    check('k2_emitted_set_admitted_same_prices', len(ak) == len(k2) and not rk and zk['veto_clears']
          and zk['ref'] == za['ref'] and zk['first'] == za['first'], [len(ak), rk])
    return {'admitted': len(a), 'veto_clears': za['veto_clears'], 'k2_admitted': len(ak)}


def rounding(n=200, seed=2434):
    rng = random.Random(seed)
    src = RT22.K1_PATH.read_text(encoding='utf-8')
    check('k1_emits_rounded_ratios_and_bare_report', 'round(float(v[0]), 4)' in src and 'json.dumps(reports[0], sort_keys=True)' in src)
    bad_reports = bad_values = 0
    k1_items, k2_items = [], []
    for t in range(n):
        ex = {}
        for row in K1.ENABLED:
            ph = K1.phi(row)
            bd = Fr(K1.F10_REF[row]) / (K1.FA_W * ph)
            bs = Fr(K1.F10_FIRST[row]) / (K1.FA_W * ph)
            ex[row] = (bd * Fr(rng.randint(85000000, 145000000), rng.randint(99000000, 101000000)),
                       bs * Fr(rng.randint(85000000, 145000000), rng.randint(99000000, 101000000)))
        sub = 'arm-%d' % t
        rep = K1.to_report('arm64', sub, ex)
        rnd = {r: (Fr(repr(round(float(a), 4))), Fr(repr(round(float(b), 4)))) for r, (a, b) in ex.items()}
        rr = K1.to_report('arm64', sub, rnd)
        dv = sum(1 for f in ('ref', 'first') for r in rep[f] if rr[f][r] != rep[f][r])
        bad_values += dv
        bad_reports += int(dv > 0)
        k1 = copy.deepcopy(rep)
        k1['receipt'] = {'k1_sha256': RT22.K1_SHA,
                         'ratios': {r: [repr(round(float(a), 4)), repr(round(float(b), 4))] for r, (a, b) in ex.items()},
                         'attestation': {'agent': sub, 'arch': 'linux-aarch64', 'peer_agent': sub + '-p', 'peer_arch': 'linux-aarch64'}}
        k1_items.append(k1)
        k2_items.append(k2_item('arm64', sub, ex))
    a1, r1 = RT22.p1_admit(k1_items)
    v2 = {upload_digest(it): v2_record(it['submitter'], 'arm64') for it in k2_items}
    a2, r2 = z5_admit(k2_items, v2)
    a3, r3 = RT22.p1_admit([join(it, v2[upload_digest(it)]) for it in k2_items])
    out = {'reports': n, 'values_per_report': 2 * len(K1.ENABLED), 'k1_rounded_reports_changed': bad_reports,
           'k1_rounded_values_changed': bad_values, 'p1_rejects_k1_rounded': len(r1),
           'z5_admits_k2_exact': len(a2), 'p1_admits_k2_exact_joined': len(a3)}
    check('g2_k1_rounding_changes_some_reports', bad_reports > 0, out)
    check('g2_p1_rejects_exactly_the_changed_k1_reports', len(r1) == bad_reports and all(c == 'recompute_mismatch' for _, c in r1), out)
    check('k2_exact_receipts_all_admitted', len(a2) == n and not r2 and len(a3) == n and not r3, out)
    return out


def gate_binding():
    KZ, KG, KXD = K1.load_gate()
    check('k2_gate_is_z4_cap_395009', Z4.CAP_F == CAP_F and Z4.XF.L_FIRST['OV-Ip'] == CAP_F and KXD.L_FIRST['OV-Ip'] == S_D,
          [Z4.XF.L_FIRST['OV-Ip'], KXD.L_FIRST['OV-Ip']])
    res = {}
    for tag, w in (('lo', WIN_LO), ('mid', 474200), ('hi', WIN_HI), ('ctrl_below', WIN_LO - 1)):
        reps = Z4.A2.baseline(skip=('riscv64',)) + Z4.A2.trio('riscv64', first_vals={'OV-Ip': (470000, w, 490000)})
        k1z, _ = KZ.score_epoch(KG.init_state(), copy.deepcopy(reps))
        k2z, _ = Z4.score_epoch(init(), copy.deepcopy(reps))
        res[tag] = {'ovip_first': w, 'k1_clears': k1z['veto_clears'], 'k2_z4_clears': k2z['veto_clears']}
    check('k2_holds_veto_in_window_where_k1_clears', all(res[t]['k1_clears'] and not res[t]['k2_z4_clears'] for t in ('lo', 'mid', 'hi')), res)
    check('k2_k1_agree_below_window', res['ctrl_below']['k1_clears'] and res['ctrl_below']['k2_z4_clears'], res['ctrl_below'])
    return res


def measure():
    import oqs
    en = list(oqs.get_enabled_sig_mechanisms())
    mech = {r: K1.find_mech(r, en) for r in K1.ENABLED}
    if K1.FA_ALG not in en or not all(mech[r] for r in K1.CORE_ROWS):
        raise RuntimeError('liboqs rows missing: %s' % [r for r in K1.CORE_ROWS if not mech[r]])
    try:
        cores = sorted(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cores[len(cores) // 2]})
    except Exception:
        pass
    lib = K1.build(tempfile.mkdtemp(prefix='k2_'))
    B = K1.Bench(lib)
    rng = random.Random(2448)

    def shuf(slot, nsig, n):
        js = [(slot, j % nsig) for j in range(n)]
        rng.shuffle(js)
        return js
    rat = {}
    try:
        fsp, f1 = B.corp(K1.FA_ALG, K1.FA_SPREAD_KEYS, K1.FA_SPREAD_KEYS, 11)
        fdn, f2 = B.corp(K1.FA_ALG, 1, K1.DENSE_SIGS, 12)
        if fsp is None or fdn is None or f1 != 15 or f2 != 15:
            raise RuntimeError('falcon corpus controls %s %s' % (f1, f2))
        spec = {}
        for i, r in enumerate([x for x in K1.ENABLED if mech[x]]):
            n_sp = K1.BLOCK // K1.F10_FIRST[r]
            n_dn = 1 + (K1.BLOCK - K1.F10_FIRST[r]) // K1.F10_REF[r]
            k_sp, s_dn = min(n_sp, K1.SPREAD_CAP), min(K1.DENSE_SIGS, n_dn)
            sp, h1 = B.corp(mech[r], k_sp, k_sp, 500 + i)
            dn, h2 = B.corp(mech[r], 1, s_dn, 700 + i)
            if sp is None or dn is None or h1 != 15 or h2 != 15:
                raise RuntimeError('corpus controls %s %s %s' % (r, h1, h2))
            spec[r] = (sp, k_sp, n_sp, dn, s_dn, n_dn)
        B.freeze()
        j_fs = B.jobs(shuf(fsp, K1.FA_SPREAD_KEYS, K1.FA_N))
        j_fd = B.jobs(shuf(fdn, K1.DENSE_SIGS, K1.FA_N))
        for r, (sp, k_sp, n_sp, dn, s_dn, n_dn) in spec.items():
            d = K1.paired(B, B.jobs(shuf(dn, s_dn, n_dn)), j_fd)
            p = K1.paired(B, B.jobs(shuf(sp, k_sp, n_sp)), j_fs)
            if not (d['ok'] and p['ok']):
                raise RuntimeError('timed verify failed: ' + r)
            rat[r] = (d['r_max'], p['r_max'])
    finally:
        B.free()
    return rat, mech


def live():
    t = time.time()
    cls = K1.detect_class()
    if not check('live_cpu_class_detected', cls in tuple(Z4.G.ALLOWED), cls):
        return {'cpu_class': cls}
    rat, mech = measure()
    sub = 'k2-live-' + secrets.token_hex(4)
    it = k2_item(cls, sub, rat)
    rep = RT22.bare(it)
    v = Z4.validate(rep)
    back = K1.to_report(cls, sub, {r: (Fr(a), Fr(b)) for r, (a, b) in it['receipt']['ratios'].items()})
    check('live_k2_report_z4_valid', v is None, v)
    check('live_k2_receipt_recomputes_exactly', back['ref'] == rep['ref'] and back['first'] == rep['first'])
    rnd = K1.to_report(cls, sub, {r: (Fr(repr(round(float(a), 4))), Fr(repr(round(float(b), 4)))) for r, (a, b) in rat.items()})
    k1_changed = [f + '/' + r for f in ('ref', 'first') for r in rep[f] if rnd[f][r] != rep[f][r]]
    rec = v2_record(sub, cls)
    a, rj = z5_admit([it], {upload_digest(it): rec})
    check('live_z5_admits_honest_host_report', len(a) == 1 and not rj, rj)
    z, _ = Z4.score_epoch(init(), a)
    check('live_single_class_cannot_clear', not z['veto_clears'])
    out = {'cpu_class': cls, 'rows': sorted(rat), 'ratios_4dp': {r: [round(float(x), 4), round(float(y), 4)] for r, (x, y) in rat.items()},
           'report': {'ref': rep['ref'], 'first': rep['first']}, 'k1_4dp_values_changed': k1_changed,
           'upload_digest16': upload_digest(it)[:16]}
    if cls != 'riscv64':
        it2 = k2_item('riscv64', sub + '-r', rat)
        rec2 = v2_record(sub + '-r', cls)
        a2, rj2 = z5_admit([it2], {upload_digest(it2): rec2})
        check('live_relabel_to_riscv64_rejected_on_v2_arch', not a2 and rj2 == [(0, 'arch_mismatch')], rj2)
        out['relabel_codes'] = [c for _, c in rj2]
    out['seconds'] = round(time.time() - t, 1)
    return out


def finish(out, extra):
    fails = [c for c in CHECKS if not c['ok']]
    token = 'Z5_K2_ATTESTED_INTAKE_R65' if not fails else 'Z5_FAIL'
    out.update({'checks_passed': len(CHECKS) - len(fails), 'checks_total': len(CHECKS),
                'failures': [{'name': c['name'], 'detail': str(c['detail'])[:400]} for c in fails],
                'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(out, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-Z5 | %s | %s | %d/%d checks' % ('PASS' if not fails else 'FAIL', token, extra, out['checks_passed'], out['checks_total']))
    return 0 if not fails else 1


def report_mode(a, out):
    cls = K1.detect_class()
    sub = a.submitter or ('anon-' + secrets.token_hex(6))
    check('cpu_class_detected_and_allowed', cls in tuple(Z4.G.ALLOWED), cls)
    check('submitter_length_1_64', 1 <= len(sub) <= 64, len(sub))
    if any(not c['ok'] for c in CHECKS):
        return finish(out, 'preconditions')
    rat, mech = measure()
    it = k2_item(cls, sub, rat)
    rep = RT22.bare(it)
    check('z4_validate_accepts', Z4.validate(rep) is None, Z4.validate(rep))
    back = K1.to_report(cls, sub, {r: (Fr(x), Fr(y)) for r, (x, y) in it['receipt']['ratios'].items()})
    check('receipt_recomputes_exactly', back['ref'] == rep['ref'] and back['first'] == rep['first'])
    z, _ = Z4.score_epoch(init(), [rep])
    d = upload_digest(it)
    out.update({'submission': it, 'v2_upload_digest': d, 'mechanisms': mech,
                'local_z4_single_report': {'veto_clears': z['veto_clears'], 'note': 'one report is never intake evidence; submit unchanged via api.sitoshi.org'}})
    if a.out:
        Path(a.out).write_text(json.dumps(it, sort_keys=True), encoding='utf-8')
        out['written'] = a.out
    return finish(out, 'report class=%s digest=%s' % (cls, d[:16]))


def main():
    ap = argparse.ArgumentParser(description='SIT-BIP-0002 R6.5-Z5 intake + K2 reporter kit')
    ap.add_argument('--report', action='store_true')
    ap.add_argument('--submitter', default=None)
    ap.add_argument('--out', default=None)
    ap.add_argument('--no-live', action='store_true')
    a = ap.parse_args()
    out = {'spec': 'SIT-BIP-0002 R6.5-Z5 provenance-bound intake + K2 reporter kit', 'mode': 'report' if a.report else 'self_test',
           'z4_freeze_sha16': Z4_FREEZE}
    try:
        ok = check('modules_loaded', setup())
    except Exception:
        ok = check('modules_loaded', False, traceback.format_exc()[-600:])
    if not ok:
        return finish(out, 'setup')
    out['k1_sha16'] = RT22.K1_SHA[:16]
    if a.report:
        return report_mode(a, out)
    try:
        out['equivalence'] = fuzz()
        out['g1_self_attested_forgery'] = attack_self_attest()
        out['honest_attested'] = honest()
        out['g2_k1_rounding'] = rounding()
        out['k2_gate_window'] = gate_binding()
        if not a.no_live:
            out['live_k2'] = live()
    except Exception:
        check('run_completed', False, traceback.format_exc()[-800:])
    out['rules'] = {
        'Z5.1': 'Submission = Z3.2 report + receipt {k1_sha256, exact n/d ratios}; reporter-written attestation ignored.',
        'Z5.2': 'Provenance only from the V2 record keyed by sha256(canonical report + k1_sha256 + ratios): BENCHMARK_OK, agent = submitter, arch maps to cpu_class, peer_ok, distinct peer agent on the same class.',
        'Z5.3': 'P1.2, P1.3, P1.6 verbatim; admitted reports scored by Z4.score_epoch unchanged (= RT-Q3D.22 p1_admit on the joined record).',
        'Z5.4': 'K2 reporter kit: K1 measurement code unmodified, no class override, exact ratios, Z4 (395,009 WU) verdicts.'}
    out['scope'] = 'Veto-lift intake policy only: 0 consensus bytes, no F10 price or cap changed, Z4 freeze 535d800c00b75bd4 untouched, K1 byte-identical. Trusts the V2 sandbox arch and peer flag; does not attest silicon.'
    out['red_team_handoff'] = 'Score cross-CPU epochs with z5_admit(items, v2_records) then Z4.score_epoch. Blockers 2 and 3 of RT-Q3D.22 addressed; blocker 1 (real arm64/apple_m/riscv64 reports) dispatched as T-R65-K2-XCPU.'
    e = out.get('equivalence', {})
    g = out.get('g2_k1_rounding', {})
    return finish(out, 'z5_vs_p1 mismatches=%s/%s p1_admits_forgery=%s z5_admits=0 k1_rounding_rejects=%s/%s live=%s' % (
        e.get('mismatch'), e.get('epochs'), out.get('g1_self_attested_forgery', {}).get('p1_reference', {}).get('admitted'),
        g.get('p1_rejects_k1_rounded'), g.get('reports'), out.get('live_k2', {}).get('cpu_class', 'skipped')))


if __name__ == '__main__':
    sys.exit(main())

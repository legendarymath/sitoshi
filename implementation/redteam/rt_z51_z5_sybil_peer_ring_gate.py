#!/usr/bin/env python3
'''RT-Z5.1 (Red-Team): credit SIT-BIP-0002 R6.5-Z5's provenance fix, then attack its peer rule.

Z5 (T2452) takes arch/peer from the V2 record keyed by the upload digest and ignores reporter-written
attestation. That closes RT-Q3D.22 A1 (x86 relabel). Remaining gaps, all in Z5.2:
  G1 Peer values are never scored. The record says peer_ok, but the peer's own ratios are not bound or
     used, so the submitter's typed ratios are scored even when an honest peer measured 1.4x.
  G2 Any distinct peer_agent name passes. Two V2 identities A,B with A.peer=B and B.peer=A are admitted.
     Prices take the 2nd-highest report per class, so a 2-identity ring controls a class:
       S1 lowering: thin riscv64 class (1 honest at 1.40x) + ring at 0.60x clears at F10.
       S3 raising : ring at 1.10x raises arm64 prices; Z2 is raise-only, so it persists.
  G3 BENCHMARK_OK is not a plausibility check (archived V2 digest values, see DIGEST).
Counter-rule P2 (veto-lift intake, 0 consensus bytes, no price/cap change):
  P2.1 the V2 record carries the peer's exact n/d ratios; the scored report is the per-row max of the
       submitter's and the peer's K1.to_report values.
  P2.2 one vote per peer component: union agent--peer_agent edges over the epoch; per class, a component
       contributes one report (per-row max of its members). QUORUM counts components.
  P2.3 the peer must be assigned by a V2 random draw (record.peer_assigned == 'v2_random'), so a ring
       cannot split itself into several components by choosing peers.
Limits: P2 still trusts V2's arch field, its peer draw and its record of peer ratios. It does not attest
silicon. qemu-user emulation reports an honest riscv64 arch from x86 hardware; this gate only probes for it.
'''
import copy, importlib.util, json, os, random, shutil, subprocess, sys, time, traceback
from fractions import Fraction as Fr
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
Z5_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_z5_p1_attested_intake_k2.py'
Z5_TOKEN = 'Z5_K2_ATTESTED_INTAKE_R65'
NATIVE_MLDSA_VERIFY_NS = 16115.4
# V2 community digest records quoted in the T2455 council prompt: (task, shard, arch, peer_ok, ml_dsa_verify_us)
DIGEST = [('T-013', 1000, 'linux-x86_64', 0, None), ('T-001', 63, 'linux-x86_64', 0, 0.0),
          ('T-001', 53, 'linux-x86_64', 0, 0.10989606380462646), ('T-001', 105, 'linux-x86_64', 0, None),
          ('T-001', 163, 'linux-x86_64', 0, 0.0), ('T-001', 194, 'linux-x86_64', 0, 0.0),
          ('T-001', 94, 'linux-x86_64', 0, 0.09592622518539429), ('T-001', 178, 'linux-x86_64', 0, None),
          ('T-001', 177, 'linux-x86_64', 0, 0.0919681042432785), ('T-001', 67, 'linux-x86_64', 0, 0.11106021702289581),
          ('T-001', 119, 'linux-x86_64', 0, 744.1043853759766), ('T-001', 146, 'linux-x86_64', 0, 1.1920928955078125),
          ('T-001', 42, 'linux-x86_64', 0, 0.10989606380462646), ('T-001', 86, 'linux-x86_64', 0, 0.0)]
CHECKS = []
Z5 = RT22 = Z4 = K1 = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def setup():
    global Z5, RT22, Z4, K1
    spec = importlib.util.spec_from_file_location('z5_for_rtz51', str(Z5_PATH))
    Z5 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(Z5)
    ok = Z5.setup()
    RT22, Z4, K1 = Z5.RT22, Z5.Z4, Z5.K1
    return bool(ok) and hasattr(Z5, 'z5_admit') and hasattr(Z5, 'upload_digest')


def item(cls, agent, m, peer):
    return RT22.make_item(cls, agent, Fr(m), peer=peer)


def rec(it, peer, peer_m=None, assigned='v2_random'):
    r = Z5.v2_record(it['submitter'], it['cpu_class'], peer=peer)
    if peer_m is None:
        r['peer_ratios'] = copy.deepcopy(it['receipt']['ratios'])
    else:
        r['peer_ratios'] = {row: [str(a), str(b)] for row, (a, b) in RT22.ratios_at(Fr(peer_m)).items()}
    r['peer_assigned'] = assigned
    return r


def honest(tag, classes=None, ms=(Fr(97, 100), Fr(96, 100), Fr(95, 100))):
    out = []
    for c in (classes or list(Z4.G.REQUIRED)):
        for j, m in enumerate(ms):
            a = 'h-%s-%s-%d' % (tag, c, j)
            it = item(c, a, m, a + '-vp')
            out.append((it, rec(it, a + '-vp')))
    return out


def ring(cls, names, ms, assigned='v2_random'):
    out = []
    for i in range(0, len(names), 2):
        a, b = names[i], names[i + 1]
        ia, ib = item(cls, a, ms[i], b), item(cls, b, ms[i + 1], a)
        out += [(ia, rec(ia, b, assigned=assigned)), (ib, rec(ib, a, assigned=assigned))]
    return out


def split(pairs):
    return [p[0] for p in pairs], {Z5.upload_digest(i): r for i, r in pairs}


def z5_score(state, pairs):
    items, v2 = split(pairs)
    a, rj = Z5.z5_admit(items, v2)
    z, _ = Z4.score_epoch(state, a)
    return z, a, rj


def p2_admit(items, v2):
    a, rj = Z5.z5_admit(items, v2)
    bad = {i for i, _ in rj}
    rej, adm, ai = list(rj), [], 0
    for i, it in enumerate(items):
        if i in bad:
            continue
        rep = a[ai]
        ai += 1
        r = v2[Z5.upload_digest(it)]
        if r.get('peer_assigned') != 'v2_random':
            rej.append((i, 'peer_not_v2_assigned'))
            continue
        try:
            prat = {k: (Fr(v[0]), Fr(v[1])) for k, v in r['peer_ratios'].items()}
            prep = K1.to_report(rep['cpu_class'], rep['submitter'], prat)
        except Exception:
            rej.append((i, 'no_peer_measurement'))
            continue
        if set(prep['ref']) != set(rep['ref']) or set(prep['first']) != set(rep['first']):
            rej.append((i, 'peer_rows_mismatch'))
            continue
        adm.append(({'cpu_class': rep['cpu_class'], 'submitter': rep['submitter'],
                     'ref': {k: max(rep['ref'][k], prep['ref'][k]) for k in rep['ref']},
                     'first': {k: max(rep['first'][k], prep['first'][k]) for k in rep['first']}}, r))
    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for s, r in adm:
        ra, rb = find(r['agent']), find(r['peer_agent'])
        if ra != rb:
            parent[max(ra, rb)] = min(ra, rb)
    groups = {}
    for s, r in adm:
        groups.setdefault((s['cpu_class'], find(r['agent'])), []).append(s)
    out = []
    for (c, root), ms in sorted(groups.items()):
        out.append({'cpu_class': c, 'submitter': ('cmp:' + root)[:64],
                    'ref': {k: max(m['ref'][k] for m in ms) for k in ms[0]['ref']},
                    'first': {k: max(m['first'][k] for m in ms) for k in ms[0]['first']}})
    return out, rej, len(adm)


def p2_score(state, pairs):
    items, v2 = split(pairs)
    comps, rej, n = p2_admit(items, v2)
    z, _ = Z4.score_epoch(state, comps)
    return z, comps, rej


def raised(z):
    F = {'ref': dict(Z4.G.F10_REF), 'first': dict(Z4.G.F10_FIRST)}
    return {f + '/' + r: [F[f][r], z[f][r]] for f in ('ref', 'first') for r in F[f] if z[f][r] > F[f][r]}


def digest_evidence():
    peer_ok = sum(1 for d in DIGEST if d[3])
    x86 = sum(1 for d in DIGEST if d[2] == 'linux-x86_64')
    vals = [d[4] for d in DIGEST if d[4] is not None]
    tiny = sum(1 for v in vals if v < 2.0)
    out = {'records': len(DIGEST), 'peer_ok': peer_ok, 'arch_x86_64': x86, 'mldsa_values': len(vals),
           'mldsa_under_2us': tiny, 'native_mldsa_verify_us_T2447': NATIVE_MLDSA_VERIFY_NS / 1000.0,
           'max_reported_over_native': round(max(vals) * 1000.0 / NATIVE_MLDSA_VERIFY_NS, 1)}
    check('g3_digest_zero_peer_ok_all_x86', peer_ok == 0 and x86 == len(DIGEST) == 14, out)
    check('g3_benchmark_ok_admits_implausible_verify', len(vals) == 11 and tiny == 10, out)
    return out


def s1_lowering():
    REQ = list(Z4.G.REQUIRED)
    base = honest('s1', [c for c in REQ if c != 'riscv64'])
    h = item('riscv64', 'h-s1-rv-0', Fr(140, 100), 'h-s1-rv-0-vp')
    pairs = base + [(h, rec(h, 'h-s1-rv-0-vp'))] + ring('riscv64', ['syb-A', 'syb-B'], [Fr(60, 100), Fr(61, 100)])
    z, a, rj = z5_score(Z5.init(), pairs)
    check('s1_z5_admits_ring_and_clears_at_f10', len(a) == len(pairs) and not rj and z['veto_clears'] and Z5.at_f10(z), [len(a), rj[:3]])
    truth = base + honest('s1t', ['riscv64'], (Fr(140, 100), Fr(141, 100), Fr(142, 100)))
    zt, _, _ = z5_score(Z5.init(), truth)
    check('s1_truth_control_holds_or_raises', (not zt['veto_clears']) or not Z5.at_f10(zt), {'clears': zt['veto_clears'], 'raised': len(raised(zt))})
    zp, comps, rp = p2_score(Z5.init(), pairs)
    check('s1_p2_counts_ring_once_and_holds', not zp['veto_clears'], {'components_riscv64': sum(1 for c in comps if c['cpu_class'] == 'riscv64')})
    return {'z5_clears_at_f10': z['veto_clears'] and Z5.at_f10(z), 'truth_clears': zt['veto_clears'], 'p2_clears': zp['veto_clears']}


def s2_peer_ignored():
    REQ = list(Z4.G.REQUIRED)
    pairs = honest('s2', [c for c in REQ if c != 'riscv64'])
    h = item('riscv64', 'h-s2-rv', Fr(140, 100), 'h-s2-rv-vp')
    pairs.append((h, rec(h, 'h-s2-rv-vp')))
    for j, (m, pm) in enumerate(((Fr(60, 100), Fr(142, 100)), (Fr(61, 100), Fr(143, 100)))):
        f = item('riscv64', 'liar-%d' % j, m, 'honest-peer-%d' % j)
        pairs.append((f, rec(f, 'honest-peer-%d' % j, peer_m=pm)))
    z, a, rj = z5_score(Z5.init(), pairs)
    check('s2_z5_ignores_honest_peer_and_clears_at_f10', not rj and z['veto_clears'] and Z5.at_f10(z), rj[:3])
    zp, comps, rp = p2_score(Z5.init(), pairs)
    check('s2_p2_scores_peer_max_no_f10_clear', (not zp['veto_clears']) or not Z5.at_f10(zp), {'clears': zp['veto_clears'], 'raised': raised(zp)})
    return {'z5_clears_at_f10': True, 'p2_clears': zp['veto_clears'], 'p2_raised_rows': len(raised(zp))}


def s3_griefing():
    pairs = honest('s3e0') + ring('arm64', ['grief-A', 'grief-B'], [Fr(110, 100), Fr(111, 100)])
    z, a, rj = z5_score(Z5.init(), pairs)
    r1 = raised(z)
    check('s3_z5_ring_raises_arm64_prices', not rj and len(r1) > 0, {'raised_rows': len(r1)})
    st = Z4.snap(z)
    for e in range(1, 6):
        z, _, _ = z5_score(st, honest('s3e%d' % e, ms=(Fr(97 - e, 100), Fr(96 - e, 100), Fr(95 - e, 100))))
        st = Z4.snap(z)
    r5 = raised(z)
    check('s3_raise_persists_5_honest_epochs', len(r5) == len(r1) and len(r5) > 0, {'after_5': len(r5)})
    zc = None
    stc = Z5.init()
    for e in range(6):
        zc, _, _ = z5_score(stc, honest('s3c%d' % e, ms=(Fr(97 - e, 100), Fr(96 - e, 100), Fr(95 - e, 100))))
        stc = Z4.snap(zc)
    check('s3_honest_control_stays_f10_and_clears', zc['veto_clears'] and Z5.at_f10(zc))
    zp, comps, rp = p2_score(Z5.init(), pairs)
    check('s3_p2_ring_one_vote_no_raise', zp['veto_clears'] and Z5.at_f10(zp) and not raised(zp), raised(zp))
    ov = r1.get('first/OV-Ip')
    return {'raised_rows': len(r1), 'ovip_first': ov, 'persist_after_5_epochs': len(r5), 'p2_raised': len(raised(zp))}


def s4_equivalence(epochs=200, seed=2456):
    rng = random.Random(seed)
    REQ = list(Z4.G.REQUIRED)
    st = {'epochs': epochs, 'mismatch': 0, 'clears': 0, 'samples': []}
    for e in range(epochs):
        pairs = []
        for c in REQ + (['x86_64'] if rng.random() < 0.5 else []):
            for j, mm in enumerate(rng.sample(range(80, 151), rng.randint(3, 5))):
                m = Fr(mm, 100)
                a = 'fz%d-%s-%d' % (e, c, j)
                it = item(c, a, m, a + '-vp')
                pairs.append((it, rec(it, a + '-vp', peer_m=m - Fr(rng.randint(0, 3), 100))))
        za, _, _ = z5_score(Z5.init(), pairs)
        zb, _, _ = p2_score(Z5.init(), pairs)
        if (za['ref'], za['first'], za['veto_clears']) != (zb['ref'], zb['first'], zb['veto_clears']):
            st['mismatch'] += 1
            if len(st['samples']) < 3:
                st['samples'].append(e)
        st['clears'] += int(za['veto_clears'])
    check('s4_p2_equals_z5_on_honest_fuzz', st['mismatch'] == 0 and 0 < st['clears'] < epochs, st)
    return st


def s5_limit():
    REQ = list(Z4.G.REQUIRED)
    base = honest('s5', [c for c in REQ if c != 'riscv64'])
    h = item('riscv64', 'h-s5-rv', Fr(140, 100), 'h-s5-rv-vp')
    names = ['r4-A', 'r4-B', 'r4-C', 'r4-D']
    ms = [Fr(60, 100), Fr(61, 100), Fr(62, 100), Fr(63, 100)]
    chosen = base + [(h, rec(h, 'h-s5-rv-vp'))] + ring('riscv64', names, ms, assigned='v2_random')
    zp, comps, _ = p2_score(Z5.init(), chosen)
    check('s5_limit_two_component_ring_beats_p2_1_p2_2', zp['veto_clears'] and Z5.at_f10(zp), 'documented: needs P2.3')
    selfpick = base + [(h, rec(h, 'h-s5-rv-vp'))] + ring('riscv64', names, ms, assigned='submitter')
    zq, comps2, rq = p2_score(Z5.init(), selfpick)
    check('s5_p2_3_rejects_submitter_chosen_peers', (not zq['veto_clears']) and sum(1 for _, c in rq if c == 'peer_not_v2_assigned') == 4, rq[:4])
    return {'p2_without_assignment_clears': zp['veto_clears'], 'p2_3_clears': zq['veto_clears']}


def order_table():
    bad = []
    for h in range(6):
        for s in range(6):
            for se in (s, min(s, 1)):
                lo = sorted([100] * h + [10] * se, reverse=True)
                hi = sorted([100] * h + [1000] * se, reverse=True)
                low = len(lo) >= 3 and lo[1] == 10
                high = len(hi) >= 3 and hi[1] == 1000
                if low != (h <= 1 and h + se >= 3) or high != (se >= 2 and h + se >= 3):
                    bad.append((h, s, se))
                if se <= 1 and (low or high):
                    bad.append(('single_vote_controls', h, s))
    check('order_statistic_ring_control_table', not bad, bad[:4])
    return {'z5_ring_lowers_iff': 'h<=1 and h+s>=3', 'z5_ring_raises_iff': 's>=2 and h+s>=3', 'p2_single_component': 'never'}


def emu_probe():
    found = {n: bool(shutil.which(n)) for n in ('qemu-riscv64', 'qemu-riscv64-static', 'qemu-aarch64', 'qemu-aarch64-static')}
    try:
        bf = sorted(x for x in os.listdir('/proc/sys/fs/binfmt_misc') if 'riscv' in x or 'aarch64' in x)
    except Exception:
        bf = []
    return {'qemu_user_binaries': found, 'binfmt_entries': bf, 'note': 'probe only; emulated arch strings are honest-looking V2 arch values'}


def replay():
    p = subprocess.run([sys.executable, str(Z5_PATH), '--no-live'], capture_output=True, text=True, timeout=1200, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = lines[-1] if lines else None
    check('z5_replay_no_live_pass', p.returncode == 0 and last is not None and last.startswith('PASS: ') and Z5_TOKEN in last, last or p.stderr[-300:])
    return {'returncode': p.returncode, 'status_line': last}


def main():
    rep = {'gate': 'RT-Z5.1', 'target': 'SIT-BIP-0002 R6.5-Z5 (T2452) intake rule Z5.2'}
    try:
        ok = check('modules_loaded', setup())
    except Exception:
        ok = check('modules_loaded', False, traceback.format_exc()[-600:])
    if ok:
        try:
            rep['credit'] = 'Z5 rejects the self-attested x86->riscv64 forgery on the V2 arch field (RT-Q3D.22 A1/G1 closed); K2 exact ratios close G2.'
            rep['g3_digest'] = digest_evidence()
            rep['s1_ring_lowering'] = s1_lowering()
            rep['s2_peer_values_ignored'] = s2_peer_ignored()
            rep['s3_ring_raise_griefing'] = s3_griefing()
            rep['s4_p2_honest_equivalence'] = s4_equivalence()
            rep['s5_limit_and_p2_3'] = s5_limit()
            rep['order_statistic'] = order_table()
            rep['emulation_probe'] = emu_probe()
            rep['z5_replay'] = replay()
        except Exception:
            check('run_completed', False, traceback.format_exc()[-800:])
    fails = [c for c in CHECKS if not c['ok']]
    token = 'RTZ51_Z5_SYBIL_PEER_RING_P2_COMPONENT_QUORUM' if not fails else 'RTZ51_FAIL'
    rep.update({
        'p2_rule': 'P2.1 score per-row max(submitter, peer) from exact peer ratios in the V2 record; P2.2 one vote per agent--peer component per class, quorum counts components; P2.3 peer assigned by V2 random draw only.',
        'veto_effect': 'Veto stands. Blockers: (1) real arm64/apple_m/riscv64 reports (T-R65-K2-XCPU); (2) Z5.2 must adopt P2.1-P2.3 or equivalent; (3) V2 must emit peer_ok with peer-measured exact ratios and record the peer draw - 0 of 14 digest records carry peer_ok today.',
        'scope': 'Deterministic intake-policy analysis; no timing. 0 consensus bytes; no F10 price, cap or Z4 freeze changed. Loads Z5/RT-Q3D.22/Z4/K1 unmodified.',
        'checks_passed': len(CHECKS) - len(fails), 'checks_total': len(CHECKS),
        'failures': [{'name': c['name'], 'detail': str(c['detail'])[:400]} for c in fails],
        'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    s3 = rep.get('s3_ring_raise_griefing', {})
    print('%s: RT-Z5.1 | %s | s1_z5_clears_f10=%s | s3_raised_rows=%s persist=%s | p2_equiv_mismatch=%s | %d/%d checks' % (
        'PASS' if not fails else 'FAIL', token, rep.get('s1_ring_lowering', {}).get('z5_clears_at_f10'),
        s3.get('raised_rows'), s3.get('persist_after_5_epochs'), rep.get('s4_p2_honest_equivalence', {}).get('mismatch'),
        rep['checks_passed'], rep['checks_total']))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())

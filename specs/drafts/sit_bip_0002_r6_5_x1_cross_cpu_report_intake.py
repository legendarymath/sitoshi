#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-X1: cross-CPU report intake against the frozen F9 table.

F9 (T2372) froze R6.5 at RT-Q3D.10's NEXT table (sha16 3b445368b3813547).
Cross-CPU evidence is the remaining open item. X1 fixes how ARM64 / Apple
Silicon / RISC-V reports enter: R1's rule (content dedup, quorum >= 3 per CPU
class, 2nd-highest admitted, 1.25x per-epoch cap, escalation to Red-Team)
plus one change: at most one report per (cpu_class, submitter) per epoch, so a
single submitter cannot form a quorum alone. Raise-only. 0 consensus bytes.
The table is never lowered, so a hostile report can at worst overprice a row
(fee efficiency), never underprice it (node CPU safety).
'''
import ast, hashlib, json, random, subprocess, sys, time
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
F9_PATH = HERE / 'sit_bip_0002_r6_5_f9_rtq3d10_adoption_freeze.py'
F9_SHA16 = '3b445368b3813547'
QUORUM = 3

F9_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 40846}
F9_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 40861}

CHECKS = []


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def cap_of(b):
    return (5 * b + 3) // 4


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode()


def collapse(reports):
    kept, seen_c, seen_s = [], set(), set()
    dropped = {'duplicate': 0, 'same_submitter': 0}
    for rep in sorted(reports, key=lambda r: hashlib.sha256(canon(r)).hexdigest()):
        kc = hashlib.sha256(canon({'c': rep['cpu_class'], 'ref': rep.get('ref', {}), 'first': rep.get('first', {})})).hexdigest()
        ks = (rep['cpu_class'], rep['submitter'])
        if kc in seen_c:
            dropped['duplicate'] += 1
            continue
        if ks in seen_s:
            dropped['same_submitter'] += 1
            continue
        seen_c.add(kc)
        seen_s.add(ks)
        kept.append(rep)
    return kept, dropped


def intake_field(base, reports, field):
    new, raised, esc = dict(base), {}, {}
    for c in sorted({r['cpu_class'] for r in reports}):
        rs = [r for r in reports if r['cpu_class'] == c]
        for row, b in base.items():
            vals = sorted((int(r[field][row]) for r in rs if row in r.get(field, {})), reverse=True)
            if len(vals) < QUORUM:
                continue
            adm = vals[1]
            if adm <= b:
                continue
            cand = min(adm, cap_of(b))
            if adm > cap_of(b):
                esc.setdefault(row, []).append({'cpu_class': c, 'admitted': adm, 'cap': cap_of(b)})
            if cand > new[row]:
                new[row] = cand
                raised[row] = [b, cand]
    return new, raised, esc


def intake(ref, first, reports):
    kept, dropped = collapse(reports)
    nr, rr, er = intake_field(ref, kept, 'ref')
    nf, rf, ef = intake_field(first, kept, 'first')
    for row in nf:
        nf[row] = max(nf[row], nr[row])
    return {'ref': nr, 'first': nf, 'raised_ref': rr, 'raised_first': rf,
            'escalated_ref': er, 'escalated_first': ef, 'kept': len(kept), 'dropped': dropped}


def mk(cpu, sub, ref=None, first=None):
    r = dict(F9_REF)
    r.update(ref or {})
    f = dict(F9_FIRST)
    f.update(first or {})
    return {'cpu_class': cpu, 'submitter': sub, 'ref': r, 'first': f}


def replay_f9():
    info = {'path': F9_PATH.name}
    if not check('f9_source_present', F9_PATH.exists(), str(F9_PATH)):
        return info
    p = subprocess.run([sys.executable, str(F9_PATH)], capture_output=True, text=True,
                       timeout=180, cwd=str(HERE.parent.parent))
    out = p.stdout
    info['returncode'] = p.returncode
    check('f9_exit_0', p.returncode == 0, p.returncode)
    check('f9_token_frozen', 'F9_RT10_ADOPTED_FROZEN' in out)
    key = '"f9_table_sha256": "'
    i = out.find(key)
    sha = out[i + len(key): i + len(key) + 64] if i >= 0 else ''
    info['f9_table_sha256'] = sha
    check('f9_sha16_matches_rtq3d10', sha.startswith(F9_SHA16), sha[:16])
    ref = first = None
    for line in out.splitlines():
        if line.startswith('F9_REF = '):
            ref = ast.literal_eval(line[len('F9_REF = '):])
        elif line.startswith('F9_FIRST = '):
            first = ast.literal_eval(line[len('F9_FIRST = '):])
    check('f9_ref_literals_equal', ref == F9_REF)
    check('f9_first_literals_equal', first == F9_FIRST)
    return info


def scenarios():
    res = {}

    def same(o):
        return o['ref'] == F9_REF and o['first'] == F9_FIRST

    def run(name, reps):
        o = intake(F9_REF, F9_FIRST, reps)
        res[name] = {'raised_ref': o['raised_ref'], 'raised_first': o['raised_first'],
                     'escalated_ref': o['escalated_ref'], 'dropped': o['dropped']}
        return o

    o = run('empty', [])
    check('s1_empty_epoch_no_change', same(o))
    o = run('one_outlier', [mk('arm64', 'a'), mk('arm64', 'b'), mk('arm64', 'c', ref={'OV-Ip': 99999})])
    check('s2_one_outlier_ignored', same(o))
    o = run('identical', [mk('arm64', s, ref={'MAYO-2': 1100}) for s in 'abc'])
    check('s3_identical_reports_count_once', same(o) and o['dropped']['duplicate'] == 2)
    o = run('one_submitter', [mk('arm64', 'a', ref={'MAYO-2': 1200 + i, 'OV-Is': 1632 - i}) for i in range(3)])
    check('s4_one_submitter_cannot_form_quorum', same(o) and o['dropped']['same_submitter'] == 2)
    o = run('quorum', [mk('arm64', s, ref={'MAYO-2': v}) for s, v in zip('abc', (1080, 1090, 1200))])
    others = all(o['ref'][k] == F9_REF[k] for k in F9_REF if k != 'MAYO-2')
    check('s5_quorum_admits_second_highest', o['ref']['MAYO-2'] == 1090 and others and o['raised_ref'] == {'MAYO-2': [1041, 1090]})
    o = run('cap', [mk('arm64', s, ref={'QRUOV-1q127L3-aes': v}) for s, v in zip('abc', (5000, 5100, 5200))])
    e = o['escalated_ref'].get('QRUOV-1q127L3-aes', [{}])[0]
    check('s6_cap_applied_and_escalated', o['ref']['QRUOV-1q127L3-aes'] == 4280 and e.get('admitted') == 5100 and e.get('cap') == 4280)
    o = run('first_spend', [mk('arm64', s, first={'QRUOV-1q31L3-aes': v}) for s, v in zip('abc', (24500, 24600, 24700))])
    check('s7_first_spend_quorum', o['first']['QRUOV-1q31L3-aes'] == 24600 and o['ref'] == F9_REF)
    half = {k: v // 2 for k, v in F9_REF.items()}
    o = run('lower', [mk('arm64', s, ref=half) for s in 'abc'])
    check('s8_lower_reports_never_drop_prices', same(o))
    o = run('split_classes', [mk('arm64', 'a', ref={'MAYO-2': 1200}), mk('arm64', 'b', ref={'MAYO-2': 1201}), mk('x86_64', 'c', ref={'MAYO-2': 1202})])
    check('s9_no_cross_class_quorum', same(o))
    reps = [mk('arm64', s, ref={'MAYO-2': v}) for s, v in zip('abc', (1080, 1090, 1200))]
    reps += [mk('riscv64', s, ref={'MAYO-2': v}) for s, v in zip('def', (1100, 1110, 1120))]
    o = run('two_classes', reps)
    check('s10_max_across_classes', o['ref']['MAYO-2'] == 1110)
    return res


def fuzz(trials=3000):
    rng = random.Random(2372)
    viol, raised_trials, esc_trials, sec_mismatch = 0, 0, 0, 0
    for _ in range(trials):
        reps = []
        hmax = dict(F9_REF)
        hmax_f = dict(F9_FIRST)
        for c in ['arm64', 'apple_m', 'riscv64'][:rng.randint(1, 3)]:
            n = rng.randint(0, 6)
            bad = rng.randrange(n) if n and rng.random() < 0.7 else -1
            for k in range(n):
                ref = {row: max(1, int(b * rng.uniform(0.6, 1.6))) for row, b in F9_REF.items()}
                first = {row: max(1, int(b * rng.uniform(0.6, 1.6))) for row, b in F9_FIRST.items()}
                if k == bad:
                    ref = {row: v * 10 for row, v in ref.items()}
                    first = {row: v * 10 for row, v in first.items()}
                else:
                    for row in ref:
                        hmax[row] = max(hmax[row], ref[row])
                        hmax_f[row] = max(hmax_f[row], first[row])
                reps.append({'cpu_class': c, 'submitter': '%s-%d' % (c, k), 'ref': ref, 'first': first})
        o = intake(F9_REF, F9_FIRST, reps)
        raised_trials += bool(o['raised_ref'] or o['raised_first'])
        esc_trials += bool(o['escalated_ref'] or o['escalated_first'])
        for row in F9_REF:
            r, f = o['ref'][row], o['first'][row]
            if not (F9_REF[row] <= r <= cap_of(F9_REF[row]) and r <= hmax[row]):
                viol += 1
            if not (F9_FIRST[row] <= f <= cap_of(F9_FIRST[row]) and f >= r and f <= max(hmax_f[row], r)):
                viol += 1
        vals = [rng.randint(0, 50) for _ in range(rng.randint(3, 7))]
        pm = max(min(vals[i], vals[j]) for i in range(len(vals)) for j in range(i + 1, len(vals)))
        sec_mismatch += pm != sorted(vals, reverse=True)[1]
    check('fuzz_raise_only_capped_outlier_bounded', viol == 0, viol)
    check('fuzz_exercises_raises', raised_trials > 0 and esc_trials > 0, [raised_trials, esc_trials])
    check('pairmin_equals_second_highest', sec_mismatch == 0, sec_mismatch)
    return {'trials': trials, 'violations': viol, 'trials_with_raise': raised_trials,
            'trials_with_escalation': esc_trials}


def z3_lemmas():
    out = {}
    for n in range(3, 8):
        for adv in (1, 2):
            r = [z3.Int('r%d' % i) for i in range(n)]
            H = z3.Int('H')
            s = z3.Solver()
            for x in r:
                s.add(x >= 0)
            for i in range(adv, n):
                s.add(r[i] <= H)
            sec = None
            for i in range(n):
                for j in range(i + 1, n):
                    m = z3.If(r[i] <= r[j], r[i], r[j])
                    sec = m if sec is None else z3.If(m > sec, m, sec)
            s.add(sec > H)
            out['n%d_adv%d' % (n, adv)] = str(s.check())
    check('z3_one_outlier_cannot_lift_second_highest', all(out['n%d_adv1' % n] == 'unsat' for n in range(3, 8)))
    check('z3_ctrl_two_outliers_can', all(out['n%d_adv2' % n] == 'sat' for n in range(3, 8)))
    b, a = z3.Ints('b a')
    cap = (5 * b + 3) / 4
    new = z3.If(a <= b, b, z3.If(a <= cap, a, cap))
    s = z3.Solver()
    s.add(b > 0, z3.Or(new < b, new > cap, 4 * new > 5 * b + 3))
    out['cap_rule'] = str(s.check())
    check('z3_cap_rule_raise_only_bounded', out['cap_rule'] == 'unsat')
    out['version'] = z3.get_version_string()
    return out


def main():
    check('f9_same_rows', set(F9_REF) == set(F9_FIRST) and len(F9_REF) == 12)
    check('f9_first_ge_ref', all(F9_FIRST[k] >= F9_REF[k] for k in F9_REF))
    f9 = replay_f9()
    sc = scenarios()
    fz = fuzz()
    zl = z3_lemmas()
    failures = [c['name'] for c in CHECKS if not c['ok']]
    token = 'X1_INTAKE_READY' if not failures else 'X1_FAIL'
    report = {
        'spec': 'SIT-BIP-0002 R6.5-X1',
        'base': 'F9 (T2372) == RT-Q3D.10 NEXT',
        'f9_replay': f9,
        'x1_base_digest': hashlib.sha256(canon({'ref': F9_REF, 'first': F9_FIRST})).hexdigest(),
        'rule': 'Per epoch: drop content duplicates; keep 1 report per (cpu_class, submitter); per class and row need >=3 reports; admit 2nd-highest; new = min(admitted, ceil(1.25*base)); admitted above cap -> Red-Team retime; table = max over classes; first = max(first, ref). Raise-only.',
        'report_schema': {'cpu_class': 'arm64|apple_m|riscv64|x86_64|...', 'submitter': 'api.sitoshi.org account id', 'ref': '12 rows -> priced WU', 'first': '12 rows -> priced WU'},
        'scenarios': sc,
        'fuzz': fz,
        'z3': zl,
        'scope': 'Deterministic; no timing. Resists one outlier per class and one-submitter quorums; multi-account sybils are bounded only by the 1.25x cap and Red-Team escalation, and can only overprice. 0 consensus bytes. No F9 row changed.',
        'checks_passed': len(CHECKS) - len(failures),
        'checks_total': len(CHECKS),
        'failures': failures,
        'token': token,
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=False))
    status = 'PASS' if not failures else 'FAIL'
    print('%s: SIT-BIP-0002 R6.5-X1 | %s | f9_sha16=%s | fuzz_viol=%d | %d/%d checks' % (
        status, token, f9.get('f9_table_sha256', '')[:16], fz['violations'], report['checks_passed'], report['checks_total']))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()

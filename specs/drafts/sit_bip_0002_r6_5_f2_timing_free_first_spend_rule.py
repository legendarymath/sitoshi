#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-F2: timing-free first-spend charge rule for the frozen MAYO/OV/QRUOV table.

Rule text (proposed for SIT-BIP-0002 R6.5, v1.5):
  For each priced algorithm a, with |sig| and |pk| fixed by a's named parameter set:
    C_ref(a)   = FROZEN_REF[a]                                   (E4 constant, unchanged)
    C_first(a) = max(cs(|sig|) + |sig| + cs(|pk|) + |pk|, C_ref(a))
  where cs(n) is the Bitcoin CompactSize length of n. No consensus charge depends on a timing run.

Why: E4 froze C_ref, but every harness still took C_first = max(E2 live first, FROZEN_REF), and E2
computes its first charge as max(wf, c2r, cpu_spread) from timing. F1 (T2319) found the result
bit-identical over 3 runs. Its printed values are byte floors (OV-Is-pkc 66,678 = 1+96+5+66,576;
QRUOV-1q127L3-aes 24,460 = 1+200+3+24,256) or the frozen ref (MAYO-3 4,629). RT-Q3D.5 (T2316) proposed
exactly this rule and timed blocks at it.

F2 passes (exit 0) only if all of these hold:
  1. FROZEN_REF is read from E4 by AST, has 10 entries and equals E6's EXPECT_T2302;
  2. the byte-floor table, computed here from liboqs sizes, reproduces F1's five printed anchors;
  3. one unchanged E2 run gives max(charge_first_e2, FROZEN_REF) == floor for all 10 algorithms
     (the timing term never raises a first-spend price above the rule);
  4. RT-Q3D.5, run unchanged, reports floor_first_wu equal to this table (two independent codings)
     and prints the token RTQ3D5_E4_CLOSED.
Price-only. Changes no reference charge, enables nothing, adds 0 consensus bytes. q31 stays unpriced.
'''
import ast, hashlib, json, subprocess, sys, time, warnings
warnings.filterwarnings('ignore')
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
D = ROOT / 'specs' / 'drafts'
E2 = D / 'sit_bip_0002_r6_5_e2_block_shaped_enablement_gate.py'
E4 = D / 'sit_bip_0002_r6_5_e4_frozen_charge_rtq3d_closure.py'
E6 = D / 'sit_bip_0002_r6_5_e6_frozen_charge_rtq3d4_rrmax_freeze.py'
F1 = D / 'sit_bip_0002_r6_5_f1_first_spend_charge_stability.py'
RTQ3D5 = ROOT / 'implementation' / 'redteam' / 'rt_q3d5_e4_floor_first_closure_gate.py'
# Effective first-spend charges printed in the F1 (T2319) receipt, identical in all 3 runs.
F1_ANCHORS = {'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678,
              'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629}
Q31 = ('QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake')
CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:200]))
    return ok


def sha(p):
    try:
        return hashlib.sha256(Path(p).read_bytes()).hexdigest()[:16]
    except Exception:
        return None


def literal(path, name):
    try:
        tree = ast.parse(Path(path).read_text(encoding='utf-8'))
    except Exception:
        return None
    for node in tree.body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name) and node.targets[0].id == name):
            try:
                return ast.literal_eval(node.value)
            except Exception:
                return None
    return None


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def json_block(text):
    lines = text.splitlines()
    a = lines.index('{')
    b = len(lines) - 1 - lines[::-1].index('}')
    return json.loads(chr(10).join(lines[a:b + 1]))


def run(path, timeout):
    p = subprocess.run([sys.executable, str(path)], cwd=str(ROOT), capture_output=True, text=True,
                       timeout=timeout)
    rep = None
    try:
        rep = json_block(p.stdout)
    except Exception:
        pass
    return p.returncode, rep, p.stdout[-400:]


def finish(report, T0):
    report.update(checks_passed=len(CHECKS) - len(FAILS), checks_total=len(CHECKS), failures=FAILS,
                  runtime_s=round(time.time() - T0, 2))
    print(json.dumps(report, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-F2 | %s | %d/%d checks | %s' % (
        'PASS' if not FAILS else 'FAIL', report.get('verdict'), len(CHECKS) - len(FAILS), len(CHECKS),
        report.get('line', '')))
    sys.exit(0 if not FAILS else 1)


def main():
    T0 = time.time()
    report = {'gate': 'SIT-BIP-0002 R6.5-F2 (timing-free first-spend charge rule)',
              'rule': 'C_ref = FROZEN_REF; C_first = max(cs(sig)+sig+cs(pk)+pk, FROZEN_REF); no timing input',
              'source_sha256_16': {k: sha(v) for k, v in
                                   {'E2': E2, 'E4': E4, 'E6': E6, 'F1': F1, 'RTQ3D5': RTQ3D5}.items()}}
    ck('sources_present', all(report['source_sha256_16'].values()), report['source_sha256_16'])
    frozen = literal(E4, 'FROZEN_REF')
    expect = literal(E6, 'EXPECT_T2302')
    ck('e4_frozen_10', isinstance(frozen, dict) and len(frozen) == 10, frozen)
    ck('e4_equals_e6', frozen == expect, {'e4': frozen, 'e6': expect})
    ck('no_q31_priced', isinstance(frozen, dict) and not any(a in frozen for a in Q31))
    if FAILS:
        report['verdict'] = 'F2_INPUT_INVALID'
        finish(report, T0)
    frozen = {str(k): int(v) for k, v in frozen.items()}

    import oqs
    en = set(oqs.get_enabled_sig_mechanisms())
    ck('all_enabled', all(a in en for a in frozen), [a for a in frozen if a not in en])
    if FAILS:
        report['verdict'] = 'F2_INPUT_INVALID'
        finish(report, T0)
    table = {}
    for a in sorted(frozen, key=frozen.get):
        with oqs.Signature(a) as s:
            d = s.details
        sl, pl = int(d['length_signature']), int(d['length_public_key'])
        wr = cs(sl) + sl
        wf = wr + cs(pl) + pl
        table[a] = {'sig_B': sl, 'pk_B': pl, 'witness_ref_B': wr, 'witness_first_B': wf,
                    'frozen_ref_wu': frozen[a], 'C_first_wu': max(wf, frozen[a]),
                    'binding': 'bytes' if wf > frozen[a] else 'frozen_ref'}
        ck('ref_covers_sig_witness:' + a, frozen[a] >= wr, (frozen[a], wr))
    for a, v in F1_ANCHORS.items():
        ck('f1_anchor:' + a, a in table and table[a]['C_first_wu'] == v,
           (v, table.get(a, {}).get('C_first_wu')))

    rc, e2, tail = run(E2, 900)
    ck('e2_rc0', rc == 0, tail)
    e2rows = {}
    for r in (e2 or {}).get('table', []):
        try:
            e2rows[r['alg']] = int(r['charge_first_e2_wu'])
        except Exception:
            pass
    ck('e2_rows_10', sorted(e2rows) == sorted(frozen), sorted(e2rows))
    e2_mismatch, e2_raw_below = [], []
    for a, t in table.items():
        if a not in e2rows:
            continue
        eff = max(e2rows[a], frozen[a])
        t['e2_live_first_wu'] = e2rows[a]
        t['e2_effective_first_wu'] = eff
        if eff != t['C_first_wu']:
            e2_mismatch.append((a, eff, t['C_first_wu']))
        if e2rows[a] < t['C_first_wu']:
            e2_raw_below.append((a, e2rows[a], t['C_first_wu']))
    ck('e2_effective_equals_floor_10_of_10', not e2_mismatch, e2_mismatch)

    rc5, r5, tail5 = run(RTQ3D5, 1500)
    ck('rtq3d5_rc0', rc5 == 0, tail5)
    r5rows = {t['alg']: t for t in (r5 or {}).get('table', []) if 'alg' in t}
    ck('rtq3d5_rows_10', sorted(r5rows) == sorted(frozen), sorted(r5rows))
    r5_mismatch = [(a, r5rows[a].get('floor_first_wu'), table[a]['C_first_wu'])
                   for a in table if a in r5rows and r5rows[a].get('floor_first_wu') != table[a]['C_first_wu']]
    ck('rtq3d5_floor_equals_f2_table', not r5_mismatch, r5_mismatch)
    token = (r5 or {}).get('token')
    ck('rtq3d5_token_closed', token == 'RTQ3D5_E4_CLOSED', {'token': token, 'gates': (r5 or {}).get('gates')})
    report['rtq3d5'] = {'token': token, 'gates': (r5 or {}).get('gates'), 'worst': (r5 or {}).get('worst'),
                        'breaks': (r5 or {}).get('breaks'), 'control_noise': (r5 or {}).get('control_noise'),
                        'z3': (r5 or {}).get('z3'), 'notes': (r5 or {}).get('notes')}

    verdict = ('F2_TIMING_FREE_FIRST_RULE_ADOPTED_RTQ3D5_CLOSED' if not FAILS
               else 'F2_RULE_NOT_ADOPTED')
    report.update({
        'verdict': verdict, 'table': table,
        'FROZEN_FIRST_derived': {a: t['C_first_wu'] for a, t in table.items()},
        'binding_counts': {'bytes': sum(t['binding'] == 'bytes' for t in table.values()),
                           'frozen_ref': sum(t['binding'] == 'frozen_ref' for t in table.values())},
        'e2_live_first_below_floor_reported_only': e2_raw_below,
        'scope': 'Byte floors from liboqs parameter sizes; one unchanged E2 run on one host; RT-Q3D.5 run unchanged (one pinned core, native OQS_SIG_verify). Reference charges unchanged. q31 profiles stay unpriced. Price-only; enables nothing; 0 consensus bytes; v1.2 frozen.'})
    report['line'] = 'floor==E2eff %d/10 | F1 anchors %d/5 | RT-Q3D.5 floor match %s | token %s | bytes-bound %d, ref-bound %d' % (
        10 - len(e2_mismatch), sum(1 for a, v in F1_ANCHORS.items() if table.get(a, {}).get('C_first_wu') == v),
        not r5_mismatch, token, report['binding_counts']['bytes'], report['binding_counts']['frozen_ref'])
    finish(report, T0)


if __name__ == '__main__':
    main()

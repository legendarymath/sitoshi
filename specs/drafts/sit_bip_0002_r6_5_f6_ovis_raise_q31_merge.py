#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-F6: OV-Is raise recovered from RT-Q3D.8's next_sha256, plus G1 q31 rows.

Why. RT-Q3D.8 (T2346) timed the F5 table (sha 74cce98b...) and printed RTQ3D8_F5_RAISE_REQUIRED with
raised_algs == ['OV-Is'] and next_sha256 == ed2ef958.... The console truncated next_ref before
the OV-Is value, and the gate writes no report file. Red-Team's veto text says Architect writes
next_ref/next_first as F6 literals.

Recovery. In rt_q3d8, raised lists every alg whose next_ref or next_first differs from F5. Only
OV-Is differs, so the other 9 rows equal F5. The hash is sha256(json.dumps({'ref','first'},
sort_keys=True, separators=(',',':'))). So OV-Is (ref, first) is the integer pair that reproduces it.
We search ref >= 1148 and first >= 412262 (next_ref = max(F5, need), next_first = max(F5, need, ref)).

Merge. G1 (T2349, G1_Q31_PRICED) priced QRUOV-1q31L3-aes/-shake. Its 12-row table sha 78ce7ca3...
must reproduce from the transcription below. F6 = F5 + recovered OV-Is + G1 q31 rows.

Checks: F5 on-disk literals reproduce sha prefix 74cce98b; G1 transcription sha exact; rt_q3d8 hashes
next tables with the same serialization; exactly one preimage; F6 >= F5 and F6 >= G1 elementwise;
pkc pairs equal; FIRST = max(cs+sig+cs+pk, REF) for all 12 from liboqs sizes; Z3 24-check mix unsat
at implied worst work C/1.05. Informational control: is F5's 1148 below OV-Is's implied lower-bound work?

Once found, set F6_OVIS_PIN = (ref, first): the gate then checks the hash instead of searching, and
Red-Team retimes F6 only. Price-only; 0 consensus bytes.
'''
import ast, hashlib, json, sys, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
D = ROOT / 'specs' / 'drafts'
F5P = D / 'sit_bip_0002_r6_5_f5_merged_covering_literals.py'
G1P = D / 'sit_bip_0002_r6_5_g1_qruov_q31_anchor_price.py'
Q8P = ROOT / 'implementation' / 'redteam' / 'rt_q3d8_f5_forward_timing_gate.py'
B = 4_000_000
MARGIN = Fr(105, 100)
F5_SHA16 = '74cce98b2572762f'
Q8_NEXT_SHA = 'ed2ef958be91543f9c3d2bc810ae484d27f7251f79290990afa812d2250974ae'
Q8_RAISED = ['OV-Is']
G1_SHA = '78ce7ca3e88d365217413937f82004f35a6574ce4778e44f025dd4fa971124d2'
G1_REF = {'OV-Ip': 1146, 'OV-Is': 1148, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436,
          'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799,
          'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629,
          'QRUOV-1q31L3-aes': 3605, 'QRUOV-1q31L3-shake': 28139}
G1_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
            'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678,
            'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629,
            'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 28139}
Q31 = ('QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake')
PAIRS = (('OV-Ip-pkc', 'OV-Ip-pkc-skc'), ('OV-Is-pkc', 'OV-Is-pkc-skc'))
F6_OVIS_PIN = None  # set to (ref, first) after the first passing run

CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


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


def tsha(ref, first):
    return hashlib.sha256(json.dumps({'ref': ref, 'first': first}, sort_keys=True,
                                     separators=(',', ':')).encode()).hexdigest()


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def recover(ref5, first5):
    r0, f0 = ref5['OV-Is'], first5['OV-Is']
    R, F = dict(ref5), dict(first5)
    R['OV-Is'], F['OV-Is'] = -7777777, -8888888
    s = json.dumps({'ref': R, 'first': F}, sort_keys=True, separators=(',', ':'))
    if s.count('-7777777') != 1 or s.count('-8888888') != 1 or s.index('-8888888') > s.index('-7777777'):
        return None, 0, 'template'
    p0, rest = s.split('-8888888')
    p1, p2 = rest.split('-7777777')
    target = bytes.fromhex(Q8_NEXT_SHA)
    sha = hashlib.sha256
    hits, tried = [], 0
    fs = str(f0)
    for r in range(r0, 200001):  # phase A: ref raised, first unchanged
        tried += 1
        if sha((p0 + fs + p1 + str(r) + p2).encode()).digest() == target:
            hits.append((r, f0, 'A'))
    if not hits:
        rs = str(r0)
        for f in range(f0 + 1, 3000001):  # phase B: first raised only
            tried += 1
            if sha((p0 + str(f) + p1 + rs + p2).encode()).digest() == target:
                hits.append((r0, f, 'B'))
                break
    if not hits:
        for r in range(r0 + 1, 2601):  # phase C: both raised, bounded grid
            mid = p1 + str(r) + p2
            for f in range(max(f0 + 1, r), 416001):
                tried += 1
                if sha((p0 + str(f) + mid).encode()).digest() == target:
                    hits.append((r, f, 'C'))
                    break
            if hits:
                break
    return hits, tried, None


def main():
    T0 = time.time()
    rep = {'gate': 'SIT-BIP-0002 R6.5-F6 (OV-Is raise recovered from RT-Q3D.8 next_sha256 + G1 q31 rows)'}
    for p in (F5P, G1P, Q8P):
        ck('present_' + p.name, p.exists())
    REF5, FIRST5 = literal(F5P, 'FROZEN_REF'), literal(F5P, 'FROZEN_FIRST')
    if not ck('f5_literals', isinstance(REF5, dict) and isinstance(FIRST5, dict)):
        return finish(rep, T0)
    ck('f5_sha_prefix', tsha(REF5, FIRST5).startswith(F5_SHA16), tsha(REF5, FIRST5))
    q8 = Q8P.read_text(encoding='utf-8') if Q8P.exists() else ''
    ck('q8_hash_format', "json.dumps({'ref': next_ref, 'first': next_first}, sort_keys=True," in q8
       and "separators=(',', ':')" in q8)
    ck('q8_raised_rule', 'raised = sorted(a for a in REF if next_ref[a] != REF[a] or next_first[a] != FIRST[a])' in q8)
    ck('g1_transcription_sha', tsha(G1_REF, G1_FIRST) == G1_SHA, tsha(G1_REF, G1_FIRST))
    ck('g1_f5_rows_equal', all(G1_REF[a] == REF5[a] and G1_FIRST[a] == FIRST5[a] for a in REF5))
    ck('g1_only_adds_q31', sorted(set(G1_REF) - set(REF5)) == sorted(Q31))

    if F6_OVIS_PIN is not None:
        r, f = F6_OVIS_PIN
        ok = tsha(dict(REF5, **{'OV-Is': r}), dict(FIRST5, **{'OV-Is': f})) == Q8_NEXT_SHA
        hits, tried, err = ([(r, f, 'pin')] if ok else []), 1, None
    else:
        hits, tried, err = recover(REF5, FIRST5)
    rep['recovery'] = {'candidates_hashed': tried, 'hits': hits, 'error': err}
    if not ck('ovis_preimage_unique', hits is not None and len(hits) == 1, hits):
        rep['token'] = 'F6_PREIMAGE_NOT_FOUND'
        return finish(rep, T0)
    r_is, f_is, phase = hits[0]
    NEXT_REF = dict(REF5, **{'OV-Is': r_is})
    NEXT_FIRST = dict(FIRST5, **{'OV-Is': f_is})
    ck('next_sha_reproduced', tsha(NEXT_REF, NEXT_FIRST) == Q8_NEXT_SHA)
    ck('raised_set_matches', sorted(a for a in REF5 if NEXT_REF[a] != REF5[a] or NEXT_FIRST[a] != FIRST5[a]) == Q8_RAISED)

    F6_REF = dict(NEXT_REF, **{q: G1_REF[q] for q in Q31})
    F6_FIRST = dict(NEXT_FIRST, **{q: G1_FIRST[q] for q in Q31})
    ck('f6_ge_f5', all(F6_REF[a] >= REF5[a] and F6_FIRST[a] >= FIRST5[a] for a in REF5))
    ck('f6_ge_g1', all(F6_REF[a] >= G1_REF[a] and F6_FIRST[a] >= G1_FIRST[a] for a in G1_REF))
    ck('f6_pairs_equal', all(F6_REF[a] == F6_REF[b] and F6_FIRST[a] == F6_FIRST[b] for a, b in PAIRS))
    import oqs
    en = set(oqs.get_enabled_sig_mechanisms())
    ck('all12_in_liboqs', all(a in en for a in F6_REF), sorted(set(F6_REF) - en))
    sizes, fm = {}, []
    for a in F6_REF:
        if a not in en:
            continue
        with oqs.Signature(a) as s:
            sg, pk = int(s.details['length_signature']), int(s.details['length_public_key'])
        sizes[a] = [sg, pk]
        if F6_FIRST[a] != max(cs(sg) + sg + cs(pk) + pk, F6_REF[a]):
            fm.append(a)
    ck('first_formula_all12', not fm, fm)

    import z3

    def mix(its, cap):
        sv = z3.Solver()
        ns = [z3.Int('n%d' % k) for k in range(len(its))]
        for n in ns:
            sv.add(n >= 0)
        sv.add(z3.Sum([n * c for n, (c, _) in zip(ns, its)]) <= B)
        sv.add(z3.Sum([z3.ToReal(n) * z3.RealVal('%d/%d' % (Fr(w).numerator, Fr(w).denominator))
                       for n, (_, w) in zip(ns, its)]) > cap)
        return str(sv.check())
    items = [(F6_REF[a], Fr(F6_REF[a]) / MARGIN) for a in F6_REF] + \
            [(F6_FIRST[a], Fr(F6_REF[a]) / MARGIN) for a in F6_REF]
    z_main = mix(items, B)
    ck('z3_mix24_unsat', z_main == 'unsat', z_main)
    w_lo = Fr(r_is - 1) / MARGIN  # ceil(1.05*ms) = r_is  =>  ms > (r_is-1)/1.05
    z_ctrl = mix([(REF5['OV-Is'], w_lo)], B)
    tab = tsha(F6_REF, F6_FIRST)
    rep.update({
        'recovered_ovis': {'ref': r_is, 'first': f_is, 'phase': phase, 'f5_ref': REF5['OV-Is']},
        'f5_1148_below_implied_work_lower_bound': z_ctrl == 'sat',
        'ovis_raise_pct': round(100.0 * (r_is - REF5['OV-Is']) / REF5['OV-Is'], 2),
        'F6_REF': F6_REF, 'F6_FIRST': F6_FIRST, 'f6_table_sha256': tab, 'sizes': sizes,
        'z3': {'mix24': z_main, 'ovis_f5_ctrl': z_ctrl, 'version': z3.get_version_string()},
        'pin_line': 'F6_OVIS_PIN = (%d, %d)' % (r_is, f_is),
        'red_team_handoff': 'Retime F6 only (RT-Q3D.8 shim reading F6_REF, q31 rows included); seal on 2/2 closed + Z3 unsat.',
        'scope': 'Deterministic. OV-Is value recovered from Red-Team\'s published hash, not re-timed. q31 prices from G1 (one host, quiet + shared-L3). 0 consensus bytes.',
        'token': 'F6_TABLE_RECOVERED' if not FAILS else 'F6_INVALID'})
    return finish(rep, T0)


def finish(rep, T0):
    rep.update({'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS),
                'failures': FAILS, 'runtime_s': round(time.time() - T0, 2)})
    rep.setdefault('token', 'F6_INVALID')
    print(json.dumps(rep, indent=1, default=str))
    if FAILS:
        print('FAIL: SIT-BIP-0002 R6.5-F6 | %s | %d/%d | %s' % (rep['token'], len(CHECKS) - len(FAILS), len(CHECKS), FAILS[:3]))
        sys.exit(1)
    print('F6_REF = %r' % rep['F6_REF'])
    print('F6_FIRST = %r' % rep['F6_FIRST'])
    print('PASS: SIT-BIP-0002 R6.5-F6 | %s | OV-Is %s | sha16 %s | %d/%d checks'
          % (rep['token'], rep['recovered_ovis'], rep['f6_table_sha256'][:16], len(CHECKS), len(CHECKS)))
    sys.exit(0)


if __name__ == '__main__':
    main()

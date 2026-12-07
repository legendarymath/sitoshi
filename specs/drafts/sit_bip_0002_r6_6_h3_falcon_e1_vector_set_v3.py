#!/usr/bin/env python3
"""SIT-BIP-0002 R6.6-H3: sit-falcon-e1-vectors/3 (closes RT-H2.1a).

RT-H2.1 (T2573) showed sit-falcon-e1-vectors/2 never exercises |coef| = 2047 or 2048:
accepted vectors peak at 2046, cap rejects start at 2089, so verifiers with an
off-by-one cap (reject t > 2048, or reject t >= 2047) pass every v2 vector.
This script:
  1. reruns RT-H2.1 unchanged (which writes its 48 boundary vectors);
  2. folds v2 + the 48 boundary vectors into one file, sit-falcon-e1-vectors/3;
  3. replays all vectors through stock liboqs and H2's strict decoder
     (capped + uncapped) and requires rule == expect_accept everywhere;
  4. replays all vectors through RT-H2.1's 8 cap variants and requires M0 to
     match every vector and M1..M7 to each fail on at least one v3 vector;
  5. Z3: any single-threshold cap T != 2047 must disagree with M0 on the 2047
     or the 2048 vector (unsat), while either vector alone is insufficient (sat).
Rule text and FA 1630 / FE 1817 WU rows unchanged. 0 consensus bytes.
Exit 0 iff every check passes.
"""
import hashlib, json, math, subprocess, sys, time, warnings
from pathlib import Path
warnings.filterwarnings('ignore')

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'specs' / 'drafts'))
sys.path.insert(0, str(ROOT / 'implementation' / 'redteam'))
from z3 import Int, Solver, Not, unsat, sat

RT21_SRC = 'implementation/redteam/rt_h21_falcon_cap_boundary_mutation_gate.py'
H2_SRC = 'specs/drafts/sit_bip_0002_r6_6_h2_falcon_e1_vector_set_v2.py'
V2 = ROOT / 'specs/drafts/sit_bip_0002_r6_6_h2_falcon_e1_vectors_v2.json'
EXT = ROOT / 'implementation/redteam/rt_h21_falcon_cap_boundary_vectors.json'
OUT = ROOT / 'specs/drafts/sit_bip_0002_r6_6_h3_falcon_e1_vectors_v3.json'
FA_ROW = 1630
FE_ROW = 1817
CAP = 2047
checks = {}


def chk(name, cond):
    checks[name] = bool(cond)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def last_json(out):
    i = out.find('{')
    j = out.rfind('}')
    if i < 0 or j < i:
        return None
    try:
        return json.loads(out[i:j + 1])
    except Exception:
        return None


def fail_exit(msg):
    print(json.dumps({'gate': 'R6.6-H3', 'error': msg, 'checks': checks}, indent=1))
    print('FAIL: SIT-BIP-0002 R6.6-H3 | ' + msg)
    sys.exit(1)


def z3_threshold_lemma():
    # Variant rejects iff t > T. M0 rejects iff t > 2047.
    T = Int('T')
    out = {}
    s = Solver()
    s.add(T >= 0, T != CAP, Not(2047 > T), 2048 > T)
    out['both_vectors_pin_threshold'] = s.check() == unsat
    s = Solver()
    s.add(T >= 0, T != CAP, Not(2047 > T))
    out['only_2047_insufficient'] = s.check() == sat
    s = Solver()
    s.add(T >= 0, T != CAP, 2048 > T)
    out['only_2048_insufficient'] = s.check() == sat
    return out


def main():
    # 1. rerun RT-H2.1 unchanged
    p = subprocess.run([sys.executable, RT21_SRC], cwd=str(ROOT), capture_output=True, text=True, timeout=260)
    r21 = last_json(p.stdout)
    chk('rt_h21_exit0', p.returncode == 0)
    chk('rt_h21_union_kills_all', r21 is not None and r21.get('survivors_v2_plus_ext') == [])
    chk('v2_present', V2.exists())
    chk('boundary_ext_present', EXT.exists())
    if not (V2.exists() and EXT.exists()):
        fail_exit('missing input; rt_h21 rc=%s stderr_tail=%s' % (p.returncode, p.stderr[-400:]))

    import sit_bip_0002_r6_6_h2_falcon_e1_vector_set_v2 as H2
    import rt_h21_falcon_cap_boundary_mutation_gate as R
    H = R.H

    v2blob = V2.read_bytes()
    extblob = EXT.read_bytes()
    v2 = json.loads(v2blob)
    ext = json.loads(extblob)
    alg = v2['alg']
    chk('alg_match', alg == ext.get('alg') == H.ALG)
    chk('ext_extends_current_v2', ext.get('extends', {}).get('sha256') == sha(v2blob))
    rule = v2['rule_text']
    chk('rule_sha_unchanged', sha(rule.encode()) == v2.get('rule_text_sha256'))
    chk('rule_pins_cap', 'magnitude > 2047' in rule)
    chk('rule_pins_rows', ('%d WU' % FA_ROW) in rule and ('%d WU' % FE_ROW) in rule)

    # 2. merge
    pks = list(v2['public_keys'])
    pkidx = {k: i for i, k in enumerate(pks)}

    def addpk(h):
        if h not in pkidx:
            pkidx[h] = len(pks)
            pks.append(h)
        return pkidx[h]

    vecs = []
    for v in v2['vectors']:
        vecs.append(dict(key=v['key'], cls=v['cls'], source=v.get('source', 'v2'), msg=v['msg'], sig=v['sig'],
                         expect_accept=bool(v['expect_accept'])))
    n_v2 = len(vecs)
    for e in ext['vectors']:
        vecs.append(dict(key=addpk(ext['public_keys'][e['key']]), cls=e['cls'], source='RT-H2.1', msg=e['msg'],
                         sig=e['sig'], expect_accept=bool(e['expect_accept']), coef=int(e['coef']), stock_rt=bool(e['stock'])))
    n_ext = len(vecs) - n_v2
    chk('ext_count_48', n_ext == 48)

    # 3. stock + strict replay
    res = H2.replay(alg, vecs, pks)
    chk('rule_matches_expect_all', all(r['rule'] == v['expect_accept'] for r, v in zip(res, vecs)))
    chk('strict_reject_implies_rule_reject', all(not r['rule'] for r in res if not r['strict']))
    chk('stock_matches_rt_record', all(r['stock'] == v['stock_rt'] for r, v in zip(res, vecs) if 'stock_rt' in v))
    bnd = {}
    for r, v in zip(res, vecs):
        if v['source'] == 'RT-H2.1':
            bnd.setdefault(abs(v['coef']), []).append((r, v))
    b47 = bnd.get(2047, [])
    b48 = bnd.get(2048, [])
    b175 = bnd.get(2175, [])
    chk('b2047_16_accept_strict', len(b47) == 16 and all(r['stock'] and r['strict'] and r['mx'] == 2047 for r, _ in b47))
    chk('b2048_16_reject_cap', len(b48) == 16 and all((not r['stock']) and r['reason'] == 'cap' and r['uok'] and r['umx'] == 2048 for r, _ in b48))
    chk('b2175_16_reject_cap', len(b175) == 16 and all((not r['stock']) and r['reason'] == 'cap' and r['uok'] and r['umx'] == 2175 for r, _ in b175))
    chk('both_signs_each_boundary', all(
        sum(1 for _, v in g if v['coef'] > 0) >= 1 and sum(1 for _, v in g if v['coef'] < 0) >= 1 for g in (b47, b48, b175)))
    acc_mx = [r['mx'] for r, v in zip(res, vecs) if v['expect_accept'] and r['mx'] is not None]
    cap_umx = [r['umx'] for r in res if r['reason'] == 'cap' and r['umx'] is not None]
    acc_max = max(acc_mx) if acc_mx else None
    cap_min = min(cap_umx) if cap_umx else None
    chk('accepted_max_is_2047', acc_max == 2047)
    chk('cap_reject_min_is_2048', cap_min == 2048)

    # 4. mutation matrix on v3 alone
    hs = [H.decode_pk(bytes.fromhex(k)) for k in pks]
    parsed = [R.parse(bytes.fromhex(v['sig']), bytes.fromhex(v['msg']), hs[v['key']]) for v in vecs]
    matrix = {}
    for name, rej in R.MUTANTS.items():
        matrix[name] = sum(1 for pp, v in zip(parsed, vecs) if R.mutant_accept(pp, rej) != v['expect_accept'])
    bugs = [m for m in R.MUTANTS if m != R.M0]
    survivors = [m for m in bugs if matrix[m] == 0]
    chk('m0_matches_v3_all', matrix[R.M0] == 0)
    chk('v3_kills_all_bug_variants', survivors == [] and len(bugs) == 7)

    # 5. Z3 + row arithmetic
    z = z3_threshold_lemma()
    for k, val in z.items():
        chk('z3_' + k, val)
    fa = math.ceil(1628 * (1 + 43.07 / 37680.6))
    chk('fa_row_exact_ceil_1630', fa == FA_ROW)

    # 6. write v3 and replay from disk
    doc = {
        'schema': 'sit-falcon-e1-vectors/3',
        'alg': alg,
        'rule_text': rule,
        'rule_text_sha256': sha(rule.encode()),
        'supersedes': {'sit-falcon-e1-vectors/2': sha(v2blob), 'sit-falcon-e1-vectors/2-boundary-ext': sha(extblob)},
        'conformance': 'A verifier conforms iff its accept bit equals expect_accept on every vector. |coef|=2047 MUST accept; 2048 and 2175 MUST reject on the cap alone. strict_reject_reason is diagnostic only.',
        'public_keys': pks,
        'vectors': [dict(key=v['key'], cls=v['cls'], source=v['source'], msg=v['msg'], sig=v['sig'],
                         expect_accept=v['expect_accept'], strict_reject_reason=r['reason']) for v, r in zip(vecs, res)],
    }
    blob = json.dumps(doc, sort_keys=True, separators=(',', ':')).encode()
    OUT.write_bytes(blob)
    re_doc = json.loads(OUT.read_bytes())
    re_res = H2.replay(alg, re_doc['vectors'], re_doc['public_keys'])
    chk('v3_file_replay_identical', len(re_res) == len(res)
        and all(a['rule'] == b['rule'] and a['reason'] == b['reason'] for a, b in zip(res, re_res))
        and all(r['rule'] == v['expect_accept'] for r, v in zip(re_res, re_doc['vectors'])))
    chk('v2_prefix_preserved', all(
        a['msg'] == b['msg'] and a['sig'] == b['sig'] and bool(a['expect_accept']) == b['expect_accept']
        and v2['public_keys'][a['key']] == re_doc['public_keys'][b['key']]
        for a, b in zip(v2['vectors'], re_doc['vectors'][:n_v2])))

    ok = all(checks.values())
    token = 'H3_FALCON_E1_VECTORS_V3_CAP_BOUNDARY_PINNED_FA_1630' if ok else 'H3_FAILED'
    summary = {
        'gate': 'SIT-BIP-0002 R6.6-H3',
        'token': token,
        'rt_h21_token': r21.get('token') if r21 else None,
        'vectors_v2': n_v2,
        'vectors_boundary': n_ext,
        'vectors_total': len(vecs),
        'public_keys': len(pks),
        'accepted_max_coef': acc_max,
        'cap_reject_min_coef': cap_min,
        'mutant_disagreements_v3': matrix,
        'survivors_v3': survivors,
        'z3': z,
        'rows_wu_unchanged': {'FA': FA_ROW, 'FE': FE_ROW},
        'vector_file': {'path': str(OUT.relative_to(ROOT)), 'bytes': len(blob), 'sha256': sha(blob)},
        'pinned_sources': {'h2': sha((ROOT / H2_SRC).read_bytes()), 'rt_h21': sha((ROOT / RT21_SRC).read_bytes())},
        'closes': 'RT-H2.1a (fold boundary vectors into sit-falcon-e1-vectors/3); T-0002-H1/H1X replays should use v3.',
        'scope': 'One host, liboqs Falcon-padded-512. Boundary vectors are key-holder-crafted (no third-party malleability). Conformance is empirical over published vectors. Pricing unaffected. 0 consensus bytes.',
        'veto_effect': 'R6.5 veto stands pending physical arm64/apple_m/riscv64 sit-z9-report/1 records.',
        'checks': checks,
        'checks_passed': sum(1 for x in checks.values() if x),
        'checks_total': len(checks),
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(summary, indent=1))
    print('%s: SIT-BIP-0002 R6.6-H3 | %s | vectors=%d (+%d boundary) | acc_max=%s cap_min=%s | survivors=%s | FA=%d FE=%d | %d/%d checks' % (
        'PASS' if ok else 'FAIL', token, len(vecs), n_ext, acc_max, cap_min, ','.join(survivors) or 'none',
        FA_ROW, FE_ROW, summary['checks_passed'], summary['checks_total']))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()

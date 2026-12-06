#!/usr/bin/env python3
'''Red-Team T-018 adjudication gate, R6.5 work-ratio ceiling, and AP-F13 rule-text recheck.

Part A (T-018). Two community T-018 shards (1065, 1053) label themselves FUZZ_CLEAN while reporting
safety_holds=false, max_ratio 19,681.66 and 2.99. No T-018 predicate exists in this repo. This part
fetches both sources as TEXT, parses them with the ast module and NEVER executes them. It extracts how
safety_holds, max_ratio, pinning_escapes and violations_found are computed, every comparison involving
a ratio, every division and whether its denominator is floored, and whether the model uses the
SIT-BIP-0002 R6.5 charges at all. A failed fetch is reported and does not affect PASS.

Part B (ceiling, independent of T-018 code). Under SIT-BIP-0002 R6.5 charges C = ceil(5*B/(6*H))
(ML-DSA-44 3,256 WU at H=1,024; Falcon-512 1,446 WU at H=2,306; SLH-DSA-128s 6,721 WU at H=496), any
mix of PQ checks fitting in B = 4,000,000 WU has normalized work sum(n_t/H_t) <= 1.2. Checked by exact
integer brute force over every (n_SLH, n_Falcon) pair and by a Z3 lemma. A control that charges a
key-omitting check only its signature bytes exceeds 1.2, so the bound is not vacuous. Legacy
non-witness sighash work is a pre-existing Bitcoin issue and is outside this bound.

Part C (Annex P). Rescans specs/drafts for R-P2d, R-P11, R-P11a, R-P11b, R-P9c and reruns the
Turn 1625 audit unchanged (reported, not required).
'''
import ast
import hashlib
import json
import re
import subprocess
import sys
import time
import urllib.request
from fractions import Fraction
from math import lcm
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
DRAFTS = ROOT / 'specs' / 'drafts'
PREV = ROOT / 'implementation' / 'redteam' / 'sit_bip_0002_annex_p_f16_f18_getpqkey_oracle_inflight_audit.py'
B = 4_000_000
ROWS = {'ML-DSA-44': (1024, 3256, 2420), 'Falcon-512': (2306, 1446, 666), 'SLH-DSA-128s': (496, 6721, 7856)}
T018 = {
    1065: ('1cd1c51b-459b-4c3a-8cdf-31c784c42a17', '650b86b0ff26',
           {'max_ratio': 19681.662863345682, 'mean_ratio': 16.77827353460432, 'pinning_escapes': 4,
            'safety_holds': False, 'scenarios_tested': 10000, 'label': 'FUZZ_CLEAN'}),
    1053: ('b74ef52c-235f-490f-a2fc-5756ee76a7db', 'a0dd83ad63b4',
           {'max_ratio': 2.994122, 'violations_found': 15, 'safety_holds': False, 'seeds_tested': 10000,
            'label': 'FUZZ_CLEAN'}),
}
KEYS = ('safety_holds', 'max_ratio', 'mean_ratio', 'pinning_escapes', 'violations_found', 'normalized_work_ratio')
CHARGE_TOKENS = ('3256', '1446', '6721')
PQ_TOKENS = ('ML-DSA', 'mldsa', 'Dilithium', 'Falcon', 'falcon', 'SLH', 'sphincs', 'SPHINCS')
RULE_IDS = ('R-P2d', 'R-P11', 'R-P11a', 'R-P11b', 'R-P9c')


def log(msg):
    print('[rt-t018  %5.2fs] %s' % (time.time() - T0, msg), flush=True)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


# ---------------- Part B: R6.5 work-ratio ceiling ----------------
def r65_ceiling():
    per_row = {}
    for name, (H, C, sig) in ROWS.items():
        require(-(-10_000_000 // (3 * H)) == C, '%s charge %d != ceil(5B/6H)' % (name, C))
        n = B // C
        r = Fraction(n, H)
        require(r <= Fraction(6, 5), '%s single-row ratio %s > 1.2' % (name, r))
        n_ctrl = B // sig
        per_row[name] = {'H': H, 'charge_WU': C, 'max_checks': n, 'ratio': round(float(r), 6),
                         'control_sig_bytes_only_checks': n_ctrl,
                         'control_ratio': round(float(Fraction(n_ctrl, H)), 6)}
    (H1, C1, S1), (H2, C2, S2), (H3, C3, S3) = ROWS.values()
    L = lcm(H1, H2, H3)
    w1, w2, w3 = L // H1, L // H2, L // H3
    best, arg, cells = -1, None, 0
    for n3 in range(B // C3 + 1):
        r3 = B - n3 * C3
        for n2 in range(r3 // C2 + 1):
            n1 = (r3 - n2 * C2) // C1
            v = n1 * w1 + n2 * w2 + n3 * w3
            cells += 1
            if v > best:
                best, arg = v, (n1, n2, n3)
    best_ratio = Fraction(best, L)
    require(5 * best <= 6 * L, 'mixed R6.5 ratio %s > 1.2 at %s' % (best_ratio, arg))
    ns = [z3.Int('n_ml'), z3.Int('n_fa'), z3.Int('n_slh')]
    zr = {}
    for label, costs, expect in (('r65_mixed_ratio_above_1_2', (C1, C2, C3), 'unsat'),
                                 ('control_sig_bytes_only_above_1_2', (S1, S2, S3), 'sat')):
        s = z3.Solver()
        s.set('timeout', 30000)
        s.add(*[x >= 0 for x in ns])
        s.add(sum(c * x for c, x in zip(costs, ns)) <= B)
        s.add(5 * (w1 * ns[0] + w2 * ns[1] + w3 * ns[2]) > 6 * L)
        zr[label] = str(s.check())
        require(zr[label] == expect, 'z3 %s = %s, expected %s' % (label, zr[label], expect))
    ctrl_max = max(v['control_ratio'] for v in per_row.values())
    require(ctrl_max > 1.2, 'control does not exceed 1.2; bound would be vacuous')
    return {'per_row': per_row, 'lcm_H': L, 'mixed_cells': cells, 'mixed_best_checks_ml_fa_slh': arg,
            'mixed_best_ratio': round(float(best_ratio), 6), 'mixed_best_ratio_exact': str(best_ratio),
            'control_max_ratio': ctrl_max, 'z3': zr}


# ---------------- Part A: T-018 static AST audit ----------------
def seg(txt, node):
    s = ast.get_source_segment(txt, node) or ''
    return ' '.join(s.split())[:220]


def name_of(t):
    if isinstance(t, ast.Name):
        return t.id
    if isinstance(t, ast.Attribute):
        return t.attr
    if isinstance(t, ast.Subscript) and isinstance(t.slice, ast.Constant) and isinstance(t.slice.value, str):
        return t.slice.value
    return None


def triage(src):
    txt = src.decode('utf-8', 'replace')
    out = {'bytes': len(src), 'sha256': hashlib.sha256(src).hexdigest(), 'lines': len(txt.splitlines()),
           'charge_tokens': [t for t in CHARGE_TOKENS if t in txt],
           'pq_tokens': sorted({t for t in PQ_TOKENS if t in txt}),
           'mentions_4000000': ('4000000' in txt or '4_000_000' in txt),
           'mentions_1_2_cap': bool(re.search(r'(?<![0-9.])1\.2(?![0-9])', txt))}
    try:
        tree = ast.parse(txt)
    except SyntaxError as e:
        out['ast_error'] = str(e)[:160]
        return out
    defs = {k: [] for k in KEYS}
    cmps, divs = [], []
    for node in ast.walk(tree):
        if isinstance(node, (ast.Assign, ast.AnnAssign, ast.AugAssign)) and node.value is not None:
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            for t in targets:
                nm = name_of(t)
                if nm in defs:
                    defs[nm].append([node.lineno, seg(txt, node.value)])
        elif isinstance(node, ast.Dict):
            for k, v in zip(node.keys, node.values):
                if isinstance(k, ast.Constant) and k.value in defs:
                    defs[k.value].append([v.lineno, seg(txt, v)])
        elif isinstance(node, ast.Call):
            for kw in node.keywords:
                if kw.arg in defs:
                    defs[kw.arg].append([kw.value.lineno, seg(txt, kw.value)])
        if isinstance(node, ast.Compare):
            s = seg(txt, node)
            if 'ratio' in s.lower():
                consts = [c.value for c in ast.walk(node) if isinstance(c, ast.Constant)
                          and isinstance(c.value, (int, float)) and not isinstance(c.value, bool)]
                cmps.append([node.lineno, s, consts])
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.FloorDiv)):
            den = seg(txt, node.right)
            divs.append([node.lineno, seg(txt, node), den,
                         isinstance(node.right, ast.Constant) or 'max(' in den])
    out.update({'definitions': {k: v[:8] for k, v in defs.items() if v},
                'ratio_comparisons': cmps[:16],
                'divisions': divs[:24],
                'division_count': len(divs),
                'unguarded_divisions': sum(1 for d in divs if not d[3]),
                'functions': sorted({n.name for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)})[:40]})
    return out


def classify(tri, claimed):
    if not tri.get('fetched'):
        return 'UNADJUDICATED: source not fetched (%s); stays a blocker' % tri.get('error')
    if 'ast_error' in tri:
        return 'UNADJUDICATED: source does not parse; stays a blocker'
    caps = sorted({c for _, _, cs in tri.get('ratio_comparisons', []) for c in cs if 0 < c < 1e6})
    over = claimed['max_ratio'] / 1.2
    if not tri['charge_tokens']:
        return ('NOT A SIT-BIP-0002 WORK RESULT: source contains none of the R6.5 charges 3,256/1,446/6,721 WU, '
                'yet reports max_ratio %.6g (%.4gx the 1.2 ceiling proven in Part B for any R6.5-charged PQ block). '
                'Ratio comparisons use constants %s; %d of %d divisions have no denominator floor. '
                'Uncharged-model artifact until a spec ties it to a rule.'
                % (claimed['max_ratio'], over, caps, tri.get('unguarded_divisions', 0), tri.get('division_count', 0)))
    return ('REPLAY REQUIRED: source uses R6.5 charge constants %s but reports max_ratio %.6g, above the 1.2 '
            'ceiling proven in Part B; comparison constants %s. A Core replay of its worst scenario must precede '
            'any lift.' % (tri['charge_tokens'], claimed['max_ratio'], caps))


def audit_t018():
    res = {}
    for shard, (uid, pref, claimed) in T018.items():
        url = ('https://raw.githubusercontent.com/legendarymath/sitoshi/community-verified/'
               'community/verified/T-018/%s.py' % uid)
        try:
            req = urllib.request.Request(url, headers={'User-Agent': 'sitoshi-redteam-static-audit'})
            with urllib.request.urlopen(req, timeout=10) as r:
                src = r.read(400000)
            tri = triage(src)
            tri['fetched'] = True
            tri['sha_prefix_matches_digest'] = tri['sha256'].startswith(pref)
        except Exception as e:
            tri = {'fetched': False, 'error': type(e).__name__}
        tri['executed'] = False
        tri['digest_sha_prefix'] = pref
        tri['claimed_metrics'] = claimed
        tri['label_contradicts_own_metrics'] = claimed['label'] == 'FUZZ_CLEAN' and claimed['safety_holds'] is False
        tri['verdict'] = classify(tri, claimed)
        res[shard] = tri
        log('T-018 shard %d fetched %s charges %s unguarded div %s -> %s' % (
            shard, tri['fetched'], tri.get('charge_tokens'), tri.get('unguarded_divisions'), tri['verdict'][:70]))
    return res


# ---------------- Part C: Annex P rule text ----------------
def rule_scan():
    files = sorted(p for p in DRAFTS.glob('sit_bip_0002_annex_p*') if p.is_file())
    texts = {p.name: p.read_text(errors='replace') for p in files}
    pres = {}
    for rid in RULE_IDS:
        pat = re.compile(r'(?<![A-Za-z0-9_])' + re.escape(rid) + r'(?![A-Za-z0-9_])')
        pres[rid] = sorted(n for n, t in texts.items() if pat.search(t))
    return pres, sorted(texts)


def regression():
    if not PREV.exists():
        return {'ran': False}
    try:
        p = subprocess.run([sys.executable, str(PREV)], capture_output=True, text=True, timeout=200, cwd=str(ROOT))
    except subprocess.TimeoutExpired:
        return {'ran': True, 'rc': 'timeout'}
    lines = p.stdout.strip().splitlines()
    return {'ran': True, 'rc': p.returncode, 'tail': lines[-1][:240] if lines else ''}


def main():
    b = r65_ceiling()
    log('R6.5 ceiling: mixed best %.6f at %s over %d cells; control %.4f; z3 %s' % (
        b['mixed_best_ratio'], b['mixed_best_checks_ml_fa_slh'], b['mixed_cells'], b['control_max_ratio'], b['z3']))
    t018 = audit_t018()
    require(all(t['label_contradicts_own_metrics'] for t in t018.values()), 'T-018 label consistency changed')
    pres, files = rule_scan()
    log('rule-text scan %s over %d drafts' % (pres, len(files)))
    reg = regression()
    log('regression Turn 1625 %s' % reg)
    blockers = []
    if not (pres['R-P2d'] and pres['R-P11']):
        blockers.append('AP-F13: R-P2d and R-P11 rule text absent from specs/drafts')
    if not pres['R-P11a']:
        blockers.append('AP-F16: R-P11a (scoped, once-per-elision getpqkey responder) absent')
    if not pres['R-P11b']:
        blockers.append('AP-F17: R-P11b (100 in flight, sender grace retention, elided-only penalty) absent')
    for shard, tri in t018.items():
        if not tri['verdict'].startswith('NOT A SIT-BIP-0002'):
            blockers.append('T-018 shard %d work ratio: %s' % (shard, tri['verdict'][:100]))
    blockers.append('T-018 shard 1065 pinning_escapes=4: relay-policy predicate unstated in repo')
    nonblocking = []
    if not pres['R-P9c']:
        nonblocking.append('AP-F15: R-P9c parallel refetch not yet rule text')
    nonblocking.append('AP-F18: R-P2d must define the full-key update as move-to-tail')
    report = {
        'part_b_r65_ceiling': b,
        'part_a_t018_static_audit': t018,
        'part_c_rule_text_presence': pres, 'annex_p_drafts_scanned': files,
        'regression_turn1625': reg,
        'remaining_blockers': blockers, 'nonblocking': nonblocking,
        'veto_lift_condition': ('specs/drafts states R-P2d, R-P11, R-P11a and R-P11b (or stricter); the Turn 1625 '
                                'audit and this gate rerun unchanged and PASS; T-018 pinning predicate published or '
                                'withdrawn by its submitter.'),
        'z3_version': z3.get_version_string(),
        'scope': ('Part B is exact integer arithmetic over SIT-BIP-0002 R6.5 charges and honest per-block check counts; '
                  'legacy sighash work and FE-1 rows are outside it. Part A fetches community code as text only; '
                  'nothing is executed, and token classification is heuristic. Annex P items are modeled, not run in bitcoind.'),
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    print('PASS: R6.5 mixed max ratio %s = %.6f <= 1.2 over %d cells (z3 %s), control %.4f (z3 %s); '
          'T-018 1065 -> %s | 1053 -> %s; rule text %s; regression rc %s; blockers %d' % (
              b['mixed_best_ratio_exact'], b['mixed_best_ratio'], b['mixed_cells'],
              b['z3']['r65_mixed_ratio_above_1_2'], b['control_max_ratio'], b['z3']['control_sig_bytes_only_above_1_2'],
              t018[1065]['verdict'][:40], t018[1053]['verdict'][:40],
              {k: len(v) for k, v in pres.items()}, reg.get('rc'), len(blockers)))


if __name__ == '__main__':
    main()

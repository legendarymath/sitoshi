#!/usr/bin/env python3
"""Red-Team: T-005 shards 421/378 emergency brake, and the v0.9 release-scope gate for Annex P.

Part A. The V2 digest flags T-005 shards 421 (block_wu=810,000, ratio=81) and 378
(block_wu=640, ratio=49.23) as EXPLOIT_FOUND. Turn 1592's audit cleared shard 508 only. This part
bounds the PQ verification work any block of the reported weight can carry, in honest-block
equivalents (Turn 24 counts 1,024 / 2,306 / 496 checks), under two models:
  (1) the SIT-BIP-0002 R6.5 charges (3,256 / 1,446 / 6,721 WU per check);
  (2) the attacker-favourable model with no charge rule: 1 WU per witness signature byte
      (2,420 / 666 / 7,856 B).
It also derives the reference weight implied by each shard's ratio, to test whether the harness
ratio is a single function of block weight. Community sources are fetched as text and parsed
with ast. No community code is executed, and the fetch does not gate the verdict.

Part B. Release-scope gate. This part scans specs/drafts/SIT-BIP-0001.typ for Annex P rule text
(Annex P, getpqkey(s), pqkeys, key elision, R-P<n>) and T-018 or pinning references. This
decides whether the open Annex P findings (AP-F13/F16/F17) and the T-018 pinning question bind
the v0.9 release or only Annex P's adoption.

Part C. Regression: rerun the Turn 1630 gate unchanged.
"""
import ast
import hashlib
import json
import math
import re
import subprocess
import sys
import time
import urllib.request
from fractions import Fraction
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
TYP = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
REG = ROOT / 'implementation' / 'redteam' / 'community_t018_static_ast_audit_and_r65_ratio_ceiling.py'

MAX_W = 4_000_000
TARGET = Fraction(6, 5)
ML, FAL, SLH = 'ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s'
ORDER = (SLH, ML, FAL)
HONEST = {ML: 1024, FAL: 2306, SLH: 496}
FLOORS = {ML: 3256, FAL: 1446, SLH: 6721}
SIG_B = {ML: 2420, FAL: 666, SLH: 7856}
RAW = 'https://raw.githubusercontent.com/legendarymath/sitoshi/community-verified/community/verified/T-005/'

# Verbatim from the V2 Core Digest: shard, exploit_found, block_wu, ratio, sha prefix, file uuid
T005 = [
    (421, True, 810000, '81', '0e540ff777cf', '42708784-d358-4ce7-b604-679e44804700'),
    (378, True, 640, '49.23076923076923', '343563714f08', '5cf423a1-2915-4a0b-9e0c-b5b5f8d9830e'),
    (508, True, 640000, '64', 'c6d140435805', 'fa4e8255-069b-462f-9701-3aa13cd9928d'),
    (383, False, 1280000, '1.2', 'c6f7a6228b4e', 'f094481b-228a-454a-ba80-25bde08ec06f'),
    (366, False, 2240000, '0.56', 'f904ee06a42b', '690347c7-c6e5-4985-8922-435e9327d758'),
    (464, False, 10000, '1', '6f6913efc2fa', '91053e22-e18d-4fb7-8cf5-d1ce6442607e'),
]
NEW_SHARDS = (421, 378)


def log(msg):
    print(f'[rt-t005-421-378 {time.time() - T0:5.2f}s] {msg}', file=sys.stderr)


def require(cond, msg):
    if not cond:
        raise SystemExit(f'FAIL: {msg}')


def integer_max(budget, cost):
    """Exact max honest-block work of any integer check mix whose summed cost fits the budget."""
    lcm = math.lcm(*HONEST.values())
    w = {k: lcm // HONEST[k] for k in ORDER}
    cs, cm, cf = cost[SLH], cost[ML], cost[FAL]
    best, mix = -1, None
    for s in range(budget // cs + 1):
        rem = budget - s * cs
        for m in range(rem // cm + 1):
            f = (rem - m * cm) // cf
            num = s * w[SLH] + m * w[ML] + f * w[FAL]
            if num > best:
                best, mix = num, (s, m, f)
    s, m, f = mix
    return Fraction(best, lcm), {'slh': s, 'ml': m, 'falcon': f,
                                 'cost_wu': s * cs + m * cm + f * cf,
                                 'work': round(best / lcm, 6)}


def reach(budget, cost, work_min):
    """Continuous relaxation: unsat here implies no integer mix reaches work_min."""
    n = {k: z3.Real('n_' + k[:3]) for k in ORDER}
    s = z3.Solver()
    s.add(*[n[k] >= 0 for k in ORDER])
    s.add(z3.Sum([n[k] * cost[k] for k in ORDER]) <= budget)
    s.add(z3.Sum([n[k] * z3.Q(1, HONEST[k]) for k in ORDER]) >= z3.RealVal(str(work_min)))
    return str(s.check())


def fetch(uuid, prefix):
    url = RAW + uuid + '.py'
    try:
        req = urllib.request.Request(url, headers={'User-Agent': 'sitoshi-redteam-triage'})
        with urllib.request.urlopen(req, timeout=8) as r:
            body = r.read(2_000_000)
    except Exception as e:  # non-gating: the verdict rests on the work bound
        return {'fetched': False, 'error': type(e).__name__}
    text = body.decode('utf-8', 'replace')
    sha = hashlib.sha256(body).hexdigest()
    info = {'fetched': True, 'bytes': len(body), 'sha256': sha,
            'sha_prefix_matches_digest': sha.startswith(prefix), 'executed': False}
    try:
        tree = ast.parse(text)
        divs = sum(1 for n in ast.walk(tree)
                   if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Div, ast.FloorDiv)))
        consts = sorted({n.value for n in ast.walk(tree)
                         if isinstance(n, ast.Constant) and isinstance(n.value, (int, float))
                         and not isinstance(n.value, bool)})
        info.update({'divisions': divs, 'numeric_constants': consts[:40],
                     'has_10000': 10000 in consts, 'has_13': 13 in consts, 'has_4000000': 4000000 in consts})
    except SyntaxError:
        info['ast'] = 'syntax_error'
    info['mentions_r65_charges'] = any(t in text for t in ('3256', '1446', '6721'))
    info['mentions_honest_counts'] = any(t in text for t in ('1024', '2306', '496'))
    info['mentions_signature_scheme'] = any(t in text for t in ('ML-DSA', 'Dilithium', 'Falcon', 'SLH', 'SPHINCS'))
    return info


def part_a():
    min_prod_bytes = min(SIG_B[k] * HONEST[k] for k in ORDER)
    rows = []
    for shard, flagged, wu, ratio_s, sha, uuid in T005:
        r, w = Fraction(ratio_s), Fraction(wu)
        require(w.denominator == 1 and 0 < w <= MAX_W, f'shard {shard} weight valid')
        bw, bmix = integer_max(wu, SIG_B)
        rw, rmix = integer_max(wu, FLOORS)
        row = {'shard': shard, 'sha': sha, 'flagged': flagged, 'block_wu': wu, 'ratio': ratio_s,
               'implied_reference_wu': round(float(w / r), 3),
               'label_consistent_with_1.2': flagged == (r > TARGET),
               'fits_one_pq_signature': wu >= min(SIG_B.values()),
               'bytes_only_integer_max': bmix, 'r65_integer_max': rmix,
               'bytes_only_continuous_bound': round(wu / min_prod_bytes, 6)}
        require(rw <= bw, f'shard {shard}: R6.5 never exceeds bytes-only')
        if flagged:
            zb, zr = reach(wu, SIG_B, r), reach(wu, FLOORS, r)
            row['z3_bytes_only_reach_claim'] = zb
            row['z3_r65_reach_claim'] = zr
            require(zb == 'unsat' and zr == 'unsat', f'shard {shard}: claimed {ratio_s}x unreachable')
            row['verdict'] = (f'CLEARED: no PQ check mix in {wu:,} WU reaches {ratio_s}x; '
                              f'max {bmix["work"]}x with zero charges, {rmix["work"]}x under R6.5')
        if shard in NEW_SHARDS:
            row['source_text_scan'] = fetch(uuid, sha)
        rows.append(row)
    require(all(x['label_consistent_with_1.2'] for x in rows), 'labels follow ratio > 1.2')
    s378 = next(x for x in rows if x['shard'] == 378)
    require(not s378['fits_one_pq_signature'] and s378['bytes_only_integer_max']['work'] == 0,
            'shard 378: 640 WU holds zero PQ signatures')
    denoms = sorted({x['implied_reference_wu'] for x in rows})
    require(len(denoms) >= 2, f'implied reference weights {denoms}')
    log(f'implied reference WU across shards: {denoms}')

    g_bytes, g_bmix = integer_max(MAX_W, SIG_B)
    g_r65, g_rmix = integer_max(MAX_W, FLOORS)
    ceiling = Fraction(2605, 1000)
    require(g_r65 <= TARGET, 'R6.5 full block <= 1.2x')
    require(Fraction(26, 10) < g_bytes < ceiling, f'bytes-only full block in (2.6, 2.605): {float(g_bytes)}')
    z = {'bytes_only_4M_reach_2.605': reach(MAX_W, SIG_B, ceiling),
         'bytes_only_4M_reach_2.6_control': reach(MAX_W, SIG_B, Fraction(26, 10)),
         'r65_4M_reach_1.2': reach(MAX_W, FLOORS, TARGET)}
    require(z['bytes_only_4M_reach_2.605'] == 'unsat', 'no valid block reaches 2.605x even uncharged')
    require(z['bytes_only_4M_reach_2.6_control'] == 'sat', 'control: 2.6x reachable uncharged (model has teeth)')
    require(z['r65_4M_reach_1.2'] == 'unsat', 'R6.5 bound holds')
    over = [x['shard'] for x in rows if x['flagged'] and Fraction(x['ratio']) > g_bytes]
    require(sorted(over) == sorted(x['shard'] for x in rows if x['flagged']),
            'every flagged claim exceeds the uncharged physical ceiling of any valid block')
    log(f'global ceilings: R6.5 {float(g_r65):.6f}x, uncharged {float(g_bytes):.6f}x; flagged over ceiling {over}')
    return {'rows': rows, 'implied_reference_wu_set': denoms,
            'global_r65_max': g_rmix, 'global_bytes_only_max': g_bmix, 'z3': z,
            'verdict': ('BRAKE CLEARED for shards 421, 378 and 508: each claimed ratio exceeds the 2.6045x '
                        'ceiling that any 4,000,000 WU block can reach with zero charges (1.1999x under R6.5). '
                        'The six shards imply four different reference weights, so the harness ratio '
                        'measures neither block weight against a fixed reference nor verification work.')}


PATTERNS = {'annex_p': r'Annex\s+P\b', 'getpqkey': r'getpqkeys?\b', 'pqkeys': r'\bpqkeys\b',
            'key_elision': r'(?i)key[- ]elision', 'rp_rule_ids': r'\bR-P\d', 't018': r'T-018',
            'pinning': r'(?i)\bpinning\b'}
EXCLUSION = r'(?is)Annex\s+P.{0,240}?(out of (?:v0\.9 )?scope|deferred|non-normative|not normative|excluded|informative only)'


def part_b():
    if not TYP.exists():
        return {'typ_present': False, 'annex_p_status': 'TYP_MISSING'}
    text = TYP.read_text(encoding='utf-8', errors='replace')
    counts = {k: len(re.findall(p, text)) for k, p in PATTERNS.items()}
    annex_hits = sum(counts[k] for k in ('annex_p', 'getpqkey', 'pqkeys', 'key_elision', 'rp_rule_ids'))
    excluded = re.search(EXCLUSION, text) is not None
    if annex_hits == 0:
        status = 'ABSENT'
    elif excluded:
        status = 'EXCLUDED'
    else:
        status = 'NORMATIVE'
    log(f'release typ scan {counts}; Annex P status {status}')
    return {'typ_present': True, 'typ_sha256': hashlib.sha256(text.encode()).hexdigest(),
            'typ_bytes': len(text.encode()), 'token_counts': counts,
            'annex_p_status': status, 'explicit_exclusion_line': excluded,
            't018_or_pinning_in_release': counts['t018'] + counts['pinning'] > 0}


def part_c():
    out = subprocess.run([sys.executable, str(REG)], capture_output=True, text=True, timeout=300)
    tail = out.stdout.strip().splitlines()[-1] if out.stdout.strip() else ''
    require(out.returncode == 0, f'Turn 1630 regression exited {out.returncode}: {out.stderr[-300:]}')
    return {'ran': True, 'rc': out.returncode, 'tail': tail[:400]}


def main():
    a = part_a()
    b = part_b()
    c = part_c()
    blockers, nonblocking = [], []
    st = b.get('annex_p_status')
    if st == 'NORMATIVE':
        blockers += ['AP-F13: R-P2d/R-P11 absent while Annex P is normative in the release text',
                     'AP-F16: R-P11a absent', 'AP-F17: R-P11b absent']
    elif st in ('ABSENT', 'TYP_MISSING'):
        blockers.append('v0.9 text must state that Annex P (relay key elision, 0 consensus bytes) is out of v0.9 '
                        'scope; AP-F13/F16/F17 stay open against Annex P adoption')
    else:
        nonblocking.append('AP-F13/F16/F17 bind Annex P adoption only (excluded from v0.9 text)')
    if b.get('t018_or_pinning_in_release'):
        blockers.append('T-018 pinning predicate unstated while the release text references T-018 or pinning')
    else:
        nonblocking.append('T-018 shard 1065 pinning_escapes=4: no release rule references it; tracked against relay policy')
    nonblocking += ['AP-F15: R-P9c parallel refetch not rule text', 'AP-F18: R-P2d move-to-tail not rule text']
    report = {'schema': 'sitoshi/redteam/t005-421-378-release-scope/1',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              't005': a, 'release_scope': b, 'regression_turn1630': c,
              'remaining_blockers': blockers, 'nonblocking': nonblocking,
              'directive_9': ('Annex P has consumed more than 6 consecutive Red-Team turns (1598-1630). Red-Team '
                              'requests a freeze: defer Annex P to a later release with AP-F13/F16/F17 recorded open.'),
              'veto_lift_condition': ('SIT-BIP-0001.typ states Annex P is out of v0.9 scope (or Architect publishes '
                                      'R-P2d, R-P11, R-P11a, R-P11b), and this gate reruns unchanged and PASSes.'),
              'scope': ('PQ-check work in Turn 24 honest-block equivalents; witness bytes at 1 WU (attacker maximum). '
                        'Legacy non-witness quadratic sighash is a pre-existing Bitcoin issue outside the SIT-BIP-0002 '
                        'meter. Community code fetched as text only, never executed. Token scan of the release '
                        'text is lexical.'),
              'z3_version': z3.get_version_string(), 'status': 'PASS',
              'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    s = {x['shard']: x for x in a['rows']}
    print(f"PASS: T-005 421 max {s[421]['bytes_only_integer_max']['work']}x (claim 81), "
          f"378 max {s[378]['bytes_only_integer_max']['work']}x (claim 49.23), "
          f"508 max {s[508]['bytes_only_integer_max']['work']}x (claim 64); global uncharged "
          f"{a['global_bytes_only_max']['work']}x; implied refs {a['implied_reference_wu_set']}; "
          f"Annex P in release: {st}; blockers {len(blockers)}")


if __name__ == '__main__':
    main()

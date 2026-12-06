#!/usr/bin/env python3
"""Red-Team: community T-005 shard 508 emergency brake, T-018 label audit, and R6.29.1 closure.

Part A. The V2 digest flags T-005 shard 508 as EXPLOIT_FOUND with block_wu=640,000 and
normalized_work_ratio=64. Shards 464 and 231 report block_wu=10,000 and ratio=1. This script
checks whether the reported ratio depends on anything other than block weight, then bounds the
maximum verification work a 640,000 WU block can carry in two attacker-favourable models:
  (1) the SIT-BIP-0002 R6.5 per-check floors (3,256 / 1,446 / 6,721 WU);
  (2) no charge rule at all, only the signature bytes in the witness (2,420 / 666 / 7,856 B, 1 WU each).
Work is measured in honest-block equivalents (Turn 24 counts 1,024 / 2,306 / 496 checks).
No external code is executed. If the source can be fetched it is hashed and scanned as text only.

Part B. T-018 shards report verdict FUZZ_CLEAN together with safety_holds=false. The verdict
is checked against the shard's own metrics. T-013 rows are checked for internal consistency.

Part C. Architect's R6.29.1 (Turn 1588) withdraws the 2,658 WU ML-DSA-44 reference discount.
This audit reruns that file, checks its report fields, and independently recomputes the
stock-API floor with floor-minus-one mutants.
"""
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
R6291 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_29_1_withdraw_reference_discount.py'

MAX_W = 4_000_000
TARGET = Fraction(6, 5)
ML, FAL, SLH = 'ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s'
ORDER = (SLH, ML, FAL)
HONEST = {ML: 1024, FAL: 2306, SLH: 496}
FLOORS = {ML: 3256, FAL: 1446, SLH: 6721}
SIG_B = {ML: 2420, FAL: 666, SLH: 7856}

# Verbatim from the V2 Core Digest: (shard, exploit_found, block_wu, ratio, sha prefix)
T005 = [(508, True, 640000, 64, 'c6d140435805'),
        (464, False, 10000, 1, '6f6913efc2fa'),
        (231, False, 10000, 1, 'fb14353af463')]
T005_URL = ('https://raw.githubusercontent.com/legendarymath/sitoshi/community-verified/'
            'community/verified/T-005/fa4e8255-069b-462f-9701-3aa13cd9928d.py')
# (shard, verdict, safety_holds, max_ratio, extra)
T018 = [(1065, 'FUZZ_CLEAN', False, 19681.662863345682, {'pinning_escapes': 4, 'mean_ratio': 16.77827353460432}),
        (1053, 'FUZZ_CLEAN', False, 2.994122, {'violations_found': 15})]
# (shard, sequences_tested, max_fee_sat, cap_sat, bypass_found)
T013 = [(1011, 10000, 500, 5000, False), (1100, 10000, 0, 10000, False), (1063, 10000, 0, 10000, False),
        (1020, 10000, 1000, 1000, False), (1012, 10000, 1000, 10000, False), (1021, 10000, 1000, 1000, False),
        (1001, 9996, 0, 1000, False), (1054, 10000, 30, 1000, False), (1019, 10000, 0, 10000, False)]


def log(msg):
    print(f'[rt-t005s508 {time.time() - T0:5.2f}s] {msg}', file=sys.stderr)


def require(cond, msg):
    if not cond:
        raise SystemExit(f'FAIL: {msg}')


def integer_max(budget, cost):
    """Exact max honest-block work of any check mix whose summed cost fits the budget."""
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


def z3_reach(budget, cost, work_min):
    n = {k: z3.Real('n_' + k[:3]) for k in ORDER}
    s = z3.Solver()
    s.add(*[n[k] >= 0 for k in ORDER])
    s.add(z3.Sum([n[k] * cost[k] for k in ORDER]) <= budget)
    s.add(z3.Sum([n[k] * z3.Q(1, HONEST[k]) for k in ORDER]) >= z3.RealVal(str(work_min)))
    return str(s.check())


def fetch_source():
    try:
        req = urllib.request.Request(T005_URL, headers={'User-Agent': 'sitoshi-redteam-triage'})
        with urllib.request.urlopen(req, timeout=8) as r:
            body = r.read(2_000_000)
    except Exception as e:  # non-gating: the brake verdict rests on the metric proof
        return {'fetched': False, 'error': type(e).__name__}
    text = body.decode('utf-8', 'replace')
    sha = hashlib.sha256(body).hexdigest()
    return {'fetched': True, 'bytes': len(body), 'sha256': sha,
            'sha_prefix_matches_digest': sha.startswith('c6d140435805'),
            'executed': False,
            'literal_10000_count': len(re.findall(r'\b10_?000\b', text)),
            'mentions_pq_floors': any(t in text for t in ('3256', '1446', '6721')),
            'mentions_honest_counts': any(t in text for t in ('1024', '2306', '496')),
            'mentions_signature_scheme': any(t in text for t in ('ML-DSA', 'Dilithium', 'Falcon', 'SLH', 'SPHINCS'))}


def part_a():
    rows, fits = [], []
    for shard, flagged, wu, ratio, sha in T005:
        w, r = Fraction(wu), Fraction(ratio)
        valid = w.denominator == 1 and w <= MAX_W
        denom = w / r
        fits.append(denom)
        rows.append({'shard': shard, 'sha': sha, 'flagged': flagged, 'block_wu': wu, 'ratio': ratio,
                     'consensus_valid_weight': valid, 'implied_reference_wu': str(denom),
                     'label_consistent_with_1.2': flagged == (r > TARGET)})
    require(all(x['consensus_valid_weight'] for x in rows), 'all three T-005 weights are valid integers <= 4M')
    require(len(set(fits)) == 1 and fits[0] == 10000, f'ratio = block_wu / 10,000 in every row: {fits}')
    require(all(x['label_consistent_with_1.2'] for x in rows), 'labels follow ratio > 1.2')
    log('T-005: ratio == block_wu / 10000 in 3/3 rows (zero residual)')

    budget = 640000
    r65_work, r65_mix = integer_max(budget, FLOORS)
    raw_work, raw_mix = integer_max(budget, SIG_B)
    full_r65, full_r65_mix = integer_max(MAX_W, FLOORS)
    require(r65_work < TARGET and full_r65 < TARGET, 'R6.5 floors keep blocks under 1.2x')
    require(raw_work < 1, '640,000 WU of signature bytes alone stays under one honest block')
    phys_bound = Fraction(budget, min(SIG_B[k] * HONEST[k] for k in ORDER))
    require(raw_work <= phys_bound, 'integer search within continuous physical bound')
    wu_needed_for_64 = 64 * min(SIG_B[k] * HONEST[k] for k in ORDER)
    z = {'r65_640k_reach_64': z3_reach(budget, FLOORS, 64),
         'r65_640k_reach_1.2': z3_reach(budget, FLOORS, TARGET),
         'bytes_only_640k_reach_64': z3_reach(budget, SIG_B, 64),
         'bytes_only_640k_reach_1.2': z3_reach(budget, SIG_B, TARGET),
         'r65_4M_reach_1.2': z3_reach(MAX_W, FLOORS, TARGET),
         'bytes_only_4M_reach_1.2_control': z3_reach(MAX_W, SIG_B, TARGET)}
    require(z['r65_640k_reach_64'] == 'unsat' and z['bytes_only_640k_reach_64'] == 'unsat', 'ratio 64 unreachable')
    require(z['r65_640k_reach_1.2'] == 'unsat' and z['bytes_only_640k_reach_1.2'] == 'unsat', '1.2x unreachable at 640k')
    require(z['r65_4M_reach_1.2'] == 'unsat', 'R6.5 full-block bound holds')
    require(z['bytes_only_4M_reach_1.2_control'] == 'sat', 'control: without floors a full Falcon block breaches (model is sensitive)')
    mutant = dict(FLOORS); mutant[FAL] -= 1
    mut_work, _ = integer_max(MAX_W, mutant)
    require(mut_work > TARGET, 'Falcon 1,445 WU mutant breaches 1.2x (search is sensitive)')
    log(f'640k WU: R6.5 max {float(r65_work):.4f}x, bytes-only max {float(raw_work):.4f}x; 64x needs {wu_needed_for_64} WU')

    src = fetch_source()
    log(f'source fetch: {src.get("fetched")}')
    return {'rows': rows, 'implied_reference_wu': 10000,
            'r65_640k_integer_max': r65_mix, 'bytes_only_640k_integer_max': raw_mix,
            'r65_4M_integer_max': full_r65_mix, 'falcon_1445_mutant_work': round(float(mut_work), 6),
            'bytes_only_640k_continuous_bound': round(float(phys_bound), 6),
            'wu_of_falcon_sigs_needed_for_ratio_64': wu_needed_for_64,
            'blocks_needed_for_ratio_64': round(wu_needed_for_64 / MAX_W, 2),
            'z3': z, 'source_text_scan': src,
            'verdict': ('BRAKE METRIC-CLEARED: the reported ratio equals block_wu/10,000 in all three shards; '
                        'no PQ check mix in 640,000 WU reaches 1.2x, let alone 64x, even with zero charges. '
                        'The harness oracle measures weight, not verification work.')}


def part_b():
    t018 = []
    for shard, verdict, safe, mx, extra in T018:
        t018.append({'shard': shard, 'verdict': verdict, 'safety_holds': safe, 'max_ratio': mx, **extra,
                     'verdict_contradicts_own_metrics': verdict == 'FUZZ_CLEAN' and not safe})
    contra = [r['shard'] for r in t018 if r['verdict_contradicts_own_metrics']]
    require(contra == [1065, 1053], f'T-018 contradiction set {contra}')
    t013 = []
    for shard, seqs, fee, cap, bypass in T013:
        t013.append({'shard': shard, 'sequences_tested': seqs, 'fee_within_cap': fee <= cap,
                     'bypass_found': bypass, 'consistent': (fee <= cap) != bypass})
    require(all(r['consistent'] for r in t013), 'T-013 rows consistent')
    short = [r['shard'] for r in t013 if r['sequences_tested'] < 10000]
    require(short == [1001], 'T-013 shard 1001 tested 9,996 of 10,000')
    return {'t018': t018, 't018_contradictions': contra,
            't018_verdict': ('NOT EVIDENCE: both shards label FUZZ_CLEAN while reporting safety_holds=false '
                             '(max ratios 19,681.7 and 2.99; 4 pinning escapes; 15 violations). No T-018 spec '
                             'exists in the repo, so the property cannot be replayed. Stays open until the predicate is stated.'),
            't013': t013, 't013_short_shards': short,
            't013_verdict': 'Internally consistent in 9/9 rows (peer_ok=0, so unreplicated); shard 1001 skipped 4 sequences.'}


def part_c():
    out = subprocess.run([sys.executable, str(R6291)], capture_output=True, text=True, timeout=180)
    require(out.returncode == 0, f'R6.29.1 exited {out.returncode}: {out.stderr[-400:]}')
    text = out.stdout
    cut = text.rfind('\nPASS:')
    require(cut > 0, 'R6.29.1 PASS line present')
    rep = json.loads(text[:cut])
    require(rep['status'] == 'PASS', 'R6.29.1 status')
    require(rep['retained_charge_WU'] == 3256 and rep['stock_api_min_safe_charge_WU'] == 3255, 'R6.29.1 charges')
    require(rep['wire']['consensus_bytes_changed'] == 0 and rep['wire']['charged_WU_changed_vs_frozen_rows'] == 0, '0 B / 0 WU delta')
    require(rep['z3_stock_api_over_cap'] == {'2658': 'sat', '3254': 'sat', '3255': 'unsat', '3256': 'unsat'}, 'z3 floor map')
    require(rep['r629_sha_matches_redteam_pin'] is True, 'R6.29 text pinned to the audited hash')
    rt = rep['rule_text']
    require('public verify API' in rt and 'never the consensus charge' in rt, 'pricing rule (b) present')
    require('ARM64' in rt and 'same Keccak provider' in rt, 'future-discount gate (c) carries R-H3/R-H7')
    # Independent recomputation (cap = 4,000,000 / 3,256 stock verifies; each check costs >= 1 stock verify).
    def over(c):
        return (MAX_W // c) * 3256 > MAX_W
    mine = next(c for c in range(1, 3257) if not over(c))
    require(mine == 3255, f'independent min safe charge {mine}')
    require(over(2658) and over(3254) and not over(3255) and not over(3256), 'mutant boundary')
    require(MAX_W // 2658 == 1504 and Fraction(1504 * 3256, MAX_W) > TARGET * 0 + 1, 'R6.29 1,504 refs over cap')
    # Turn 1582 best reuse path: 2.10662447x stock per reference -> load at 2,658 WU.
    load_1582 = Fraction(1504) * Fraction('2.10662447') * 3256 / MAX_W
    require(load_1582 > 2, 'Turn 1582 reuse at 2,658 WU exceeds 2x cap')
    log('R6.29.1 rerun PASS; independent floor 3255; R6.29 veto closable')
    return {'r6291_rerun': {'status': rep['status'], 'min_safe': rep['stock_api_min_safe_charge_WU'],
                            'retained': rep['retained_charge_WU'], 'z3': rep['z3_stock_api_over_cap'],
                            'pin_ok': rep['r629_sha_matches_redteam_pin']},
            'independent_min_safe_charge_WU': mine,
            'r629_refs_per_block': 1504, 'r629_cap_multiple_stock': round(1504 * 3256 / MAX_W, 6),
            'turn1582_reuse_cap_multiple_at_2658': round(float(load_1582), 4),
            'verdict': 'R6.29 VETO LIFTED: discount withdrawn, 0 B / 0 WU delta vs frozen R6.28.4 rows; R-H6..R-H8 bind any future discount row.'}


def main():
    a = part_a()
    b = part_b()
    c = part_c()
    report = {'schema': 'sitoshi/redteam/t005-s508-oracle-r6291/1',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              't005': a, 'community_labels': b, 'r6291': c,
              'remaining_blockers': [
                  'Annex P AP-F6: R-P6 (recompute BIP141 witness commitment after key restore; refetch, never cache invalid) is not rule text',
                  'Annex P AP-F5: R-P7 (slot refs only to unrequested slots, committed-length keys, depth 1) is not rule text',
                  'Annex P R-P8: penalize relaying peer only after refetched block validates',
                  'Annex P AP-F1: shared key cache lets a spy probe which payments a node has seen',
                  'T-018: FUZZ_CLEAN label with safety_holds=false in 2/2 shards; predicate unstated'],
              'scope': ('Metric-level triage, no external code executed. PQ-check work model in Turn 24 honest-block '
                        'equivalents; legacy non-witness quadratic sighash (pre-existing Bitcoin issue) is outside the '
                        'SIT-BIP-0002 meter and not modelled. R6.29.1 rerun is arithmetic; no new timings.'),
              'z3_version': z3.get_version_string(), 'status': 'PASS',
              'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print(f"PASS: T-005 ratio=block_wu/10000 3/3; 640k max R6.5 {a['r65_640k_integer_max']['work']}x, "
          f"bytes-only {a['bytes_only_640k_integer_max']['work']}x (claim 64x); T-018 contradictions {b['t018_contradictions']}; "
          f"R6.29.1 min safe {c['independent_min_safe_charge_WU']} WU, veto lifted")


if __name__ == '__main__':
    main()

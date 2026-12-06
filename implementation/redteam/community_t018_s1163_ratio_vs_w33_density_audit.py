#!/usr/bin/env python3
'''Red-Team T-018 shard 1163 under SIT-BIP-0002 W3.3.

The V2 digest lists T-018 shard 1163 as FUZZ_CLEAN with block_wu 1,000,000, max_ratio 1.4826745948242321
and safety_holds false. 1.48 exceeds the 1.2x consumer-node brake, so Red-Team asks whether any block
charged under W3.3 (ML-DSA-44 3,256 / Falcon 1,446 / SLH-DSA-128s 7,859 WU; H = 1024 / 2306 / 496)
can reach it under either reading of the ratio:
  absolute  sum_k n_k / H_k                              (reference blocks of PQ work in this block)
  density   (sum_k n_k / H_k) * 4,000,000 / block_wu     (work per WU against a full reference block)
Exact integer search and Z3 cover both readings, plus a bytes-only control (charge = signature bytes,
the attacker maximum) and the largest per-algorithm charge that would reproduce 1.4827. The six T-018
sources in the digest are fetched for a static AST scan only and never executed. The Turn 1948
shard-460 audit is rerun as a regression.
'''
import ast, hashlib, json, math, subprocess, sys, time, urllib.request
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
T0 = time.time()
REF = 4_000_000
ALGS = ('ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-128s')
H = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-128s': 496}
W33 = {'ML-DSA-44': 3256, 'Falcon-padded-512': 1446, 'SLH-DSA-128s': 7859}
SIG = {'ML-DSA-44': 2420, 'Falcon-padded-512': 666, 'SLH-DSA-128s': 7856}
BRAKE = F(6, 5)
BLOCK_WU = 1_000_000
CLAIM = 1.4826745948242321
RAW = 'https://raw.githubusercontent.com/legendarymath/sitoshi/community-verified/community/verified/T-018/'
REGRESSION = 'implementation/redteam/community_t005_s460_twin_weight_disposition_w33.py'
DIGEST = [
    (1163, '16864917-1719-4154-a9b6-e32ed0597e05', 'e12601fff773', 892),
    (937, 'bb86ef28-f4de-4a68-abd2-eb1ce77f1f35', '3a2b1a93134f', 4952),
    (1098, '84a7c6a6-0e6a-4a3a-acbf-5fe8e5274914', 'e486735f3ec4', 4536),
    (1096, 'ac1d0239-857e-407e-864e-c1de19d68321', '4bea636d4f56', 2324),
    (906, 'd9a23b1c-7fde-4ecc-af9f-00bd8a758195', '5b358c0b78f7', 4999),
    (926, '246163db-9eee-450d-91eb-14888128f3e9', '19a06a3d7bc3', 2253),
]
SCENARIOS = 10000


def log(msg):
    print('[rt-t018-1163 %6.2fs] %s' % (time.time() - T0, msg), flush=True)


def ref_costs(ch):
    return {a: H[a] * ch[a] for a in ALGS}


def cont_bound(ch, budget):
    rc = ref_costs(ch)
    a = min(ALGS, key=lambda k: rc[k])
    return F(budget, rc[a]), a


def int_bound(ch, budget):
    lcm = math.lcm(*H.values())
    w = {a: lcm // H[a] for a in ALGS}
    rc = ref_costs(ch)
    best_a = min(ALGS, key=lambda k: rc[k])
    o1, o2 = [a for a in ALGS if a != best_a]
    best, arg = -1, None
    for n1 in range(budget // ch[o1] + 1):
        r1 = budget - n1 * ch[o1]
        for n2 in range(r1 // ch[o2] + 1):
            r2 = r1 - n2 * ch[o2]
            n0 = r2 // ch[best_a]
            v = n0 * w[best_a] + n1 * w[o1] + n2 * w[o2]
            if v > best:
                best, arg = v, {best_a: n0, o1: n1, o2: n2}
    return F(best, lcm), arg


def q(x):
    f = F(x)
    return z3.RealVal('%d/%d' % (f.numerator, f.denominator))


def z3_reach(ch, target, budget=None, strict=False):
    s = z3.Solver()
    n = {a: z3.Real('n_' + a.replace('-', '_')) for a in ALGS}
    for a in ALGS:
        s.add(n[a] >= 0)
    work = z3.Sum([n[a] * q(F(1, H[a])) for a in ALGS])
    wu = z3.Sum([n[a] * ch[a] for a in ALGS])
    if budget is None:
        b = z3.Real('B')
        s.add(b > 0, b <= REF, wu <= b)
        lhs, rhs = work * REF, q(target) * b
    else:
        s.add(wu <= budget)
        lhs, rhs = work, q(target)
    s.add(lhs > rhs if strict else lhs >= rhs)
    return str(s.check())


def implied_charges(claim):
    out = {}
    for a in ALGS:
        cstar = math.floor(F(REF) / (H[a] * claim))
        lo = dict(W33)
        lo[a] = cstar
        hi = dict(W33)
        hi[a] = cstar + 1
        out[a] = {'max_charge_reaching_claim_wu': cstar, 'w33_charge_wu': W33[a],
                  'signature_bytes': SIG[a], 'below_w33_by_wu': W33[a] - cstar,
                  'at_least_signature_bytes': cstar >= SIG[a],
                  'z3_at_cstar': z3_reach(lo, claim), 'z3_at_cstar_plus_1': z3_reach(hi, claim)}
    return out


def fetch(url):
    try:
        with urllib.request.urlopen(url, timeout=15) as r:
            return r.read(), None
    except Exception as e:
        return None, repr(e)[:160]


def static_scan(src_bytes):
    out = {'bytes': len(src_bytes), 'sha256': hashlib.sha256(src_bytes).hexdigest()}
    src = src_bytes.decode('utf-8', 'replace')
    try:
        tree = ast.parse(src)
    except SyntaxError as e:
        out['parse_error'] = str(e)[:160]
        return out
    nums = sorted({nd.value for nd in ast.walk(tree) if isinstance(nd, ast.Constant)
                   and isinstance(nd.value, (int, float)) and not isinstance(nd.value, bool)})
    out['numeric_constants'] = nums[:48]
    out['numeric_constant_count'] = len(nums)
    out['w33_charge_constants'] = [c for c in (3256, 1446, 7859) if c in nums]
    out['signature_byte_constants'] = [c for c in (2420, 666, 7856) if c in nums]
    out['honest_count_constants'] = [c for c in (1024, 2306, 496) if c in nums]
    out['divisions'] = sum(1 for nd in ast.walk(tree)
                           if isinstance(nd, ast.BinOp) and isinstance(nd.op, (ast.Div, ast.FloorDiv)))
    imps = set()
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Import):
            imps.update(x.name.split('.')[0] for x in nd.names)
        elif isinstance(nd, ast.ImportFrom) and nd.module:
            imps.add(nd.module.split('.')[0])
    out['imports'] = sorted(imps)
    lines = src.splitlines()
    out['safety_holds_lines'] = [ln.strip()[:140] for ln in lines if 'safety_holds' in ln][:6]
    out['max_ratio_lines'] = [ln.strip()[:140] for ln in lines if 'max_ratio' in ln][:6]
    low = src.lower()
    out['mentions'] = {k: k in low for k in ('pinning', 'rbf', 'ancestor', 'descendant', 'feerate', 'oqs', 'bitcoind')}
    return out


def main():
    fails = []
    claim = F(CLAIM)
    bytes_only = dict(SIG)

    rows = {}
    for name, ch in (('w33', W33), ('signature_bytes_only', bytes_only)):
        cb, bind = cont_bound(ch, BLOCK_WU)
        ib, arg = int_bound(ch, BLOCK_WU)
        dens, _ = cont_bound(ch, REF)
        rows[name] = {'binding_algorithm': bind, 'abs_cont_at_1M': round(float(cb), 6),
                      'abs_int_at_1M': round(float(ib), 6), 'abs_int_counts': arg,
                      'density_cont_any_weight': round(float(dens), 6),
                      'claim_over_density_bound': round(CLAIM / float(dens), 6)}
        if ib > cb:
            fails.append(name + ': integer optimum above continuous bound')
        if ib >= claim:
            fails.append(name + ': absolute ratio at 1M reaches claim')
        log('%s: abs int %.6f cont %.6f | density %.6f binds %s' % (
            name, float(ib), float(cb), float(dens), bind))
    if F(REF, min(ref_costs(W33).values())) >= BRAKE:
        fails.append('W3.3 density ceiling not below 1.2')

    z = {
        'w33_abs_1M_reach_claim': z3_reach(W33, claim, BLOCK_WU),
        'w33_density_reach_claim': z3_reach(W33, claim),
        'w33_density_above_1.2': z3_reach(W33, BRAKE, strict=True),
        'w33_density_reach_bound_exact': z3_reach(W33, F(REF, min(ref_costs(W33).values()))),
        'bytes_abs_1M_reach_claim': z3_reach(bytes_only, claim, BLOCK_WU),
        'bytes_density_reach_claim': z3_reach(bytes_only, claim),
        'bytes_density_above_1.2': z3_reach(bytes_only, BRAKE, strict=True),
    }
    expect = {'w33_abs_1M_reach_claim': 'unsat', 'w33_density_reach_claim': 'unsat',
              'w33_density_above_1.2': 'unsat', 'w33_density_reach_bound_exact': 'sat',
              'bytes_abs_1M_reach_claim': 'unsat', 'bytes_density_reach_claim': 'sat',
              'bytes_density_above_1.2': 'sat'}
    for k, v in expect.items():
        if z[k] != v:
            fails.append('z3 %s = %s, expected %s' % (k, z[k], v))
    log('z3: %s' % z)

    imp = implied_charges(claim)
    for a, r in imp.items():
        if r['z3_at_cstar'] != 'sat' or r['z3_at_cstar_plus_1'] != 'unsat':
            fails.append(a + ': implied-charge boundary not tight')
        if r['max_charge_reaching_claim_wu'] >= W33[a]:
            fails.append(a + ': adopted W3.3 charge would reach the claim')
        log('%s: claim needs charge <= %d WU (W3.3 %d, sig bytes %d)' % (
            a, r['max_charge_reaching_claim_wu'], W33[a], SIG[a]))
    explainable = [a for a, r in imp.items() if r['at_least_signature_bytes']]

    escapes = [d[3] for d in DIGEST]
    pinning = {'shards': [d[0] for d in DIGEST], 'pinning_escapes': escapes,
               'escape_rate_min': min(escapes) / SCENARIOS, 'escape_rate_max': max(escapes) / SCENARIOS,
               'labels_contradict_metrics': 'all six labelled FUZZ_CLEAN while reporting safety_holds=false',
               'ruling': 'pinning_escapes is a mempool relay outcome with no consensus predicate and no '
                         'block verification work; non-blocking, consistent with the AP-F19 T-018 ruling'}

    scans = {}
    for shard, uid, pref, _ in DIGEST:
        body, err = fetch(RAW + uid + '.py')
        if body is None:
            scans[str(shard)] = {'fetched': False, 'executed': False, 'gating': False, 'error': err}
            continue
        sc = static_scan(body)
        sc.update({'fetched': True, 'executed': False, 'gating': False,
                   'sha_prefix_matches_digest': sc['sha256'].startswith(pref)})
        scans[str(shard)] = sc
    s1163 = scans.get('1163', {})
    if not s1163.get('fetched'):
        scan_verdict = 'source not fetched; verdict rests on Parts A-C'
    elif len(s1163.get('w33_charge_constants', [])) == 3:
        scan_verdict = ('REPLAY REQUIRED: source names all W3.3 charges yet reports a ratio above the '
                        'W3.3 density ceiling; its ratio cannot be W3.3-charged work')
    else:
        scan_verdict = ('source does not apply all three W3.3 charges (found %s); its max_ratio is not a '
                        'measurement of W3.3-charged verification work' % s1163.get('w33_charge_constants'))
    log('scan 1163: %s' % scan_verdict[:110])

    t = time.time()
    try:
        p = subprocess.run([sys.executable, REGRESSION], cwd=str(ROOT), capture_output=True,
                           text=True, timeout=600)
        rc, tail = p.returncode, (p.stdout or '')[-240:]
    except Exception as e:
        rc, tail = -1, repr(e)[:200]
    if rc != 0:
        fails.append('Turn 1948 shard-460 regression rc %d' % rc)
    log('regression rc %d in %.1f s' % (rc, time.time() - t))

    w = rows['w33']
    out = {
        'finding': 'T-018 shard 1163 max_ratio vs SIT-BIP-0002 W3.3',
        'claim': {'shard': 1163, 'block_wu': BLOCK_WU, 'max_ratio': CLAIM, 'mean_ratio': 0.49580681830462137,
                  'safety_holds': False, 'label': 'FUZZ_CLEAN', 'peer_ok': 0},
        'bounds': rows,
        'z3': z,
        'implied_charges': imp,
        'algorithms_that_could_explain_claim_with_charge_ge_sig_bytes': explainable,
        'pinning_ledger': pinning,
        'community_static_scan': scans,
        'scan_verdict_1163': scan_verdict,
        'regression': {'script': REGRESSION, 'rc': rc, 'stdout_tail': tail},
        'demand': ('T-018 harness must state its ratio normalization and emit the per-check charges it '
                   'applied; any ratio above 1.2 must come with a block whose PQ checks are charged '
                   '3,256 / 1,446 / 7,859 WU, otherwise it is not evidence against W3.3.'),
        'scope': ('PQ checks priced at W3.3 or at signature bytes only. Relay-policy pinning is outside '
                  'the block work meter. Community code fetched for static scan only, never executed.'),
        'fails': fails,
        'z3_version': z3.get_version_string(),
        'status': 'PASS' if not fails else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    if fails:
        print('FAIL: ' + '; '.join(fails))
        sys.exit(1)
    print('PASS: T-018 shard 1163 CLEARED under W3.3 | claim %.5f > density ceiling %.6f (any weight); '
          'abs at 1M <= %.6f | claim needs Falcon <= %d or ML-DSA <= %d WU; SLH <= %d < %d sig bytes | '
          'pinning non-blocking | regression PASS | %.1f s' % (
              CLAIM, w['density_cont_any_weight'], w['abs_cont_at_1M'],
              imp['Falcon-padded-512']['max_charge_reaching_claim_wu'],
              imp['ML-DSA-44']['max_charge_reaching_claim_wu'],
              imp['SLH-DSA-128s']['max_charge_reaching_claim_wu'], SIG['SLH-DSA-128s'],
              time.time() - T0))


if __name__ == '__main__':
    main()

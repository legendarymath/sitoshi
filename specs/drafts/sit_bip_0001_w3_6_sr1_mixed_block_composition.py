#!/usr/bin/env python3
'''SIT-BIP-0001 W3.6: an SR-1 claim carrier composes with metered PQ checks and FE-1 inside one block.

0 consensus bytes. R10.2 (SIT-BIP-0501) raised D' to 2,200,000 WU and noted, without proof, that the W3.3
1.2x global bound is unaffected. W3.6 proves the note for mixed blocks.

Model (all work in units of one honest reference block, 1.0 = reference block):
  * SR-1 carrier: charged weight D' + SKEL + U_chain*(n+1), n in 1..255 (R10.2-c).
      receiver work rs <= cap(D') = 1.2*D'/4,000,000 (R10.2-b)
      per-claim chain work <= 1.2/4M per WU of U_chain*(n+1)   (conservative: priced at the ceiling)
      skeleton work <= 1.2/4M * 533 (conservative model) or 0 (skeleton-free model)
  * W3.3 stock checks: charge W33[k], work 1/H[k] (W3.4 tables).
  * FE-1: work <= 1.2/4M per charged WU, by the R6.5.6-b lemma (LIM/4M per WU in FU, LIM = 1.2*2306).
  * Any other weight: 0 metered work (legacy quadratic sighash stays outside the meter, as in W3.5).

Rules:
  W3.6-a At most one SR-1 carrier fits a block: 2*(D' + 533 + 1,664*2) > 4,000,000.
  W3.6-b Every metered class does at most 1.2/4M work per charged WU, so any valid mixed block does at most 1.2x
         work. The conservative model reaches 1.2x exactly. The skeleton-free model tops out at 1.2*(1 - 533/4M).
  W3.6-c Mixing costs nothing: in the worst mixed block, the tolerated SR-1 receiver slowdown equals R10.2's
         standalone figure (622 bp at D' = 2,200,000; 43 bp at 2,080,000), or more in the skeleton-free model.
  W3.6-d No rule change. This confirms the R10.2 note. It does not reopen D', C_FE or the W3.3 charges.
'''
import hashlib
import importlib.util
import json
import math
import re
import subprocess
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
R102 = DR / 'sit_bip_0501_r10_2_robust_margin_reprice.py'
R656 = DR / 'sit_bip_0304_r6_5_6_mixed_block_freeze.py'
W34 = DR / 'sit_bip_0001_w3_4_t005_report_admission.py'

B = 4_000_000
SIX5 = F(6, 5)
DENS = SIX5 / B
SKEL, U_CHAIN = 533, 1664
N_MIN, N_MAX = 1, 255
R_HI = F('0.62130') + F(5, 10 ** 6)
D_OLD = 2_080_000

FAILS = []


def need(c, m):
    if not c:
        FAILS.append(m)
    return bool(c)


def log(m):
    print('[w3.6 %5.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def q(x):
    x = F(x)
    return z3.Q(x.numerator, x.denominator)


def cap(d):
    return DENS * d


def charge(n, d):
    return d + SKEL + U_CHAIN * (n + 1)


# ------------------------------------------------------------ A. pins and live R10.2 rerun
sources = {}
for p in (R102, R656, W34):
    if need(p.exists(), 'missing %s' % p.name):
        sources[p.name] = sha(p)
if FAILS:
    print(json.dumps({'status': 'FAIL', 'fails': FAILS}))
    sys.exit(1)

t102, t656 = R102.read_text(errors='ignore'), R656.read_text(errors='ignore')
for pat in [r'SKEL,\s*U_CHAIN\s*=\s*533,\s*1_664', r'B,\s*GRID\s*=\s*4_000_000,\s*40_000',
            r"R_PRINTED\s*=\s*Fr\('0\.62130'\)", r'D_OLD\s*=\s*2_080_000',
            r'return d \+ SKEL \+ U_CHAIN \* \(n \+ 1\)']:
    need(re.search(pat, t102) is not None, 'R10.2 pin missing: ' + pat)
need('ks_h + np_h <= 1.2 * D_prime / 4,000,000' in t102, 'R10.2-b receiver cap text missing')
for pat in [r'LIM\s*=\s*F\(6,\s*5\)\s*\*\s*FAL_H', r'BLOCK\s*=\s*4_000_000', r'FAL_H\s*=\s*2306']:
    need(re.search(pat, t656) is not None, 'R6.5.6 pin missing: ' + pat)
need('R6.5.6-b Lemma' in t656 and 'every class earns at most LIM/4M per WU' in t656,
     'R6.5.6-b per-WU lemma text missing')

p = subprocess.run([sys.executable, str(R102)], cwd=str(ROOT), capture_output=True, text=True, timeout=300)
r102 = {'rc': p.returncode}
try:
    lines = p.stdout.strip().splitlines()
    js = json.loads('\n'.join(lines[:-1]))
    r102.update({'status': js['status'], 'D_new_wu': js['D_new_wu'], 'D_old_wu': js['D_old_wu'],
                 'slowdown_new_bp': js['tolerance_bp']['new']['slowdown'],
                 'slowdown_old_bp': js['tolerance_bp']['old']['slowdown'], 'pass_line': lines[-1][:200]})
except Exception as e:  # noqa
    r102['parse_error'] = repr(e)
need(p.returncode == 0 and r102.get('status') == 'PASS', 'R10.2 live rerun failed: %s' % r102)
D_NEW = int(r102.get('D_new_wu', 0))
need(D_NEW == 2_200_000, 'R10.2 D_new is %s, expected 2,200,000' % D_NEW)
need(r102.get('D_old_wu') == D_OLD, 'R10.2 D_old mismatch')
log('R10.2 rerun %s' % r102)

spec = importlib.util.spec_from_file_location('w34', W34)
w34 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w34)
KEYS, H, W33 = w34.KEYS, w34.HONEST, w34.W33
need(W33 == {w34.ML: 3256, w34.FAL: 1446, w34.SLH: 7859}, 'W3.3 charge table changed')
need(H == {w34.ML: 1024, w34.FAL: 2306, w34.SLH: 496}, 'honest count table changed')
pq_dens = {k: F(1, W33[k] * H[k]) for k in KEYS}
pq_max = max(pq_dens.values())
need(pq_max == F(1, 3_334_144), 'PQ max density not 1/3,334,144')
need(pq_max < DENS, 'a W3.3 class exceeds 1.2/4M per WU')
log('PQ densities (per WU) %s | ceiling %s' % ({k: str(v) for k, v in pq_dens.items()}, DENS))

# ------------------------------------------------------------ B. exact LP optimum per n (fractional knapsack)

def lp_max(d, n, rs, skel_work, fe1=True):
    c = charge(n, d)
    if c > B:
        return None
    fill = DENS if fe1 else pq_max
    return rs + DENS * U_CHAIN * (n + 1) + (DENS * SKEL if skel_work else 0) + fill * (B - c)


lp = {}
for tag, d in (('new', D_NEW), ('old', D_OLD)):
    cons = [lp_max(d, n, cap(d), True) for n in range(N_MIN, N_MAX + 1)]
    free = [lp_max(d, n, cap(d), False) for n in range(N_MIN, N_MAX + 1)]
    pq_only = [lp_max(d, n, cap(d), True, fe1=False) for n in range(N_MIN, N_MAX + 1)]
    meas = [lp_max(d, n, R_HI, True) for n in range(N_MIN, N_MAX + 1)]
    need(all(v is not None for v in cons), '%s: some n does not fit a block' % tag)
    need(all(v == SIX5 for v in cons), '%s: conservative LP optimum not exactly 1.2 for every n' % tag)
    need(all(v == SIX5 * (1 - F(SKEL, B)) for v in free), '%s: skeleton-free optimum not 1.2(1-533/4M)' % tag)
    need(max(pq_only) < SIX5, '%s: PQ-only fill reaches 1.2' % tag)
    need(max(meas) == R_HI + DENS * (B - d), '%s: measured-host optimum mismatch' % tag)
    lp[tag] = {'D': d, 'cons_max': str(max(cons)), 'skel_free_max': float(max(free)),
               'pq_only_fill_max': float(max(pq_only)),
               'pq_only_worst_n': N_MIN + pq_only.index(max(pq_only)),
               'measured_host_max': float(max(meas)),
               'two_carriers_min_wu': 2 * charge(N_MIN, d)}
    need(2 * charge(N_MIN, d) > B, '%s: two SR-1 carriers fit a block' % tag)
log('LP %s' % lp)


def bp_cons(d):
    return math.floor((cap(d) / R_HI - 1) * 10000)


def bp_free(d):
    return math.floor((DENS * (d + SKEL) / R_HI - 1) * 10000)


tol = {'new': {'cons': bp_cons(D_NEW), 'skel_free': bp_free(D_NEW)},
       'old': {'cons': bp_cons(D_OLD), 'skel_free': bp_free(D_OLD)}}
need(tol['new']['cons'] == r102.get('slowdown_new_bp'), 'mixed conservative tolerance != R10.2 standalone')
need(tol['old']['cons'] == r102.get('slowdown_old_bp') == 43, 'old mixed tolerance != 43 bp')
need(tol['new']['skel_free'] >= tol['new']['cons'], 'skeleton-free tolerance below conservative')
log('tolerance bp %s' % tol)

# ------------------------------------------------------------ C. Z3

def z3_block(d, rs_ub, skel_work, target, strict=True, carrier=True):
    s = z3.Solver()
    x = {k: z3.Real('x%d' % i) for i, k in enumerate(KEYS)}
    f, o, rs, wc, wf, wsk = z3.Reals('f o rs wc wf wsk')
    n = z3.Int('n')
    nr = z3.ToReal(n)
    s.add(f >= 0, o >= 0, wf >= 0, wf <= q(DENS) * f, *[x[k] >= 0 for k in KEYS])
    stock_w = z3.Sum([x[k] * W33[k] for k in KEYS])
    stock_u = z3.Sum([x[k] * z3.Q(1, H[k]) for k in KEYS])
    if carrier:
        s.add(n >= N_MIN, n <= N_MAX, rs >= 0, rs <= q(rs_ub), wc >= 0, wc <= q(DENS * U_CHAIN) * (nr + 1),
              wsk >= 0, wsk <= (q(DENS * SKEL) if skel_work else 0))
        s.add(q(d + SKEL) + U_CHAIN * (nr + 1) + stock_w + f + o <= B)
        work = rs + wc + wsk + stock_u + wf
    else:
        s.add(stock_w + f + o <= B)
        work = stock_u + wf
    s.add(work > q(target) if strict else work >= q(target))
    return str(s.check())


def two_carriers(d):
    s = z3.Solver()
    a, b = z3.Ints('a b')
    s.add(a >= N_MIN, a <= N_MAX, b >= N_MIN, b <= N_MAX)
    s.add(2 * (d + SKEL) + U_CHAIN * (a + 1) + U_CHAIN * (b + 1) <= B)
    return str(s.check())


TOP_FREE = SIX5 * (1 - F(SKEL, B))
lem = {}
for tag, d in (('new', D_NEW), ('old', D_OLD)):
    bc, bf = tol[tag]['cons'], tol[tag]['skel_free']
    lem.update({
        '%s_L1_cons_over_1.2' % tag: (z3_block(d, cap(d), True, SIX5), 'unsat'),
        '%s_L2_cons_reaches_1.2' % tag: (z3_block(d, cap(d), True, SIX5, strict=False), 'sat'),
        '%s_L3_free_over_top' % tag: (z3_block(d, cap(d), False, TOP_FREE), 'unsat'),
        '%s_L4_free_reaches_top' % tag: (z3_block(d, cap(d), False, TOP_FREE, strict=False), 'sat'),
        '%s_L5_two_carriers_fit' % tag: (two_carriers(d), 'unsat'),
        '%s_L6_cons_slow_%dbp_over_1.2' % (tag, bc): (z3_block(d, R_HI * (1 + F(bc, 10000)), True, SIX5), 'unsat'),
        '%s_L7_cons_slow_%dbp_over_1.2' % (tag, bc + 1): (z3_block(d, R_HI * (1 + F(bc + 1, 10000)), True, SIX5), 'sat'),
        '%s_L8_free_slow_%dbp_over_1.2' % (tag, bf): (z3_block(d, R_HI * (1 + F(bf, 10000)), False, SIX5), 'unsat'),
        '%s_L9_free_slow_%dbp_over_1.2' % (tag, bf + 1): (z3_block(d, R_HI * (1 + F(bf + 1, 10000)), False, SIX5), 'sat'),
        '%s_L10_measured_over_bound' % tag: (z3_block(d, R_HI, True, R_HI + DENS * (B - d)), 'unsat'),
    })
lem['L11_no_carrier_over_1.2'] = (z3_block(D_NEW, 0, True, SIX5, carrier=False), 'unsat')
lem['L12_no_carrier_pq_fe1_reaches_1.2'] = (z3_block(D_NEW, 0, True, SIX5, strict=False, carrier=False), 'sat')
for k, (got, want) in lem.items():
    need(got == want, 'z3 %s = %s (want %s)' % (k, got, want))
z3_out = {k: v[0] for k, v in lem.items()}
log('z3 %s' % z3_out)

rule = {
    'W3.6-a': 'At most one SR-1 carrier per block: 2 x %d WU > 4,000,000 at D_prime = %d (2 x %d at %d).' % (
        charge(N_MIN, D_NEW), D_NEW, charge(N_MIN, D_OLD), D_OLD),
    'W3.6-b': 'Every metered class (SR-1 receiver at its R10.2-b cap, SR-1 chain, W3.3 stock checks, FE-1 under R6.5.6-b) does at most 1.2/4,000,000 work per charged WU. Any valid mixed block therefore does at most 1.2x (conservative model, reached exactly) or 1.2*(1-533/4M) = %.8f (skeleton-free).' % float(TOP_FREE),
    'W3.6-c': 'Composition costs SR-1 no margin: worst-mixed-block receiver slowdown tolerance %d bp conservative / %d bp skeleton-free at D_prime = %d (R10.2 standalone %d bp); %d / %d bp at %d.' % (
        tol['new']['cons'], tol['new']['skel_free'], D_NEW, r102.get('slowdown_new_bp', -1), tol['old']['cons'], tol['old']['skel_free'], D_OLD),
    'W3.6-d': '0 consensus bytes. Confirms the R10.2 note; D_prime, C_FE/K_FE and the W3.3 charges are unchanged.',
}
status = 'PASS' if not FAILS else 'FAIL'
out = {'spec': 'SIT-BIP-0001', 'revision': 'W3.6', 'sources_sha256': sources, 'r10_2_rerun': r102,
       'ceiling_per_wu': str(DENS), 'pq_density_per_wu': {k: str(v) for k, v in pq_dens.items()},
       'lp_optimum': lp, 'tolerance_bp': tol, 'z3': z3_out, 'z3_version': z3.get_version_string(),
       'rule_text': rule, 'scope': 'Legacy quadratic sighash and non-metered weight carry 0 metered work, as in W3.5. FE-1 density relies on the R6.5.6-b lemma at u <= U_mix(1,602).',
       'fails': FAILS, 'status': status, 'runtime_s': round(time.time() - T0, 2)}
print(json.dumps(out, indent=1, sort_keys=True))
print('%s: W3.6 | D %d | 1 carrier/block | mixed max cons %s skel-free %.8f | PQ-only %.6f | tol %d/%d bp (R10.2 %s) | old %d/%d bp | z3 %d lemmas | %.2f s' % (
    status, D_NEW, lp.get('new', {}).get('cons_max'), float(TOP_FREE), lp.get('new', {}).get('pq_only_fill_max', 0),
    tol['new']['cons'], tol['new']['skel_free'], r102.get('slowdown_new_bp'), tol['old']['cons'], tol['old']['skel_free'],
    len(lem), time.time() - T0))
sys.exit(0 if not FAILS else 1)

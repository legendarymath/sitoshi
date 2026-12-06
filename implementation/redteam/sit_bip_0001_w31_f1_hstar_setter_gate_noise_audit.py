#!/usr/bin/env python3
'''Red-Team W31-F1: W3.1's paired PQ-share gate for the algorithm that sets H* has no real headroom.

SIT-BIP-0001 W3.1 (Turn 1875) qualifies a host iff every paired median
    metric = (t(B) - t(stock subset)) / (1.2 * H*_h * W_P / 4M)  <=  1.
For the algorithm that sets H*_h (SLH-DSA-128s on the reference host), the charge is
C = ceil(5*4M/(6*H)), so the reference rate sits at
    rho = 4,000,000 / (1.2 * 496 * 6721) = 0.99991520...
and the metric is exactly rho * L, with L = (paired per-check time) / (reference per-check time).
The W3.1-b rule therefore passes only if L <= 1/rho = 1.0000848: 0.0085% headroom, far below
timing noise. This audit:
  A. checks the identity and its threshold with exact rationals and Z3;
  B. reuses W3.1's own Rust/libsecp256k1 build, pure-Python BIP-340 signer and liboqs plumbing;
  C. runs K independent replays (default 8) of 20 order-balanced rounds each over
     1,024 BIP-340 checks, the three W1 reference panels and the 64-SLH mixed block;
  D. reports the W3.1-b fail count across replays, the replay-to-replay spread versus the
     headroom, m_h for each replay (W3-c), and a nested bootstrap upper bound U on the pooled metric.
Proposed W3.1-d (0 consensus bytes, a tighter rule): a host qualifies only if U <= 1 over >= 8
independent replays.
Status PASS means the audit executed with all integrity checks green. The finding is in 'verdict'.
'''
import collections
import ctypes as ct
import hashlib
import importlib.util
import json
import math
import os
import random
import statistics
import sys
import tempfile
import time
from fractions import Fraction as Fr
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
W31_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0001_w3_1_same_run_native_panel.py'
WU = 4_000_000
R = Fr(6, 5)
N_S = 1024
FIX = 16
SLH = 'SLH-DSA-128s'
CHARGE = {'ML-DSA-44': 3256, 'Falcon-padded-512': 1446, SLH: 6721}
REF = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, SLH: 496}
N_MIX = 64
WP_SLH = N_MIX * CHARGE[SLH]
K = int(os.environ.get('RT_W31_REPLAYS', '8'))
ROUND_MULT = 4
B = int(os.environ.get('RT_W31_BOOT', '1000'))
fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def q(f):
    f = Fr(f)
    return z3.Q(f.numerator, f.denominator)


def file_sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location('w31_panel', W31_PATH)
w31 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w31)
need(w31.CHARGE == CHARGE and w31.REF == REF and w31.N_S == N_S and w31.FIX == FIX,
     'W3.1 constants drifted from this audit')
need(w31.MIXES.get('mix_slh64') == {SLH: N_MIX}, 'W3.1 mix_slh64 composition drifted')

# ---------------------------------------------------------------- Part A: exact structure + Z3
rho = {l: Fr(WU) / (R * REF[l] * CHARGE[l]) for l in REF}
rho_slh = rho[SLH]
L_crit = 1 / rho_slh
headroom = L_crit - 1
need(rho_slh < 1 and headroom < Fr(1, 10000), 'SLH structural headroom is not sub-0.01%')


def z3_part():
    p, h, c = z3.Reals('p h c')
    base = [p > 0, h > 0, c > 0]
    metric = (p * c) / (q(R) * (REF[SLH] * h) * c * CHARGE[SLH] / WU)
    L = p / h
    s1 = z3.Solver(); s1.set('timeout', 60000)
    s1.add(*base); s1.add(metric != L * q(rho_slh))
    s2 = z3.Solver(); s2.set('timeout', 60000)
    s2.add(*base); s2.add(metric <= 1, L > q(L_crit))
    s3 = z3.Solver(); s3.set('timeout', 60000)
    s3.add(*base); s3.add(L == q(L_crit * Fr(1000001, 1000000)), metric > 1)
    return {'identity_metric_eq_rho_L': str(s1.check()), 'pass_implies_L_le_1_over_rho': str(s2.check()),
            'ctrl_L_plus_1e-6_flags': str(s3.check())}


z = z3_part()
need(z['identity_metric_eq_rho_L'] == 'unsat', 'Z3 identity: %s' % z)
need(z['pass_implies_L_le_1_over_rho'] == 'unsat', 'Z3 threshold: %s' % z)
need(z['ctrl_L_plus_1e-6_flags'] == 'sat', 'Z3 control: %s' % z)


# ---------------------------------------------------------------- Part B/C: native replays
def summarize(rounds, names_ok=True):
    med = {nm: statistics.median([rd[nm] for rd in rounds]) for nm in rounds[0]}
    ref = {l: med['ref_' + l] for l in REF}
    h_alg = max(ref, key=ref.get)
    H = ref[h_alg]
    dP = 1.2 * H / WU
    metric = statistics.median([(rd['mix_slh64'] - rd['schnorr_1024']) / (dP * WP_SLH) for rd in rounds])
    t_ref = ref[SLH] / REF[SLH]
    L = statistics.median([(rd['mix_slh64'] - rd['schnorr_1024']) / N_MIX / t_ref for rd in rounds])
    m_h = (med['schnorr_1024'] / N_S / 50) / dP
    return {'metric': metric, 'L': L, 'm_h': m_h, 'Hstar_alg': h_alg, 'Hstar_ms': H / 1e6,
            'rho_ref': {l: (ref[l] / REF[l]) / (dP * CHARGE[l]) for l in REF}}


with tempfile.TemporaryDirectory(prefix='rt-w31f1-') as scratch:
    lib, meta = w31.build(Path(scratch))
    rows = []
    for k in range(FIX):
        sk = w31.sha(b'rt-w31f1-sk' + bytes([k]))
        msg = w31.sha(b'rt-w31f1-msg' + bytes([k]))
        aux = w31.sha(b'rt-w31f1-aux' + bytes([k]))
        pk, sig = w31.sign340(sk, msg, aux)
        need(w31.verify340(pk, msg, sig), 'python BIP-340 self-verify %d' % k)
        rows.append(pk + msg + sig)
    srows = b''.join(rows)
    need(lib.schnorr(srows, FIX, FIX) == FIX, 'libsecp256k1 rejects fixtures')
    need(lib.schnorr(w31.flip(srows, 32), FIX, FIX) == FIX - 1, 'BIP-340 changed-message control')

    import oqs
    enabled = oqs.get_enabled_sig_mechanisms()
    oqs_path = w31.mapped('liboqs.so')
    oq = ct.CDLL(str(oqs_path))
    oq.OQS_SIG_new.argtypes = [ct.c_char_p]
    oq.OQS_SIG_new.restype = ct.c_void_p
    verify = ct.cast(oq.OQS_SIG_verify, ct.c_void_p)
    pqf = {}
    for label, keys in w31.WANT.items():
        nm = next((n for key in keys for n in enabled if w31.norm(n) == key), None)
        if nm is None:
            raise RuntimeError('missing stock algorithm ' + label)
        alg = oq.OQS_SIG_new(nm.encode())
        recs = []
        for k in range(FIX):
            msg = w31.sha(b'rt-w31f1' + nm.encode() + bytes([k]))
            with oqs.Signature(nm) as signer:
                pkk = signer.generate_keypair()
                sg = signer.sign(msg)
                need(signer.verify(msg, sg, pkk), 'stock positive ' + nm)
            recs.append((msg, pkk, sg))
        kl, sl = len(recs[0][1]), len(recs[0][2])
        need(all(len(p_) == kl and len(s_) == sl for _, p_, s_ in recs), 'variable width ' + nm)
        blob = b''.join(m + p_ + s_ for m, p_, s_ in recs)
        pqf[label] = (alg, blob, kl, sl)
        need(lib.pq(verify, alg, blob, kl, sl, FIX, FIX) == FIX, 'native positive ' + label)
        need(lib.pq(verify, alg, w31.flip(blob, 0), kl, sl, FIX, FIX) == FIX - 1, 'native negative ' + label)

    def run_pq(label, count):
        alg, blob, kl, sl = pqf[label]
        return lib.pq(verify, alg, blob, kl, sl, FIX, count)

    tasks = {'schnorr_1024': ((lambda: lib.schnorr(srows, FIX, N_S)), N_S)}
    for l, c in REF.items():
        tasks['ref_' + l] = ((lambda l=l, c=c: run_pq(l, c)), c)
    tasks['mix_slh64'] = ((lambda: lib.schnorr(srows, FIX, N_S) + run_pq(SLH, N_MIX)), N_S + N_MIX)
    names = list(tasks)
    n = len(names)

    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    replays = []
    for rep in range(K):
        for nm, (fn, cnt) in tasks.items():
            for _ in range(2):
                if fn() != cnt:
                    raise RuntimeError('warmup ' + nm)
        rounds, orders = [], []
        for r in range(ROUND_MULT * n):
            base = names if (r // n) % 2 == 0 else names[::-1]
            order = base[r % n:] + base[:r % n]
            times = {}
            for nm in order:
                fn, cnt = tasks[nm]
                t0 = time.thread_time_ns()
                got = fn()
                el = time.thread_time_ns() - t0
                if got != cnt or el <= 0:
                    raise RuntimeError('timing validation ' + nm)
                times[nm] = el
            rounds.append(times)
            orders.append(order)
        for nm in names:
            pos = collections.Counter(o.index(nm) for o in orders)
            need(pos == dict.fromkeys(range(n), ROUND_MULT), 'order imbalance %s replay %d' % (nm, rep))
        replays.append(rounds)

# ---------------------------------------------------------------- Part D: analysis
summaries = [summarize(rr) for rr in replays]
metrics = [s['metric'] for s in summaries]
Ls = [s['L'] for s in summaries]
fail_replays = sum(1 for m in metrics if m > 1)
slh_sets_H = all(s['Hstar_alg'] == SLH for s in summaries)
if not slh_sets_H:
    notes.append('SLH-DSA did not set H* in every replay; rho*L identity applies only to replays where it did')
mean_m = statistics.mean(metrics)
sd_m = statistics.stdev(metrics) if K > 1 else 0.0
z_score = (1 - mean_m) / sd_m if sd_m > 0 else None
ref_slh_ms = [s['Hstar_ms'] for s in summaries if s['Hstar_alg'] == SLH]
cv_H = statistics.stdev(ref_slh_ms) / statistics.mean(ref_slh_ms) if len(ref_slh_ms) > 1 else None

rng = random.Random(1876)
boot = []
for _ in range(B):
    ms = []
    for _k in range(K):
        rr = replays[rng.randrange(K)]
        rs = [rr[rng.randrange(len(rr))] for _ in range(len(rr))]
        ms.append(summarize(rs)['metric'])
    boot.append(statistics.median(ms))
boot.sort()
U = boot[max(0, math.ceil(0.95 * B) - 1)]
p_exceed = sum(1 for b in boot if b > 1) / B
pooled = statistics.median(metrics)
mh_min = min(s['m_h'] for s in summaries)

rule_defect = bool(fail_replays > 0 or (z_score is not None and z_score < 2) or sd_m > float(headroom))
w31d_pass = bool(U <= 1 and slh_sets_H)
blockers = []
if not w31d_pass:
    blockers.append('W31-F1: pooled bootstrap U = %.6f > 1 (or H* not set by SLH-DSA in every replay); SLH-DSA in-mix rate exceeds the 1.2x cap on this host; demand a charge margin C_SLH >= ceil(6721*U) or a re-derived H*' % U)
blockers.append('W31-F1 rule text: Architect must replace W3.1-b "every paired median <= 1" with W3.1-d (U <= 1 over >= 8 independent replays) for the algorithm that sets H*')

verdict = ('W3.1-b single-run gate is noise-decided for the algorithm that sets H* (%s); ' % (
    'observed %d/%d replay fails' % (fail_replays, K) if fail_replays else 'replay sd %.2e vs headroom %.2e, z=%s' % (
        sd_m, float(headroom), 'n/a' if z_score is None else '%.2f' % z_score))) + (
    'under W3.1-d this host PASSES (U=%.6f <= 1).' % U if w31d_pass else 'under W3.1-d this host FAILS (U=%.6f).' % U)

out = {
    'audit': 'Red-Team W31-F1: H*-setter paired-gate noise audit of SIT-BIP-0001 W3.1; 0 consensus bytes',
    'pins': {'w31_sha256': file_sha(W31_PATH), 'audit_sha256': file_sha(__file__),
             'liboqs': str(oqs_path), 'liboqs_sha256': file_sha(oqs_path),
             'panel_so_sha256': meta.get('panel_so_sha256'), 'rustc': meta.get('rustc'), 'pinned_cpu': core},
    'partA': {'rho_exact': {l: str(v) for l, v in rho.items()}, 'rho_float': {l: float(v) for l, v in rho.items()},
              'L_crit_slh': float(L_crit), 'headroom_slh': float(headroom), 'z3': z},
    'replays': [{'metric': round(s['metric'], 7), 'L': round(s['L'], 7), 'm_h': round(s['m_h'], 4),
                 'Hstar_alg': s['Hstar_alg'], 'Hstar_ms': round(s['Hstar_ms'], 4),
                 'rho_ref': {l: round(v, 6) for l, v in s['rho_ref'].items()}} for s in summaries],
    'replays_K': K, 'rounds_per_replay': ROUND_MULT * len(names),
    'w31b_fail_replays': fail_replays,
    'metric_mean': mean_m, 'metric_sd_between_replays': sd_m, 'sd_over_headroom': sd_m / float(headroom),
    'z_score_to_1': z_score, 'Hstar_cv_between_replays': cv_H,
    'pooled_metric_median': pooled, 'L_median_of_replays': statistics.median(Ls),
    'bootstrap': {'B': B, 'U95': U, 'p_pooled_gt_1': p_exceed},
    'W3c_m_h_min': mh_min, 'W3c_all_replays_m_h_ge_1': bool(mh_min >= 1),
    'slh_sets_Hstar_every_replay': slh_sets_H,
    'rule_defect_confirmed': rule_defect, 'w31d_host_pass': w31d_pass,
    'verdict': verdict,
    'W2_F1_status': 'CLOSED in substance by W3 + W3.1: stock-only blocks yield no PQ metric; same-run m_h >= 1 in all %d replays here (min %.3f).' % (K, mh_min) if mh_min >= 1 else 'REOPENED: m_h < 1 in a replay',
    'demand_W3.1-d': 'For the algorithm that sets H*_h, W3-d passes iff the nested-bootstrap one-sided 95% upper bound U of the pooled paired metric over >= 8 independent replays (>= 20 order-balanced rounds each) is <= 1. Other algorithms keep W3.1-b. 0 consensus bytes; strictly tighter than a single 16-round median.',
    'remaining_release_blockers': blockers,
    'scope': 'One pinned server core, warm native verification via W3.1\'s own build (rust-secp256k1 0.29.1, liboqs C by function pointer), 16 cycled fixtures as in W3.1. Sighash, legacy ECDSA and quadratic-sighash cases are outside the timers. No consumer or ARM64 hosts. FE-1 and SR-1H items are not in v0.9 and are not tested here.',
    'notes': notes, 'fails': fails,
    'status': 'PASS' if not fails else 'FAIL',
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
print('%s: W31-F1 | rho_slh %.8f headroom %.2e | K=%d fails(W3.1-b) %d | metric mean %.5f sd %.2e (sd/headroom %.1f) | U95 %.6f p>1 %.3f | m_h min %.3f | W3.1-d host %s | z3 %s/%s/%s | %.1f s' % (
    out['status'], float(rho_slh), float(headroom), K, fail_replays, mean_m, sd_m, sd_m / float(headroom),
    U, p_exceed, mh_min, 'PASS' if w31d_pass else 'FAIL', z['identity_metric_eq_rho_L'],
    z['pass_implies_L_le_1_over_rho'], z['ctrl_L_plus_1e-6_flags'], out['runtime_s']))
sys.exit(0 if not fails else 1)

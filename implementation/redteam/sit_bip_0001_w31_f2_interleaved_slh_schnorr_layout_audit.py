#!/usr/bin/env python3
'''Red-Team W31-F2: interleaved Schnorr/SLH-DSA layout audit for SIT-BIP-0001 W3.1 (0 consensus bytes).

W31-F1 (Turn 1880) measured L = 1.00107 for 64 SLH-DSA-128s checks placed after 1,024 BIP-340 checks,
against a structural headroom of 1/rho - 1 = 0.0085%. This audit asks where that excess comes from and
whether a hostile miner can make it larger by interleaving the two kinds of check:
  1. run length: 64 SLH checks alone versus the 496-check reference panel (L_count);
  2. batched interference: (mix - stock) / (64 SLH alone) (R_schnorr_batched);
  3. interleaving: 64 x [k Schnorr checks, then 1 SLH check] for k = 1 and k = 16, priced by a 2x2
     design with zero-count native calls so harness overhead cancels:
         L_int(k) = ((I_k - A_k) / 64) / t_ref,  X(k) = (I_k - A_k) / (B - N) - 1,
     where A_k replaces each SLH check with a zero-count call, B replaces each Schnorr call with a
     zero-count call, and N replaces both.
For each layout it reports a nested bootstrap 95% interval over K independent replays, the W3-d metric
rho*L, and the smallest SLH-DSA charge C with rho(C)*U <= 1, checked with Z3.
Status PASS means every integrity check held. The finding is in 'verdict'.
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
SLH = 'SLH-DSA-128s'
C_SLH = 6721
REF_N = 496
N_S = 1024
FIX = 16
N_MIX = 64
K = int(os.environ.get('RT_W31F2_REPLAYS', '6'))
ROUND_MULT = 2
B = int(os.environ.get('RT_W31F2_BOOT', '800'))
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
need(w31.CHARGE.get(SLH) == C_SLH and w31.REF.get(SLH) == REF_N and w31.FIX == FIX and w31.N_S == N_S,
     'W3.1 constants drifted from this audit')

rho = Fr(WU) / (R * REF_N * C_SLH)
L_crit = 1 / rho
need(abs(float(rho) - 0.9999152) < 1e-6, 'rho_slh drifted from W31-F1')


def c_needed(L):
    return math.ceil(Fr(WU) * Fr(L) / (R * REF_N))


need(c_needed(1) == C_SLH, 'charge formula does not reproduce 6721 WU at L = 1')
need(c_needed(L_crit) == C_SLH, 'charge formula: L_crit must still fit 6721 WU')
need(c_needed(L_crit * Fr(1000001, 1000000)) == C_SLH + 1, 'charge formula control: L_crit + 1e-6 must need 6722 WU')

# ---------------------------------------------------------------- native build, fixtures, controls
with tempfile.TemporaryDirectory(prefix='rt-w31f2-') as scratch:
    lib, meta = w31.build(Path(scratch))
    rows = []
    for k in range(FIX):
        sk = w31.sha(b'rt-w31f2-sk' + bytes([k]))
        msg = w31.sha(b'rt-w31f2-msg' + bytes([k]))
        aux = w31.sha(b'rt-w31f2-aux' + bytes([k]))
        pk, sig = w31.sign340(sk, msg, aux)
        need(w31.verify340(pk, msg, sig), 'python BIP-340 self-verify %d' % k)
        rows.append(pk + msg + sig)
    srows = b''.join(rows)
    need(lib.schnorr(srows, FIX, FIX) == FIX, 'libsecp256k1 rejects fixtures')
    need(lib.schnorr(w31.flip(srows, 32), FIX, FIX) == FIX - 1, 'BIP-340 changed-message control')
    need(lib.schnorr(srows, FIX, 0) == 0, 'zero-count schnorr call must verify nothing')

    import oqs
    enabled = oqs.get_enabled_sig_mechanisms()
    oqs_path = w31.mapped('liboqs.so')
    oq = ct.CDLL(str(oqs_path))
    oq.OQS_SIG_new.argtypes = [ct.c_char_p]
    oq.OQS_SIG_new.restype = ct.c_void_p
    verify = ct.cast(oq.OQS_SIG_verify, ct.c_void_p)
    nm = next((n for key in w31.WANT[SLH] for n in enabled if w31.norm(n) == key), None)
    if nm is None:
        raise RuntimeError('missing stock SLH-DSA-128s')
    alg = oq.OQS_SIG_new(nm.encode())
    recs = []
    for k in range(FIX):
        msg = w31.sha(b'rt-w31f2' + nm.encode() + bytes([k]))
        with oqs.Signature(nm) as signer:
            pkk = signer.generate_keypair()
            sg = signer.sign(msg)
            need(signer.verify(msg, sg, pkk), 'stock positive %d' % k)
        recs.append((msg, pkk, sg))
    kl, sl = len(recs[0][1]), len(recs[0][2])
    need(all(len(p_) == kl and len(s_) == sl for _, p_, s_ in recs), 'variable SLH width')
    blob = b''.join(m + p_ + s_ for m, p_, s_ in recs)
    one = [m + p_ + s_ for m, p_, s_ in recs]
    need(lib.pq(verify, alg, blob, kl, sl, FIX, FIX) == FIX, 'native SLH positive')
    need(lib.pq(verify, alg, w31.flip(blob, 0), kl, sl, FIX, FIX) == FIX - 1, 'native SLH negative')
    need(all(lib.pq(verify, alg, one[k], kl, sl, 1, 1) == 1 for k in range(FIX)), 'single-fixture SLH positive')
    need(lib.pq(verify, alg, w31.flip(one[3], 0), kl, sl, 1, 1) == 0, 'single-fixture SLH negative')
    need(lib.pq(verify, alg, one[0], kl, sl, 1, 0) == 0, 'zero-count pq call must verify nothing')

    S = lib.schnorr
    P = lib.pq

    def inter(ks, kp):
        tot = 0
        for i in range(N_MIX):
            tot += S(srows, FIX, ks)
            tot += P(verify, alg, one[i % FIX], kl, sl, 1, kp)
        return tot

    tasks = {
        'schnorr_1024': ((lambda: S(srows, FIX, N_S)), N_S),
        'ref_slh496': ((lambda: P(verify, alg, blob, kl, sl, FIX, REF_N)), REF_N),
        'slh64': ((lambda: P(verify, alg, blob, kl, sl, FIX, N_MIX)), N_MIX),
        'mix_slh64': ((lambda: S(srows, FIX, N_S) + P(verify, alg, blob, kl, sl, FIX, N_MIX)), N_S + N_MIX),
        'I1': ((lambda: inter(1, 1)), 2 * N_MIX),
        'A1': ((lambda: inter(1, 0)), N_MIX),
        'I16': ((lambda: inter(16, 1)), 17 * N_MIX),
        'A16': ((lambda: inter(16, 0)), 16 * N_MIX),
        'B': ((lambda: inter(0, 1)), N_MIX),
        'N': ((lambda: inter(0, 0)), 0),
    }
    names = list(tasks)
    n = len(names)
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    replays = []
    for rep in range(K):
        for nm_, (fn, cnt) in tasks.items():
            for _ in range(2):
                if fn() != cnt:
                    raise RuntimeError('warmup ' + nm_)
        rounds, orders = [], []
        for r in range(ROUND_MULT * n):
            base = names if (r // n) % 2 == 0 else names[::-1]
            order = base[r % n:] + base[:r % n]
            times = {}
            for nm_ in order:
                fn, cnt = tasks[nm_]
                t0 = time.thread_time_ns()
                got = fn()
                el = time.thread_time_ns() - t0
                if got != cnt or el <= 0:
                    raise RuntimeError('timing validation ' + nm_)
                times[nm_] = el
            rounds.append(times)
            orders.append(order)
        for nm_ in names:
            pos = collections.Counter(o.index(nm_) for o in orders)
            need(pos == dict.fromkeys(range(n), ROUND_MULT), 'order imbalance %s replay %d' % (nm_, rep))
        replays.append(rounds)


# ---------------------------------------------------------------- analysis
def ratios(rd):
    t_ref = rd['ref_slh496'] / REF_N
    return {
        'L_mix_batched': (rd['mix_slh64'] - rd['schnorr_1024']) / N_MIX / t_ref,
        'L_count_64_vs_496': rd['slh64'] / N_MIX / t_ref,
        'R_schnorr_batched': (rd['mix_slh64'] - rd['schnorr_1024']) / rd['slh64'],
        'L_interleave_k1': (rd['I1'] - rd['A1']) / N_MIX / t_ref,
        'L_interleave_k16': (rd['I16'] - rd['A16']) / N_MIX / t_ref,
        'L_percall_alone': (rd['B'] - rd['N']) / N_MIX / t_ref,
        'X_k1': (rd['I1'] - rd['A1']) / (rd['B'] - rd['N']) - 1,
        'X_k16': (rd['I16'] - rd['A16']) / (rd['B'] - rd['N']) - 1,
    }


pre = [[ratios(rd) for rd in rr] for rr in replays]
KEYS = list(pre[0][0])
per_rep = [{k: statistics.median([r[k] for r in pr]) for k in KEYS} for pr in pre]
point = {k: statistics.median([p[k] for p in per_rep]) for k in KEYS}
rng = random.Random(1882)
boot = {k: [] for k in KEYS}
for _ in range(B):
    reps = []
    for _k in range(K):
        pr = pre[rng.randrange(K)]
        rs = [pr[rng.randrange(len(pr))] for _ in range(len(pr))]
        reps.append({k: statistics.median([r[k] for r in rs]) for k in KEYS})
    for k in KEYS:
        boot[k].append(statistics.median([x[k] for x in reps]))
ci = {}
for k in KEYS:
    bs = sorted(boot[k])
    ci[k] = {'lo05': bs[max(0, math.floor(0.05 * B))], 'hi95': bs[min(B - 1, math.ceil(0.95 * B) - 1)]}

GATE = ['L_mix_batched', 'L_interleave_k1', 'L_interleave_k16']
gate = {}
for k in GATE:
    U_L = ci[k]['hi95']
    gate[k] = {'L_point': point[k], 'L_lo05': ci[k]['lo05'], 'L_hi95': U_L,
               'metric_point': float(rho) * point[k], 'U_metric': float(rho) * U_L,
               'C_needed_WU': c_needed(U_L), 'passes_W31d_at_6721': bool(c_needed(U_L) <= C_SLH)}
worst = max(GATE, key=lambda k: ci[k]['hi95'])
C_req = gate[worst]['C_needed_WU']


def z3_charge(LU, creq):
    C = z3.Int('C')
    lhs = q(Fr(WU) * Fr(LU))
    den = q(R * REF_N)
    s1 = z3.Solver(); s1.set('timeout', 60000)
    s1.add(C >= creq, lhs > den * C)
    s2 = z3.Solver(); s2.set('timeout', 60000)
    s2.add(C == creq - 1, lhs <= den * C)
    s3 = z3.Solver(); s3.set('timeout', 60000)
    s3.add(C == C_SLH, lhs > den * C)
    return {'creq_and_above_pass': str(s1.check()), 'creq_minus_1_passes': str(s2.check()),
            'current_6721_fails': str(s3.check())}


zc = z3_charge(ci[worst]['hi95'], C_req)
need(zc['creq_and_above_pass'] == 'unsat', 'Z3: some C >= C_req still fails: %s' % zc)
need(zc['creq_minus_1_passes'] == 'unsat', 'Z3: C_req is not minimal: %s' % zc)
need(zc['current_6721_fails'] == ('sat' if C_req > C_SLH else 'unsat'), 'Z3 current-charge check disagrees with exact arithmetic: %s' % zc)

count_sig = bool(ci['L_count_64_vs_496']['lo05'] > 1)
batched_interf_sig = bool(ci['R_schnorr_batched']['lo05'] > 1)
inter_sig = {kk: bool(ci['X_' + kk]['lo05'] > 0) for kk in ('k1', 'k16')}
amplifies = bool(any(ci['L_interleave_' + kk]['lo05'] > ci['L_mix_batched']['hi95'] for kk in ('k1', 'k16')))
f2_open = bool(C_req > C_SLH)
Hstar_ms = statistics.median([rd['ref_slh496'] for rr in replays for rd in rr]) / 1e6
dec = {'ln_L_mix': math.log(point['L_mix_batched']), 'ln_L_count': math.log(point['L_count_64_vs_496']),
       'ln_R_schnorr': math.log(point['R_schnorr_batched']),
       'note': 'medians of products are not exactly products of medians; ln terms are approximate shares'}

causes = []
if count_sig:
    causes.append('short-run cost (64 vs 496 checks) significant')
if batched_interf_sig:
    causes.append('Schnorr cache interference in batched mix significant')
for kk, v in inter_sig.items():
    if v:
        causes.append('interleave %s interaction X > 0 significant' % kk)
if not causes:
    causes.append('no component significant at the 5% level')
verdict = ('Worst layout %s: U_metric = %.6f; ' % (worst, gate[worst]['U_metric'])) + (
    'SLH-DSA charge must rise from 6721 to %d WU (Z3-minimal) on this host. ' % C_req if f2_open else
    'the 6721 WU charge holds for every tested layout on this host. ') + (
    'Interleaving is worse than the batched mix. ' if amplifies else 'Interleaving is not significantly worse than the batched mix. ') + (
    'Causes: ' + '; '.join(causes) + '.')

blockers = []
if f2_open:
    blockers.append('W31-F2: layout %s gives U_metric %.6f > 1; C_SLH must be >= %d WU, or H* must be measured on that layout' % (worst, gate[worst]['U_metric'], C_req))
blockers.append('W31-F1 rule text: Architect must adopt W3.1-d (U <= 1 over >= 8 replays) and include the interleaved layouts L_interleave_k1/k16 in the H*-setter gate')

out = {
    'audit': 'Red-Team W31-F2: interleaved Schnorr/SLH-DSA layout audit of SIT-BIP-0001 W3.1; 0 consensus bytes',
    'pins': {'w31_sha256': file_sha(W31_PATH), 'audit_sha256': file_sha(__file__),
             'liboqs': str(oqs_path), 'liboqs_sha256': file_sha(oqs_path),
             'panel_so_sha256': meta.get('panel_so_sha256'), 'rustc': meta.get('rustc'), 'pinned_cpu': core},
    'rho_slh': float(rho), 'L_crit': float(L_crit), 'Hstar_ms_median': Hstar_ms,
    'replays_K': K, 'rounds_per_replay': ROUND_MULT * n, 'bootstrap_B': B,
    'point': point, 'ci90': ci, 'per_replay': [{k: round(v, 7) for k, v in p.items()} for p in per_rep],
    'gate': gate, 'worst_layout': worst, 'C_SLH_required_WU': C_req, 'z3_charge': zc,
    'honest_slh_checks_per_block': {'at_6721': WU // C_SLH, 'at_C_req': WU // max(C_req, C_SLH)},
    'decomposition': dec,
    'flags': {'count_effect_sig': count_sig, 'batched_interference_sig': batched_interf_sig,
              'interleave_interaction_sig': inter_sig, 'interleave_amplifies': amplifies, 'F2_open': f2_open},
    'verdict': verdict,
    'remaining_release_blockers': blockers,
    'scope': 'One pinned server core, warm native verification via the W3.1 build (rust-secp256k1 0.29.1, liboqs C by function pointer), 16 cycled fixtures. Interleaved layouts use one native call per check group; zero-count calls cancel call overhead. Sighash, legacy ECDSA and quadratic-sighash work are outside the timers. No consumer or ARM64 hosts. FE-1 and SR-1H are not in v0.9.',
    'notes': notes, 'fails': fails,
    'status': 'PASS' if not fails else 'FAIL',
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
print('%s: W31-F2 | H* %.2f ms | L mix %.5f [%.5f] count %.5f schnorrB %.5f int_k1 %.5f [%.5f] int_k16 %.5f [%.5f] | X k1 %.5f k16 %.5f | worst %s U_metric %.6f | C_req %d | z3 %s/%s/%s | %.1f s' % (
    out['status'], Hstar_ms, point['L_mix_batched'], ci['L_mix_batched']['hi95'], point['L_count_64_vs_496'],
    point['R_schnorr_batched'], point['L_interleave_k1'], ci['L_interleave_k1']['hi95'],
    point['L_interleave_k16'], ci['L_interleave_k16']['hi95'], point['X_k1'], point['X_k16'],
    worst, gate[worst]['U_metric'], C_req, zc['creq_and_above_pass'], zc['creq_minus_1_passes'],
    zc['current_6721_fails'], out['runtime_s']))
sys.exit(0 if not fails else 1)

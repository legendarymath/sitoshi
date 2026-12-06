#!/usr/bin/env python3
'''Red-Team W31-F3: distinct-signature reference audit for SIT-BIP-0001 W3.1 / W31-F2 (0 consensus bytes).

W3.1 measures H* (the time of the 496-check SLH-DSA-128s reference block) by cycling 16 stock
signatures, about 126 KB that stays resident in L2. A block that spends its whole budget on SLH-DSA at
the 6,721 WU charge carries floor(4,000,000 / 6,721) = 595 distinct 7,856-byte signatures (about 4.7 MB).
W31-F2 (Turn 1885) priced interleaved layouts against the recycled reference. This audit generates 595
distinct stock key/signature pairs and asks, on one pinned core:
  Q1  Does an honest full block of 595 distinct SLH-DSA checks exceed the 1.2x cap when H* comes
      from 16 recycled fixtures?  (L_fullD_vs_ref16)
  Q2  Does the W31-F2 interleave k=16 penalty persist with distinct signatures?  (L_int16_D_vs_ref16)
  Q3  If W3.3 redefines H* on 496 distinct records (refD), does every tested layout fit the unchanged
      6,721 WU charge?  (gate D: fullD, batched mix, interleave k=16, each against refD)
For each gate: nested bootstrap 95% upper bound over K replays and the Z3-minimal SLH charge.
Status PASS means every integrity check held. The finding is in 'verdict'.
'''
import collections
import ctypes as ct
import hashlib
import importlib.util
import json
import math
import multiprocessing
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
F2_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0001_w31_f2_interleaved_slh_schnorr_layout_audit.py'
WU = 4_000_000
R = Fr(6, 5)
SLH = 'SLH-DSA-128s'
C_SLH = 6721
REF_N = 496
N_S = 1024
FIX = 16
N_MIX = 64
KI = 16
N_D = WU // C_SLH
K = int(os.environ.get('RT_W31F3_REPLAYS', '5'))
ROUND_MULT = 2
B = int(os.environ.get('RT_W31F3_BOOT', '800'))
WORKERS = max(1, min(32, os.cpu_count() or 1))
fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def q(f):
    f = Fr(f)
    return z3.Q(f.numerator, f.denominator)


def file_sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def _gen(args):
    name, i = args
    import oqs
    msg = hashlib.sha256(b'rt-w31f3-msg' + i.to_bytes(4, 'big')).digest()
    with oqs.Signature(name) as s:
        pk = s.generate_keypair()
        sg = s.sign(msg)
        ok = s.verify(msg, sg, pk)
    return i, msg, bytes(pk), bytes(sg), bool(ok)


spec = importlib.util.spec_from_file_location('w31_panel', W31_PATH)
w31 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w31)
need(w31.CHARGE.get(SLH) == C_SLH and w31.REF.get(SLH) == REF_N and w31.FIX == FIX and w31.N_S == N_S,
     'W3.1 constants drifted from this audit')
need(N_D == 595, 'full-block SLH count at 6721 WU must be 595')

rho = Fr(WU) / (R * REF_N * C_SLH)
L_crit = 1 / rho
need(abs(float(rho) - 0.9999152) < 1e-6, 'rho_slh drifted from W31-F1')


def c_needed(L):
    return math.ceil(Fr(WU) * Fr(L) / (R * REF_N))


need(c_needed(1) == C_SLH, 'charge formula does not reproduce 6721 WU at L = 1')
need(c_needed(L_crit) == C_SLH, 'charge formula: L_crit must still fit 6721 WU')
need(c_needed(L_crit * Fr(1000001, 1000000)) == C_SLH + 1, 'charge formula control: L_crit + 1e-6 must need 6722 WU')

# ---------------------------------------------------------------- 595 distinct stock SLH-DSA fixtures
import oqs
enabled = oqs.get_enabled_sig_mechanisms()
nm = next((n for key in w31.WANT[SLH] for n in enabled if w31.norm(n) == key), None)
if nm is None:
    raise RuntimeError('missing stock SLH-DSA-128s')
tg = time.time()
with multiprocessing.get_context('fork').Pool(WORKERS) as pool:
    got = pool.map(_gen, [(nm, i) for i in range(N_D)], chunksize=2)
gen_s = round(time.time() - tg, 2)
got.sort(key=lambda g: g[0])
need([g[0] for g in got] == list(range(N_D)), 'fixture indices')
need(all(g[4] for g in got), 'stock SLH positive in signer processes')
need(len({g[2] for g in got}) == N_D and len({g[3] for g in got}) == N_D, 'public keys and signatures must all be distinct')
recs = [(g[1], g[2], g[3]) for g in got]
kl, sl = len(recs[0][1]), len(recs[0][2])
need(all(len(m) == 32 and len(p) == kl and len(s) == sl for m, p, s in recs), 'variable SLH record width')
need(sl == 7856, 'SLH-DSA-128s signature must be 7856 bytes')
stride = 32 + kl + sl
blobD = b''.join(m + p + s for m, p, s in recs)
blob16 = blobD[(N_D - FIX) * stride:]
oneD = [blobD[i * stride:(i + 1) * stride] for i in range(N_D)]
one16 = oneD[N_D - FIX:]
seq16 = [one16[i % FIX] for i in range(N_MIX)]
windowsD = [[oneD[(j * N_MIX + i) % N_D] for i in range(N_MIX)] for j in range(N_D)]
chunks = [blobD[j * N_MIX * stride:(j + 1) * N_MIX * stride] for j in range(N_D // N_MIX)]

# ---------------------------------------------------------------- native build, controls, timing
with tempfile.TemporaryDirectory(prefix='rt-w31f3-') as scratch:
    lib, meta = w31.build(Path(scratch))
    rows = []
    for k in range(FIX):
        sk = w31.sha(b'rt-w31f3-sk' + bytes([k]))
        msg = w31.sha(b'rt-w31f3-smsg' + bytes([k]))
        aux = w31.sha(b'rt-w31f3-aux' + bytes([k]))
        pk, sig = w31.sign340(sk, msg, aux)
        need(w31.verify340(pk, msg, sig), 'python BIP-340 self-verify %d' % k)
        rows.append(pk + msg + sig)
    srows = b''.join(rows)
    S = lib.schnorr
    P = lib.pq
    need(S(srows, FIX, FIX) == FIX, 'libsecp256k1 rejects fixtures')
    need(S(w31.flip(srows, 32), FIX, FIX) == FIX - 1, 'BIP-340 changed-message control')
    need(S(srows, FIX, 0) == 0, 'zero-count schnorr call must verify nothing')

    oqs_path = w31.mapped('liboqs.so')
    oq = ct.CDLL(str(oqs_path))
    oq.OQS_SIG_new.argtypes = [ct.c_char_p]
    oq.OQS_SIG_new.restype = ct.c_void_p
    verify = ct.cast(oq.OQS_SIG_verify, ct.c_void_p)
    alg = oq.OQS_SIG_new(nm.encode())
    if not alg:
        raise RuntimeError('OQS_SIG_new ' + nm)
    need(P(verify, alg, blobD, kl, sl, N_D, N_D) == N_D, 'native SLH positive on all 595 distinct records')
    need(P(verify, alg, w31.flip(blobD, 300 * stride), kl, sl, N_D, N_D) == N_D - 1, 'native SLH changed-message control')
    need(P(verify, alg, blob16, kl, sl, FIX, FIX) == FIX, 'native SLH positive on recycled 16')
    need(P(verify, alg, oneD[0], kl, sl, 1, 0) == 0, 'zero-count pq call must verify nothing')
    need(all(P(verify, alg, c, kl, sl, N_MIX, N_MIX) == N_MIX for c in chunks), 'native SLH positive on every mix chunk')

    def make_inter(windows):
        st = [0]

        def run(ks, kp):
            w = windows[st[0] % len(windows)]
            st[0] += 1
            tot = 0
            for row in w:
                tot += S(srows, FIX, ks)
                tot += P(verify, alg, row, kl, sl, 1, kp)
            return tot
        return run

    inter16 = make_inter([seq16])
    interD = make_inter(windowsD)
    mst = [0]

    def mixD():
        c = chunks[mst[0] % len(chunks)]
        mst[0] += 1
        return S(srows, FIX, N_S) + P(verify, alg, c, kl, sl, N_MIX, N_MIX)

    tasks = {
        'schnorr_1024': ((lambda: S(srows, FIX, N_S)), N_S),
        'ref16': ((lambda: P(verify, alg, blob16, kl, sl, FIX, REF_N)), REF_N),
        'refD': ((lambda: P(verify, alg, blobD, kl, sl, N_D, REF_N)), REF_N),
        'fullD': ((lambda: P(verify, alg, blobD, kl, sl, N_D, N_D)), N_D),
        'mixD': (mixD, N_S + N_MIX),
        'I16_16': ((lambda: inter16(KI, 1)), (KI + 1) * N_MIX),
        'I16_D': ((lambda: interD(KI, 1)), (KI + 1) * N_MIX),
        'A16': ((lambda: inter16(KI, 0)), KI * N_MIX),
        'B_D': ((lambda: interD(0, 1)), N_MIX),
        'N': ((lambda: inter16(0, 0)), 0),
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
                g = fn()
                el = time.thread_time_ns() - t0
                if g != cnt or el <= 0:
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
    t16 = rd['ref16'] / REF_N
    tD = rd['refD'] / REF_N
    dI = (rd['I16_D'] - rd['A16']) / N_MIX
    dI16 = (rd['I16_16'] - rd['A16']) / N_MIX
    dM = (rd['mixD'] - rd['schnorr_1024']) / N_MIX
    fD = rd['fullD'] / N_D
    pc = (rd['B_D'] - rd['N']) / N_MIX
    return {
        'L_refD_vs_ref16': tD / t16,
        'L_fullD_vs_ref16': fD / t16,
        'L_mixD_vs_ref16': dM / t16,
        'L_int16_16_vs_ref16': dI16 / t16,
        'L_int16_D_vs_ref16': dI / t16,
        'L_fullD_vs_refD': fD / tD,
        'L_mixD_vs_refD': dM / tD,
        'L_int16_D_vs_refD': dI / tD,
        'L_percallD_vs_refD': pc / tD,
        'X_int16_D': dI / pc - 1,
    }


pre = [[ratios(rd) for rd in rr] for rr in replays]
KEYS = list(pre[0][0])
per_rep = [{k: statistics.median([r[k] for r in pr]) for k in KEYS} for pr in pre]
point = {k: statistics.median([p[k] for p in per_rep]) for k in KEYS}
rng = random.Random(1887)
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


def gate_of(keys):
    g = {}
    for k in keys:
        U_L = ci[k]['hi95']
        g[k] = {'L_point': point[k], 'L_lo05': ci[k]['lo05'], 'L_hi95': U_L,
                'metric_point': float(rho) * point[k], 'U_metric': float(rho) * U_L,
                'C_needed_WU': c_needed(U_L), 'passes_at_6721': bool(c_needed(U_L) <= C_SLH)}
    worst = max(keys, key=lambda k: ci[k]['hi95'])
    return g, worst, g[worst]['C_needed_WU']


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


GATE_16 = ['L_fullD_vs_ref16', 'L_mixD_vs_ref16', 'L_int16_16_vs_ref16', 'L_int16_D_vs_ref16']
GATE_D = ['L_fullD_vs_refD', 'L_mixD_vs_refD', 'L_int16_D_vs_refD']
g16, w16, creq16 = gate_of(GATE_16)
gD, wD, creqD = gate_of(GATE_D)
z16 = z3_charge(ci[w16]['hi95'], creq16)
zD = z3_charge(ci[wD]['hi95'], creqD)
for tag, zc, cr in (('ref16', z16, creq16), ('refD', zD, creqD)):
    need(zc['creq_and_above_pass'] == 'unsat', 'Z3 %s: some C >= C_req still fails: %s' % (tag, zc))
    need(zc['creq_minus_1_passes'] == 'unsat', 'Z3 %s: C_req is not minimal: %s' % (tag, zc))
    need(zc['current_6721_fails'] == ('sat' if cr > C_SLH else 'unsat'), 'Z3 %s current-charge check disagrees: %s' % (tag, zc))

honest_violation = bool(g16['L_fullD_vs_ref16']['C_needed_WU'] > C_SLH)
recycled_understates = bool(ci['L_refD_vs_ref16']['lo05'] > 1)
f2_replicated = bool(not g16['L_int16_16_vs_ref16']['passes_at_6721'])
f2_persists_distinct = bool(not g16['L_int16_D_vs_ref16']['passes_at_6721'])
closable_by_refD = bool(creqD <= C_SLH)
Hstar16_ms = statistics.median([rd['ref16'] for rr in replays for rd in rr]) / 1e6
HstarD_ms = statistics.median([rd['refD'] for rr in replays for rd in rr]) / 1e6

verdict = ('Q1 honest 595-distinct full block vs recycled H*: U_metric %.6f (%s). ' % (
    g16['L_fullD_vs_ref16']['U_metric'], 'EXCEEDS the 1.2x cap' if honest_violation else 'within the cap')
    + 'Q2 interleave k16 on distinct signatures vs recycled H*: U_metric %.6f (C_req %d WU). ' % (
        g16['L_int16_D_vs_ref16']['U_metric'], g16['L_int16_D_vs_ref16']['C_needed_WU'])
    + 'Q3 with H* timed on 496 distinct records, worst layout %s U_metric %.6f: ' % (wD, gD[wD]['U_metric'])
    + ('6721 WU holds for every tested layout; W31-F2 closes by redefining the reference, with no charge change.' if closable_by_refD
       else 'the SLH charge must rise to %d WU (Z3-minimal) even against a distinct-record H*.' % creqD))

blockers = []
if honest_violation:
    blockers.append('W31-F3a: an honest block of 595 distinct SLH-DSA checks gives U_metric %.6f against the 16-fixture H*; W3.1 must time H* on >= 496 distinct stock signatures' % g16['L_fullD_vs_ref16']['U_metric'])
if closable_by_refD:
    blockers.append('W31-F2 closable at 6721 WU: Architect must adopt W3.3 = W3.1-d (U <= 1 over >= 8 replays) + H* timed on 496 distinct records + gate-D layouts (fullD, batched mix, interleave k=16)')
else:
    blockers.append('W31-F2 stands against a distinct-record H*: layout %s needs C_SLH >= %d WU' % (wD, creqD))
blockers.append('W31-F1 rule text: W3.1-d not yet adopted in any specs/drafts W3.x file')

out = {
    'audit': 'Red-Team W31-F3: distinct-signature reference audit of SIT-BIP-0001 W3.1 / W31-F2; 0 consensus bytes',
    'pins': {'w31_sha256': file_sha(W31_PATH), 'f2_sha256': file_sha(F2_PATH) if F2_PATH.exists() else None,
             'audit_sha256': file_sha(__file__), 'liboqs': str(oqs_path), 'liboqs_sha256': file_sha(oqs_path),
             'panel_so_sha256': meta.get('panel_so_sha256'), 'rustc': meta.get('rustc'), 'pinned_cpu': core,
             'oqs_name': nm},
    'fixtures': {'distinct_records': N_D, 'record_bytes': stride, 'distinct_footprint_bytes': len(blobD),
                 'recycled_footprint_bytes': len(blob16), 'signer_workers': WORKERS, 'gen_s': gen_s},
    'rho_slh': float(rho), 'L_crit': float(L_crit),
    'Hstar16_ms_median': Hstar16_ms, 'HstarD_ms_median': HstarD_ms,
    'replays_K': K, 'rounds_per_replay': ROUND_MULT * n, 'bootstrap_B': B,
    'point': point, 'ci90': ci, 'per_replay': [{k: round(v, 7) for k, v in p.items()} for p in per_rep],
    'gate_ref16': g16, 'worst_ref16': w16, 'C_req_ref16_WU': creq16, 'z3_ref16': z16,
    'gate_refD': gD, 'worst_refD': wD, 'C_req_refD_WU': creqD, 'z3_refD': zD,
    'flags': {'honest_full_block_violates_vs_ref16': honest_violation,
              'recycled_reference_understates_H': recycled_understates,
              'f2_k16_replicated_vs_ref16': f2_replicated,
              'f2_persists_with_distinct_sigs_vs_ref16': f2_persists_distinct,
              'f2_closable_by_distinct_reference': closable_by_refD},
    'verdict': verdict,
    'remaining_release_blockers': blockers,
    'scope': 'One pinned server core, warm native verification via the W3.1 build (rust-secp256k1 0.29.1, liboqs C by function pointer). 595 distinct stock SLH-DSA-128s keys and signatures (one key per record); Schnorr side keeps 16 cycled fixtures as in W31-F2. Sighash, legacy ECDSA, block deserialization and quadratic-sighash work are outside the timers. No consumer or ARM64 hosts. FE-1 and SR-1H are not in v0.9.',
    'notes': notes, 'fails': fails,
    'status': 'PASS' if not fails else 'FAIL',
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
print('%s: W31-F3 | H*16 %.2f ms H*D %.2f ms | refD/ref16 %.5f [%.5f] | fullD/ref16 %.5f U %.6f | int16_16 %.5f int16_D/16 %.5f [%.5f] | vs refD: fullD %.5f mixD %.5f int16_D %.5f | worst16 %s C %d | worstD %s C %d | z3 %s/%s/%s %s/%s/%s | %.1f s' % (
    out['status'], Hstar16_ms, HstarD_ms, point['L_refD_vs_ref16'], ci['L_refD_vs_ref16']['hi95'],
    point['L_fullD_vs_ref16'], g16['L_fullD_vs_ref16']['U_metric'], point['L_int16_16_vs_ref16'],
    point['L_int16_D_vs_ref16'], ci['L_int16_D_vs_ref16']['hi95'], point['L_fullD_vs_refD'],
    point['L_mixD_vs_refD'], point['L_int16_D_vs_refD'], w16, creq16, wD, creqD,
    z16['creq_and_above_pass'], z16['creq_minus_1_passes'], z16['current_6721_fails'],
    zD['creq_and_above_pass'], zD['creq_minus_1_passes'], zD['current_6721_fails'], out['runtime_s']))
sys.exit(0 if not fails else 1)

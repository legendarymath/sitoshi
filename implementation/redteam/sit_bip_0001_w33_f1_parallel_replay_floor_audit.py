#!/usr/bin/env python3
'''Red-Team W33-F1 (retry): parallel-replay closure audit of SIT-BIP-0001 W3.3's 7,859 WU SLH-DSA floor.

Turn 1902 ran the W3.1-d gate (>= 8 replays x >= 20 order-balanced rounds) serially and hit the 180 s
verify limit. Here the K replays run at the same time, each pinned to a distinct physical core (SMT siblings
excluded). Every timing ratio is formed inside one replay process, so the reference and the layout share
that core and the shared-cache state at that moment.

At C_SLH = 7,859 WU a block holds floor(4e6 / 7859) = 508 SLH-DSA-128s checks. The audit generates 508
distinct stock key/signature pairs and times 13 hostile layouts against both H* references:
  vs ref16 (16 recycled sigs, W3.1 H*) : fullD, mixD, int16_16, int16_D, int1_D, intML_D, intFA_D
  vs refD  (496 distinct sigs)         : fullD, mixD, int16_D, int1_D, intML_D, intFA_D
int16/int1 = 16 or 1 Schnorr checks before every SLH check; intML/intFA = one ML-DSA-44 / Falcon-padded-512
check before every SLH check (the mixed-input case W3.3 reprices). The gate is the W3.1-d gate: the nested
bootstrap 95% upper bound U_L, scaled by kappa(7859) = 0.855125, must be <= 1, i.e. U_L <= 1.16942.
status PASS means every integrity check held. The finding is in 'verdict'.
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
W33_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0001_w3_3_slh_signature_field_floor.py'
F3_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0001_w31_f3_distinct_signature_reference_audit.py'
WU = 4_000_000
R = Fr(6, 5)
SLH, ML, FA = 'SLH-DSA-128s', 'ML-DSA-44', 'Falcon-padded-512'
C_OLD, C_NEW = 6721, 7859
SIG_SLH = 7856
REF_N = 496
N_S = 1024
FIX = 16
N_MIX = 64
KI = 16
N_D = WU // C_NEW
K = max(8, int(os.environ.get('RT_W33F1_REPLAYS', '8')))
ROUND_MULT = 2
B = int(os.environ.get('RT_W33F1_BOOT', '800'))
GEN_WORKERS = max(1, min(64, os.cpu_count() or 1))
fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def q(f):
    f = Fr(f)
    return z3.Q(f.numerator, f.denominator)


def file_sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def c_needed(L):
    return math.ceil(Fr(WU) * Fr(L) / (R * REF_N))


# ---------------------------------------------------------------- host-independent arithmetic
field_slh = 3 + SIG_SLH  # CompactSize 0xfd + 2 bytes for a 7,856-byte item
need(field_slh == C_NEW, 'SLH field weight %d != 7859' % field_slh)
need(N_D == 508, 'SLH checks per block at 7859 WU must be 508, got %d' % N_D)
need(N_D * C_NEW == 3_992_372, 'literal field total for 508 sigs must match Turn 1896 (3,992,372 WU)')
need((N_D + 1) * C_NEW - WU == 231, '509 fields must exceed the ceiling by 231 WU')
kappa_new = Fr(WU) / (R * REF_N * C_NEW)
kappa_old = Fr(WU) / (R * REF_N * C_OLD)
L_crit_new = 1 / kappa_new
need(abs(float(kappa_new) - 0.855125) < 1e-6, 'kappa(7859) drifted')
need(abs(float(kappa_old) - 0.9999152) < 1e-6, 'kappa(6721) drifted')
need(c_needed(1) == C_OLD, 'charge formula must give 6721 at L = 1')
need(c_needed(L_crit_new) == C_NEW, 'L_crit(7859) must fit 7859')
need(c_needed(L_crit_new * Fr(1000001, 1000000)) == C_NEW + 1, 'L_crit + 1e-6 must need 7860')
w33_src = W33_PATH.read_text() if W33_PATH.exists() else ''
need('SLH: 7859}' in w33_src and 'W3.3-d' in w33_src, 'W3.3 rule text (C_SLH = 7859, W3.3-d gate) not found in specs/drafts')


def _gen(args):
    name, i, tag = args
    import oqs
    msg = hashlib.sha256(tag + i.to_bytes(4, 'big')).digest()
    with oqs.Signature(name) as s:
        pk = s.generate_keypair()
        sg = s.sign(msg)
        ok = s.verify(msg, sg, pk)
    return i, msg, bytes(pk), bytes(sg), bool(ok)


spec = importlib.util.spec_from_file_location('w31_panel', W31_PATH)
w31 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w31)
need(w31.REF.get(SLH) == REF_N and w31.FIX == FIX and w31.N_S == N_S, 'W3.1 constants drifted from this audit')

import oqs
enabled = oqs.get_enabled_sig_mechanisms()


def stock(key):
    n = next((n for k in w31.WANT[key] for n in enabled if w31.norm(n) == k), None)
    if n is None:
        raise RuntimeError('missing stock ' + key)
    return n


nm_slh, nm_ml, nm_fa = stock(SLH), stock(ML), stock(FA)
tg = time.time()
jobs = ([(nm_slh, i, b'rt-w33f1-slh') for i in range(N_D)] + [(nm_ml, i, b'rt-w33f1-ml') for i in range(FIX)]
        + [(nm_fa, i, b'rt-w33f1-fa') for i in range(FIX)])
with multiprocessing.get_context('fork').Pool(GEN_WORKERS) as pool:
    got = pool.map(_gen, jobs, chunksize=1)
gen_s = round(time.time() - tg, 2)
g_slh, g_ml, g_fa = got[:N_D], got[N_D:N_D + FIX], got[N_D + FIX:]
for tag, g, cnt in (('SLH', g_slh, N_D), ('ML', g_ml, FIX), ('FA', g_fa, FIX)):
    need([x[0] for x in g] == list(range(cnt)), '%s fixture order' % tag)
    need(all(x[4] for x in g), '%s stock positive in signer processes' % tag)
    need(len({x[2] for x in g}) == cnt and len({x[3] for x in g}) == cnt, '%s keys/signatures must be distinct' % tag)


def pack(g):
    recs = [(x[1], x[2], x[3]) for x in g]
    kl_, sl_ = len(recs[0][1]), len(recs[0][2])
    need(all(len(m) == 32 and len(p) == kl_ and len(s) == sl_ for m, p, s in recs), 'variable record width')
    st = 32 + kl_ + sl_
    blob = b''.join(m + p + s for m, p, s in recs)
    return blob, kl_, sl_, st, [blob[i * st:(i + 1) * st] for i in range(len(recs))]


blobD, kl, sl, stride, oneD = pack(g_slh)
need(sl == SIG_SLH, 'SLH-DSA-128s signature must be 7856 bytes')
ml_blob, kl_ml, sl_ml, _, ml_one = pack(g_ml)
fa_blob, kl_fa, sl_fa, _, fa_one = pack(g_fa)
need(sl_ml == 2420 and kl_ml == 1312, 'ML-DSA-44 sizes')
need(sl_fa == 666 and kl_fa == 897, 'Falcon-padded-512 sizes')
blob16 = blobD[(N_D - FIX) * stride:]
one16 = oneD[N_D - FIX:]
seq16 = [one16[i % FIX] for i in range(N_MIX)]
windowsD = [[oneD[(j * N_MIX + i) % N_D] for i in range(N_MIX)] for j in range(N_D)]
chunks = [blobD[j * N_MIX * stride:(j + 1) * N_MIX * stride] for j in range(N_D // N_MIX)]


# ---------------------------------------------------------------- physical-core selection
def siblings(c):
    p = Path('/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list' % c)
    try:
        txt = p.read_text().strip()
    except OSError:
        return {c}
    out = set()
    for part in txt.split(','):
        part = part.strip()
        if '-' in part:
            a, b = part.split('-')
            out.update(range(int(a), int(b) + 1))
        elif part:
            out.add(int(part))
    return out or {c}


aff = sorted(os.sched_getaffinity(0))
cores, used = [], set()
for c in aff:
    if c == 0 and len(aff) > 2 * K:
        continue
    sb = siblings(c)
    if sb & used:
        continue
    cores.append(c)
    used |= sb
    if len(cores) == K:
        break
if len(cores) < K:
    notes.append('only %d distinct physical cores available; replays run in waves' % len(cores))
need(len(cores) >= 1, 'no usable core')

TASKS = {}


def _replay(arg):
    rep, core = arg
    os.sched_setaffinity(0, {core})
    names = list(TASKS)
    n = len(names)
    tw = time.time()
    for nm_, (fn, cnt) in TASKS.items():
        for _ in range(2):
            if fn() != cnt:
                raise RuntimeError('warmup ' + nm_)
    rounds, orders = [], []
    for r in range(ROUND_MULT * n):
        base = names if (r // n) % 2 == 0 else names[::-1]
        order = base[r % n:] + base[:r % n]
        times = {}
        for nm_ in order:
            fn, cnt = TASKS[nm_]
            t0 = time.thread_time_ns()
            g = fn()
            el = time.thread_time_ns() - t0
            if g != cnt or el <= 0:
                raise RuntimeError('timing validation ' + nm_)
            times[nm_] = el
        rounds.append(times)
        orders.append(order)
    balanced = all(dict(collections.Counter(o.index(x) for o in orders)) == dict.fromkeys(range(n), ROUND_MULT)
                   for x in names)
    return {'rep': rep, 'core': core, 'affinity': sorted(os.sched_getaffinity(0)), 'rounds': rounds,
            'balanced': balanced, 'wall_s': round(time.time() - tw, 2)}


# ---------------------------------------------------------------- native build, controls, parallel timing
with tempfile.TemporaryDirectory(prefix='rt-w33f1-') as scratch:
    lib, meta = w31.build(Path(scratch))
    rows = []
    for k in range(FIX):
        sk = w31.sha(b'rt-w33f1-sk' + bytes([k]))
        msg = w31.sha(b'rt-w33f1-smsg' + bytes([k]))
        aux = w31.sha(b'rt-w33f1-aux' + bytes([k]))
        pk, sig = w31.sign340(sk, msg, aux)
        need(w31.verify340(pk, msg, sig), 'python BIP-340 self-verify %d' % k)
        rows.append(pk + msg + sig)
    srows = b''.join(rows)
    S, P = lib.schnorr, lib.pq
    need(S(srows, FIX, FIX) == FIX, 'libsecp256k1 rejects fixtures')
    need(S(w31.flip(srows, 32), FIX, FIX) == FIX - 1, 'BIP-340 changed-message control')

    oqs_path = w31.mapped('liboqs.so')
    oq = ct.CDLL(str(oqs_path))
    oq.OQS_SIG_new.argtypes = [ct.c_char_p]
    oq.OQS_SIG_new.restype = ct.c_void_p
    verify = ct.cast(oq.OQS_SIG_verify, ct.c_void_p)
    a_slh, a_ml, a_fa = (oq.OQS_SIG_new(x.encode()) for x in (nm_slh, nm_ml, nm_fa))
    if not (a_slh and a_ml and a_fa):
        raise RuntimeError('OQS_SIG_new failed')
    need(P(verify, a_slh, blobD, kl, sl, N_D, N_D) == N_D, 'native SLH positive on all 508 distinct records')
    need(P(verify, a_slh, w31.flip(blobD, 300 * stride), kl, sl, N_D, N_D) == N_D - 1, 'native SLH changed-message control')
    need(P(verify, a_slh, blob16, kl, sl, FIX, FIX) == FIX, 'native SLH positive on recycled 16')
    need(P(verify, a_slh, oneD[0], kl, sl, 1, 0) == 0, 'zero-count pq call must verify nothing')
    need(P(verify, a_ml, ml_blob, kl_ml, sl_ml, FIX, FIX) == FIX, 'native ML-DSA positive')
    need(P(verify, a_ml, w31.flip(ml_blob, 0), kl_ml, sl_ml, FIX, FIX) == FIX - 1, 'native ML-DSA changed-message control')
    need(P(verify, a_fa, fa_blob, kl_fa, sl_fa, FIX, FIX) == FIX, 'native Falcon positive')
    need(P(verify, a_fa, w31.flip(fa_blob, 0), kl_fa, sl_fa, FIX, FIX) == FIX - 1, 'native Falcon changed-message control')
    need(all(P(verify, a_slh, c, kl, sl, N_MIX, N_MIX) == N_MIX for c in chunks), 'native SLH positive on every mix chunk')

    def other_s(j, k):
        return S(srows, FIX, k)

    def other_ml(j, k):
        return P(verify, a_ml, ml_one[j % FIX], kl_ml, sl_ml, 1, k)

    def other_fa(j, k):
        return P(verify, a_fa, fa_one[j % FIX], kl_fa, sl_fa, 1, k)

    def make_inter(windows, other, k):
        st = [0]

        def run(kp):
            w = windows[st[0] % len(windows)]
            st[0] += 1
            tot = 0
            for j, row in enumerate(w):
                tot += other(j, k)
                tot += P(verify, a_slh, row, kl, sl, 1, kp)
            return tot
        return run

    i16_16 = make_inter([seq16], other_s, KI)
    i16_D = make_inter(windowsD, other_s, KI)
    i1_D = make_inter(windowsD, other_s, 1)
    i1_16 = make_inter([seq16], other_s, 1)
    iml_D = make_inter(windowsD, other_ml, 1)
    iml_16 = make_inter([seq16], other_ml, 1)
    ifa_D = make_inter(windowsD, other_fa, 1)
    ifa_16 = make_inter([seq16], other_fa, 1)
    mst = [0]

    def mixD():
        c = chunks[mst[0] % len(chunks)]
        mst[0] += 1
        return S(srows, FIX, N_S) + P(verify, a_slh, c, kl, sl, N_MIX, N_MIX)

    TASKS.update({
        'schnorr_1024': ((lambda: S(srows, FIX, N_S)), N_S),
        'ref16': ((lambda: P(verify, a_slh, blob16, kl, sl, FIX, REF_N)), REF_N),
        'refD': ((lambda: P(verify, a_slh, blobD, kl, sl, N_D, REF_N)), REF_N),
        'fullD': ((lambda: P(verify, a_slh, blobD, kl, sl, N_D, N_D)), N_D),
        'mixD': (mixD, N_S + N_MIX),
        'I16_16': ((lambda: i16_16(1)), (KI + 1) * N_MIX),
        'I16_D': ((lambda: i16_D(1)), (KI + 1) * N_MIX),
        'A16': ((lambda: i16_16(0)), KI * N_MIX),
        'I1_D': ((lambda: i1_D(1)), 2 * N_MIX),
        'A1': ((lambda: i1_16(0)), N_MIX),
        'IML_D': ((lambda: iml_D(1)), 2 * N_MIX),
        'AML': ((lambda: iml_16(0)), N_MIX),
        'IFA_D': ((lambda: ifa_D(1)), 2 * N_MIX),
        'AFA': ((lambda: ifa_16(0)), N_MIX),
    })
    n_tasks = len(TASKS)
    tp = time.time()
    results = []
    W = len(cores)
    with multiprocessing.get_context('fork').Pool(W) as pool:
        for w0 in range(0, K, W):
            wave = [(rep, cores[rep - w0]) for rep in range(w0, min(K, w0 + W))]
            results.extend(pool.map(_replay, wave, chunksize=1))
    par_s = round(time.time() - tp, 2)

results.sort(key=lambda r: r['rep'])
need([r['rep'] for r in results] == list(range(K)), 'replay set incomplete')
need(all(r['balanced'] for r in results), 'order imbalance in some replay')
need(all(r['affinity'] == [r['core']] for r in results), 'replay not pinned to its core')
for w0 in range(0, K, len(cores)):
    wc = [r['core'] for r in results[w0:w0 + len(cores)]]
    need(len(set(wc)) == len(wc), 'two concurrent replays shared a core')
need(all(len(r['rounds']) == ROUND_MULT * n_tasks for r in results), 'round count')
replays = [r['rounds'] for r in results]


# ---------------------------------------------------------------- analysis
def ratios(rd):
    t16 = rd['ref16'] / REF_N
    tD = rd['refD'] / REF_N
    d = {
        'fullD': rd['fullD'] / N_D,
        'mixD': (rd['mixD'] - rd['schnorr_1024']) / N_MIX,
        'int16_16': (rd['I16_16'] - rd['A16']) / N_MIX,
        'int16_D': (rd['I16_D'] - rd['A16']) / N_MIX,
        'int1_D': (rd['I1_D'] - rd['A1']) / N_MIX,
        'intML_D': (rd['IML_D'] - rd['AML']) / N_MIX,
        'intFA_D': (rd['IFA_D'] - rd['AFA']) / N_MIX,
    }
    out = {'L_refD_vs_ref16': tD / t16}
    for k, v in d.items():
        out['L_%s_vs_ref16' % k] = v / t16
        if k != 'int16_16':
            out['L_%s_vs_refD' % k] = v / tD
    return out


pre = [[ratios(rd) for rd in rr] for rr in replays]
KEYS = list(pre[0][0])
per_rep = [{k: statistics.median([r[k] for r in pr]) for k in KEYS} for pr in pre]
point = {k: statistics.median([p[k] for p in per_rep]) for k in KEYS}
rng = random.Random(1903)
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

GATE = [k for k in KEYS if k != 'L_refD_vs_ref16']
need(len(GATE) == 13, 'expected 13 gate layouts, got %d' % len(GATE))
gate = {}
for k in GATE:
    U_L = ci[k]['hi95']
    cn = c_needed(U_L)
    gate[k] = {'L_point': point[k], 'L_lo05': ci[k]['lo05'], 'L_hi95': U_L,
               'U_metric_at_7859': float(kappa_new) * U_L, 'U_metric_at_6721': float(kappa_old) * U_L,
               'C_needed_WU': cn, 'passes_at_7859': bool(cn <= C_NEW), 'passes_at_6721': bool(cn <= C_OLD),
               'max_replay_point_metric_at_7859': float(kappa_new) * max(p[k] for p in per_rep)}
worst = max(GATE, key=lambda k: ci[k]['hi95'])
U_worst = ci[worst]['hi95']
creq = c_needed(U_worst)
host_pass = bool(creq <= C_NEW)

C = z3.Int('C')
lhs = q(Fr(WU) * Fr(U_worst))
den = q(R * REF_N)


def zchk(*cs):
    s = z3.Solver()
    s.set('timeout', 60000)
    s.add(*cs)
    return str(s.check())


zr = {'creq_and_above_fail': zchk(C >= creq, lhs > den * C),
      'creq_minus_1_passes': zchk(C == creq - 1, lhs <= den * C),
      'fails_at_7859': zchk(C == C_NEW, lhs > den * C),
      'fails_at_6721': zchk(C == C_OLD, lhs > den * C)}
need(zr['creq_and_above_fail'] == 'unsat', 'Z3: some C >= C_req still fails: %s' % zr)
need(zr['creq_minus_1_passes'] == 'unsat', 'Z3: C_req not minimal: %s' % zr)
need(zr['fails_at_7859'] == ('unsat' if host_pass else 'sat'), 'Z3 disagrees with exact arithmetic at 7859: %s' % zr)
need(zr['fails_at_6721'] == ('unsat' if creq <= C_OLD else 'sat'), 'Z3 disagrees with exact arithmetic at 6721: %s' % zr)

single_over = [k for k in GATE if gate[k]['max_replay_point_metric_at_7859'] > 1]
headroom = float(L_crit_new) / U_worst
Hstar16_ms = statistics.median([rd['ref16'] for rr in replays for rd in rr]) / 1e6
HstarD_ms = statistics.median([rd['refD'] for rr in replays for rd in rr]) / 1e6

if host_pass:
    verdict = ('W33-F1 CLOSED on this host: all 13 hostile layouts (508 distinct SLH-DSA sigs; Schnorr k=16/k=1, ML-DSA and Falcon '
               'interleaves; batched mix; full block) pass W3.1-d at 7,859 WU against both H* references. Worst %s U_L %.6f '
               '-> U_metric %.6f; Z3-minimal C_SLH %d WU; headroom factor %.4f to L_crit 1.16942.' % (
                   worst, U_worst, float(kappa_new) * U_worst, creq, headroom))
    blockers = []
else:
    verdict = ('W33-F1 STANDS: worst layout %s has U_L %.6f > L_crit 1.16942; C_SLH must rise to %d WU (Z3-minimal).' % (
        worst, U_worst, creq))
    blockers = ['W33-F1: %s needs C_SLH >= %d WU on this host' % (worst, creq)]
if single_over:
    notes.append('single-replay point metric above 1 at 7859 for: %s' % ', '.join(single_over))

out = {
    'audit': 'Red-Team W33-F1 (retry): parallel-replay W3.1-d closure audit of SIT-BIP-0001 W3.3 C_SLH = 7,859 WU; 0 consensus bytes',
    'pins': {'w31_sha256': file_sha(W31_PATH), 'w33_sha256': file_sha(W33_PATH) if W33_PATH.exists() else None,
             'f3_sha256': file_sha(F3_PATH) if F3_PATH.exists() else None, 'audit_sha256': file_sha(__file__),
             'liboqs': str(oqs_path), 'liboqs_sha256': file_sha(oqs_path), 'panel_so_sha256': meta.get('panel_so_sha256'),
             'rustc': meta.get('rustc'), 'oqs_names': [nm_slh, nm_ml, nm_fa]},
    'arith': {'slh_field_wu': field_slh, 'slh_checks_per_block_7859': N_D, 'field_total_508': N_D * C_NEW,
              'overflow_509_wu': (N_D + 1) * C_NEW - WU, 'kappa_7859': float(kappa_new), 'kappa_6721': float(kappa_old),
              'L_crit_7859': float(L_crit_new)},
    'fixtures': {'slh_distinct': N_D, 'slh_record_bytes': stride, 'slh_footprint_bytes': len(blobD),
                 'ml_fixtures': FIX, 'fa_fixtures': FIX, 'gen_workers': GEN_WORKERS, 'gen_s': gen_s},
    'parallel': {'cores': cores, 'replays_K': K, 'waves': math.ceil(K / len(cores)), 'phase_wall_s': par_s,
                 'per_replay_wall_s': [r['wall_s'] for r in results]},
    'rounds_per_replay': ROUND_MULT * n_tasks, 'tasks': n_tasks, 'bootstrap_B': B,
    'Hstar16_ms_median': Hstar16_ms, 'HstarD_ms_median': HstarD_ms,
    'point': point, 'ci90': ci,
    'per_replay': [dict(core=results[i]['core'], **{k: round(v, 7) for k, v in p.items()}) for i, p in enumerate(per_rep)],
    'gate': gate, 'worst_layout': worst, 'U_L_worst': U_worst, 'C_req_WU': creq, 'z3': zr,
    'host_passes_at_7859': host_pass, 'headroom_factor': headroom,
    'verdict': verdict, 'remaining_release_blockers': blockers,
    'scope': 'One server host; replays run concurrently on distinct physical cores, each pinned, with all ratios formed within one replay. Concurrent replays share L3 and memory bandwidth, which penalizes the distinct-record layouts and refD more than ref16, so the ref16 gate is conservative under contention. Warm native verification via the W3.1 build (rust-secp256k1 + liboqs C by function pointer). Sighash, deserialization, legacy ECDSA and quadratic-sighash work are outside the timers. ARM64, Apple Silicon and consumer x86 are covered by the already-published T-W33F1-XCPU bounty. FE-1 and SR-1H are not in v0.9.',
    'notes': notes, 'fails': fails,
    'status': 'PASS' if not fails else 'FAIL',
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
print('%s: W33-F1 | K=%d on cores %s (%.1f s) | H*16 %.2f ms H*D %.2f ms | worst %s U_L %.5f metric@7859 %.5f @6721 %.5f | C_req %d | host %s | z3 %s/%s/%s/%s | %.1f s' % (
    out['status'], K, cores, par_s, Hstar16_ms, HstarD_ms, worst, U_worst, float(kappa_new) * U_worst,
    float(kappa_old) * U_worst, creq, 'PASS' if host_pass else 'FAIL', zr['creq_and_above_fail'], zr['creq_minus_1_passes'],
    zr['fails_at_7859'], zr['fails_at_6721'], out['runtime_s']))
sys.exit(0 if not fails else 1)

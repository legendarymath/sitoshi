#!/usr/bin/env python3
'''SIT-BIP-0001 W3.3 conformance: Red-Team W31-F3's 595-distinct-signature panel, 8 replays, scored at 7,859 WU.

Turn 1899 tried to rerun the unmodified W31-F3 audit with RT_W31F3_REPLAYS=8 and went past the pod's
per-command limit. F3 runs its replays one after another (about 20 s each) after fixture generation and a
cargo build. At K=5 it took 133 s.

This file copies F3's fixtures, its 10 timed tasks, its round schedule, its ratios, its nested bootstrap and
its gate lists. Constant and source checks below pin each of these to F3. It changes one thing: the K >= 8
replays run concurrently, each in a forked process pinned to a distinct physical core, each holding a private
copy of the 4.7 MB signature set. A further replay then runs alone on an otherwise idle host as a serial
control, and its ratios are reported next to the parallel ones.

Concurrent replays share L3 and DRAM bandwidth. Contention can only slow the distinct-signature tasks relative
to the 126 KB cycled reference, so it pushes L upward and makes the gate stricter, never looser.

Rules: 0 consensus bytes, 0 rule changes. W3.3 stays frozen.
Gate (W3.3-d = Red-Team W3.1-d, unchanged): the nested-bootstrap 95% upper bound of rho(7,859)*L must be <= 1
for every layout in F3's GATE_16 and GATE_D lists. The H*-setter score is the worse of the two references.
Run: python3 specs/drafts/sit_bip_0001_w3_3_f3_parallel_replay_conformance.py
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
import re
import statistics
import sys
import tempfile
import time
import warnings
from fractions import Fraction as Fr
from pathlib import Path

import z3

warnings.filterwarnings('ignore')
T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
W31_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0001_w3_1_same_run_native_panel.py'
W33_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0001_w3_3_slh_signature_field_floor.py'
F3_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0001_w31_f3_distinct_signature_reference_audit.py'
WU = 4_000_000
R = Fr(6, 5)
SLH = 'SLH-DSA-128s'
SIG = 7856
C_OLD = 6721
C_NEW = SIG + 3
REF_N = 496
N_S = 1024
FIX = 16
N_MIX = 64
KI = 16
ROUND_MULT = 2
N_D = WU // C_OLD
N_MAX_NEW = WU // C_NEW
K = int(os.environ.get('W33_F3_REPLAYS', '8'))
B = int(os.environ.get('W33_F3_BOOT', '800'))
WORKERS = max(1, min(32, os.cpu_count() or 1))
Q1 = chr(39)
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


# ---------------------------------------------------------------- Part A: W3.3 arithmetic
rho_old = Fr(WU) / (R * REF_N * C_OLD)
rho_new = Fr(WU) / (R * REF_N * C_NEW)
L_crit_new = 1 / rho_new
need(K >= 8, 'W3.3-d requires at least 8 replays')
need(C_NEW == 7859, 'C_SLH must equal the 7,859 WU signature field')
need(abs(float(rho_new) - 0.855125) < 1e-6, 'rho_slh(7859) drifted')
need(abs(float(L_crit_new) - 1.16942) < 1e-5, 'L_crit(7859) drifted')
need(c_needed(1) == C_OLD, 'charge formula must give 6721 WU at L = 1')
need(c_needed(L_crit_new) == C_NEW, 'L_crit(7859) must fit 7859 WU')
need(c_needed(L_crit_new * Fr(1000001, 1000000)) == C_NEW + 1, 'L_crit(7859) + 1e-6 must need 7860 WU')
need(N_D == 595 and N_MAX_NEW == 508, 'check counts: 595 at 6721 WU, 508 at 7859 WU')
need((N_MAX_NEW + 1) * C_NEW > WU, '509 SLH-DSA fields must exceed the block')

# ---------------------------------------------------------------- Part B: pin to F3 and W3.3
f3_src = F3_PATH.read_text()
for name, val in (('C_SLH', C_OLD), ('REF_N', REF_N), ('N_S', N_S), ('FIX', FIX), ('N_MIX', N_MIX),
                  ('KI', KI), ('ROUND_MULT', ROUND_MULT)):
    m = re.search('^' + name + ' = ([0-9]+)$', f3_src, re.M)
    need(m is not None and int(m.group(1)) == val, 'F3 constant %s drifted from this conformance file' % name)
TASKS = ['schnorr_1024', 'ref16', 'refD', 'fullD', 'mixD', 'I16_16', 'I16_D', 'A16', 'B_D', 'N']
for t in TASKS:
    need((Q1 + t + Q1 + ':') in f3_src, 'F3 task %s missing' % t)
GATE_16 = ['L_fullD_vs_ref16', 'L_mixD_vs_ref16', 'L_int16_16_vs_ref16', 'L_int16_D_vs_ref16']
GATE_D = ['L_fullD_vs_refD', 'L_mixD_vs_refD', 'L_int16_D_vs_refD']
KG = GATE_16 + GATE_D
need(('GATE_16 = %r' % GATE_16) in f3_src and ('GATE_D = %r' % GATE_D) in f3_src, 'F3 gate lists drifted')
need(('b' + Q1 + 'rt-w31f3-msg' + Q1) in f3_src and 'rng = random.Random(1887)' in f3_src,
     'F3 fixture tag or bootstrap seed drifted')
w33_src = W33_PATH.read_text()
need('7,859' in w33_src and 'W3.3-d' in w33_src, 'W3.3 rule file missing its constant or gate')


# ---------------------------------------------------------------- Part C: 595 distinct stock fixtures (F3 recipe)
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
need(w31.CHARGE.get(SLH) == C_OLD and w31.REF.get(SLH) == REF_N and w31.FIX == FIX and w31.N_S == N_S,
     'W3.1 constants drifted')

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
need(len({g[2] for g in got}) == N_D and len({g[3] for g in got}) == N_D, 'keys and signatures must be distinct')
recs = [(g[1], g[2], g[3]) for g in got]
KL, SL = len(recs[0][1]), len(recs[0][2])
need(all(len(m_) == 32 and len(p_) == KL and len(s_) == SL for m_, p_, s_ in recs), 'variable record width')
need(SL == SIG, 'SLH-DSA-128s signature must be 7856 bytes')
STRIDE = 32 + KL + SL
BLOBD = b''.join(m_ + p_ + s_ for m_, p_, s_ in recs)
LIB = VERIFY = ALG = SROWS = None


# ---------------------------------------------------------------- Part D: F3 tasks, replay, parallel children
def physical_cores():
    aff = sorted(os.sched_getaffinity(0))
    seen, out = set(), []
    for c in aff:
        p = Path('/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list' % c)
        sib = {c}
        if p.exists():
            for part in p.read_text().strip().split(','):
                if '-' in part:
                    a, b = part.split('-')
                    sib.update(range(int(a), int(b) + 1))
                elif part:
                    sib.add(int(part))
        key = frozenset(sib & set(aff))
        if key not in seen:
            seen.add(key)
            out.append(min(key))
    return out


def make_tasks(blob, srows, rep):
    stride = 32 + KL + SL
    blob16 = blob[(N_D - FIX) * stride:]
    oneD = [blob[i * stride:(i + 1) * stride] for i in range(N_D)]
    one16 = oneD[N_D - FIX:]
    seq16 = [one16[i % FIX] for i in range(N_MIX)]
    windowsD = [[oneD[(j * N_MIX + i) % N_D] for i in range(N_MIX)] for j in range(N_D)]
    chunks = [blob[j * N_MIX * stride:(j + 1) * N_MIX * stride] for j in range(N_D // N_MIX)]
    S, P = LIB.schnorr, LIB.pq
    calls = ROUND_MULT * len(TASKS) + 2

    def make_inter(windows, off):
        st = [off]

        def run(ks, kp):
            w = windows[st[0] % len(windows)]
            st[0] += 1
            tot = 0
            for row in w:
                tot += S(srows, FIX, ks)
                tot += P(VERIFY, ALG, row, KL, SL, 1, kp)
            return tot
        return run

    # F3 continues its window counters across sequential replays: interD serves I16_D and B_D
    # (2 calls per round-equivalent), mixD serves one task. Offsets mirror that position.
    inter16 = make_inter([seq16], 0)
    interD = make_inter(windowsD, rep * 2 * calls)
    mst = [rep * calls]

    def mixD():
        c = chunks[mst[0] % len(chunks)]
        mst[0] += 1
        return S(srows, FIX, N_S) + P(VERIFY, ALG, c, KL, SL, N_MIX, N_MIX)

    tasks = {
        'schnorr_1024': ((lambda: S(srows, FIX, N_S)), N_S),
        'ref16': ((lambda: P(VERIFY, ALG, blob16, KL, SL, FIX, REF_N)), REF_N),
        'refD': ((lambda: P(VERIFY, ALG, blob, KL, SL, N_D, REF_N)), REF_N),
        'fullD': ((lambda: P(VERIFY, ALG, blob, KL, SL, N_D, N_D)), N_D),
        'mixD': (mixD, N_S + N_MIX),
        'I16_16': ((lambda: inter16(KI, 1)), (KI + 1) * N_MIX),
        'I16_D': ((lambda: interD(KI, 1)), (KI + 1) * N_MIX),
        'A16': ((lambda: inter16(KI, 0)), KI * N_MIX),
        'B_D': ((lambda: interD(0, 1)), N_MIX),
        'N': ((lambda: inter16(0, 0)), 0),
    }
    if list(tasks) != TASKS:
        raise RuntimeError('task order drifted')
    return tasks


def run_replay(tasks, barrier):
    names = list(tasks)
    n = len(names)
    for nm_, (fn, cnt) in tasks.items():
        for _ in range(2):
            if fn() != cnt:
                raise RuntimeError('warmup ' + nm_)
    if barrier is not None:
        barrier.wait(120)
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
    bal = all(collections.Counter(o.index(x) for o in orders) == dict.fromkeys(range(n), ROUND_MULT) for x in names)
    return rounds, bal


def child(rep, core, conn, barrier):
    try:
        os.sched_setaffinity(0, {core})
        tasks = make_tasks(bytes(bytearray(BLOBD)), bytes(bytearray(SROWS)), rep)
        rounds, bal = run_replay(tasks, barrier)
        conn.send(('ok', rounds, bal, core))
    except BaseException as e:
        try:
            barrier.abort()
        except Exception:
            pass
        conn.send(('err', repr(e)))
    finally:
        conn.close()


with tempfile.TemporaryDirectory(prefix='w33-f3-') as scratch:
    LIB, meta = w31.build(Path(scratch))
    rows = []
    for k in range(FIX):
        sk = w31.sha(b'rt-w31f3-sk' + bytes([k]))
        msg = w31.sha(b'rt-w31f3-smsg' + bytes([k]))
        aux = w31.sha(b'rt-w31f3-aux' + bytes([k]))
        pk, sig = w31.sign340(sk, msg, aux)
        need(w31.verify340(pk, msg, sig), 'python BIP-340 self-verify %d' % k)
        rows.append(pk + msg + sig)
    SROWS = b''.join(rows)
    need(LIB.schnorr(SROWS, FIX, FIX) == FIX, 'libsecp256k1 rejects fixtures')
    need(LIB.schnorr(w31.flip(SROWS, 32), FIX, FIX) == FIX - 1, 'BIP-340 changed-message control')
    oqs_path = w31.mapped('liboqs.so')
    oq = ct.CDLL(str(oqs_path))
    oq.OQS_SIG_new.argtypes = [ct.c_char_p]
    oq.OQS_SIG_new.restype = ct.c_void_p
    VERIFY = ct.cast(oq.OQS_SIG_verify, ct.c_void_p)
    ALG = oq.OQS_SIG_new(nm.encode())
    if not ALG:
        raise RuntimeError('OQS_SIG_new ' + nm)
    need(LIB.pq(VERIFY, ALG, BLOBD, KL, SL, N_D, N_D) == N_D, 'native SLH positive on all 595 distinct records')
    need(LIB.pq(VERIFY, ALG, w31.flip(BLOBD, 300 * STRIDE), KL, SL, N_D, N_D) == N_D - 1,
         'native SLH changed-message control')

    phys = physical_cores()
    if len(phys) < 2:
        raise RuntimeError('need at least 2 physical cores')
    step = max(1, len(phys) // K)
    cores = phys[::step][:K]
    need(len(set(cores)) == len(cores), 'replay cores must be distinct')
    waves = [list(range(i, min(K, i + len(cores)))) for i in range(0, K, len(cores))]
    ctx = multiprocessing.get_context('fork')
    replays, rep_bal, rep_core = [None] * K, [None] * K, [None] * K
    tp = time.time()
    for wave in waves:
        barrier = ctx.Barrier(len(wave))
        procs = []
        for j, rep in enumerate(wave):
            rc, sc = ctx.Pipe(duplex=False)
            p = ctx.Process(target=child, args=(rep, cores[j], sc, barrier))
            p.start()
            sc.close()
            procs.append((rep, p, rc))
        for rep, p, rc in procs:
            res = rc.recv() if rc.poll(240) else ('err', 'timeout')
            p.join(30)
            if res[0] != 'ok':
                raise RuntimeError('replay %d: %s' % (rep, res[1]))
            replays[rep], rep_bal[rep], rep_core[rep] = res[1], res[2], res[3]
    par_s = round(time.time() - tp, 2)
    ts = time.time()
    os.sched_setaffinity(0, {cores[0]})
    ctrl_rounds, ctrl_bal = run_replay(make_tasks(bytes(bytearray(BLOBD)), bytes(bytearray(SROWS)), K), None)
    ctrl_s = round(time.time() - ts, 2)
need(all(rep_bal) and ctrl_bal, 'order imbalance in a replay')


# ---------------------------------------------------------------- Part E: F3 analysis, scored at 7,859 WU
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
Kr = len(pre)
per_rep = [{k: statistics.median([r[k] for r in pr]) for k in KEYS} for pr in pre]
point = {k: statistics.median([p_[k] for p_ in per_rep]) for k in KEYS}
rng = random.Random(1887)
boot = {k: [] for k in KEYS}
for _ in range(B):
    reps = []
    for _k in range(Kr):
        pr = pre[rng.randrange(Kr)]
        rs = [pr[rng.randrange(len(pr))] for _ in range(len(pr))]
        reps.append({k: statistics.median([r[k] for r in rs]) for k in KEYS})
    for k in KEYS:
        boot[k].append(statistics.median([x[k] for x in reps]))
ci = {}
for k in KEYS:
    bs = sorted(boot[k])
    ci[k] = {'lo05': bs[max(0, math.floor(0.05 * B))], 'hi95': bs[min(B - 1, math.ceil(0.95 * B) - 1)]}


def z3_fails_at(LU, C):
    Cv = z3.Int('C')
    s = z3.Solver()
    s.set('timeout', 60000)
    s.add(Cv == C, q(Fr(WU) * Fr(LU)) > q(R * REF_N) * Cv)
    return str(s.check())


def z3_minimal(LU, creq):
    Cv = z3.Int('C')
    s1 = z3.Solver()
    s1.add(Cv >= creq, q(Fr(WU) * Fr(LU)) > q(R * REF_N) * Cv)
    s2 = z3.Solver()
    s2.add(Cv == creq - 1, q(Fr(WU) * Fr(LU)) <= q(R * REF_N) * Cv)
    return str(s1.check()), str(s2.check())


def gate_of(keys):
    g = {}
    for k in keys:
        U = ci[k]['hi95']
        cn = c_needed(U)
        g[k] = {'L_point': point[k], 'L_hi95': U, 'U_metric_at_6721': float(rho_old) * U,
                'U_metric_at_7859': float(rho_new) * U, 'C_needed_WU': cn,
                'passes_at_6721': bool(cn <= C_OLD), 'passes_at_7859': bool(cn <= C_NEW),
                'z3_fails_at_7859': z3_fails_at(U, C_NEW), 'z3_fails_at_6721': z3_fails_at(U, C_OLD)}
        need(bool(Fr(U) * rho_new <= 1) == g[k]['passes_at_7859'], 'exact arithmetic disagrees for ' + k)
        need((g[k]['z3_fails_at_7859'] == 'unsat') == g[k]['passes_at_7859'], 'Z3 disagrees at 7859 for ' + k)
        need((g[k]['z3_fails_at_6721'] == 'unsat') == g[k]['passes_at_6721'], 'Z3 disagrees at 6721 for ' + k)
    worst = max(keys, key=lambda k: ci[k]['hi95'])
    return g, worst


g16, w16 = gate_of(GATE_16)
gD, wD = gate_of(GATE_D)
m16 = z3_minimal(ci[w16]['hi95'], g16[w16]['C_needed_WU'])
mD = z3_minimal(ci[wD]['hi95'], gD[wD]['C_needed_WU'])
need(m16 == ('unsat', 'unsat') and mD == ('unsat', 'unsat'), 'Z3: C_needed is not the minimal passing charge')
host_pass = all(v['passes_at_7859'] for g in (g16, gD) for v in g.values())
hstar_setter = max(g16[w16]['U_metric_at_7859'], gD[wD]['U_metric_at_7859'])
need(host_pass and hstar_setter <= 1, 'W3.3-d gate fails at 7859 WU on this host')

ctrl_pre = [ratios(rd) for rd in ctrl_rounds]
ctrl_point = {k: statistics.median([r[k] for r in ctrl_pre]) for k in KEYS}
ctrl_delta = {k: ctrl_point[k] / point[k] - 1 for k in KG}
ctrl_worst = max(KG, key=lambda k: ctrl_point[k])
ctrl_metric = float(rho_new) * ctrl_point[ctrl_worst]
need(ctrl_metric <= 1, 'serial control worst layout exceeds rho(7859)*L = 1')
Hstar16_ms = statistics.median([rd['ref16'] for rr in replays for rd in rr]) / 1e6
HstarD_ms = statistics.median([rd['refD'] for rr in replays for rd in rr]) / 1e6
ctrl_HstarD_ms = statistics.median([rd['refD'] for rd in ctrl_rounds]) / 1e6
contention_refD = HstarD_ms / ctrl_HstarD_ms - 1

out = {
    'check': 'SIT-BIP-0001 W3.3 conformance vs Red-Team W31-F3; 0 consensus bytes, 0 rule changes',
    'pins': {'f3_sha256': file_sha(F3_PATH), 'w31_sha256': file_sha(W31_PATH), 'w33_sha256': file_sha(W33_PATH),
             'self_sha256': file_sha(__file__), 'liboqs': str(oqs_path), 'liboqs_sha256': file_sha(oqs_path),
             'panel_so_sha256': meta.get('panel_so_sha256'), 'rustc': meta.get('rustc'), 'oqs_name': nm},
    'constants': {'C_SLH_old': C_OLD, 'C_SLH_new': C_NEW, 'rho_old': float(rho_old), 'rho_new': float(rho_new),
                  'L_crit_new': float(L_crit_new), 'max_slh_checks_old': N_D, 'max_slh_checks_new': N_MAX_NEW},
    'fixtures': {'distinct_records': N_D, 'record_bytes': STRIDE, 'footprint_bytes': len(BLOBD), 'gen_s': gen_s},
    'schedule': {'replays_K': Kr, 'rounds_per_replay': ROUND_MULT * len(TASKS), 'bootstrap_B': B,
                 'replay_cores': rep_core, 'waves': len(waves), 'physical_cores_seen': len(phys),
                 'parallel_s': par_s, 'serial_control_s': ctrl_s},
    'Hstar16_ms_median': Hstar16_ms, 'HstarD_ms_median': HstarD_ms, 'ctrl_HstarD_ms': ctrl_HstarD_ms,
    'contention_refD_parallel_vs_serial': contention_refD,
    'point': point, 'ci90': ci, 'per_replay': [{k: round(v, 7) for k, v in p_.items()} for p_ in per_rep],
    'gate_ref16': g16, 'worst_ref16': w16, 'gate_refD': gD, 'worst_refD': wD,
    'z3_minimal_ref16': m16, 'z3_minimal_refD': mD,
    'hstar_setter_U_metric_at_7859': hstar_setter, 'host_passes_at_7859': host_pass,
    'serial_control': {'point': {k: ctrl_point[k] for k in KG}, 'rel_delta_vs_parallel': ctrl_delta,
                       'worst': ctrl_worst, 'metric_at_7859': ctrl_metric},
    'turn1892_reference': {'C_req_ref16_at_6721_scoring': 6755, 'C_req_refD_at_6721_scoring': 6747},
    'scope': 'One server host, warm native verification via the W3.1 build (rust-secp256k1 0.29.1, liboqs C by function pointer). F3 tasks, fixtures, round schedule, ratios and bootstrap are copied from F3 and source-pinned. Replays run concurrently on distinct physical cores with private memory copies; a serial control replay is reported. Sighash, block deserialization and legacy work are outside the timers. No consumer or ARM64 hosts. FE-1 and SR-1H are not in v0.9.',
    'notes': notes, 'fails': fails,
    'status': 'PASS' if not fails else 'FAIL',
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
print('%s: W3.3 vs F3 | K=%d parallel cores %s | H*16 %.2f ms H*D %.2f ms | worst16 %s U_L %.5f m@7859 %.5f m@6721 %.5f C %d | worstD %s U_L %.5f m@7859 %.5f C %d | H*-setter %.5f | ctrl %s %.5f m@7859 %.5f | contention refD %+.4f | %.1f s' % (
    out['status'], Kr, rep_core, Hstar16_ms, HstarD_ms, w16, ci[w16]['hi95'], g16[w16]['U_metric_at_7859'],
    g16[w16]['U_metric_at_6721'], g16[w16]['C_needed_WU'], wD, ci[wD]['hi95'], gD[wD]['U_metric_at_7859'],
    gD[wD]['C_needed_WU'], hstar_setter, ctrl_worst, ctrl_point[ctrl_worst], ctrl_metric, contention_refD,
    out['runtime_s']))
sys.exit(0 if not fails else 1)

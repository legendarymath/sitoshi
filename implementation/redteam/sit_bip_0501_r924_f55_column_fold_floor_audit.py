#!/usr/bin/env python3
'''Red-Team SR1-F55: time the SR-1H column fold inside F36's unmeasured 15.49 ms, in the same run as H*.

F54 (Turn 1840) closed the measurable part of D = 1,280,000 WU: the ChaCha12 keystream and H* timed together.
It left t_env's non-keystream share, NONPRG = 27.7651 - 12.28 = 15.4851 ms, as an unmeasured estimate (F36).
R9.16 itemises 4.0908 ms of that share from cited rates (quadratic checks at F43's 11.51 ns, transcript,
F48 XOR program and gather, sighash). The other 11.3944 ms is what remains of the old AES-era receiver prefix
after the 12.28 ms AES credit. Every VOLE-in-the-head receiver of this shape must fold all 4,080 leaf rows
into 16 x 8 column accumulators, and that fold has never been charged against D on its own.

This audit, on one pinned core and in interleaved rounds:
  1. builds the R9.18 reference ChaCha12 kernel (its own KAT and asm scan) and times the keystream X_c12;
  2. builds the Benchmarker's Gray-walk fold (suffix ^= row; column[ctz(i)] ^= suffix, transcribed from
     implementation/consensus/sr1h_chacha12_streamed_columns.py) as baseline-ISA C, checks it byte for byte
     against a numpy oracle, and times it cache-hot and staged (255 distinct rows per tree).
     Cache-hot: the streamed receiver reuses one row BUFFER but refills it with a fresh row per leaf. Reusing
     the same row CONTENT is degenerate (an even number of identical XORs per column gives all-zero columns),
     so the hot fixture cycles a cache-resident ring of HOT_RING = 3 distinct rows (column 0 = B ^ C != 0);
  3. times the honest blocks that define H* (1,024 ML-DSA-44, 2,306 Falcon-padded-512, 496 SLH-DSA-128s);
  4. forms the measured floor t_floor = X_c12 + fold_hot + REST * s, where REST is R9.16's cited 4.0908 ms
     scaled up (never down) by s = max(1, H*/209.77), and asks Z3 whether a block within 4,000,000 WU with
     envelopes charged exactly D can exceed 1.2 * H* (median round and stress pairing);
  5. reports the time D leaves for the still-unmeasured work (seed opening, GGM expansion, leaf commitments,
     field conversion) and compares it with a SHA-256 compression-count floor for one-block leaf commitments.
The verdict is a finding; the script fails only on broken measurements, KATs or the fold oracle.
D is block space paid to miners, not a burn. 0 consensus bytes. v0.9 unaffected.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import os
import platform
import random
import shutil
import subprocess
import sys
import tempfile
import time
import warnings
from fractions import Fraction as Fr
from pathlib import Path

warnings.filterwarnings('ignore')
import numpy as np  # noqa: E402
import z3  # noqa: E402

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
B = 4_000_000
GRID = 40_000
D = 1_280_000
E_BYTES = 453_891
E_R913 = 393_859
W_OLD, W_NEW = 195_590, 225_601
TREES, PER_TREE = 16, 255
HOT_RING = 3                                 # distinct rows cycled in the cache-hot fixture (1 or 2 is degenerate)
WORDS = ((W_NEW + 511) // 512) * 16          # 7,056 u32 = 28,224 B per padded row
P_HIST_MS = Fr('209.77')
T_R916_MS = Fr('27.7651')
X_AES_HIST_MS = Fr('12.28')
NONPRG_HIST_MS = T_R916_MS - X_AES_HIST_MS     # 15.4851 ms, never timed end to end (F36)
CHECKS_MS = Fr(W_NEW - 512) * Fr('11.51') / 10 ** 6
TRANSCRIPT_MS = Fr('0.2165') * Fr(E_BYTES, E_R913)
XOR_MS = Fr('0.5796') * Fr(W_NEW, W_OLD)
GATHER_MS = Fr('0.4904') * Fr(W_NEW, W_OLD)
SIGHASH_MS = Fr('0.0163')
REST_MS = CHECKS_MS + TRANSCRIPT_MS + XOR_MS + GATHER_MS + SIGHASH_MS
RESIDUAL_MS = NONPRG_HIST_MS - REST_MS         # must hold fold + opening + GGM + commitments + conversion
PREFIX_MS = Fr('20.5023')
COMMIT_BLOCKS = TREES * PER_TREE + (TREES * PER_TREE * 32 + 63) // 64
FOLD_BYTES = TREES * PER_TREE * 2 * WORDS * 4
H_COUNT = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-SHA2-128s': 496}
SLH_ALIASES = ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']
ROUNDS = 7
BOUND_RATIO = Fr(6, 5) * D / B

fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def f(x, nd=4):
    return round(float(x), nd)


# ------------------------------------------------------------ 0. cited arithmetic (pure)
prefix_ratio = (T_R916_MS - REST_MS) / PREFIX_MS
need(Fr(1) < prefix_ratio < Fr(13, 10), 'R9.16 tau=16 prefix ratio %.4f outside (1, 1.3)' % float(prefix_ratio))
need(RESIDUAL_MS > 0, 'non-PRG residual is not positive')
need(WORDS == 7056, 'padded row width changed')
need(HOT_RING >= 3, 'hot ring of fewer than 3 rows makes every column cancel to zero')

# ------------------------------------------------------------ 1. R9.18 reference keystream kernel
spec = importlib.util.spec_from_file_location('r918', str(ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r9_18_hardware_neutral_leaf_prg.py'))
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)
need(R.VOL == 115_060_080 and R.LEAVES == TREES * PER_TREE and R.ROW == 28201, 'R9.18 fixture changed')

cpu = min(os.sched_getaffinity(0))
os.sched_setaffinity(0, {cpu})
need(os.sched_getaffinity(0) == {cpu}, 'affinity not applied')

td = tempfile.TemporaryDirectory()
tmp = Path(td.name)
arch, flags = R.arch_flags()
so = R.build(tmp, flags)
asm = R.asm_scan(tmp, flags)
lib = R.bind(ct.CDLL(so))
kat = R.kats(lib)
need(not asm['aes'] and not asm['pshufb'] and not asm['ymm'] and not asm['zmm'], 'ChaCha kernel uses non-baseline ISA: %s' % asm)

rng = random.Random(55)
seeds = rng.randbytes(16 * R.LEAVES)
salt = bytes(range(16))
buf = ct.create_string_buffer(R.ROW)
acc = ct.c_uint64()


def ks(name):
    lanes = 8 if name.endswith('l8') else 4
    ns = lib.chacha_expand(lanes, 12, seeds, salt, R.LEAVES, R.ROW, buf, ct.byref(acc))
    need(ns > 0, name + ' expand failed')
    return Fr(int(ns), 10 ** 6)


for nm in ('chacha12_l4', 'chacha12_l8'):
    ks(nm)

# ------------------------------------------------------------ 2. Gray-walk column fold (baseline ISA C)
FOLD_C = r'''
#define _POSIX_C_SOURCE 199309L
#include <stdint.h>
#include <string.h>
#include <time.h>
#define WORDS 7056
#define TREES 16
#define HOT_RING %d
static long long now(void) { struct timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t); return (long long)t.tv_sec * 1000000000LL + t.tv_nsec; }
static void fold(const uint32_t *restrict row, uint32_t *restrict suffix, uint32_t *restrict column) {
    for (unsigned j = 0; j < WORDS; ++j) { suffix[j] ^= row[j]; column[j] ^= suffix[j]; }
}
long long fold_run(const uint32_t *rows, int staged, uint32_t *suffix, uint32_t *columns) {
    long long t0 = now();
    for (unsigned tree = 0; tree < TREES; ++tree) {
        uint32_t *out = columns + (size_t)tree * 8 * WORDS;
        memset(out, 0, sizeof(uint32_t) * 8 * WORDS);
        memset(suffix, 0, sizeof(uint32_t) * WORDS);
        for (unsigned i = 255; i > 0; --i) {
            unsigned idx = staged ? (255 - i) : ((255 - i) %% HOT_RING);
            const uint32_t *row = rows + (size_t)idx * WORDS;
            fold(row, suffix, out + (size_t)__builtin_ctz(i) * WORDS);
        }
    }
    return now() - t0;
}
''' % HOT_RING
cc = shutil.which('gcc') or shutil.which('cc')
if cc is None:
    print('FAIL: no C compiler')
    sys.exit(1)
fsrc, fso, fasm = tmp / 'f55_fold.c', tmp / 'f55_fold.so', tmp / 'f55_fold.s'
fsrc.write_text(FOLD_C)
cflags = ['-O3', '-std=c11', '-fPIC']
if platform.machine() in ('x86_64', 'AMD64'):
    cflags.append('-march=x86-64')
bres = subprocess.run([cc, *cflags, '-shared', str(fsrc), '-o', str(fso)], capture_output=True, text=True)
if bres.returncode != 0:
    print('FAIL: fold build failed: ' + bres.stderr[-600:])
    sys.exit(1)
ares = subprocess.run([cc, *cflags, '-S', str(fsrc), '-o', str(fasm)], capture_output=True, text=True)
asm_txt = fasm.read_text() if ares.returncode == 0 else ''
fold_asm = {'ymm': '%ymm' in asm_txt, 'zmm': '%zmm' in asm_txt, 'xmm_or_neon': ('%xmm' in asm_txt) or ('v0.' in asm_txt)}
need(ares.returncode == 0, 'fold asm build failed')
need(not fold_asm['ymm'] and not fold_asm['zmm'], 'fold kernel uses non-baseline vector ISA: %s' % fold_asm)

flib = ct.CDLL(str(fso))
flib.fold_run.argtypes = [ct.c_void_p, ct.c_int, ct.c_void_p, ct.c_void_p]
flib.fold_run.restype = ct.c_longlong
rows = np.frombuffer(rng.randbytes(PER_TREE * WORDS * 4), dtype=np.uint32).reshape(PER_TREE, WORDS).copy()
suffix = np.zeros(WORDS, dtype=np.uint32)
cols = np.zeros(TREES * 8 * WORDS, dtype=np.uint32)


def fold_once(staged):
    ns = flib.fold_run(rows.ctypes.data, 1 if staged else 0, suffix.ctypes.data, cols.ctypes.data)
    need(ns > 0, 'fold timer non-positive')
    return Fr(int(ns), 10 ** 6)


def oracle(staged):
    s = np.zeros(WORDS, dtype=np.uint32)
    c = np.zeros((8, WORDS), dtype=np.uint32)
    for i in range(255, 0, -1):
        s ^= rows[255 - i] if staged else rows[(255 - i) % HOT_RING]
        c[(i & -i).bit_length() - 1] ^= s
    return c


fold_oracle = {}
for staged in (True, False):
    fold_once(staged)
    got = cols.reshape(TREES, 8, WORDS)
    ref = oracle(staged)
    ok = bool(np.array_equal(got[0], ref) and np.array_equal(got[TREES - 1], ref) and ref.any())
    key = 'staged' if staged else 'hot'
    fold_oracle[key] = {'match': ok, 'nonzero_columns': int(sum(bool(ref[c].any()) for c in range(8))),
                        'col_sha256_16': hashlib.sha256(got[0].tobytes()).hexdigest()[:16]}
    need(ok, 'fold kernel disagrees with numpy oracle (%s)' % key)

# SHA-256 compression floor (no per-call overhead): one block per leaf commitment + root over 32-B commitments
hb = rng.randbytes(4 << 20)
hs = []
for _ in range(5):
    t0 = time.thread_time_ns()
    hashlib.sha256(hb).digest()
    hs.append(time.thread_time_ns() - t0)
sha_ns_per_block = Fr(min(hs), len(hb) // 64)
commit_hash_ms = sha_ns_per_block * COMMIT_BLOCKS / 10 ** 6

# ------------------------------------------------------------ 3. honest blocks (liboqs, same core)
import oqs  # noqa: E402

en = set(oqs.get_enabled_sig_mechanisms())
slh = next((a for a in SLH_ALIASES if a in en), None)
need(slh is not None, 'no SLH-DSA-SHA2-128s mechanism enabled')
need('Falcon-padded-512' in en and 'ML-DSA-44' in en, 'Falcon-padded-512 / ML-DSA-44 not enabled')


def prep(mech, nkeys):
    sig = oqs.Signature(mech)
    items = []
    for i in range(nkeys):
        pk = sig.generate_keypair()
        msg = hashlib.sha256(b'SR1-F55 honest block ' + mech.encode() + bytes([i])).digest()
        sg = sig.sign(msg)
        need(sig.verify(msg, sg, pk), mech + ' rejected a valid signature')
        need(not sig.verify(bytes([msg[0] ^ 1]) + msg[1:], sg, pk), mech + ' accepted a changed digest')
        items.append((msg, sg, pk))
    for m, sg, pk in items:
        sig.verify(m, sg, pk)
    return sig, items


def per_verify(sig, items, reps):
    t0 = time.thread_time_ns()
    for _ in range(reps):
        for m, sg, pk in items:
            sig.verify(m, sg, pk)
    return Fr(time.thread_time_ns() - t0, reps * len(items) * 10 ** 6)


schemes = {'ML-DSA-44': (prep('ML-DSA-44', 16), 4),
           'Falcon-padded-512': (prep('Falcon-padded-512', 16), 4),
           'SLH-DSA-SHA2-128s': (prep(slh, 3), 2) if slh else None}

# ------------------------------------------------------------ 4. interleaved rounds
rounds = []
order = ['ks', 'fold', 'ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s']
for r in range(ROUNDS):
    k = r % len(order)
    rec = {}
    for item in order[k:] + order[:k]:
        if item == 'ks':
            rec['c12_l4'] = ks('chacha12_l4')
            rec['c12_l8'] = ks('chacha12_l8')
        elif item == 'fold':
            rec['fold_hot'] = fold_once(False)
            rec['fold_staged'] = fold_once(True)
        elif schemes.get(item):
            (sig, items), reps = schemes[item]
            rec[item] = H_COUNT[item] * per_verify(sig, items, reps)
    rec['x_c12'] = min(rec['c12_l4'], rec['c12_l8'])
    blocks = {kk: rec[kk] for kk in H_COUNT if kk in rec}
    rec['h_anchor'] = max(blocks, key=lambda kk: blocks[kk])
    rec['hstar'] = blocks[rec['h_anchor']]
    rec['s'] = max(Fr(1), rec['hstar'] / P_HIST_MS)
    rec['t_floor'] = rec['x_c12'] + rec['fold_hot'] + REST_MS * rec['s']
    rec['t_f54'] = rec['x_c12'] + NONPRG_HIST_MS * rec['s']
    rec['ratio_floor'] = rec['t_floor'] / rec['hstar']
    rounds.append(rec)
need(all(x['hstar'] > 0 and x['x_c12'] > 0 and x['fold_hot'] > 0 for x in rounds), 'non-positive timing')


# ------------------------------------------------------------ 5. Z3 and panels
def exceeds(t_env, hstar, d=D):
    rho = Fr(6, 5) * hstar / B
    s = z3.Solver()
    e, leg = z3.Ints('e leg')
    s.add(e >= 0, leg >= 0, d * e + leg <= B)
    s.add(q(t_env) * z3.ToReal(e) + q(rho) * z3.ToReal(leg) > q(Fr(6, 5) * hstar))
    res = s.check()
    out = {'result': str(res)}
    if res == z3.sat:
        m = s.model()
        out['witness'] = {'envelopes': m[e].as_long(), 'filler_wu': m[leg].as_long()}
    return out


def panel(t, hstar, x_c12, fold_ms, s, label):
    rho = Fr(6, 5) * hstar / B
    allow = rho * D
    room = allow - t
    d_req = max(-(-ceil_fr(t / rho) // GRID) * GRID, E_BYTES)
    resid = RESIDUAL_MS * s
    out = {'label': label, 'hstar_ms': f(hstar), 'x_c12_ms': f(x_c12), 'fold_ms': f(fold_ms), 'rest_scaled_ms': f(REST_MS * s),
           't_floor_ms': f(t), 'allowance_at_D_ms': f(allow), 'ratio_t_over_hstar': f(t / hstar, 5), 'bound_ratio': f(BOUND_RATIO, 5),
           'room_for_unmeasured_ms': f(room), 'residual_estimate_scaled_ms': f(resid),
           'fold_share_of_residual': f(fold_ms / resid), 'residual_left_after_fold_ms': f(resid - fold_ms),
           'commit_hash_floor_ms': f(commit_hash_ms, 5), 'room_covers_commit_floor': bool(room >= commit_hash_ms),
           'D_required_grid_wu': d_req, 'z3_D_exceeds_1p2Hstar': exceeds(t, hstar)}
    out['holds'] = out['z3_D_exceeds_1p2Hstar']['result'] == 'unsat'
    return out


med_round = sorted(rounds, key=lambda x: x['ratio_floor'])[len(rounds) // 2]
med = panel(med_round['t_floor'], med_round['hstar'], med_round['x_c12'], med_round['fold_hot'], med_round['s'], 'median-ratio round, cache-hot fold')
h_fast = min(x['hstar'] for x in rounds)
x_slow = max(x['x_c12'] for x in rounds)
f_slow = max(x['fold_hot'] for x in rounds)
s_max = max(x['s'] for x in rounds)
stress = panel(x_slow + f_slow + REST_MS * s_max, h_fast, x_slow, f_slow, s_max, 'stress: fastest H*, slowest keystream and hot fold, largest s')
fs_med = med_round['fold_staged']
staged = panel(med_round['x_c12'] + fs_med + REST_MS * med_round['s'], med_round['hstar'], med_round['x_c12'], fs_med, med_round['s'],
               'sensitivity: median round, staged fold (255 distinct rows)')

fold_gbps = Fr(FOLD_BYTES) / (med_round['fold_hot'] * 10 ** 6)   # bytes per ns = GB/s
estimate_understated = bool(f_slow > RESIDUAL_MS * s_max or not stress['room_covers_commit_floor'])
f55_blocking = not (med['holds'] and stress['holds'])

if med['holds'] and stress['holds'] and not estimate_understated:
    verdict = ('F55 floor holds on this host: keystream + measured column fold + cited REST stay within D (median ratio %.5f, stress %.5f vs %.3f). '
               'The fold uses %.1f%% of the %.2f ms residual (stress). D leaves %.2f ms (stress) for seed opening, GGM expansion, leaf commitments '
               'and field conversion; F36 must time those within that room.'
               % (med['ratio_t_over_hstar'], stress['ratio_t_over_hstar'], float(BOUND_RATIO), 100 * stress['fold_share_of_residual'],
                  stress['residual_estimate_scaled_ms'], stress['room_for_unmeasured_ms']))
elif med['holds'] and stress['holds']:
    verdict = ('F55 floor holds against D, but the R9.16 residual is understated: the measured fold (%.2f ms) or the commitment floor (%.3f ms) '
               'does not fit the estimate. D still leaves %.2f ms (stress) for the unmeasured work.'
               % (stress['fold_ms'], stress['commit_hash_floor_ms'], stress['room_for_unmeasured_ms']))
elif med['holds']:
    verdict = ('F55 OPEN (margin): the measured floor fits D in the median round but not in the stress pairing; stress requires D = %d WU.'
               % stress['D_required_grid_wu'])
else:
    verdict = ('F55 CONFIRMED: keystream + fold + REST = %.2f ms already exceeds what D = 1,280,000 WU covers against H* = %.2f ms; required D = %d WU.'
               % (med['t_floor_ms'], med['hstar_ms'], med['D_required_grid_wu']))

blockers = (['SR1-F55: measured floor exceeds D (see verdict)'] if f55_blocking else []) + [
    'SR1-F36: end-to-end receiver; seed opening, GGM expansion, leaf commitments and field conversion still untimed (budget = room_for_unmeasured_ms)',
    'R9.24 consumer-host shards (T-0501-RH) reporting r_h and e_h as same-run ratios']

status = 'PASS' if not fails else 'FAIL'
out = {
    'audit': 'SR1-F55 column-fold floor audit of SIT-BIP-0501 envelope debit D = 1,280,000 WU',
    'cited': {'t_r916_ms': f(T_R916_MS), 'aes_credit_ms': f(X_AES_HIST_MS), 'nonprg_ms': f(NONPRG_HIST_MS),
              'rest_ms': {'checks': f(CHECKS_MS), 'transcript': f(TRANSCRIPT_MS), 'xor': f(XOR_MS), 'gather': f(GATHER_MS),
                          'sighash': f(SIGHASH_MS), 'total': f(REST_MS)},
              'residual_ms': f(RESIDUAL_MS), 'prefix_ratio_tau16': f(prefix_ratio)},
    'pinned_cpu': cpu, 'arch': arch, 'flags': flags, 'kat': kat, 'asm_scan': asm, 'fold_asm': fold_asm, 'slh_mechanism': slh,
    'fold': {'oracle': fold_oracle, 'hot_ring_rows': HOT_RING, 'bytes_touched': FOLD_BYTES, 'median_hot_GBps': f(fold_gbps, 2),
             'commit_blocks': COMMIT_BLOCKS, 'sha256_ns_per_block': f(sha_ns_per_block, 2)},
    'rounds': [{'x_c12_l4_ms': f(x['c12_l4']), 'x_c12_l8_ms': f(x['c12_l8']), 'fold_hot_ms': f(x['fold_hot']),
                'fold_staged_ms': f(x['fold_staged']), 'blocks_ms': {kk: f(x[kk]) for kk in H_COUNT if kk in x},
                'hstar_anchor': x['h_anchor'], 's': f(x['s']), 't_floor_ms': f(x['t_floor']), 't_f54_ms': f(x['t_f54']),
                'ratio_floor': f(x['ratio_floor'], 5)} for x in rounds],
    'panels': {'median': med, 'stress': stress, 'staged_sensitivity': staged},
    'estimate_understated': estimate_understated,
    'verdict': verdict,
    'f55_blocking': f55_blocking,
    'remaining_release_blockers': blockers,
    'scope': ('One server core. Keystream = R9.18 reference ChaCha12; fold = Benchmarker Gray walk in baseline-ISA C, cache-hot as the reference '
              '(3-row cache-resident ring standing in for the streamed receiver\'s refilled row buffer; staged reported as sensitivity); '
              'REST cited from R9.16 and scaled up by H*/209.77, never down. Seed opening, GGM expansion, leaf commitments and field conversion are '
              'NOT timed; the SHA-256 figure is a compression-count floor under a one-block commitment model, without call overhead. H* via liboqs '
              'Python (call overhead inflates H*, favouring D). No consumer CPUs. D is block space paid to miners, not a burn. v0.9 unaffected.'),
    'notes': notes,
    'fails': fails,
    'status': status,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
print('%s: F55 median H* %.2f ms (%s) | X_c12 %.2f + fold %.2f + REST %.2f = %.2f ms, ratio %.5f vs %.5f holds=%s | stress holds=%s room %.2f ms | fold/residual %.3f | commit floor %.3f ms | blocking=%s' % (
    status, med['hstar_ms'], med_round['h_anchor'], med['x_c12_ms'], med['fold_ms'], med['rest_scaled_ms'], med['t_floor_ms'],
    med['ratio_t_over_hstar'], float(BOUND_RATIO), med['holds'], stress['holds'], stress['room_for_unmeasured_ms'],
    stress['fold_share_of_residual'], stress['commit_hash_floor_ms'], f55_blocking))
for m in fails:
    print('FAIL: ' + m)
td.cleanup()
sys.exit(0 if status == 'PASS' else 1)

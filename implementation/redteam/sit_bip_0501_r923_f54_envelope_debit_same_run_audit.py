#!/usr/bin/env python3
"""Red-Team SR1-F54: is SR-1H's envelope debit D = 1,280,000 WU covered against an honest block timed in the SAME run?

SR1-F53 (Turn 1835) closed the frozen claim surcharges U* = 1,425 / U_chain = 1,664 on a same-run basis.
The largest SR-1H charge, D, was not re-examined. D comes from R9.13 D(t) with
    t_env = 27.7651 (R9.16 receiver estimate) + 63.12 (ChaCha12 worst keystream) - 12.28 (AES-NI keystream credit)
          = 78.6051 ms exactly (frozen in R9.23 as ENV_RECEIVER_NS = 78.605 ms, i.e. rounded to 3 decimals)
which combines three numbers from different turns, set against a historical P = 209.77 ms (Turn 1712).
This audit uses the exact, unrounded sum (0.0001 ms larger than the frozen figure, i.e. attacker-favourable).
Allowance at D: 1.2 * 209.77 * 1,280,000 / 4,000,000 = 80.5517 ms -> margin 1.0248x.
P was measured at 232.88 ms in Turn 1710 (1.110x), a spread more than 4x that margin.

This audit, on one pinned core, in R interleaved rounds:
  1. builds the R9.18 reference ChaCha12 kernel (SSE2/NEON only, KAT- and asm-checked by R9.18's own code) and
     times the full proof keystream volume (4,080 leaves x 28,201 B = 115,060,080 B), plus AES-128-CTR (native);
  2. times the honest blocks that define H*: 1,024 ML-DSA-44, 2,306 Falcon-padded-512, 496 SLH-DSA-SHA2-128s;
  3. forms t_env,r = NONPRG_HIST * s_r + X_c12,r, where the unmeasured non-PRG share (15.4851 ms) is scaled by
     s_r = max(1, X_aes,r / 12.28, H*_r / 209.77)   (attacker-favourable: never credited below its estimate);
  4. Z3: with envelopes charged exactly D and filler at the same-round honest density, can a block within
     4,000,000 WU exceed 1.2 * H*_r?  Median round and stress (fastest H*, slowest keystream).
  5. reports D_required on R9.18's 40,000 WU grid and the largest non-PRG time D still absorbs.
The verdict is a finding; the script fails only on broken measurements or KATs.
D is block space paid to miners, not a burn. 0 consensus bytes. v0.9 unaffected.
"""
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
import warnings
from fractions import Fraction as Fr
from pathlib import Path

warnings.filterwarnings('ignore')
import z3  # noqa: E402

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
B = 4_000_000
GRID = 40_000
E_BYTES = 453_891
D = 1_280_000
P_HIST_MS = Fr('209.77')
P_T1710_MS = Fr('232.88')
T_R916_MS = Fr('27.7651')
X_C12_HIST_MS = Fr('63.12')
X_AES_HIST_MS = Fr('12.28')
NONPRG_HIST_MS = T_R916_MS - X_AES_HIST_MS            # 15.4851 ms, never measured end to end
T_ENV_HIST_MS = NONPRG_HIST_MS + X_C12_HIST_MS         # 78.6051 ms exact
T_ENV_FROZEN_MS = Fr('78.605')                         # R9.23 ENV_RECEIVER_NS (3-decimal rounding of the above)
H_COUNT = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-SHA2-128s': 496}
SLH_ALIASES = ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']
ROUNDS = 7
BOUND_RATIO = Fr(6, 5) * D / B                         # t_env / H* must stay <= 0.384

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


# ------------------------------------------------------------ 0. historical arithmetic (pure)
# The frozen R9.23 constant is the component sum rounded to 3 decimals; exact equality is impossible by construction.
# Require (a) the frozen value is the correct 3-decimal rounding of the exact sum, and (b) the exact sum is not below
# the frozen value (so the frozen figure never under-states t_env). The audit then uses the exact sum throughout.
need(abs(T_ENV_HIST_MS - T_ENV_FROZEN_MS) <= Fr(1, 2000),
     't_env decomposition %s ms does not round to the frozen R9.23 78.605 ms' % float(T_ENV_HIST_MS))
need(T_ENV_HIST_MS >= T_ENV_FROZEN_MS, 'exact t_env decomposition is below the frozen 78.605 ms')
if T_ENV_HIST_MS != T_ENV_FROZEN_MS:
    notes.append('t_env components sum to %s ms exactly; R9.23 freezes 78.605 ms (rounded, -%s ms). Audit uses the exact '
                 '(larger, attacker-favourable) sum.' % (float(T_ENV_HIST_MS), float(T_ENV_HIST_MS - T_ENV_FROZEN_MS)))
allow_hist = Fr(6, 5) * P_HIST_MS * D / B
margin_hist = allow_hist / T_ENV_HIST_MS
p_drift = P_T1710_MS / P_HIST_MS
d_hist = max(-(-ceil_fr(T_ENV_HIST_MS * B / (Fr(6, 5) * P_HIST_MS)) // GRID) * GRID, E_BYTES)
need(d_hist == D, 'historical D(t) does not reproduce 1,280,000 WU')
d_hist_frozen = max(-(-ceil_fr(T_ENV_FROZEN_MS * B / (Fr(6, 5) * P_HIST_MS)) // GRID) * GRID, E_BYTES)
need(d_hist_frozen == D, 'frozen t_env does not reproduce 1,280,000 WU')

# ------------------------------------------------------------ 1. R9.18 reference kernel (built and KAT-checked by its own code)
spec = importlib.util.spec_from_file_location('r918', str(ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r9_18_hardware_neutral_leaf_prg.py'))
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)
need(R.VOL == 115_060_080 and R.LEAVES == 4080 and R.ROW == 28201, 'R9.18 fixture changed')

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
need(asm['paddd'] or asm['neon_add'], 'ChaCha kernel not vectorised: %s' % asm)

rng = random.Random(54)
seeds = rng.randbytes(16 * R.LEAVES)
salt = bytes(range(16))
buf = ct.create_string_buffer(R.ROW)
acc = ct.c_uint64()


def ks(name):
    if name == 'aes128ctr':
        ns = lib.aes_expand(seeds, salt, R.LEAVES, R.ROW, buf, ct.byref(acc))
    else:
        lanes = 8 if name.endswith('l8') else 4
        ns = lib.chacha_expand(lanes, 12, seeds, salt, R.LEAVES, R.ROW, buf, ct.byref(acc))
    need(ns > 0, name + ' expand failed')
    return Fr(int(ns), 10**6)


for nm in ('chacha12_l4', 'chacha12_l8', 'aes128ctr'):
    ks(nm)

# ------------------------------------------------------------ 2. honest blocks (liboqs, same core)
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
        msg = hashlib.sha256(b'SR1-F54 honest block ' + mech.encode() + bytes([i])).digest()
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
    return Fr(time.thread_time_ns() - t0, reps * len(items) * 10**6)   # ms per verify


schemes = {'ML-DSA-44': (prep('ML-DSA-44', 16), 4),
           'Falcon-padded-512': (prep('Falcon-padded-512', 16), 4),
           'SLH-DSA-SHA2-128s': (prep(slh, 3), 2) if slh else None}

# ------------------------------------------------------------ 3. interleaved rounds
rounds = []
order = ['ks', 'ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s']
for r in range(ROUNDS):
    k = r % len(order)
    rec = {}
    for item in order[k:] + order[:k]:
        if item == 'ks':
            rec['c12_l4'] = ks('chacha12_l4')
            rec['c12_l8'] = ks('chacha12_l8')
            rec['aes'] = ks('aes128ctr')
        elif schemes.get(item):
            (sig, items), reps = schemes[item]
            rec[item] = H_COUNT[item] * per_verify(sig, items, reps)
    rec['x_c12'] = min(rec['c12_l4'], rec['c12_l8'])        # R9.18 reference = best lane width
    blocks = {kk: rec[kk] for kk in H_COUNT if kk in rec}
    rec['h_anchor'] = max(blocks, key=lambda kk: blocks[kk])
    rec['hstar'] = blocks[rec['h_anchor']]
    rec['s'] = max(Fr(1), rec['aes'] / X_AES_HIST_MS, rec['hstar'] / P_HIST_MS)
    rec['t_env'] = NONPRG_HIST_MS * rec['s'] + rec['x_c12']
    rec['ratio'] = rec['t_env'] / rec['hstar']
    rounds.append(rec)
need(all(x['hstar'] > 0 and x['x_c12'] > 0 for x in rounds), 'non-positive timing')


# ------------------------------------------------------------ 4. Z3 and requirements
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


def panel(t_env, hstar, x_c12, label):
    rho = Fr(6, 5) * hstar / B
    d_min = ceil_fr(t_env / rho)
    d_req = max(-(-d_min // GRID) * GRID, E_BYTES)
    nonprg_max = rho * D - x_c12
    out = {'label': label, 'hstar_ms': f(hstar), 'x_c12_ms': f(x_c12), 't_env_ms': f(t_env),
           'allowance_at_D_ms': f(rho * D), 'margin': f(rho * D / t_env),
           'ratio_t_over_hstar': f(t_env / hstar, 5), 'bound_ratio': f(BOUND_RATIO, 5),
           'D_required_grid_wu': d_req, 'proofs_per_block_at_D_required': B // d_req if d_req <= B else 0,
           'nonprg_ms_D_absorbs': f(nonprg_max), 'nonprg_headroom_vs_estimate': f(nonprg_max / NONPRG_HIST_MS, 3),
           'z3_D_exceeds_1p2Hstar': exceeds(t_env, hstar)}
    if d_req > E_BYTES and d_req - GRID >= E_BYTES:
        out['z3_D_required_minus_step'] = exceeds(t_env, hstar, d_req - GRID)
    out['z3_D_required'] = exceeds(t_env, hstar, d_req) if d_req <= B else {'result': 'no_fit'}
    out['holds'] = out['z3_D_exceeds_1p2Hstar']['result'] == 'unsat'
    need(out['z3_D_required']['result'] in ('unsat', 'no_fit'), label + ': D_required not unsat')
    return out


med_round = sorted(rounds, key=lambda x: x['ratio'])[len(rounds) // 2]
med = panel(med_round['t_env'], med_round['hstar'], med_round['x_c12'], 'median-ratio round')
h_fast = min(x['hstar'] for x in rounds)
x_slow = max(x['x_c12'] for x in rounds)
s_stress = max(x['s'] for x in rounds)
stress = panel(NONPRG_HIST_MS * s_stress + x_slow, h_fast, x_slow, 'stress: fastest H*, slowest keystream, largest s')
hist = panel(T_ENV_HIST_MS, P_HIST_MS, X_C12_HIST_MS, 'historical R9.18/R9.20 basis (reproduction)')
need(hist['holds'], 'historical basis does not reproduce D holding')

ks_share_live = med_round['x_c12'] / med_round['t_env']
f54_blocking = not (med['holds'] and stress['holds'])
if med['holds'] and stress['holds']:
    verdict = ('F54 measurable part CLOSED on this host: with the ChaCha12 keystream and H* timed in the same round, D = 1,280,000 WU '
               'keeps every block <= 1.2x H* (median and stress). D absorbs up to %.2f ms of non-keystream receiver work (%.2fx the 15.49 ms '
               'estimate, stress). That share is still unmeasured, so F36 stays blocking.' % (stress['nonprg_ms_D_absorbs'], stress['nonprg_headroom_vs_estimate']))
elif med['holds']:
    verdict = ('F54 OPEN (margin): D holds in the median round but fails the stress pairing; stress requires D = %d WU.' % stress['D_required_grid_wu'])
else:
    verdict = ('F54 CONFIRMED: against the same-round H* (%.2f ms) D = 1,280,000 WU under-covers t_env = %.2f ms; required D = %d WU.'
               % (med['hstar_ms'], med['t_env_ms'], med['D_required_grid_wu']))

blockers = (['SR1-F54: envelope debit D vs same-run H* (see verdict)'] if f54_blocking else []) + [
    'SR1-F36: independent end-to-end receiver; the 15.49 ms non-keystream share of t_env has never been timed end to end',
    'R9.22-c / R9.18-a consumer-host shards (T-120, T-0501-F51, G2 ARM64) as same-run ratios t/H*']

status = 'PASS' if not fails else 'FAIL'
out = {
    'audit': 'SR1-F54 same-run audit of SIT-BIP-0501 envelope debit D = 1,280,000 WU',
    'historical': {'t_env_ms': f(T_ENV_HIST_MS), 't_env_frozen_r923_ms': f(T_ENV_FROZEN_MS),
                   'components_ms': {'R9.16_estimate': f(T_R916_MS), 'chacha12_worst': f(X_C12_HIST_MS),
                                     'aesni_credit': f(X_AES_HIST_MS), 'nonprg_unmeasured': f(NONPRG_HIST_MS)},
                   'keystream_share': f(X_C12_HIST_MS / T_ENV_HIST_MS), 'allowance_at_D_ms': f(allow_hist),
                   'margin': f(margin_hist), 'p_drift_T1710_over_T1712': f(p_drift), 'drift_exceeds_margin': p_drift > margin_hist,
                   'D_t_reproduced': d_hist, 'D_t_reproduced_frozen': d_hist_frozen},
    'pinned_cpu': cpu, 'arch': arch, 'flags': flags, 'kat': kat, 'asm_scan': asm, 'slh_mechanism': slh,
    'rounds': [{'x_c12_l4_ms': f(x['c12_l4']), 'x_c12_l8_ms': f(x['c12_l8']), 'x_aes_ms': f(x['aes']),
                'blocks_ms': {kk: f(x[kk]) for kk in H_COUNT if kk in x}, 'hstar_anchor': x['h_anchor'],
                's_nonprg': f(x['s']), 't_env_ms': f(x['t_env']), 'ratio': f(x['ratio'], 5)} for x in rounds],
    'keystream_share_live': f(ks_share_live),
    'panels': {'median': med, 'stress': stress, 'historical': hist},
    'verdict': verdict,
    'f54_blocking': f54_blocking,
    'remaining_release_blockers': blockers,
    'counter_fix': ('R9.18-a/R9.22-c evidence format: qualify each host by r_h = (X_c12,h + NONPRG_h) / H*_h from one pinned run, '
                    'require r_h <= 1.2 * D / 4,000,000 = 0.384; NONPRG_h must come from the F36 end-to-end receiver, not the R9.16 estimate. '
                    'D stays a frozen integer; 0 consensus bytes.'),
    'scope': ('One server core. Keystream = R9.18 reference ChaCha12 kernel over the full tau=16 proof volume; non-keystream receiver work is the '
              'historical 15.4851 ms estimate scaled up (never down) by host-speed proxies. H* via liboqs Python (call overhead inflates H*, favouring D). '
              'Claim surcharges were cleared by F53 and are not re-timed. No consumer CPUs, no AES-less ARM. D is block space paid to miners, not a burn. v0.9 unaffected.'),
    'notes': notes,
    'fails': fails,
    'status': status,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
print('%s: F54 hist margin %.4fx (P drift %.3fx) | live median H* %.2f ms (%s) t_env %.2f ms ratio %.5f vs %.5f -> holds=%s | stress holds=%s D_req=%d | non-PRG absorbable %.2f ms (%.2fx est) | blocking=%s' % (
    status, float(margin_hist), float(p_drift), med['hstar_ms'], med_round['h_anchor'], med['t_env_ms'], med['ratio_t_over_hstar'],
    float(BOUND_RATIO), med['holds'], stress['holds'], stress['D_required_grid_wu'], stress['nonprg_ms_D_absorbs'],
    stress['nonprg_headroom_vs_estimate'], f54_blocking))
td.cleanup()
sys.exit(0 if status == 'PASS' else 1)

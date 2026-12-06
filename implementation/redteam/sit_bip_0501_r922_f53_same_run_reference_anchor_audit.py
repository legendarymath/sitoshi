#!/usr/bin/env python3
"""Red-Team SR1-F53: are R9.22's frozen SR-1H surcharges covered against an honest block timed in the SAME run?

R9.22 freezes U* = 1,425 WU per claim and U_chain = 1,664 WU per envelope (closing F52a/F52b). Its coverage
argument converts live claim timings to WU with rho_P = 1.2 * P / 4,000,000, P = 209.77 ms (Turn 1712 SLH-DSA
honest block). P is a historical constant: Turn 1710 measured the same reference block at 232.88 ms (1.110x).
R9.22's safety margin is 1.05x. Numerator (claim cost) and denominator (honest block) must therefore come
from the same run on the same core, as W1-b requires: t_k,h / C_k <= 1.2 * H*_h / 4,000,000.

This audit, in one process:
  1. replays Red-Team F51 inside bitcoind (unpinned, as originally run) for the per-claim cover cost;
  2. pins one core and runs the Release Editor's Turn 1829 native panel unchanged: 1,024 shared BIP-32
     CKDpub steps (rust-secp256k1) paired with 1,024 native liboqs ML-DSA-44 verifications;
  3. times 2,306-block Falcon-padded-512 and 496-block SLH-DSA-SHA2-128s honest verification on the same core;
  4. H*_live = max(native ML block, 2306 t_FAL, 496 t_SLH)   (P_live is the SLH block by definition);
  5. Z3: with every envelope charged exactly D at its allowance (attacker-favourable, as R9.22), does any block
     within 4,000,000 charged WU exceed 1.2 * H*_live under the frozen integers? Median and fastest-panel H*.
The verdict is a finding, not a harness failure; the script fails only on broken measurements.
U*, U_chain and D are block space paid to miners, not a burn. v0.9 unaffected.
"""
import hashlib
import importlib.util
import json
import os
import statistics
import subprocess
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
P_T1712_MS = Fr('209.77')
P_T1710_MS = Fr('232.88')
U_STAR, U_CHAIN, CLAIM, NMAX, STD, D = 1425, 1664, 239, 255, 23, 1_280_000
RHO_P = Fr(6, 5) * P_T1712_MS * 10**6 / B
COVER_FROZEN_NS = U_CHAIN * RHO_P
R922_MARGIN = Fr(21, 20)
T1826_COVER_NS = Fr('99533.6')
H_COUNT = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-SHA2-128s': 496}
SLH_ALIASES = ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']
PANELS = 7

fails, notes = [], []


def need(cond, msg):
    if not cond:
        fails.append(msg)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def f2(x, nd=3):
    return round(float(x), nd)


# ---------------------------------------------------------------- 1. F51 inside-bitcoind claim cover (unpinned)
core_live = None
rt = ROOT / 'implementation' / 'redteam' / 'sit_bip_0501_r919_f51_core_claim_derivation_reprice_audit.py'
if os.environ.get('SITOSHI_SKIP_CORE_REPLAY') != '1' and rt.exists():
    try:
        r = subprocess.run([sys.executable, str(rt)], capture_output=True, text=True, timeout=420, cwd=str(ROOT))
        s = r.stdout
        j, _ = json.JSONDecoder().raw_decode(s[s.index('{'):])
        if r.returncode == 0 and j.get('status') == 'PASS':
            cc = j.get('claim_cost_us', {})
            core_live = {k: Fr(str(cc[k])) * 1000 for k in ('cover', 'lb_one_tweak', 'est_child_plus_tweak') if k in cc}
            if 'cover' not in core_live:
                notes.append('F51 replay lacks claim_cost_us.cover')
                core_live = None
        else:
            notes.append('F51 replay status=%s rc=%d' % (j.get('status'), r.returncode))
    except Exception as ex:
        notes.append('F51 replay unavailable: %s' % type(ex).__name__)
else:
    notes.append('F51 replay skipped or missing')
if core_live is None:
    notes.append('claim cover falls back to Turn 1826 live figure 99.5336 us (not same-run)')
c_cover = core_live['cover'] if core_live else T1826_COVER_NS
same_run_cover = core_live is not None

# ---------------------------------------------------------------- 2. pin one core; Turn 1829 native panel unchanged
spec = importlib.util.spec_from_file_location('re1829', str(ROOT / 'implementation' / 'formal' / 'release_sr1h_shared_ckd_stock_density_z3.py'))
RE = importlib.util.module_from_spec(spec)
spec.loader.exec_module(RE)
import oqs  # noqa: E402  (already loaded by RE)

cpu = min(os.sched_getaffinity(0))
os.sched_setaffinity(0, {cpu})
with tempfile.TemporaryDirectory() as td:
    rows, prov = RE.run_panel(Path(td))
need(len(rows) == 8 and all(a > 0 and b > 0 for _, a, b in rows), 'Turn 1829 panel malformed')
re_data, re_min_wu = RE.certify(rows)
shared_per = [Fr(a, 1024) for _, a, _ in rows]          # 16 x 64 derivations per batch
ml_block = [Fr(b) for _, _, b in rows]                   # 1,024 native ML-DSA-44 verifications
c_chain_med = statistics.median(shared_per)
c_chain_max = max(shared_per)


# ---------------------------------------------------------------- 3. Falcon / SLH honest blocks on the same core
def time_scheme(mech, nkeys, reps):
    sig = oqs.Signature(mech)
    items = []
    for i in range(nkeys):
        pk = sig.generate_keypair()
        msg = hashlib.sha256(b'SR1-F53 honest block ' + mech.encode() + bytes([i])).digest()
        sg = sig.sign(msg)
        need(sig.verify(msg, sg, pk), mech + ' rejected a valid signature')
        need(not sig.verify(bytes([msg[0] ^ 1]) + msg[1:], sg, pk), mech + ' accepted a changed digest')
        items.append((msg, sg, pk))
    for m, sg, pk in items:
        sig.verify(m, sg, pk)
    per = []
    for _ in range(PANELS):
        t0 = time.thread_time_ns()
        for _r in range(reps):
            for m, sg, pk in items:
                sig.verify(m, sg, pk)
        per.append(Fr(time.thread_time_ns() - t0, reps * len(items)))
    return per


en = set(oqs.get_enabled_sig_mechanisms())
slh = next((a for a in SLH_ALIASES if a in en), None)
need(slh is not None, 'no SLH-DSA-SHA2-128s mechanism enabled')
need('Falcon-padded-512' in en, 'Falcon-padded-512 not enabled')
fal_per = time_scheme('Falcon-padded-512', 16, 8)
slh_per = time_scheme(slh, 3, 3) if slh else [Fr(0)]
ml_py_per = time_scheme('ML-DSA-44', 16, 8)

blocks_med = {'ML-DSA-44_native': statistics.median(ml_block),
              'Falcon-padded-512': H_COUNT['Falcon-padded-512'] * statistics.median(fal_per),
              'SLH-DSA-SHA2-128s (P_live)': H_COUNT['SLH-DSA-SHA2-128s'] * statistics.median(slh_per)}
blocks_fast = {'ML-DSA-44_native': min(ml_block),
               'Falcon-padded-512': H_COUNT['Falcon-padded-512'] * min(fal_per),
               'SLH-DSA-SHA2-128s (P_live)': H_COUNT['SLH-DSA-SHA2-128s'] * min(slh_per)}
need(all(v > 0 for v in blocks_med.values()), 'non-positive honest block time')
ml_py_block = H_COUNT['ML-DSA-44'] * statistics.median(ml_py_per)


# ---------------------------------------------------------------- 4/5. same-run requirements and Z3
def exceeds(u, uc, rho, c_claim, c_ch, nmax=NMAX):
    s = z3.Solver()
    e, n, leg = z3.Ints('e n leg')
    s.add(e >= 1, n >= e, n <= nmax * e, leg >= 0)
    s.add(D * e + (CLAIM + u) * n + uc * e + leg <= B)
    work = (q(D * rho) * z3.ToReal(e) + q(c_claim) * z3.ToReal(n) + q(c_ch) * z3.ToReal(e) + q(rho) * z3.ToReal(leg))
    s.add(work > q(B * rho))
    res = s.check()
    out = {'result': str(res)}
    if res == z3.sat:
        m = s.model()
        out['witness'] = {'envelopes': m[e].as_long(), 'claims': m[n].as_long(), 'filler_wu': m[leg].as_long()}
    return out


def panel(blocks, c_ch, label):
    hname = max(blocks, key=lambda k: blocks[k])
    hstar = blocks[hname]
    rho = Fr(6, 5) * hstar / B
    u_claim_req = max(0, ceil_fr(c_cover / rho) - CLAIM)
    u_chain_req = ceil_fr(c_ch / rho)
    out = {'label': label, 'hstar_anchor': hname, 'hstar_ms': f2(hstar / 10**6, 4),
           'hstar_over_P_T1712': f2(hstar / (P_T1712_MS * 10**6), 4),
           'rho_ns_per_wu': f2(rho, 4),
           'frozen_cover_us_this_run': f2(U_CHAIN * rho / 1000),
           'claim_cover_us': f2(c_cover / 1000), 'chain_step_us': f2(c_ch / 1000),
           'U_star_required': u_claim_req, 'U_chain_required': u_chain_req,
           'claim_headroom': f2((CLAIM + U_STAR) * rho / c_cover, 4),
           'chain_headroom': f2(U_CHAIN * rho / c_ch, 4),
           'z3_frozen_exceeds_1p2Hstar': exceeds(U_STAR, U_CHAIN, rho, c_cover, c_ch),
           'z3_frozen_std23_exceeds_1p2Hstar': exceeds(U_STAR, U_CHAIN, rho, c_cover, c_ch, STD),
           'z3_required_exceeds_1p2Hstar': exceeds(u_claim_req, u_chain_req, rho, c_cover, c_ch)}
    if u_claim_req >= 1:
        out['z3_required_minus_1_claim'] = exceeds(u_claim_req - 1, u_chain_req, rho, c_cover, c_ch)
    out['frozen_holds'] = (out['z3_frozen_exceeds_1p2Hstar']['result'] == 'unsat'
                           and out['z3_frozen_std23_exceeds_1p2Hstar']['result'] == 'unsat')
    need(out['z3_required_exceeds_1p2Hstar']['result'] == 'unsat', label + ': required integers not unsat')
    if 'z3_required_minus_1_claim' in out:
        need(out['z3_required_minus_1_claim']['result'] == 'sat', label + ': required U* not tight')
    return out


med = panel(blocks_med, c_chain_med, 'median panels, median chain step')
fast = panel(blocks_fast, c_chain_max, 'fastest honest panels, slowest chain step (stress)')
c_bind = max(c_cover, c_chain_max)
hstar_min_ms = c_bind * B / (Fr(6, 5) * U_CHAIN) / 10**6

# Turn 1829 cross-check: its 5,782-style figure anchors on the native ML block, not H*
re_explained = {'turn1829_style_min_wu_this_run': re_min_wu,
                'native_ml_block_ms': f2(blocks_med['ML-DSA-44_native'] / 10**6, 4),
                'python_ml_block_ms': f2(ml_py_block / 10**6, 4),
                'hstar_over_native_ml': f2(Fr(10**6 * med['hstar_ms']).limit_denominator(10**6) / blocks_med['ML-DSA-44_native'], 3),
                'note': 'W1-a anchors 1.2x on H* = max over honest blocks; the native ML block alone is a stricter, non-normative panel.'}

if med['frozen_holds'] and fast['frozen_holds']:
    verdict = ('F52a/F52b CLOSED on this host: R9.22 frozen U*=1,425 / U_chain=1,664 keep every block <= 1.2x the same-run H* '
               '(median and stress). F53 demand (non-blocking): restate R9.22-c qualification as a same-run ratio c_h/H*_h <= 1664*1.2/4,000,000, not microseconds against 209.77 ms.')
    f53_blocking = False
elif med['frozen_holds']:
    verdict = ('F53 OPEN (margin): frozen integers hold at median timings but fail on the fastest honest panels; '
               'stress requires U*=%d, U_chain=%d.' % (fast['U_star_required'], fast['U_chain_required']))
    f53_blocking = True
else:
    verdict = ('F53 CONFIRMED: against the same-run H* (%.2f ms) the frozen integers under-cover; required U*=%d, U_chain=%d.'
               % (med['hstar_ms'], med['U_star_required'], med['U_chain_required']))
    f53_blocking = True
if not same_run_cover:
    f53_blocking = True
    verdict += ' Claim cover was not re-measured in this run, so the result is not a same-run certificate.'

blockers = (['SR1-F53: frozen surcharges vs same-run H* (see verdict)'] if f53_blocking else []) + [
    'R9.22-c consumer-host shards (T-120 / T-0501-F51) must land before activation, as same-run ratios',
    'D = 1,280,000 still priced from historical t_env (78.605 ms) against historical P; G4 full receiver must be re-timed with H* in one run',
    'SR1-F36 independent end-to-end verifier']

status = 'PASS' if not fails else 'FAIL'
out = {
    'audit': 'SR1-F53 same-run reference anchor for SIT-BIP-0501 R9.22 frozen surcharges',
    'frozen': {'U_star': U_STAR, 'U_chain': U_CHAIN, 'cover_at_P_T1712_us': f2(COVER_FROZEN_NS / 1000), 'margin': '21/20'},
    'p_drift': {'T1710_ms': float(P_T1710_MS), 'T1712_ms': float(P_T1712_MS), 'ratio': f2(P_T1710_MS / P_T1712_MS, 4),
                'exceeds_r922_margin': P_T1710_MS / P_T1712_MS > R922_MARGIN},
    'pinned_cpu': cpu,
    'claim_cover_source': 'F51 live replay (inside bitcoind)' if same_run_cover else 'Turn 1826 fallback',
    'core_live_us': ({k: f2(v / 1000) for k, v in core_live.items()} if core_live else None),
    'chain_step_us': {'median': f2(c_chain_med / 1000), 'max': f2(c_chain_max / 1000)},
    'honest_blocks_ms_median': {k: f2(v / 10**6, 4) for k, v in blocks_med.items()},
    'honest_blocks_ms_fastest': {k: f2(v / 10**6, 4) for k, v in blocks_fast.items()},
    'slh_mechanism': slh,
    'panels': {'median': med, 'stress': fast},
    'frozen_holds_while_hstar_ms_at_least': f2(hstar_min_ms, 3),
    'turn1829_cross_check': re_explained,
    'turn1829_provenance': prov,
    'verdict': verdict,
    'f53_blocking': f53_blocking,
    'remaining_release_blockers': blockers,
    'counter_fix': 'R9.22-c: qualify each host by r_h = max(c_cover,h, c_chain,h) / H*_h measured in one pinned run; require r_h <= 1664 * 1.2 / 4,000,000 = 4.992e-4. Integers stay frozen; only evidence format changes (0 consensus bytes).',
    'scope': 'One server core. Falcon/SLH via liboqs Python binding (call overhead inflates H*, favouring R9.22); ML block native. Envelope charged exactly D at its allowance (attacker-favourable). Claim cover from bitcoind deriveaddresses differencing. No consumer CPUs. Surcharges are block space paid to miners, not a burn. v0.9 unaffected.',
    'notes': notes,
    'fails': fails,
    'status': status,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
print('%s: F53 H*_live %.2f ms (%s) = %.4fx P_T1712 | claim cover %.2f us, chain %.2f us | frozen holds median=%s stress=%s | req U*=%d U_chain=%d | holds while H* >= %.2f ms | blocking=%s' % (
    status, med['hstar_ms'], med['hstar_anchor'], med['hstar_over_P_T1712'], float(c_cover) / 1000, float(c_chain_med) / 1000,
    med['frozen_holds'], fast['frozen_holds'], med['U_star_required'], med['U_chain_required'], float(hstar_min_ms), f53_blocking))
sys.exit(0 if status == 'PASS' else 1)

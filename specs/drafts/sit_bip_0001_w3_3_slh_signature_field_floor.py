#!/usr/bin/env python3
'''SIT-BIP-0001 W3.3: SLH-DSA per-check floor = its own signature field; adopt Red-Team W3.1-d.

This answers Red-Team W31-F1 (Turn 1880) and W31-F2 (Turn 1885). It changes 1 consensus constant and 0 wire bytes.

Correction to the Turn 1889 draft: SIT-BIP-0002 R3 forbids every opcode except
OP_CHECKPQSIGVERIFY from reading an item over 520 B. That opcode pops its signature. A script
therefore cannot run two checks on one SLH-DSA signature (Part B checks this exhaustively).
The 6,721 WU floor can still bind through cross-subsidy within one input. R6.8 charges
max(W_i, sum C_a). SLH-DSA's witness bytes (7,859 WU per check) exceed its floor, while
key-referenced Falcon/ML-DSA checks have floors above their bytes (1,446 vs 669; 3,256 vs 2,423).
With 1 SLH-DSA check and 2 Falcon checks, sum C exceeds W_i. The SLH-DSA check then pays 6,721 WU
and the 0.0085% headroom applies again (Part C).

Rule text:
  W3.3-a  C_SLH := max(ceil(5*4,000,000/(6*496)), 7,856 + CompactSize(7,856)) = max(6,721, 7,859) = 7,859 WU.
          C_ML = 3,256 and C_FA = 1,446 are unchanged (their signature fields are 2,423 and 669 WU).
  W3.3-b  Honest impact: no change for any input without an ML-DSA or Falcon check, since R3 already
          gives W_i >= 7,859 per SLH check, and no change for ML-DSA/Falcon-only inputs. Mixed inputs pay
          max(0, sum C_new - max(W_i, sum C_old)) more, which is at most 1,138 WU per SLH check (Z3).
  W3.3-c  The W3-d metric for SLH-DSA is rho(C)*L with rho(7,859) = 4,000,000/(1.2*496*7,859) = 0.855125.
  W3.3-d  Red-Team's W3.1-d is adopted unchanged for the H*-setter: a host passes iff the nested-bootstrap 95%
          upper bound of rho*L is <= 1 over >= 8 independent replays of >= 20 order-balanced rounds, across
          the batched mix and the k=1 and k=16 interleaved layouts. It replaces W3.2-c for the H*-setter.
  W3.3-e  Freeze: W1, W2, W3, W3.1, W3.2 and W3.3 make 6 turns, the directive-9 maximum. Later changes go to v0.11.

Part D reruns Red-Team's unmodified W31-F2 audit with RT_W31F2_REPLAYS=8 and evaluates W3.1-d at 7,859 WU.
Run: python3 specs/drafts/sit_bip_0001_w3_3_slh_signature_field_floor.py
'''
import ast
import hashlib
import itertools
import json
import math
import os
import re
import subprocess
import sys
import time
import warnings
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
W31_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0001_w3_1_same_run_native_panel.py'
F2_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0001_w31_f2_interleaved_slh_schnorr_layout_audit.py'
WU = 4_000_000
R = Fr(6, 5)
ML, FA, SLH = 'ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-128s'
ALGS = [ML, FA, SLH]
C_OLD = {ML: 3256, FA: 1446, SLH: 6721}
REF = {ML: 1024, FA: 2306, SLH: 496}
SIG_EXPECT = {ML: 2420, FA: 666, SLH: 7856}
WANT = {ML: ['MLDSA44'], FA: ['FALCONPADDED512'], SLH: ['SLHDSAPURESHA2128S', 'SLHDSASHA2128S', 'SPHINCSSHA2128SSIMPLE']}
fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xffff else 5)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def q(f):
    f = Fr(f)
    return z3.Q(f.numerator, f.denominator)


# ---- Part 0: constants agree with W3.1 ----
w31_consts = {}
for line in W31_PATH.read_text().splitlines():
    for nm in ('CHARGE', 'REF'):
        if line.startswith(nm + ' = '):
            w31_consts[nm] = ast.literal_eval(line.split('=', 1)[1].strip())
need(w31_consts.get('CHARGE') == C_OLD, 'W3.1 CHARGE drifted: %s' % w31_consts.get('CHARGE'))
need(w31_consts.get('REF') == REF, 'W3.1 REF drifted: %s' % w31_consts.get('REF'))
for a in ALGS:
    need(math.ceil(Fr(5 * WU, 6 * REF[a])) == C_OLD[a], 'ceiling formula does not reproduce C_%s' % a)

# ---- Part A: stock liboqs signature lengths (sign + verify once each) ----
warnings.filterwarnings('ignore')
import oqs  # noqa: E402


def norm(s):
    return re.sub(r'[^A-Z0-9]', '', s.upper())


mechs = oqs.get_enabled_sig_mechanisms()
sig_len, mech_used = {}, {}
for a in ALGS:
    m = next((x for x in mechs if norm(x) in WANT[a]), None)
    need(m is not None, 'liboqs lacks %s' % a)
    if m is None:
        continue
    mech_used[a] = m
    s = oqs.Signature(m)
    pk = s.generate_keypair()
    msg = hashlib.sha256(b'SIT-BIP-0001 W3.3 ' + a.encode()).digest()
    sig = s.sign(msg)
    L = s.details['length_signature']
    need(len(sig) == L == SIG_EXPECT[a], '%s signature length %d/%d != %d' % (a, len(sig), L, SIG_EXPECT[a]))
    v = oqs.Signature(m)
    need(v.verify(msg, sig, pk), '%s stock verify failed' % a)
    need(not v.verify(msg[:-1] + bytes([msg[-1] ^ 1]), sig, pk), '%s changed-message control verified' % a)
    sig_len[a] = len(sig)
for a in ALGS:
    sig_len.setdefault(a, SIG_EXPECT[a])

FIELD = {a: sig_len[a] + cs(sig_len[a]) for a in ALGS}
C_NEW = {a: max(C_OLD[a], FIELD[a]) for a in ALGS}
need(FIELD == {ML: 2423, FA: 669, SLH: 7859}, 'signature field weights unexpected: %s' % FIELD)
need(C_NEW == {ML: 3256, FA: 1446, SLH: 7859}, 'W3.3-a constants unexpected: %s' % C_NEW)
kappa_old = {a: Fr(WU) / (R * REF[a] * C_OLD[a]) for a in ALGS}
kappa_new = {a: Fr(WU) / (R * REF[a] * C_NEW[a]) for a in ALGS}
need(abs(float(kappa_old[SLH]) - 0.9999152) < 1e-6, 'rho_slh(6721) drifted from W31-F1')
need(abs(float(kappa_new[SLH]) - 0.855125) < 1e-6, 'rho_slh(7859) unexpected')
L_crit_new = 1 / kappa_new[SLH]

# ---- Part B: bounded model check of SIT-BIP-0002 R3 (no-copy) ----
OPS = ['PA', 'PC', 'DUP', '2DUP', 'OVER', 'SWAP', 'ROT', 'DROP', 'TOALT', 'FROMALT', 'CHECK']
MAXSTACK = 8


def big(it):
    return it[0] == 'sig'


def step(st, alt, op, r3):
    st, alt = list(st), list(alt)

    def rd(*idx):
        if any(len(st) < i for i in idx):
            return False
        return not (r3 and any(big(st[-i]) for i in idx))
    if op == 'PA':
        st.append(('alg',))
    elif op == 'PC':
        st.append(('com',))
    elif op == 'DUP':
        if not rd(1):
            return None
        st.append(st[-1])
    elif op == '2DUP':
        if not rd(1, 2):
            return None
        st += [st[-2], st[-1]]
    elif op == 'OVER':
        if not rd(2):
            return None
        st.append(st[-2])
    elif op == 'SWAP':
        if not rd(1, 2):
            return None
        st[-1], st[-2] = st[-2], st[-1]
    elif op == 'ROT':
        if not rd(1, 2, 3):
            return None
        st.append(st.pop(-3))
    elif op == 'DROP':
        if not rd(1):
            return None
        st.pop()
    elif op == 'TOALT':
        if not rd(1):
            return None
        alt.append(st.pop())
    elif op == 'FROMALT':
        if not alt or (r3 and big(alt[-1])):
            return None
        st.append(alt.pop())
    elif op == 'CHECK':
        if len(st) < 4:
            return None
        a_, c_, k_, s_ = st[-1], st[-2], st[-3], st[-4]
        if not (a_ == ('alg',) and c_ == ('com',) and k_ == ('pk',) and big(s_)):
            return None
        del st[-4:]
        return tuple(st), tuple(alt), s_[1]
    if len(st) + len(alt) > MAXSTACK:
        return None
    return tuple(st), tuple(alt), None


def explore(n_sig, depth, r3):
    best, nodes, seen = 0, 0, {}
    init = [('sig', i) for i in range(n_sig)] + [('pk',)]
    for perm in set(itertools.permutations(init)):
        work = [(tuple(perm), (), tuple([0] * n_sig), depth)]
        while work:
            st, alt, uses, d = work.pop()
            nodes += 1
            best = max(best, max(uses))
            if d == 0:
                continue
            key = (st, alt, uses)
            if seen.get(key, -1) >= d:
                continue
            seen[key] = d
            for op in OPS:
                r = step(st, alt, op, r3)
                if r is None:
                    continue
                st2, alt2, used = r
                u = list(uses)
                if used is not None:
                    u[used] += 1
                work.append((st2, alt2, tuple(u), d - 1))
    return best, nodes


DEPTH = 7
mc = {}
for n_sig in (1, 2):
    b_on, n_on = explore(n_sig, DEPTH, True)
    b_off, n_off = explore(n_sig, DEPTH, False)
    mc['sigs_%d' % n_sig] = {'max_checks_per_sig_R3': b_on, 'states_R3': n_on,
                             'max_checks_per_sig_noR3_control': b_off, 'states_control': n_off}
    need(b_on == 1, 'R3 model: some script ran %d checks on one oversized signature' % b_on)
    need(b_off >= 2, 'control without R3 failed to find signature reuse (checker not discriminating)')

# ---- Part C: witness model, cross-subsidy exploit and honest impact ----


def input_weight(s, f, m, f_ref=True, m_ref=True):
    items = [7856] * s + [32] * s + [666] * f + ([] if f_ref else [897] * f) + [2420] * m + ([] if m_ref else [1312] * m)
    script = 35 * (s + f + m)
    control = 33
    wit = cs(len(items) + 2) + sum(cs(x) + x for x in items) + cs(script) + script + cs(control) + control
    return 164 + wit


def charged(s, f, m, C, **kw):
    W = input_weight(s, f, m, **kw)
    return max(W, s * C[SLH] + f * C[FA] + m * C[ML]), W


need(input_weight(0, 0, 1) == 2658, 'witness model does not reproduce Turn 58 ML-DSA reference input (2,658 WU)')
need(charged(0, 0, 1, C_OLD)[0] == 3256, 'witness model does not reproduce Turn 58 charge (3,256 WU)')

attr = {'old': [], 'new': []}
for s in range(1, 5):
    for f in range(0, 13):
        for m in range(0, 7):
            for tag, C in (('old', C_OLD), ('new', C_NEW)):
                ch, W = charged(s, f, m, C)
                attr[tag].append((Fr(ch - f * C[FA] - m * C[ML], s), s, f, m, W, ch))
min_old = min(attr['old'])
min_new = min(attr['new'])
need(min_old[0] == 6721, 'old rule: min SLH-attributable charge %s != 6721 (cross-subsidy not reproduced)' % min_old[0])
need(min_new[0] >= 7859, 'new rule: SLH-attributable charge %s < 7859' % min_new[0])
ex_ch_old, ex_W = charged(1, 2, 0, C_OLD)
ex_ch_new, _ = charged(1, 2, 0, C_NEW)
need((ex_W, ex_ch_old, ex_ch_new) == (9535, 9613, 10751), 'exploit input numbers changed: %s' % ((ex_W, ex_ch_old, ex_ch_new),))
work_unit = Fr(1, REF[SLH]) + Fr(2, REF[FA])
blk_old = {'inputs': WU // ex_ch_old, 'ratio_at_L1': float((WU // ex_ch_old) * work_unit / R)}
blk_new = {'inputs': WU // ex_ch_new, 'ratio_at_L1': float((WU // ex_ch_new) * work_unit / R)}

CASES = [('SLH single', 1, 0, 0, {}), ('SLH 2-of-2', 2, 0, 0, {}), ('SLH + Falcon (key ref)', 1, 1, 0, {}),
         ('SLH + ML-DSA (key ref)', 1, 0, 1, {}), ('SLH + ML-DSA (key disclosed)', 1, 0, 1, {'m_ref': False}),
         ('SLH + Falcon (key disclosed)', 1, 1, 0, {'f_ref': False}), ('ML-DSA ref only', 0, 0, 1, {}),
         ('Falcon ref only', 0, 1, 0, {}), ('ML-DSA 2 refs', 0, 0, 2, {})]
honest = []
for nm, s, f, m, kw in CASES:
    co, W = charged(s, f, m, C_OLD, **kw)
    cn, _ = charged(s, f, m, C_NEW, **kw)
    honest.append({'case': nm, 'W': W, 'charged_old': co, 'charged_new': cn, 'delta_WU': cn - co})
    need(cn >= co, 'charge decreased for %s' % nm)
    if f == 0 and m == 0:
        need(cn == co, 'SLH-only input %s changed charge' % nm)
    if s == 0:
        need(cn == co, 'non-SLH input %s changed charge' % nm)
    need(cn - co <= 1138 * s, 'delta above 1,138 WU per SLH check for %s' % nm)

# ---- Z3: charge algebra under R3 ----
s_, f_, m_, W_ = z3.Ints('s f m W')
base = [s_ >= 0, f_ >= 0, m_ >= 0, W_ >= FIELD[SLH] * s_ + FIELD[FA] * f_ + FIELD[ML] * m_]
Co = C_OLD[SLH] * s_ + C_OLD[FA] * f_ + C_OLD[ML] * m_
Cn = C_NEW[SLH] * s_ + C_NEW[FA] * f_ + C_NEW[ML] * m_


def mx(a, b):
    return z3.If(a >= b, a, b)


D = mx(W_, Cn) - mx(W_, Co)


def chk(*extra):
    so = z3.Solver()
    so.set('timeout', 60000)
    so.add(*base)
    so.add(*extra)
    return str(so.check())


Z = {
    'delta_outside_0_to_1138s': chk(z3.Or(D < 0, D > 1138 * s_)),
    'slh_only_input_changes': chk(f_ == 0, m_ == 0, D != 0),
    'non_slh_input_changes': chk(s_ == 0, D != 0),
    'some_hybrid_pays_more': chk(s_ >= 1, D > 0),
    'new_slh_attributable_below_7859': chk(mx(W_, Cn) - C_NEW[FA] * f_ - C_NEW[ML] * m_ < C_NEW[SLH] * s_),
    'old_exploit_slh_pays_6721': chk(s_ == 1, f_ == 2, m_ == 0, W_ == ex_W, mx(W_, Co) - C_OLD[FA] * f_ - C_OLD[ML] * m_ == 6721),
}
Z_EXPECT = {'delta_outside_0_to_1138s': 'unsat', 'slh_only_input_changes': 'unsat', 'non_slh_input_changes': 'unsat',
            'some_hybrid_pays_more': 'sat', 'new_slh_attributable_below_7859': 'unsat', 'old_exploit_slh_pays_6721': 'sat'}
for k, v in Z_EXPECT.items():
    need(Z[k] == v, 'Z3 %s = %s, expected %s' % (k, Z[k], v))

# ---- Part D: Red-Team W31-F2 rerun with >= 8 replays; W3.1-d evaluated at 7,859 WU ----
env = dict(os.environ)
env['RT_W31F2_REPLAYS'] = str(max(8, int(env.get('RT_W31F2_REPLAYS', '8'))))
p = subprocess.run([sys.executable, str(F2_PATH)], capture_output=True, text=True, env=env, timeout=3600, cwd=str(ROOT))
out = p.stdout
rep, off, dec = None, 0, json.JSONDecoder()
for ln in out.splitlines(True):
    if ln.startswith('{'):
        try:
            obj, _ = dec.raw_decode(out[off:])
            if isinstance(obj, dict) and 'gate' in obj and 'replays_K' in obj:
                rep = obj
                break
        except ValueError:
            pass
    off += len(ln)
f2_line = next((x for x in out.splitlines() if x.startswith('PASS: W31-F2') or x.startswith('FAIL: W31-F2')), None)
if rep is None:
    raise SystemExit('W31-F2 report not found; rc=%s; stdout head=%r tail=%r; stderr tail=%r' % (p.returncode, out[:600], out[-600:], p.stderr[-600:]))
need(p.returncode == 0, 'W31-F2 exited %s' % p.returncode)
need(rep.get('status') == 'PASS', 'W31-F2 integrity failures: %s' % rep.get('fails'))
need(rep.get('replays_K', 0) >= 8, 'W3.1-d needs >= 8 replays, got %s' % rep.get('replays_K'))
need(rep.get('rounds_per_replay', 0) >= 20, 'W3.1-d needs >= 20 rounds, got %s' % rep.get('rounds_per_replay'))
need(abs(rep.get('rho_slh', 0) - float(kappa_old[SLH])) < 1e-9, 'W31-F2 rho differs from W3.3 old rho')
LAYOUTS = ['L_mix_batched', 'L_interleave_k1', 'L_interleave_k16']
gate = {}
for k in LAYOUTS:
    g = rep['gate'].get(k)
    need(g is not None, 'W31-F2 gate missing layout %s' % k)
    if g is None:
        continue
    U = Fr(g['L_hi95'])
    c_need = math.ceil(Fr(WU) * U / (R * REF[SLH]))
    gate[k] = {'L_point': g['L_point'], 'L_hi95': g['L_hi95'], 'U_metric_at_6721': float(kappa_old[SLH] * U),
               'U_metric_at_7859': float(kappa_new[SLH] * U), 'C_needed_WU': c_need,
               'passes_W31d_at_6721': bool(c_need <= C_OLD[SLH]), 'passes_W31d_at_7859': bool(c_need <= C_NEW[SLH])}
worst = max(gate, key=lambda k: gate[k]['L_hi95'])
Uw = Fr(gate[worst]['L_hi95'])
zs = z3.Solver()
zs.add(q(Fr(WU) * Uw) > q(R * REF[SLH]) * C_NEW[SLH])
z_gate_7859 = str(zs.check())
zs2 = z3.Solver()
zs2.add(q(Fr(WU) * Uw) > q(R * REF[SLH]) * C_OLD[SLH])
z_gate_6721 = str(zs2.check())
host_pass = bool(all(v['passes_W31d_at_7859'] for v in gate.values()) and len(gate) == 3)
need(z_gate_7859 == ('unsat' if host_pass else 'sat'), 'Z3 gate check disagrees with exact arithmetic')
need(host_pass, 'W3.1-d at 7,859 WU FAILS on this host: worst %s U_metric %.6f' % (worst, gate[worst]['U_metric_at_7859']))

report = {
    'draft': 'SIT-BIP-0001 W3.3: SLH-DSA signature-field floor + W3.1-d adoption; 1 consensus constant, 0 wire bytes',
    'pins': {'w33_sha256': sha(__file__), 'w31_sha256': sha(W31_PATH), 'f2_sha256': sha(F2_PATH),
             'liboqs_mechanisms': mech_used, 'z3': z3.get_version_string()},
    'constants': {'C_old': C_OLD, 'C_new': C_NEW, 'signature_field_WU': FIELD, 'REF': REF},
    'kappa_old': {a: float(v) for a, v in kappa_old.items()}, 'kappa_new': {a: float(v) for a, v in kappa_new.items()},
    'slh_L_crit_new': float(L_crit_new),
    'slh_max_checks_per_block': {'at_6721': WU // C_OLD[SLH], 'at_7859': WU // C_NEW[SLH]},
    'r3_model_check': {'depth': DEPTH, 'opcodes': OPS, 'max_stack': MAXSTACK, 'results': mc},
    'cross_subsidy': {'min_slh_attributable_old': {'WU': str(min_old[0]), 's_f_m': min_old[1:4], 'W': min_old[4], 'charged': min_old[5]},
                      'min_slh_attributable_new': {'WU': str(min_new[0]), 's_f_m': min_new[1:4], 'W': min_new[4], 'charged': min_new[5]},
                      'exploit_input_1slh_2falcon': {'W': ex_W, 'charged_old': ex_ch_old, 'charged_new': ex_ch_new},
                      'exploit_block_old': blk_old, 'exploit_block_new': blk_new},
    'honest_impact': honest,
    'z3_charge_algebra': Z,
    'w31d_gate': {'replays_K': rep.get('replays_K'), 'rounds_per_replay': rep.get('rounds_per_replay'),
                  'bootstrap_B': rep.get('bootstrap_B'), 'Hstar_ms_median': rep.get('Hstar_ms_median'),
                  'layouts': gate, 'worst_layout': worst, 'z3_fail_at_7859': z_gate_7859, 'z3_fail_at_6721': z_gate_6721,
                  'host_passes_at_7859': host_pass, 'f2_summary_line': f2_line, 'f2_verdict': rep.get('verdict')},
    'scope': 'Charge algebra and the R3 model check are host-independent. The witness model matches Turn 58 (2,658 WU) and assumes key references cost 0 witness bytes and the leaf sits at depth 0. Timing comes from one pinned server core via the unmodified W31-F2 audit. No ARM64 or consumer hosts are tested; T-W31F1 covers those. ML-DSA and Falcon gates are unchanged and remain as W3.2 measured them. FE-1 and SR-1H are not in v0.9.',
    'notes': notes, 'fails': fails,
    'status': 'PASS' if not fails else 'FAIL',
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(report, indent=1, default=str))
print('%s: W3.3 | C_SLH %d->%d | kappa_SLH %.6f->%.6f Lcrit %.5f | R3 maxuse %d (ctrl %d) | xsub old %s new %s | blk old %.5f new %.5f | W31d K=%s worst %s U %.5f metric@7859 %.5f @6721 %.5f | host %s | %.1f s' % (
    report['status'], C_OLD[SLH], C_NEW[SLH], float(kappa_old[SLH]), float(kappa_new[SLH]), float(L_crit_new),
    mc['sigs_1']['max_checks_per_sig_R3'], mc['sigs_1']['max_checks_per_sig_noR3_control'], min_old[0], min_new[0],
    blk_old['ratio_at_L1'], blk_new['ratio_at_L1'], rep.get('replays_K'), worst, gate[worst]['L_hi95'],
    gate[worst]['U_metric_at_7859'], gate[worst]['U_metric_at_6721'], 'PASS' if host_pass else 'FAIL', report['runtime_s']))
sys.exit(0 if not fails else 1)

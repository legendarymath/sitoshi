#!/usr/bin/env python3
"""SIT-BIP-0002 R6.6-F2: direct FE-1 (tapleaf 0xc4) timing panels, decided by F1's own code.

F1 (T2531) froze how a measured FE-1 panel replaces the assumed 1641/1471 carry.
F2 produces those panels and changes no F1 rule.

  F2.1  Each panel: 64 fresh Falcon-padded-512 keys, one distinct prepared digest
        and one signature per key (D1). FE arm = native FE-1 check (V1-V5 of
        SIT-BIP-0304: canonical s2, canonical s1 operand, norm, hash-to-point,
        slot division with tail, SHA256(0xe1||pack14(E)) commitment). Falcon arm =
        SHA256(pk) commitment check plus stock liboqs verify. Same records, same
        12 rounds, arm order alternated each round, thread CPU ns.
  F2.2  The sit-fe1-panel/1 records go to validate()/decide() lifted verbatim from
        the pinned F1 source via ast; F2 does not restate the rule.
  F2.3  Grind guard (raise-only): 16 keys x 8 re-signatures of one digest; keep the
        slowest per key in each arm, time the kept sets paired, r_g = median ratio.
        FE_final = max(F1 decision, ceil(FA * r_g)).
  F2.4  Z3: no mix of Falcon and FE-1 checks within 4,000,000 WU exceeds the
        Falcon-equivalent work at FE_final; a row of ceil(FA*r)-1 must be sat.

--panel-only skips the F1 rerun and pins FA=1628, FE=1817 (for external Linux hosts).
Scope: one host, hot records, prepared digests. Physical arm64/apple_m/riscv64 remain open.
"""
import argparse
import ast
import ctypes as ct
import hashlib
import importlib.util
import json
import math
import os
import platform
import re
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
import oqs
import z3

T0 = time.time()
HERE = Path(__file__).resolve()
ROOT = HERE.parents[2]
F1 = ROOT / 'specs/drafts/sit_bip_0002_r6_6_f1_fe1_panel_intake.py'
T69 = ROOT / 'implementation/consensus/falcon_eval_commitment_cost.py'
F1_SHA = 'ecb4f2dff3c682d2494144657c073870cb0247d1d2ad01be6634c9602a1d9c58'
SCHEME = 'Falcon-padded-512'
Q, N = 12289, 512
KEYS, ROUNDS, REPS, MAX_PANELS = 64, 12, 8, 5
G_KEYS, G_SIGS, G_REPS = 16, 8, 32
FA_PIN, FE_PIN = 1628, 1817
BLOCK_WU = 4_000_000

checks, failures = {}, []


def check(name, cond):
    checks[name] = bool(cond)
    if not cond:
        failures.append(name)


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


ap = argparse.ArgumentParser()
ap.add_argument('--panel-only', action='store_true')
args = ap.parse_args()

# ------------------------------------------------------------- F1 rows + rule
f1_line = None
if args.panel_only:
    FA, FE_S1 = FA_PIN, FE_PIN
else:
    p = subprocess.run([sys.executable, str(F1)], cwd=str(ROOT), capture_output=True, text=True, timeout=600)
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS:')]
    f1_line = lines[-1] if lines else None
    m = re.search(r'FA=(\d+) FE=(\d+)', f1_line or '')
    check('f1_rerun_pass', p.returncode == 0 and m is not None and 'F1_FE1_PANEL_INTAKE_FROZEN' in (f1_line or ''))
    if m is None:
        print(json.dumps({'checks': checks, 'f1_tail': (p.stdout + p.stderr)[-2000:]}, indent=1))
        print('FAIL: SIT-BIP-0002 R6.6-F2 | F1 did not rerun')
        sys.exit(1)
    FA, FE_S1 = int(m.group(1)), int(m.group(2))
    check('f1_rows_pinned', (FA, FE_S1) == (FA_PIN, FE_PIN))

f1_src = F1.read_bytes()
check('f1_source_pinned', hashlib.sha256(f1_src).hexdigest() == F1_SHA)
WANT_FN = {'validate', 'median_ratio', 'decide'}
WANT_CONST = {'FE_NUM', 'FE_DEN', 'MIN_KEYS', 'MIN_ROUNDS', 'MIN_PANELS', 'MIN_PANELS_SPREAD',
              'SPREAD_LIMIT', 'BLOCK_WU', 'HEX64'}
body = []
for node in ast.parse(f1_src.decode()).body:
    if isinstance(node, ast.FunctionDef) and node.name in WANT_FN:
        body.append(node)
    elif isinstance(node, ast.Assign):
        names = {x.id for t in node.targets for x in ast.walk(t) if isinstance(x, ast.Name)}
        if names and names <= WANT_CONST:
            body.append(node)
F1NS = {'re': re, 'Fraction': Fraction, 'math': math, 'FA': FA, 'FE_S1': FE_S1}
exec(compile(ast.Module(body=body, type_ignores=[]), str(F1), 'exec'), F1NS)
check('f1_rule_code_lifted', WANT_FN <= set(F1NS) and F1NS.get('MIN_KEYS') == KEYS
      and F1NS.get('MIN_ROUNDS') == ROUNDS)
validate, decide, median_ratio = F1NS['validate'], F1NS['decide'], F1NS['median_ratio']
R_HOLD = Fraction(FE_S1, FA)

# ------------------------------------------------------------- FE-1 native verifier (T1069)
spec = importlib.util.spec_from_file_location('t69_fe1', T69)
t69 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t69)

core = None
if hasattr(os, 'sched_setaffinity'):
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})

roots = np.array(t69.ROOTS, dtype=np.int64)
V = np.empty((N, N), dtype=np.int64)
col = np.ones(N, dtype=np.int64)
for k in range(N):
    V[:, k] = col
    col = col * roots % Q


def fast_fixture(pk, msg, sig):
    require(len(pk) == 897 and pk[0] == 9 and len(msg) == 32, 'key/digest format')
    packed = int.from_bytes(pk[1:], 'big')
    h = np.array([(packed >> (14 * (N - 1 - j))) & 16383 for j in range(N)], dtype=np.int64)
    require(int(h.max()) < Q, 'key range')
    s2 = np.array(t69.decode_signature(sig), dtype=np.int64)
    prod = np.convolve(h, s2)
    s2h = prod[:N].copy()
    s2h[:N - 1] -= prod[N:]
    c = np.array(t69.hash_point(sig[1:41], msg), dtype=np.int64)
    s1 = ((c - s2h + Q // 2) % Q) - Q // 2
    require(int((s1 * s1).sum() + (s2 * s2).sum()) <= 34034726, 'Falcon norm')
    ev = (V @ h) % Q
    zs = (V @ (s2 % Q)) % Q
    missing = [j for j in range(N) if int(zs[j]) == 0]
    tail = b''.join(int(ev[j]).to_bytes(2, 'big') for j in missing)
    op = bytes([0xd1]) + t69.encode_short([int(x) for x in s1]) + tail
    return {'msg': msg.hex(), 'sig': sig.hex(), 'pk': pk.hex(), 'op': op.hex(),
            'coeff': hashlib.sha256(pk).hexdigest(),
            'eval': hashlib.sha256(bytes([0xe1]) + t69.pack14([int(x) for x in ev])).hexdigest(),
            'zero_slots': missing}


def cpu_model():
    try:
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            k, _, v = line.partition(':')
            if k.strip().lower() in ('model name', 'cpu model', 'uarch', 'isa') and v.strip():
                return v.strip()
    except OSError:
        pass
    return platform.processor() or ('unknown-' + platform.machine())


oqslib, oqspath = t69.already_loaded_oqs()
liboqs_sha = hashlib.sha256(Path(oqspath).read_bytes()).hexdigest()
fe_impl_sha = hashlib.sha256(t69.C.encode()).hexdigest()
stock = ct.cast(oqslib.OQS_SIG_verify, ct.c_void_p)
alg = oqslib.OQS_SIG_new(SCHEME.encode())
require(alg, 'native Falcon backend')
tmp = tempfile.TemporaryDirectory()
lib = t69.native_library(Path(tmp.name))
CPU = cpu_model()


def sign_rows(label, nkeys, nsigs):
    out = []
    with oqs.Signature(SCHEME) as s:
        for i in range(nkeys):
            pk = s.generate_keypair()
            msg = hashlib.sha256(label + i.to_bytes(4, 'big')).digest()
            group = []
            for _ in range(nsigs):
                sig = s.sign(msg)
                require(s.verify(msg, sig, pk), 'stock signing control')
                group.append(fast_fixture(pk, msg, sig))
            out.append(group)
    return out


def wrong_payment(recs, n):
    fe = fa = 0
    for i in range(n):
        r = recs[i]
        r.msg[0] ^= 1
        fa += lib.batch(ct.byref(r), 1, 1, 0, alg, stock) == 0
        fe += lib.batch(ct.byref(r), 1, 1, 2, alg, stock) == 0
        r.msg[0] ^= 1
    return int(fe), int(fa)


def paired(recs_fe, recs_fa, n, reps):
    for mode, recs in ((2, recs_fe), (0, recs_fa)):
        require(lib.batch(recs, n, 1, mode, alg, stock) == n, 'warmup accepts')
    fe, fa, fe_first = [], [], 0
    for r in range(ROUNDS):
        order = ((2, recs_fe), (0, recs_fa)) if r % 2 == 0 else ((0, recs_fa), (2, recs_fe))
        fe_first += order[0][0] == 2
        got = {}
        for mode, recs in order:
            t = time.thread_time_ns()
            c = lib.batch(recs, n, reps, mode, alg, stock)
            e = time.thread_time_ns() - t
            require(c == n * reps and e > 0, 'timed pass')
            got[mode] = int(e)
        fe.append(got[2])
        fa.append(got[0])
    return fe, fa, fe_first == ROUNDS // 2


# ------------------------------------------------------------- F2.1 panels
records, panel_info = [], []
cross_ok, ctrl_ok, rej_ok, distinct_ok = True, True, True, True
decision = None
for pi in range(MAX_PANELS):
    rows = [g[0] for g in sign_rows(b'SIT-BIP-0002 R6.6-F2 panel ' + bytes([pi]), KEYS, 1)]
    if pi == 0:
        for r in rows[:4]:
            fresh = t69.fixture(*(bytes.fromhex(r[k]) for k in ('pk', 'msg', 'sig')))
            cross_ok = cross_ok and fresh == r
    recs = t69.as_native(rows)
    try:
        t69.controls(lib, recs, alg, stock)
    except ValueError:
        ctrl_ok = False
    fe_rej, fa_rej = wrong_payment(recs, len(rows))
    rej_ok = rej_ok and fe_rej == fa_rej == len(rows)
    nk, nm, ns = (len({r[k] for r in rows}) for k in ('pk', 'msg', 'sig'))
    distinct_ok = distinct_ok and nk == nm == ns == KEYS
    fe, fa, balanced = paired(recs, recs, len(rows), REPS)
    rec = {'schema': 'sit-fe1-panel/1', 'host_arch': platform.machine(), 'cpu_model': CPU,
           'distinct_keys': nk, 'distinct_messages': nm, 'distinct_signatures': ns,
           'rounds': ROUNDS, 'paired': True, 'order_balanced': balanced,
           'fe_digest_mode': 'prepared', 'falcon_digest_mode': 'prepared',
           'fe_wrong_payment_rejections': fe_rej, 'falcon_wrong_payment_rejections': fa_rej,
           'liboqs_sha256': liboqs_sha, 'fe_impl_sha256': fe_impl_sha,
           'reps_per_key': REPS, 'core': core, 'fe_ns': fe, 'falcon_ns': fa}
    records.append(rec)
    ops = sorted(len(r['op']) // 2 for r in rows)
    panel_info.append({'panel': pi, 'median_ratio': round(float(median_ratio(rec)), 5),
                       'fe_us_per_check': round(statistics.median(fe) / (KEYS * REPS) / 1000, 3),
                       'falcon_us_per_check': round(statistics.median(fa) / (KEYS * REPS) / 1000, 3),
                       'zero_slot_payments': sum(bool(r['zero_slots']) for r in rows),
                       'op_bytes': [ops[0], ops[len(ops) // 2], ops[-1]]})
    if len(records) >= F1NS['MIN_PANELS']:
        decision = decide(records)
        if decision['status'] != 'NEED_PANELS':
            break
if decision is None:
    decision = decide(records)

# ------------------------------------------------------------- F2.3 grind guard
groups = sign_rows(b'SIT-BIP-0002 R6.6-F2 grind ', G_KEYS, G_SIGS)
g_distinct = all(len({r['sig'] for r in g}) == G_SIGS for g in groups)


def one_ns(row, mode):
    rec = t69.as_native([row])
    require(lib.batch(rec, 1, 1, mode, alg, stock) == 1, 'grind record accepts')
    best = None
    for _ in range(3):
        t = time.thread_time_ns()
        c = lib.batch(rec, 1, G_REPS, mode, alg, stock)
        e = time.thread_time_ns() - t
        require(c == G_REPS, 'grind pass')
        best = e if best is None else min(best, e)
    return best


sel_fe, sel_fa, fe_var, fa_var = [], [], [], []
for g in groups:
    tf = [one_ns(r, 2) for r in g]
    ta = [one_ns(r, 0) for r in g]
    sel_fe.append(g[tf.index(max(tf))])
    sel_fa.append(g[ta.index(max(ta))])
    fe_var.append(max(tf) / min(tf))
    fa_var.append(max(ta) / min(ta))
gfe, gfa, gbal = paired(t69.as_native(sel_fe), t69.as_native(sel_fa), G_KEYS, REPS * 4)
r_ground = median_ratio({'fe_ns': gfe, 'falcon_ns': gfa})

# ------------------------------------------------------------- decision
terminal = decision['status'] in ('HOLD', 'RAISE')
r_used = decision.get('r_used')
fe_f1 = decision['fe']
fe_final = max(fe_f1, math.ceil(FA * r_ground))
r_eff = max(r_used if r_used is not None else Fraction(0), r_ground)


def zblock(row, r):
    nF, nE = z3.Reals('nF nE')
    s = z3.Solver()
    s.set('timeout', 20000)
    s.add(nF >= 0, nE >= 0, FA * nF + row * nE <= BLOCK_WU,
          (nF + z3.Q(r.numerator, r.denominator) * nE) * FA > BLOCK_WU)
    return str(s.check())


z = {'final_row_covers_r_eff': zblock(fe_final, r_eff),
     'control_ceil_minus_1': zblock(math.ceil(FA * r_eff) - 1, r_eff)}

check('fixture_crosscheck_t69', cross_ok)
check('native_controls_all_panels', ctrl_ok)
check('wrong_payment_rejected_both_arms', rej_ok)
check('panels_d1_distinct', distinct_ok)
check('panels_all_accepted_by_f1', all(validate(r) is None for r in records))
check('panels_decided', terminal and decision['accepted'] >= F1NS['MIN_PANELS'])
check('hold_raise_consistent', terminal and ((decision['status'] == 'HOLD') == (r_used <= R_HOLD)))
check('raise_only', fe_final >= FE_S1 and fe_f1 >= FE_S1)
check('grind_distinct_resigns', g_distinct and gbal)
check('z3_final_unsat', z['final_row_covers_r_eff'] == 'unsat')
check('z3_control_sat', z['control_ceil_minus_1'] == 'sat')

oqslib.OQS_SIG_free(alg)
tmp.cleanup()
status = 'RAISE' if fe_final > FE_S1 else 'HOLD'
token = 'F2_FE1_DIRECT_PANELS_' + status
receipt = {
    'draft': 'SIT-BIP-0002 R6.6-F2',
    'mode': 'panel-only' if args.panel_only else 'full',
    'f1_tail': f1_line,
    'rows_in': {'FA': FA, 'FE': FE_S1},
    'r_hold_max': f'{R_HOLD} = {float(R_HOLD):.6f}',
    'host': {'arch': platform.machine(), 'cpu_model': CPU, 'core': core, 'liboqs': oqspath,
             'liboqs_sha256': liboqs_sha, 'fe_impl_sha256': fe_impl_sha},
    'panels': panel_info,
    'f1_decision': {k: (str(v) if isinstance(v, Fraction) else v) for k, v in decision.items()},
    'r_used_float': float(r_used) if r_used is not None else None,
    'grind': {'keys': G_KEYS, 'resigns': G_SIGS, 'r_ground': str(r_ground), 'r_ground_float': round(float(r_ground), 5),
              'fe_slowest_over_fastest_max': round(max(fe_var), 4),
              'falcon_slowest_over_fastest_max': round(max(fa_var), 4),
              'fe_ns': gfe, 'falcon_ns': gfa},
    'fe_final': fe_final,
    'z3': z,
    'records': records,
    'scope': 'One host, hot prepared-digest records, native FE-1 (T1069 C) vs SHA256(pk)+stock liboqs. No block replay, no cold cache, no physical non-x86 hosts.',
    'veto_effect': 'Supplies the F1 FE-1 panel on this host. R6.5 veto stands pending physical arm64/apple_m/riscv64 sit-z9-report/1 records.',
    'source_sha256': hashlib.sha256(HERE.read_bytes()).hexdigest(),
    'checks': checks, 'checks_passed': sum(checks.values()), 'checks_total': len(checks),
    'failures': failures, 'token': token, 'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(receipt, indent=1, default=str))
ok = not failures
print(f"{'PASS' if ok else 'FAIL'}: SIT-BIP-0002 R6.6-F2 | {token} | panels={len(records)} "
      f"r_max={float(r_used) if r_used is not None else -1:.5f} r_ground={float(r_ground):.5f} "
      f"r_hold<={float(R_HOLD):.5f} | FA={FA} FE={fe_final} | {sum(checks.values())}/{len(checks)} checks")
sys.exit(0 if ok else 1)

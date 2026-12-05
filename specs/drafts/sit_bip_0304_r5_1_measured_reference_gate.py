#!/usr/bin/env python3
'''SIT-BIP-0304 R5.1: measured FE-1 reference cost for the R5.4(c) activation gate.

R5 (Turn 1167) marked rho_ref, the cost of a 0xc4 key reference in stock-verify units, as
unmeasured on every platform. Turn 1110's native harness
implementation/consensus/fe1_reference_table_cost.cpp already measures it: the paths eval_lookup and
eval_build_lookup verify valid Falcon-padded-512 payments in the evaluation domain against cached
1,024-byte evaluation slots (FE-1.4.6), paired against stock liboqs verify on one pinned thread.

Normative text (clarifies R5.4(c); no consensus rule or constant changes):
  R5.4(c') rho_ref is the largest paired_max_vs_stock_direct over the eval_lookup and
           eval_build_lookup paths across the 1-, 32- and 256-key fixtures of
           fe1_reference_table_cost.cpp, built with -std=c++17 -O3 against the platform's liboqs.
           The ARM64 panel runs the same harness unmodified.
  R5.5     SIT-BIP-0304 rule text is frozen at R5/R5.1 for v0.8. Only panel evidence remains open.

This script rebuilds and reruns that harness live, compares the result with the Turn 1110 receipt,
feeds the measured rho_ref into the unchanged R5 gate function and checks the mixed block with Z3.
Scope: warm table, at most 256 distinct keys (256 KiB of evaluations); one x86 host.
'''
import hashlib
import importlib.util
import json
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
R5_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r5_per_check_charge_gate.py'
CPP = ROOT / 'implementation' / 'consensus' / 'fe1_reference_table_cost.cpp'
T1110_MEDIAN = F('0.4718288102')
T1110_MAX = F('0.5871987929')
REF_PATHS = ('eval_lookup', 'eval_build_lookup')
T0 = time.monotonic()


def log(msg):
    print('[r5.1 %6.2fs] %s' % (time.monotonic() - T0, msg), file=sys.stderr, flush=True)


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def q(x):
    return z3.Q(x.numerator, x.denominator)


def solve(*cs):
    s = z3.Solver()
    s.set('timeout', 60000)
    s.add(*cs)
    return str(s.check())


def build_and_run():
    require(CPP.exists(), 'Turn 1110 harness missing')
    candidates = [
        ['-I/usr/local/include', '-L/usr/local/lib', '-L/usr/local/lib64', '-Wl,-rpath,/usr/local/lib',
         '-Wl,-rpath,/usr/local/lib64', '-loqs', '-lcrypto', '-pthread'],
        ['-loqs', '-lcrypto', '-pthread'],
    ]
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'fe1_reference_table_cost'
        errs, used = [], None
        for flags in candidates:
            r = subprocess.run(['g++', '-std=c++17', '-O3', str(CPP), '-o', str(exe)] + flags,
                               capture_output=True, text=True)
            if r.returncode == 0:
                used = flags
                break
            errs.append(r.stderr[-300:])
        require(used is not None, 'g++ build failed: ' + ' | '.join(errs))
        log('built harness with %s' % ' '.join(used))
        r = subprocess.run([str(exe)], capture_output=True, text=True, timeout=1800)
        require(r.returncode == 0, 'harness failed: ' + r.stderr[-400:])
        out = json.loads(r.stdout)
    require(out.get('status') == 'PASS' and out.get('algorithm') == 'Falcon-padded-512', 'harness status')
    return out, used


def main():
    r5 = load('r5', R5_PATH)
    require(r5.C_FE == 1591 and r5.R_MAX == F(11, 10), 'R5 constants moved')
    b7 = r5.load_b7()
    p = b7.frozen_constants()
    K, _flip, ovh, _n_b7, _w_b7, _r_safe = b7.block_model(p)
    K = F(K)
    B, H, fd1_wu, floor_wu, r_x86 = p['block'], p['h'], p['fd1'], p['floor'], p['r_fe']
    rc = F(r5.C_FE) / K

    out, flags = build_and_run()
    per_fixture, worst, medians = [], F(0), []
    for fx in out['fixtures']:
        require(fx['valid_controls'] == fx['payments'] and fx['changed_message_controls'] == fx['payments'],
                'harness controls')
        row = {'distinct_keys': fx['distinct_keys']}
        for name in ('stock_lookup',) + REF_PATHS:
            pth = fx['paths'][name]
            mx, md = F(str(pth['paired_max_vs_stock_direct'])), F(str(pth['paired_median_vs_stock_direct']))
            row[name] = {'median': round(float(md), 4), 'max': round(float(mx), 4),
                         'us_per_payment': round(float(pth['median_us_per_payment']), 3)}
            if name in REF_PATHS:
                worst = max(worst, mx)
                medians.append(md)
        row['stock_direct_us_per_payment'] = round(float(fx['paths']['stock_direct']['median_us_per_payment']), 3)
        per_fixture.append(row)
    rho_ref = worst
    log('measured rho_ref (worst paired max) = %.4f; Turn 1110 = %.4f' % (float(rho_ref), float(T1110_MAX)))

    # R5 gate, unchanged, now with the measured reference ratio.
    alpha = (max((r5.DEC_NS[L] - r5.DEC_NS[r5.MIN_OP]) / (L - r5.MIN_OP) for L in r5.DEC_NS if L > r5.MIN_OP)
             / r5.STOCK_NS)
    x86_r685 = r_x86 + alpha * (r5.L_TOP - r5.X86_HONEST_OP_MIN)
    x86 = r5.gate({'platform': 'x86-64 (%s)' % out.get('cpu_model', '?'), 'r_fe_685': x86_r685,
                   'alpha': alpha, 'rho_ref': rho_ref}, K)
    x86_t1110 = r5.gate({'platform': 'x86-64 (Turn 1110 receipt)', 'r_fe_685': x86_r685,
                         'alpha': alpha, 'rho_ref': T1110_MAX}, K)
    arm = r5.gate({'platform': 'ARM64 (T-0304-ARM64-RFE / -BAND / -REF)', 'r_fe_685': None,
                   'alpha': None, 'rho_ref': None}, K)
    require(x86_t1110['verdict'] == 'PASS', 'Turn 1110 receipt must pass the R5 gate')
    require(arm['verdict'] == 'PENDING', 'ARM64 must stay pending')

    # Z3: mixed block at the measured reference ratio.
    nf, nr, nd, ns = z3.Ints('nf nr nd ns')
    base = [nf >= 0, nr >= 0, nd >= 0, ns >= 0,
            ovh + r5.C_FE * nf + r5.C_FE * nr + fd1_wu * nd + floor_wu * ns <= B]
    zs = {
        'mixed_block_measured_rho_exceeds_1p2x': solve(*base, q(rc) * z3.ToReal(nf) + q(rho_ref) * z3.ToReal(nr)
                                                       + q(r5.R_FD1) * z3.ToReal(nd) + z3.ToReal(ns)
                                                       > q(F(12, 10) * H)),
        'refs_only_measured_rho_exceeds_1p2x': solve(nr >= 0, ovh + r5.C_FE * nr <= B,
                                                     q(rho_ref) * z3.ToReal(nr) > q(F(12, 10) * H)),
    }
    within_limit = rho_ref <= r5.R_MAX
    if within_limit:
        require(zs['mixed_block_measured_rho_exceeds_1p2x'] == 'unsat', 'Z3 mixed block at measured rho')
        require(zs['refs_only_measured_rho_exceeds_1p2x'] == 'unsat', 'Z3 refs-only block at measured rho')
    n_ref = (B - ovh) // r5.C_FE
    block_ratio_refs_only = rho_ref * n_ref / H
    charge_needed_refs_only = -((-(rho_ref * K).numerator) // (rho_ref * K).denominator)

    report = {
        'spec': 'SIT-BIP-0304 R5.1 measured reference cost for R5.4(c); rule text frozen (R5.5)',
        'status': 'PASS',
        'harness': {'source': str(CPP.relative_to(ROOT)), 'sha256': sha(CPP), 'link_flags': flags,
                    'cpu_model': out.get('cpu_model'), 'architecture': out.get('architecture'),
                    'compiler': out.get('compiler'), 'liboqs': out.get('liboqs'),
                    'paired_passes': out.get('paired_passes')},
        'fixtures': per_fixture,
        'rho_ref': {'measured_worst_paired_max': round(float(rho_ref), 6),
                    'measured_median_of_medians': round(float(sorted(medians)[len(medians) // 2]), 6),
                    'turn_1110_max': float(T1110_MAX), 'turn_1110_median': float(T1110_MEDIAN),
                    'delta_vs_turn_1110': round(float(rho_ref - T1110_MAX), 6),
                    'limit_r_max': str(r5.R_MAX), 'within_limit': bool(within_limit),
                    'headroom_to_limit': round(float(r5.R_MAX - rho_ref), 6)},
        'block': {'max_refs_per_block': n_ref,
                  'refs_only_block_cpu_ratio_at_measured_rho': round(float(block_ratio_refs_only), 6),
                  'charge_refs_alone_would_need_wu': charge_needed_refs_only,
                  'charge_kept_wu': r5.C_FE,
                  'note': 'C_FE stays 1,591 for all 0xc4 checks; no per-type discount is introduced.'},
        'activation_panel': [x86, x86_t1110, arm],
        'activation_overall': 'PASS' if (x86['verdict'] == 'PASS' and arm['verdict'] == 'PASS') else 'PENDING',
        'z3': zs, 'z3_version': z3.get_version_string(),
        'inputs_sha256': {R5_PATH.name: sha(R5_PATH), CPP.name: sha(CPP)},
        'scope': ('Warm ordered table with at most 256 distinct keys (256 KiB). A block can reference up to '
                  '%d slots (~%.1f MiB); cache-cold reference cost and ARM64 are unmeasured.'
                  % (n_ref, n_ref * 1024 / 2 ** 20)),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS: R5.1 x86 rho_ref=%.4f (T1110 %.4f) <= %s; x86 gate %s; refs-only block %.4fx; activation %s'
          % (float(rho_ref), float(T1110_MAX), r5.R_MAX, x86['verdict'], float(block_ratio_refs_only),
             report['activation_overall']))


if __name__ == '__main__':
    main()

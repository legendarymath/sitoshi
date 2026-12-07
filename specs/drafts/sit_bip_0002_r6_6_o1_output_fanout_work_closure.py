#!/usr/bin/env python3
'''SIT-BIP-0002 R6.6-O1: close the output-count gap in S1's Taproot digest work charge.

S1 (T2528) split the BIP-341 script-path digest into s_in (per input) and s_tx (per transaction) from
T2521 fixtures with two outputs. Larger payments hash more bytes into sha_outputs. Surveyor's T2533 measured
that directly: 2 -> 512 outputs adds 8,676.756 ns of sha_outputs construction for +63,248 base WU
(0.1372 ns per WU). BIP-341 computes sha_outputs once per transaction, so this cost scales with output
bytes, which already pay 4 WU each, and not with the number of PQ checks.

O1 rules (0 consensus bytes, no row change unless the gate forces one):
  O1.1 Output bytes are a free LP class with work density d_o = SAFETY * max(archived T2533, rerun rows)
       ns per base WU, converted to Falcon units using S1's anchor (min of the two host anchors).
  O1.2 The S1 composite lemma, extended with that class, must be unsat for every mix of PQ checks,
       transactions, output weight, 0 or 1 SR-1 receiver (plus the carrier stress variant), at any
       weight <= 4,000,000 WU.
  O1.3 Liveness control: the same lemma with d_o = 1.01 * CAP must be sat, so the output term is live.
  O1.4 The cap must be at least 2x the bounded output density.
Scope: archived S1/C1/C2 work tables, the T2533 receipt plus an optional same-host rerun. Signature
verification is not repriced. Non-default hash types are out of scope.
'''
import hashlib
import importlib.util
import json
import math
import re
import statistics
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
C1P = HERE / 'sit_bip_0002_r6_5_c1_composite_block_closure.py'
C2P = HERE / 'sit_bip_0002_r6_5_c2_falcon_seal_k1_anchor.py'
S1P = HERE / 'sit_bip_0002_r6_6_s1_taproot_digest_work_charge.py'
T2533P = ROOT / 'implementation' / 'crypto' / 'taproot_output_hash_fanout.py'

T2533_ARCHIVED = {'output_count': 512, 'extra_base_WU': 63248, 'extra_ns': Fr('8676.755859375')}
SAFETY = 4
S1_ROWS = {'FA': 1628, 'FE': 1817, 'ML': 3920, 'SLH': 28108}
PAYMENTS, REPEATS = 32, 16

CHECKS, FAILS = {}, []


def ck(name, ok, detail=None):
    CHECKS[name] = bool(ok)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return bool(ok)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def run(path, timeout):
    try:
        p = subprocess.run([sys.executable, str(path)], capture_output=True, text=True,
                           timeout=timeout, cwd=str(ROOT))
        return p.returncode, p.stdout, p.stderr[-600:]
    except Exception as e:  # noqa: BLE001
        return None, '', repr(e)[:300]


def last_json(out):
    for line in reversed(out.strip().splitlines()):
        line = line.strip()
        if line.startswith('{'):
            try:
                return json.loads(line)
            except Exception:  # noqa: BLE001
                continue
    return None


def main():
    pins = {'C1': sha(C1P), 'C2': sha(C2P), 'S1': sha(S1P), 'T2533': sha(T2533P)}
    if not ck('required_pins_present', all(pins.values()), pins):
        return finish({'pins_sha256': pins}, 'O1_GATE_FAILED')

    # S1 must still pass unchanged and report the rows O1 builds on.
    rc, out, err = run(S1P, 120)
    m = re.search(r'PASS: SIT-BIP-0002 R6\.6-S1 .*FA=(\d+) FE=(\d+) ML=(\d+) SLH=(\d+)', out)
    s1_rows = {k: int(v) for k, v in zip(('FA', 'FE', 'ML', 'SLH'), m.groups())} if m else None
    ck('s1_rerun_pass', rc == 0 and s1_rows == S1_ROWS, {'rc': rc, 'rows': s1_rows, 'err': err})

    C1 = load(C1P, 'c1_for_o1')
    C2 = load(C2P, 'c2_for_o1')
    S1 = load(S1P, 's1_for_o1')
    q, CAP, BLOCK = C1.q, C1.CAP, C1.BLOCK

    # Rebuild S1's work vector exactly (same code path as S1.main).
    cells = [C1.LIMIT / ((BLOCK // C1.C_D3) * C1.HEAD), C1.T2505['distinct64'] + C1.UP4,
             C1.T2505['blockN'] + C1.UP4, C2.T2510['k512_d_rel'],
             C2.T2511['d_relN'] + C1.UP4, C2.T2511['d_relG'] + C1.UP4]
    g = max(Fr(1), C2.T2511['d_relG'] / C2.T2511['d_relN'], C2.T2511['gainF'] / C2.T2511['gainML'])
    d_used = max(cells) * g
    wc = C1.corrected(C1.works0(), d_used)
    split = {}
    for sch in ('FA', 'ML'):
        d1, d16 = S1.T2521[(sch, 1)]['delta'], S1.T2521[(sch, 16)]['delta']
        s_in_x = (16 * d16 - d1) / 15
        split[sch] = (s_in_x, d1 - s_in_x)
    s_in_ns = max(v[0] for v in split.values())
    s_tx_ns = max(v[1] for v in split.values())
    fu_fa = S1.T2521[('FA', 16)]['prepared'] / wc['FA']
    fu_ml = S1.T2521[('ML', 16)]['prepared'] / (Fr(C1.ARCH['a1x']['ML']) + C1.ROUND)
    fu_ns = min(fu_fa, fu_ml)
    s_in, s_tx = s_in_ns / fu_ns, s_tx_ns / fu_ns
    ws = {c: wc[c] + s_in for c in ('FA', 'FE', 'ML', 'SLH')}
    cm = {c: math.ceil(ws[c] / CAP) for c in ws}
    fa = max(S1.C2_ROWS['FA'], cm['FA'])
    rows = {'FA': fa, 'FE': max(S1.C2_ROWS['FE'], C1.fe_prov(fa), cm['FE']),
            'ML': max(S1.C2_ROWS['ML'], cm['ML']), 'SLH': max(S1.C2_ROWS['SLH'], cm['SLH'])}
    ck('s1_rows_reproduce_locally', rows == S1_ROWS, rows)

    # T2533 provenance: rebuild mode hashes the output vector, cached mode copies a 32-byte digest.
    src = T2533P.read_text(encoding='utf-8')
    ck('t2533_source_rebuilds_sha_outputs', 'if (rebuild) hash_bytes(outputs' in src and 'cached + 32*i' in src)
    ck('t2533_archived_weight_arithmetic', 4 * (510 * 31 + 2) == T2533_ARCHIVED['extra_base_WU'])
    dens_arch = T2533_ARCHIVED['extra_ns'] / T2533_ARCHIVED['extra_base_WU']
    ck('t2533_archived_density_positive', dens_arch > 0, float(dens_arch))

    # Optional same-host rerun of T2533 (raise-only input to the density bound).
    rc2, out2, err2 = run(T2533P, 220)
    rr = last_json(out2) if rc2 == 0 else None
    rerun = {'available': bool(rr and rr.get('status') == 'PASS'), 'rc': rc2}
    dens_all = [dens_arch]
    if rerun['available']:
        per_row, flat = [], {}
        rej_ok = True
        for row in rr['rows']:
            inc = row.get('incremental_ns_per_extra_base_WU')
            if inc is not None:
                per_row.append({'outputs': row['output_count'], 'extra_WU': row['extra_base_WU_vs_two_outputs'],
                                'ns_per_WU': round(inc, 5)})
                dens_all.append(Fr(inc))
            flat[row['output_count']] = statistics.median(v['cached_ns'] for v in row['visits']) / (PAYMENTS * REPEATS)
            rej_ok &= all(v == PAYMENTS for v in row['recipient_change_rejections'].values())
        rerun.update({'rows': per_row, 'cached_ns_per_digest': {k: round(v, 2) for k, v in flat.items()},
                      'cached_flatness_max_over_min': round(max(flat.values()) / min(flat.values()), 4),
                      'architecture': rr.get('architecture'), 'openssl': rr.get('openssl')})
        ck('rerun_recipient_changes_rejected', rej_ok)
    else:
        rerun['err'] = err2
    dens_max = max(dens_all)
    d_o_ns = SAFETY * dens_max
    d_o = d_o_ns / fu_ns
    cap_ns_per_wu = CAP * fu_ns
    ck('cap_at_least_2x_output_bound', cap_ns_per_wu >= 2 * d_o_ns, (float(cap_ns_per_wu), float(d_o_ns)))

    def lemma(prices, receiver, d_out, stress=False):
        s = z3.Solver()
        s.set(timeout=30000)
        n = {c: z3.Real('n_' + c) for c in prices}
        t, r, wt, wo = z3.Reals('t r wt wo')
        tot = z3.Sum(list(n.values()))
        s.add(*[n[c] >= 0 for c in n], t >= 0, t <= tot, r >= 0, r <= (1 if receiver else 0),
              wo >= 0, wt > 0, wt <= BLOCK)
        rw = C1.CARRIER if stress else C1.RESERVE
        rf = C1.RCV_FU + ((s_in + s_tx) if stress else 0)
        s.add(z3.Sum([n[c] * prices[c] for c in n]) + t * S1.O_TX + r * rw + wo <= wt)
        s.add(z3.Sum([n[c] * q(ws[c]) for c in n]) + t * q(s_tx) + r * q(rf) + wo * q(d_out) > q(CAP) * wt)
        return str(s.check())

    z = {'with_receiver': lemma(rows, True, d_o), 'no_receiver': lemma(rows, False, d_o),
         'receiver_stress_carrier': lemma(rows, True, d_o, True)}
    ck('o1_composite_unsat', all(v == 'unsat' for v in z.values()), z)
    ctrl = lemma(rows, False, CAP * Fr(101, 100))
    ck('z3_output_term_live_sat', ctrl == 'sat', ctrl)
    ck('rows_unchanged', rows == S1_ROWS, rows)

    rep = {
        'draft': 'SIT-BIP-0002 R6.6-O1 (output-count closure for the S1 digest work charge)',
        'pins_sha256': pins,
        's1_rows_wu': rows,
        's_in_ns': round(float(s_in_ns), 3), 's_tx_ns': round(float(s_tx_ns), 3),
        'fu_anchor_ns': round(float(fu_ns), 1),
        't2533_archived_ns_per_WU': round(float(dens_arch), 5),
        'rerun': rerun,
        'density_used_ns_per_WU': {'max_measured': round(float(dens_max), 5), 'safety': SAFETY,
                                   'bound': round(float(d_o_ns), 5)},
        'cap_ns_per_WU': round(float(cap_ns_per_wu), 3),
        'cap_over_measured': round(float(cap_ns_per_wu / dens_max), 1),
        'output_density_fu_per_WU': float(d_o), 'cap_fu_per_WU': float(CAP),
        'z3': z, 'z3_control_1p01_cap': ctrl,
        'scope': 'S1/C1/C2 archived single-host work tables; T2533 receipt plus optional same-host rerun. sha_outputs is computed once per transaction (BIP-341); SIGHASH_SINGLE/ANYONECANPAY variants not modeled. No signature timing changed.',
        'veto_effect': 'Does not lift R6.5. Removes the two-output fixture caveat from S1. Open blockers: physical arm64/apple_m/riscv64 sit-z9-report/1 records and the measured FE-1 panel (F1 intake).',
    }
    return finish(rep, 'O1_GATE_FAILED' if FAILS else 'O1_OUTPUT_FANOUT_COVERED_ROWS_UNCHANGED', rows)


def finish(rep, token, rows=None):
    rep = dict(rep)
    rep.update({'checks': CHECKS, 'checks_passed': sum(1 for v in CHECKS.values() if v), 'checks_total': len(CHECKS),
                'failures': FAILS, 'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    if FAILS:
        print('FAIL: SIT-BIP-0002 R6.6-O1 | %s' % ','.join(FAILS))
        return 1
    print('PASS: SIT-BIP-0002 R6.6-O1 | %s | FA=%d FE=%d ML=%d SLH=%d | out=%.4f ns/WU (x%d) cap=%.2f ns/WU | %d/%d checks' % (
        token, rows['FA'], rows['FE'], rows['ML'], rows['SLH'], rep['density_used_ns_per_WU']['max_measured'],
        SAFETY, rep['cap_ns_per_WU'], len(CHECKS), len(CHECKS)))
    return 0


if __name__ == '__main__':
    sys.exit(main())

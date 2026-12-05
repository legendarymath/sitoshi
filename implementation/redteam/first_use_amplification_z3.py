#!/usr/bin/env python3
'''Red-Team: does first-use ML-DSA key disclosure (SIT-BIP-0301) reopen PQ verification
amplification under SIT-BIP-0002 len(pk)+len(sig) pricing?

For each scheme, a Z3 optimizer finds the 4,000,000 WU block that forces the most PQ checks
under three debit rules:
  R_full_per_input : every check debits len(pk)+len(sig) from its own input budget (witness + 50)
  R_sig_per_input  : a check whose key an earlier input of the same tx disclosed debits len(sig) only
  R_full_pooled    : every check debits len(pk)+len(sig) from one transaction-wide budget
A second solver proves no block exceeds the optimum (UNSAT). Verify times are re-measured
with liboqs. The Turn 9 interleaved fixture (labels 0,1,0,2,1,3,2,0) is replayed under each rule.
Scope: byte-level witness model, single attacker transaction, standardness ignored (miner block).
'''
import json
import statistics
import sys
import time

import oqs
from z3 import Int, Optimize, Solver, Sum, sat

MAX_BLOCK_WU = 4_000_000
TX_OVERHEAD_WU = 4 * (4 + 1 + 1 + 4 + 43) + 2
NONWIT_INPUT_WU = 4 * 41
CONTROL_BLOCK_B = 33
PER_CHECK_SCRIPT_B = 34
BUDGET_BASE = 50
MAX_CHECKS_PER_INPUT = 6
ENVELOPE_FACTOR = 1.2
RULES = ('R_full_per_input', 'R_sig_per_input', 'R_full_pooled')
CANDIDATES = {
    'ML-DSA-44': ['ML-DSA-44', 'Dilithium2'],
    'Falcon-padded-512': ['Falcon-padded-512', 'Falcon-512'],
    'SLH-DSA-SHA2-128s': ['SLH_DSA_PURE_SHA2_128S', 'SPHINCS+-SHA2-128s-simple'],
}
REPS = {'ML-DSA-44': 2000, 'Falcon-padded-512': 1000, 'SLH-DSA-SHA2-128s': 60}
INTERLEAVED = [0, 1, 0, 2, 1, 3, 2, 0]


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def witness_B(pk, sig, kc, ko):
    n = kc + ko
    items = [sig] * n + [pk] * kc + [PER_CHECK_SCRIPT_B * n + 1, CONTROL_BLOCK_B]
    return cs(len(items)) + sum(cs(x) + x for x in items)


def debit(rule, pk, sig, kc, ko):
    if rule == 'R_sig_per_input':
        return kc * (pk + sig) + ko * sig
    return (kc + ko) * (pk + sig)


def measure(label):
    enabled = oqs.get_enabled_sig_mechanisms()
    name = next(c for c in CANDIDATES[label] if c in enabled)
    with oqs.Signature(name) as s:
        pk = s.generate_keypair()
        msg = bytes(range(32))
        sig = s.sign(msg)
        assert s.verify(msg, sig, pk)
        assert not s.verify(bytes(32), sig, pk)
        means = []
        for _ in range(7):
            t = time.perf_counter()
            for _ in range(REPS[label]):
                s.verify(msg, sig, pk)
            means.append((time.perf_counter() - t) / REPS[label] * 1e3)
    return name, len(pk), len(sig), statistics.median(means)


def templates(rule, pk, sig):
    out = []
    for kc in range(MAX_CHECKS_PER_INPUT + 1):
        for ko in range(MAX_CHECKS_PER_INPUT + 1 - kc):
            if kc + ko == 0:
                continue
            w = witness_B(pk, sig, kc, ko)
            d = debit(rule, pk, sig, kc, ko)
            if rule.endswith('per_input') and w + BUDGET_BASE < d:
                continue
            out.append({'kc': kc, 'ko': ko, 'wit': w, 'budget': w + BUDGET_BASE,
                        'debit': d, 'wu': NONWIT_INPUT_WU + w})
    return out


def constraints(rule, ts, xs):
    cons = [x >= 0 for x in xs]
    cons.append(Sum([x * t['wu'] for x, t in zip(xs, ts)]) + TX_OVERHEAD_WU <= MAX_BLOCK_WU)
    cons.append(Sum([x * t['kc'] for x, t in zip(xs, ts)]) >= 1)
    if rule == 'R_full_pooled':
        cons.append(Sum([x * (t['budget'] - t['debit']) for x, t in zip(xs, ts)]) >= 0)
    return cons


def worst_block(rule, pk, sig):
    ts = templates(rule, pk, sig)
    xs = [Int('x_%d' % i) for i in range(len(ts))]
    checks = Sum([x * (t['kc'] + t['ko']) for x, t in zip(xs, ts)])
    opt = Optimize()
    opt.add(*constraints(rule, ts, xs))
    opt.maximize(checks)
    assert opt.check() == sat
    m = opt.model()
    best = m.eval(checks, model_completion=True).as_long()
    used = []
    for x, t in zip(xs, ts):
        c = m.eval(x, model_completion=True).as_long()
        if c > 0:
            used.append({'kc': t['kc'], 'ko': t['ko'], 'wit_B': t['wit'], 'count': c})
    s = Solver()
    s.add(*constraints(rule, ts, xs))
    s.add(checks >= best + 1)
    proof = str(s.check())
    omitted = sum(u['count'] * u['ko'] for u in used)
    return best, proof, omitted, used


def fixture(rule, pk, sig):
    seen = set()
    budget = deb = wit_total = 0
    per_ok = True
    for label in INTERLEAVED:
        kc = 0 if label in seen else 1
        ko = 1 - kc
        seen.add(label)
        w = witness_B(pk, sig, kc, ko)
        d = debit(rule, pk, sig, kc, ko)
        per_ok = per_ok and (w + BUDGET_BASE >= d)
        budget += w + BUDGET_BASE
        deb += d
        wit_total += w
    valid = (budget >= deb) if rule == 'R_full_pooled' else per_ok
    full = len(INTERLEAVED) * witness_B(pk, sig, 1, 0)
    return {'valid': valid, 'carried_keys': len(seen),
            'witness_saved_WU': (full - wit_total) if valid else 0,
            'saving_if_valid_WU': full - wit_total}


def main():
    t0 = time.time()
    failures = []
    rows = []
    for label in CANDIDATES:
        name, pk, sig, vms = measure(label)
        honest_wu = NONWIT_INPUT_WU + witness_B(pk, sig, 1, 0)
        honest_checks = (MAX_BLOCK_WU - TX_OVERHEAD_WU) // honest_wu
        honest_ms = honest_checks * vms
        row = {'scheme': label, 'liboqs_name': name, 'pk_B': pk, 'sig_B': sig,
               'verify_ms': round(vms, 5), 'honest_checks': honest_checks,
               'honest_block_ms': round(honest_ms, 2), 'rules': {}}
        for rule in RULES:
            best, proof, omitted, used = worst_block(rule, pk, sig)
            if proof != 'unsat':
                failures.append('%s/%s optimum not proven (%s)' % (label, rule, proof))
            ms = best * vms
            row['rules'][rule] = {'max_checks': best, 'omitted_key_checks': omitted,
                                  'block_ms': round(ms, 2),
                                  'amplification_vs_own_honest_x': round(ms / honest_ms, 3),
                                  'no_larger_block': proof, 'block_shape': used,
                                  'interleaved_fixture': fixture(rule, pk, sig)}
        rows.append(row)
    envelope_ms = ENVELOPE_FACTOR * max(r['honest_block_ms'] for r in rows)
    for r in rows:
        for rule in RULES:
            rr = r['rules'][rule]
            rr['within_global_envelope'] = rr['block_ms'] <= envelope_ms
            rr['within_standalone_1_2x'] = rr['amplification_vs_own_honest_x'] <= ENVELOPE_FACTOR
        if not r['rules']['R_sig_per_input']['within_global_envelope']:
            failures.append('%s R_sig worst block exceeds global envelope' % r['scheme'])
    ml = next(r for r in rows if r['scheme'] == 'ML-DSA-44')
    fx = ml['rules']['R_sig_per_input']['interleaved_fixture']
    if not (fx['valid'] and fx['witness_saved_WU'] == 5260):
        failures.append('Turn 9 5,260 WU saving not reproduced: %r' % fx)
    if ml['rules']['R_full_per_input']['interleaved_fixture']['valid']:
        failures.append('R_full_per_input unexpectedly funds key-omitting ML-DSA inputs (Turn 15 says unsat)')
    report = {'max_block_WU': MAX_BLOCK_WU, 'budget_base': BUDGET_BASE,
              'global_envelope_ms': round(envelope_ms, 2), 'envelope_rule': '1.2 x slowest honest block',
              'schemes': rows, 'elapsed_s': round(time.time() - t0, 2), 'failures': failures,
              'scope': 'Byte-level witness model; one attacker transaction; liboqs host timings; key references limited to the same transaction.'}
    print(json.dumps(report, indent=2))
    for r in rows:
        parts = ['%s=%d (%.1f ms, %.3fx)' % (k, v['max_checks'], v['block_ms'], v['amplification_vs_own_honest_x'])
                 for k, v in r['rules'].items()]
        print('[%s] %-18s honest=%.1f ms  %s' % ('PASS' if not failures else 'FAIL', r['scheme'], r['honest_block_ms'], '  '.join(parts)))
    if failures:
        print('FAIL:', failures)
        sys.exit(1)
    print('[PASS] optima proven; R_sig worst blocks within %.1f ms global envelope; Turn 9 saving = 5260 WU' % envelope_ms)


if __name__ == '__main__':
    main()

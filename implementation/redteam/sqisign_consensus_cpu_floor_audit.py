#!/usr/bin/env python3
'''Red-Team gate G-SQI: what per-check weight must SQIsign carry before any SIT-BIP admits it?

SIT-BIP-0002 R6.5 / SIT-BIP-0303 bound worst-case block verification at 1.2x the
honest Falcon-saturated block: at the 1,446 WU Falcon floor the budget is 2,767.2
stock Falcon-padded-512 checks per 4,000,000 WU block. No draft in specs/drafts
prices SQIsign, yet Turn 1116 verified 40 SQIsign-p324-3 signatures (with 24 Falcon
signatures) in 158.0 ms, about 3.9 ms each. This audit:
  1. measures stock liboqs verify time for SQIsign-p324-3 and Falcon-padded-512 on
     one pinned core, with message-flip and signature-flip rejection controls;
  2. derives a conservative ratio r_lo = p10(SQIsign) / p90(Falcon). Python call
     overhead inflates the Falcon time more than the SQIsign time, so r is
     understated and the floor computed from it is a lower bound;
  3. reports the block-level damage if SQIsign were charged only its raw witness
     bytes (pk + sig + 2 compact-size prefixes; the 164 WU stripped input is
     excluded, which favours the attacker less than reality would);
  4. uses Z3 over every integer mix of Falcon checks (1,446 WU) and SQIsign checks
     (C WU) to find the smallest C for which no block exceeds the 2,767.2-check
     budget, and confirms the block at C-1 is satisfiable (over budget).
'''
import hashlib
import json
import os
import statistics
import sys
import time

import oqs
import z3

BLOCK_WU = 4_000_000
FALCON = 'Falcon-padded-512'
SQI = 'SQIsign-p324-3'
FALCON_FLOOR_WU = 1446
BUDGET_TENTHS = 27672  # 2,767.2 stock Falcon checks (1.2x at 1,446 WU), scaled by 10
T0 = time.time()


def log(msg):
    print(f'[g-sqi] {msg} at {time.time() - T0:.1f}s', file=sys.stderr, flush=True)


def need(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def pct(xs, p):
    s = sorted(xs)
    return s[min(len(s) - 1, max(0, int(round(p / 100.0 * (len(s) - 1)))))]


def bench(name, keys, msgs_per_key, reps):
    need(name in oqs.get_enabled_sig_mechanisms(), f'{name} not enabled in liboqs')
    samples, pk_len, sig_max, controls = [], 0, 0, 0
    for k in range(keys):
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            pk_len = len(pk)
            for j in range(msgs_per_key):
                msg = hashlib.sha256(f'G-SQI/{name}/{k}/{j}'.encode()).digest()
                sig = signer.sign(msg)
                sig_max = max(sig_max, len(sig))
                with oqs.Signature(name) as v:
                    need(v.verify(msg, sig, pk), f'{name}: honest signature rejected')
                    flipped = msg[:-1] + bytes([msg[-1] ^ 1])
                    need(not v.verify(flipped, sig, pk), f'{name}: message flip accepted')
                    bad = bytearray(sig)
                    bad[len(bad) // 2] ^= 0x01
                    need(not v.verify(msg, bytes(bad), pk), f'{name}: signature flip accepted')
                    controls += 2
                    for _ in range(reps):
                        a = time.thread_time_ns()
                        ok = v.verify(msg, sig, pk)
                        b = time.thread_time_ns()
                        need(ok, f'{name}: timed verify rejected')
                        samples.append(b - a)
        log(f'{name} key {k + 1}/{keys} done')
    return {'name': name, 'pk_bytes': pk_len, 'sig_bytes_max': sig_max, 'controls_rejected': controls,
            'samples': len(samples), 'median_ns': int(statistics.median(samples)),
            'p10_ns': int(pct(samples, 10)), 'p90_ns': int(pct(samples, 90))}


def over_budget(w_s, t_f, t_s):
    nf, ns = z3.Ints('nf ns')
    s = z3.Solver()
    s.add(nf >= 0, ns >= 0, nf * FALCON_FLOOR_WU + ns * w_s <= BLOCK_WU)
    s.add(10 * (nf * t_f + ns * t_s) > BUDGET_TENTHS * t_f)
    r = s.check()
    need(r in (z3.sat, z3.unsat), 'z3 unknown')
    if r == z3.sat:
        m = s.model()
        return True, {'falcon': m[nf].as_long(), 'sqisign': m[ns].as_long()}
    return False, None


def main():
    try:
        os.sched_setaffinity(0, {sorted(os.sched_getaffinity(0))[-1]})
        pinned = sorted(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        pinned = None
    falcon_a = bench(FALCON, keys=6, msgs_per_key=2, reps=200)
    sqi = bench(SQI, keys=6, msgs_per_key=2, reps=5)
    falcon_b = bench(FALCON, keys=2, msgs_per_key=2, reps=200)  # drift check after SQIsign
    t_f_hi = max(falcon_a['p90_ns'], falcon_b['p90_ns'])
    t_s_lo = sqi['p10_ns']
    need(t_s_lo > t_f_hi, 'SQIsign not slower than Falcon; ratio model invalid')
    r_lo = t_s_lo / t_f_hi
    r_med = sqi['median_ns'] / falcon_a['median_ns']

    # Closed-form SQIsign-only floor, then Z3 over all mixed blocks.
    c = 1
    while (BLOCK_WU // c) * t_s_lo * 10 > BUDGET_TENTHS * t_f_hi:
        c = max(c + 1, int(c * 1.01))
    while c > 1 and (BLOCK_WU // (c - 1)) * t_s_lo * 10 <= BUDGET_TENTHS * t_f_hi:
        c -= 1
    c_closed = c
    steps = 0
    while over_budget(c, t_f_hi, t_s_lo)[0]:
        c += 1
        steps += 1
        need(steps < 5000, 'mixed-block floor search did not converge')
    c_min = c
    sat_below, witness_below = over_budget(c_min - 1, t_f_hi, t_s_lo)
    need(sat_below, 'C_min - 1 should be over budget')
    need(not over_budget(c_min, t_f_hi, t_s_lo)[0], 'C_min should be within budget')
    log('z3 floor search done')

    w_raw = sqi['pk_bytes'] + sqi['sig_bytes_max'] + 2
    n_raw = BLOCK_WU // w_raw
    raw_over, raw_witness = over_budget(w_raw, t_f_hi, t_s_lo)
    need(raw_over, 'raw-weight SQIsign expected over budget')
    budget_ns = BUDGET_TENTHS * t_f_hi / 10
    raw_block_ns = n_raw * t_s_lo
    out = {
        'gate': 'G-SQI',
        'pinned_cpus': pinned,
        'falcon': falcon_a, 'falcon_after': falcon_b, 'sqisign': sqi,
        'ratio_conservative_p10_over_p90': round(r_lo, 3),
        'ratio_median': round(r_med, 3),
        'budget_stock_falcon_checks': 2767.2,
        'budget_seconds_at_falcon_p90': round(budget_ns / 1e9, 6),
        'raw_charge_wu': w_raw,
        'raw_checks_per_block': n_raw,
        'raw_block_seconds_lower_bound': round(raw_block_ns / 1e9, 3),
        'raw_over_budget_factor_lower_bound': round(raw_block_ns / budget_ns, 1),
        'raw_z3_witness_block': raw_witness,
        'floor_wu_closed_form_sqisign_only': c_closed,
        'floor_wu_z3_all_mixes': c_min,
        'z3_over_budget_at_floor_minus_1': witness_below,
        'z3_version': z3.get_version_string(),
        'scope': 'Stock liboqs verify via liboqs-python on one pinned core; ratio understated by Python call overhead, so the floor is a lower bound. Excludes SQIsign key decoding outside verify, script/control-block weight and the 164 WU stripped input.',
        'verdict': {
            'sqisign_unpriced_admissible': False,
            'min_floor_wu_per_sqisign_check': c_min,
            'floor_vs_block_fraction': round(c_min / BLOCK_WU, 5)
        },
        'status': 'PASS'
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    log('done')


if __name__ == '__main__':
    main()

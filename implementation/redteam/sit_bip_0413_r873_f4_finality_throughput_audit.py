#!/usr/bin/env python3
# Red-Team 0413-R873-F4: R8.7.3's finality cap (e-F_fin<=6) never strands a coin,
# but it caps a wallet at 6 new epochs per finality window. R8.7.4 keeps a single
# cap e-F_fin<=G and sets the restore gap to G=1024.
# Abstract signer/restore model: no receipt bytes. Every invoice is paid; a share of
# payers double-spends after the signer accepts the receipt but before finality.
# Exit 0 iff every check holds.
import heapq
import json
import math
import random
import statistics
import sys
import time

import z3

T0 = time.time()


def log(msg):
    sys.stderr.write('[rt-r873f4 %7.2fs] %s' % (time.time() - T0, msg) + chr(10))
    sys.stderr.flush()


POLICIES = {
    'r872': {'cap_f': 3, 'cap_fin': None, 'restore_gap': 3},
    'r873': {'cap_f': 3, 'cap_fin': 6, 'restore_gap': 6},
    'r874': {'cap_f': None, 'cap_fin': 1024, 'restore_gap': 1024},
}
LAMBDAS = [0.1, 0.5, 2.0, 8.0]
FINALITY = [24, 100]
RECEIPT_DELAY = [7, 36]
BLOCKS = 3000
P_ATTACKER = 0.3
SEED = 4130873


def nakamoto(q, z):
    p = 1.0 - q
    lam = z * q / p
    total = 1.0
    for k in range(z + 1):
        pois = math.exp(-lam + k * math.log(lam) - math.lgamma(k + 1))
        total -= pois * (1.0 - (q / p) ** (z - k))
    return max(total, 0.0)


def poisson(rng, lam):
    limit = math.exp(-lam)
    k = 0
    prod = rng.random()
    while prod > limit:
        k += 1
        prod *= rng.random()
    return k


def make_trace(lam, seed):
    rng = random.Random(seed)
    trace = []
    for t in range(BLOCKS):
        for _ in range(poisson(rng, lam)):
            trace.append((t, rng.random() < P_ATTACKER))
    return trace


def restore(funded, gap):
    found = 0
    miss = 0
    epoch = 0
    top = max(funded)
    while miss < gap and epoch <= top + gap:
        if epoch in funded:
            found += 1
            miss = 0
        else:
            miss += 1
        epoch += 1
    return found, epoch


def simulate(policy, trace, finality, receipt_delay):
    cap_f = policy['cap_f']
    cap_fin = policy['cap_fin']
    f_cnt = 0
    f_fin = 0
    last = 0
    funded = {0}
    events = []
    opened = 0
    refused = 0
    idx = 0
    for t in range(BLOCKS):
        while events and events[0][0] <= t:
            _, kind, epoch = heapq.heappop(events)
            if kind == 0:
                f_cnt = max(f_cnt, epoch)
            else:
                f_fin = max(f_fin, epoch)
        while idx < len(trace) and trace[idx][0] == t:
            attacker = trace[idx][1]
            idx += 1
            epoch = last + 1
            if cap_f is not None and epoch - f_cnt > cap_f:
                refused += 1
                continue
            if cap_fin is not None and epoch - f_fin > cap_fin:
                refused += 1
                continue
            last = epoch
            opened += 1
            confirm = t + 1
            # receipt (R8.8 headers) raises F for honest and attacker payments alike
            heapq.heappush(events, (confirm + receipt_delay, 0, epoch))
            if not attacker:
                heapq.heappush(events, (confirm + finality, 1, epoch))
                funded.add(epoch)
            # attacker funding is double-spent below finality: never final, absent from chain
    found, scanned = restore(funded, policy['restore_gap'])
    requests = opened + refused
    return {
        'requests': requests,
        'opened': opened,
        'served_fraction': round(opened / requests, 6) if requests else 1.0,
        'funded_coins': len(funded),
        'stranded': len(funded) - found,
        'restore_epochs_derived': scanned,
    }


def strand_model(n, cap, gap, finalized):
    s = z3.Solver()
    f = [z3.Bool('f%d' % e) for e in range(n)]
    anchor = [z3.Int('a%d' % e) for e in range(n)]
    s.add(f[0])
    for e in range(1, n):
        s.add(anchor[e] >= 0, anchor[e] < e, e - anchor[e] <= cap)
        if e > 1:
            s.add(anchor[e] >= anchor[e - 1])
        if finalized:
            s.add(z3.Or([z3.And(anchor[e] == k, f[k]) for k in range(e)]))
    cases = []
    for j in range(1, n):
        for start in range(1, j - gap + 1):
            cases.append(z3.And(f[j], *[z3.Not(f[k]) for k in range(start, start + gap)]))
    s.add(z3.Or(cases))
    return str(s.check())


def symbolic_lemma():
    g, gr, e, ff, run = z3.Ints('G Gr e ff L')
    s = z3.Solver()
    s.add(g >= 1, gr >= g, run >= gr, ff >= 0, ff < e - run, e - ff <= g)
    return str(s.check())


def main():
    checks = {}
    log('nakamoto')
    nak = {
        'q0.1_z5': nakamoto(0.1, 5),
        'q0.3_z7': nakamoto(0.3, 7),
        'q0.3_z24': nakamoto(0.3, 24),
        'q0.3_z100': nakamoto(0.3, 100),
    }
    checks['nakamoto_reference_q0.1_z5'] = abs(nak['q0.1_z5'] - 0.0009137) < 2e-6

    log('z3')
    z = {}
    for cap in (3, 6, 8):
        z['fin_cap%d_gap%d' % (cap, cap)] = strand_model(18, cap, cap, True)
        z['fin_cap%d_gap%d' % (cap, cap - 1)] = strand_model(18, cap, cap - 1, True)
    z['r872_unfinalized_cap3_gap3'] = strand_model(18, 3, 3, False)
    z['symbolic_gap_ge_cap'] = symbolic_lemma()
    expected = {
        'fin_cap3_gap3': 'unsat', 'fin_cap3_gap2': 'sat',
        'fin_cap6_gap6': 'unsat', 'fin_cap6_gap5': 'sat',
        'fin_cap8_gap8': 'unsat', 'fin_cap8_gap7': 'sat',
        'r872_unfinalized_cap3_gap3': 'sat',
        'symbolic_gap_ge_cap': 'unsat',
    }
    checks['z3_matches_expected'] = z == expected

    log('monte carlo')
    cells = []
    for lam in LAMBDAS:
        trace = make_trace(lam, SEED + int(lam * 1000))
        for fin in FINALITY:
            for hr in RECEIPT_DELAY:
                row = {'lambda_per_block': lam, 'finality_blocks': fin, 'receipt_headers': hr}
                for name, pol in POLICIES.items():
                    row[name] = simulate(pol, trace, fin, hr)
                cells.append(row)
        log('  lambda %.1f done' % lam)

    def cell(lam, fin, hr):
        for c in cells:
            if c['lambda_per_block'] == lam and c['finality_blocks'] == fin and c['receipt_headers'] == hr:
                return c
        raise KeyError((lam, fin, hr))

    strand = {n: sum(c[n]['stranded'] for c in cells) for n in POLICIES}
    checks['r872_strands_under_rollback'] = strand['r872'] > 0
    checks['r873_zero_strands'] = strand['r873'] == 0
    checks['r874_zero_strands'] = strand['r874'] == 0
    key = cell(2.0, 100, 7)
    checks['r873_throttled_l2_d100'] = key['r873']['served_fraction'] < 0.2
    checks['r874_serves_l2_all'] = all(cell(2.0, fin, hr)['r874']['served_fraction'] > 0.95
                                       for fin in FINALITY for hr in RECEIPT_DELAY)
    checks['r874_dominates_r873'] = all(c['r874']['served_fraction'] >= c['r873']['served_fraction'] - 0.02
                                        for c in cells)
    med_scan = statistics.median(c['r874']['restore_epochs_derived'] for c in cells)

    status = 'PASS' if all(checks.values()) else 'FAIL'
    verdict = ('R873-F4: the e-F_fin<=6 cap is safe (Z3 unsat when restore gap >= cap; symbolic lemma unsat; gap cap-1 sat) '
               'but limits a wallet to 6 opens per finality window. At 2 invoices/block, D=100, 7-header receipts, '
               'served R8.7.2/R8.7.3/R8.7.4 = %.3f/%.3f/%.3f. Stranded coins over all cells with 30%% double-spending payers: '
               '%d/%d/%d. R8.7.4 (single cap e-F_fin<=1024, restore gap 1024, 0 consensus bytes) keeps 0 strands; '
               'median restore derives %d epochs. Reorg success q=0.3: z=7 %.4f, z=24 %.2e, z=100 %.2e.') % (
        key['r872']['served_fraction'], key['r873']['served_fraction'], key['r874']['served_fraction'],
        strand['r872'], strand['r873'], strand['r874'], int(med_scan),
        nak['q0.3_z7'], nak['q0.3_z24'], nak['q0.3_z100'])
    out = {
        'finding': '0413-R873-F4',
        'scope': 'Abstract signer/restore model; every invoice paid; attacker payers double-spend after receipt and before finality; refused requests go to the stateless fallback. Unpaid-invoice reissue rules not modeled.',
        'policies': POLICIES,
        'blocks': BLOCKS,
        'p_attacker': P_ATTACKER,
        'nakamoto': nak,
        'z3': z,
        'z3_expected': expected,
        'stranded_total': strand,
        'r874_median_restore_epochs_derived': med_scan,
        'cells': cells,
        'checks': checks,
        'status': status,
        'verdict': verdict,
        'weight_units': 0,
        'runtime_s': round(time.time() - T0, 3),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print(status + ': ' + verdict)
    log('done')
    return 0 if status == 'PASS' else 1


if __name__ == '__main__':
    sys.exit(main())

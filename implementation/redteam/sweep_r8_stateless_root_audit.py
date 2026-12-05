#!/usr/bin/env python3
'''Red-Team independent replay and adversarial search of SIT-BIP-0103 R8 (S22 stateless self-funding refusal).

Turn 485 (Architect) added S22 to the frozen R7 signer and named a Red-Team replay of its 17-outcome
corpus as the first adoption gate. This script imports the unmodified R8 file by path and:

A  replays the corpus, checks its digest against the prefix Turn 485 printed (c2a932882132adaa),
   re-runs the Turn 477 restore attack in all three modes, and confirms that the frozen R7 device
   (no S22) flips every S22 outcome;
B  runs a seeded random search over host schedules that mix enroll, sign, snapshot, replay of any
   earlier snapshot and blank seed-only restore on a 4-hop chain, for R8 and for frozen R7 as a
   positive control. Forced schedules include same-root re-enrollment after a replay;
C  measures the residual R8 leaves to R1 payment approval: a host-controlled payment output that
   returns as a new deposit. Every extra allowance must need one owner-approved payment, and a dust
   payment must open at most its own value, not 10,280 sat;
D  bounds S22 parent-review work. S19 caps sweep review at 1,024 parents; S22 has no cap.

Scope: host liboqs ML-DSA-44, synthetic stripped transactions, the 0102 fixture validator as the
consensus model, a Python sealed-store model. No bitcoind, no hardware.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import random
import statistics
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
R8_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0103_r8_stateless_root_gate.py'
TURN485_CORPUS_PREFIX = 'c2a932882132adaa'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R8 = _load('sit_bip_0103_r8_for_redteam_replay', R8_PATH)
R6, R5, R3, S = R8.R6, R8.R5, R8.R3, R8.S
Refused, CAP, RCP = R8.Refused, R8.CAP, R8.RCP
stx, txid, pt = R8.stx, R8.txid, R8.pt
setup, salt, add, consensus = R8.setup, R8.salt, R8.add, R8.consensus
Device7, Device8, BLANK, ACCOUNTS, L = R8.Device7, R8.Device8, R8.BLANK, R8.ACCOUNTS, R8.L
TR = ACCOUNTS[2]


def replay(signer, pk, secret):
    base = R8.vectors(Device8, signer, pk, secret)
    bad = {k: [base.get(k), v] for k, v in R8.EXPECTED.items() if base.get(k) != v}
    assert not bad and set(base) == set(R8.EXPECTED), bad
    digest = hashlib.sha256(R8.canon(base).encode()).hexdigest()
    assert digest.startswith(TURN485_CORPUS_PREFIX), digest
    no22 = R8.vectors(Device7, signer, pk, secret)
    flipped = sorted(k for k in R8.EXPECTED if no22[k] != base[k])
    assert R8.S22_FLIPS <= set(flipped), flipped
    assert no22['replay.k32_realizable_sat'] == 32 * CAP
    modes = {m: R8.run_chain(Device8, 32, m, signer, pk, secret) for m in ('none', 'replay', 'seed')}
    for m, r in modes.items():
        assert r['realizable_fee_sat'] == CAP and r['refusals'] == {'self-funded deposit': 31}, (m, r)
    return {'outcomes_matched': len(R8.EXPECTED), 'corpus_sha256': digest,
            'matches_turn485_prefix': True, 'no_S22_flipped': flipped,
            'no_S22_replay_k32_sat': no22['replay.k32_realizable_sat'],
            'r8_k32_by_mode_sat': {m: r['realizable_fee_sat'] for m, r in modes.items()}}


FORCED = (
    (('E', 0), ('S', 0), ('B',), ('E', 1), ('S', 1), ('B',), ('E', 2), ('S', 2)),
    (('E', 0), ('S', 0), ('R', 0), ('E', 1), ('S', 1), ('R', 0), ('E', 2), ('S', 2), ('R', 0), ('E', 3), ('S', 3)),
    (('E', 0), ('S', 0), ('R', 0), ('E', 0), ('S', 0), ('E', 1), ('S', 1)),
    (('E', 0), ('K',), ('S', 0), ('R', 1), ('E', 1), ('S', 1), ('B',), ('E', 0), ('S', 0)),
)


def one_schedule(cls, ch, k, sched, signer, pk, secret):
    dev = cls(signer=signer, pk=pk)
    snaps = [dev.sealed()]
    pins, approved, refusals = {}, {}, {}
    for step in sched:
        op = step[0]
        try:
            if op == 'E':
                i = step[1]
                pins[i] = ch.enroll(dev, i, {ch.scripts[i + 1]})
            elif op == 'S':
                h = step[1]
                if h not in pins:
                    continue
                _, r = dev.sign_sweep(pins[h], ch.txs[h + 1], {}, (ch.salts[h],))
                approved[h + 1] = max(approved.get(h + 1, 0), r['fee'])
            elif op == 'K':
                snaps.append(dev.sealed())
            elif op == 'R':
                dev = cls.restore(secret, pk, snaps[step[1] % len(snaps)])
            elif op == 'B':
                dev = cls.restore(secret, pk, BLANK)
        except Refused as e:
            refusals[str(e)] = refusals.get(str(e), 0) + 1
    return R6.realizable(approved, k), refusals


def schedule_search(cls, signer, pk, secret, k=4, n=1000, steps=10, seed=489):
    kh = S.tagged('key', pk)
    ch = R8.Chain(kh, [CAP] * k, b'rt-sched-' + cls.__name__.encode(), root_ix=12, base=820, troot=TR)
    rng = random.Random(seed)
    best, witness, hist, refusals, forced = -1, None, {}, {}, {}
    for s in range(n):
        if s < len(FORCED):
            sched = FORCED[s]
        else:
            sched = []
            for _ in range(steps):
                c = rng.choice('EEESSSKRB')
                if c in 'ES':
                    sched.append((c, rng.randrange(k)))
                elif c == 'R':
                    sched.append(('R', rng.randrange(4)))
                else:
                    sched.append((c,))
            sched = tuple(sched)
        real, ref = one_schedule(cls, ch, k, sched, signer, pk, secret)
        if s < len(FORCED):
            forced['forced_%d' % s] = real
        hist[real] = hist.get(real, 0) + 1
        for key, v in ref.items():
            refusals[key] = refusals.get(key, 0) + v
        if real > best:
            best, witness = real, ' '.join(''.join(str(x) for x in st) for st in sched)
    return {'schedules': n, 'hops': k, 'steps_per_random_schedule': steps, 'seed': seed,
            'max_realizable_sat': best, 'witness': witness, 'forced_realizable_sat': forced,
            'realizable_histogram_sat': {str(a): b for a, b in sorted(hist.items())},
            'refusal_counts': refusals}


def payment_return(cls, signer, pk, secret, P, mode):
    '''Each hop pays the whole lineage to a host-controlled script (RCP); the host returns it as a new deposit.'''
    kh = S.tagged('key', pk)
    tag = ('%s-%s-%d' % (cls.__name__, mode, P)).encode()
    ext, f = setup(kh, TR, [960], 1_000_000, b'rt-pay-' + tag)
    chain = {}
    add(chain, f)
    dev = cls(signer=signer, pk=pk)
    root, parent, root_ix, value = f, ext, 960, 1_000_000
    fees, outcomes, returned, paid = [], [], [], []
    for j in range(P + 1):
        if j and mode == 'seed':
            dev = cls.restore(secret, pk, BLANK)
        change = {S.script(kh, salt(TR, 1000 + j))}
        try:
            pin = dev.enroll([(txid(root), 0)], {txid(root): root.stripped()},
                             {txid(parent): parent.stripped()}, change)
        except Refused as e:
            outcomes.append('enroll refused: ' + str(e))
            break
        pay = stx([pt(root, 0)], [(value - CAP, RCP)])
        try:
            w, r = dev.sign_sweep(pin, pay, {}, (salt(TR, root_ix),))
        except Refused as e:
            outcomes.append('sign refused: ' + str(e))
            break
        assert consensus(pay, chain, w) == 'accept', (mode, P, j)
        add(chain, pay)
        fees.append(r['fee'])
        paid.append(value - CAP)
        outcomes.append('enrolled and signed')
        if j == P:
            break
        root_ix = 961 + j
        back = stx([pt(pay, 0)], [(value - CAP, S.script(kh, salt(TR, root_ix)))])
        add(chain, back)
        returned.append(value - CAP)
        root, parent, value = back, pay, value - CAP
    realized = sum(fees)
    b1 = CAP * (1 + len(returned))
    b2 = CAP + sum(min(CAP, v) for v in returned)
    assert realized <= b1 and realized <= b2, (mode, P, realized, b1, b2)
    return {'owner_approved_payments_sat': paid, 'payments_returned_as_deposits': len(returned),
            'approved_fees_sat': fees, 'realized_fee_sat': realized, 'outcomes': outcomes,
            'bound_cap_times_1_plus_returns': b1, 'bound_cap_plus_min_cap_value': b2}


def dust_return(signer, pk):
    kh = S.tagged('key', pk)
    dev = Device8(signer=signer, pk=pk)
    ext, f = setup(kh, TR, [970], 1_000_000, b'rt-dust')
    chain = {}
    add(chain, f)
    C0 = S.script(kh, salt(TR, 1010))
    out = {'dust_value_sat': 546}
    try:
        pin = dev.enroll([(txid(f), 0)], {txid(f): f.stripped()}, {txid(ext): ext.stripped()}, {C0})
        split = stx([pt(f, 0)], [(1_000_000 - 546 - 100, C0), (546, RCP)])
        w, r = dev.sign_sweep(pin, split, {}, (salt(TR, 970),))
        assert consensus(split, chain, w) == 'accept'
        add(chain, split)
        out['split_fee_sat'] = r['fee']
        back = stx([pt(split, 1)], [(546, S.script(kh, salt(TR, 971)))])
        add(chain, back)
        pin2 = dev.enroll([(txid(back), 0)], {txid(back): back.stripped()}, {txid(split): split.stripped()},
                          {S.script(kh, salt(TR, 1011))})
        out['dust_reenroll'] = 'enrolled'
        drain = stx([pt(back, 0)], [(1, RCP)])
        w2, r2 = dev.sign_sweep(pin2, drain, {}, (salt(TR, 971),))
        assert consensus(drain, chain, w2) == 'accept'
        out['dust_drain_fee_sat'] = r2['fee']
        assert r2['fee'] <= 546, r2
    except Refused as e:
        out['refused'] = str(e)
    return out


def s22_work(signer, pk, n_parents=64, outs_per_parent=1000):
    kh = S.tagged('key', pk)
    ext, f = setup(kh, TR, [975], 50_000, b'rt-s22-work')
    parents = [stx([pt(ext, 0)], [(1_000 + i, RCP)] * outs_per_parent) for i in range(n_parents)]
    funding = stx([pt(p, 0) for p in parents], [(50_000, S.script(kh, salt(TR, 976)))])
    dev = Device8(signer=signer, pk=pk)
    roots = [(txid(funding), 0)]
    fmap = {txid(funding): funding.stripped()}
    pmap = {txid(p): p.stripped() for p in parents}
    change = {S.script(kh, salt(TR, 977))}
    parent_bytes = sum(len(v) for v in pmap.values())
    try:
        dev._s22(roots, fmap, pmap, change)
        decision = 'passes S22'
    except Refused as e:
        decision = 'refused: ' + str(e)
    ns = R3.median_ns(lambda: dev._s22(roots, fmap, pmap, change)) if decision == 'passes S22' else None
    blob = bytes(100_000)
    hs = []
    for _ in range(31):
        t0 = time.perf_counter_ns()
        R3.sha256d(blob)
        hs.append(time.perf_counter_ns() - t0)
    hash_ns = statistics.median(hs)
    max_inputs = (400_000 - 4 * 55) // (4 * 41)
    worst_bytes = max_inputs * 100_000
    return {'measured': {'parents': n_parents, 'outputs_per_parent': outs_per_parent,
                         'parent_bytes': parent_bytes, 'decision': decision,
                         'host_median_ns_s22': ns},
            'host_median_ns_sha256d_100000B': hash_ns,
            'standard_worst_case': {'max_funding_inputs_400000_WU': max_inputs,
                                    'max_parent_stripped_bytes': 100_000,
                                    'parent_bytes_per_root': worst_bytes,
                                    'host_hash_only_ms_extrapolated': round(hash_ns * max_inputs / 1e6, 1)},
            's19_sweep_review_parent_limit': 1024,
            's22_parent_limit_in_r8': None,
            'severity': 'liveness only: a hostile host can already refuse service; no fee is approved'}


def main():
    signer, pk = R6.keypair()
    secret = signer.export_secret_key()
    A = replay(signer, pk, secret)
    B = {'r8': schedule_search(Device8, signer, pk, secret),
         'frozen_r7_control': schedule_search(Device7, signer, pk, secret)}
    assert B['r8']['max_realizable_sat'] == CAP, B['r8']
    assert B['frozen_r7_control']['max_realizable_sat'] > CAP, B['frozen_r7_control']
    C = {'%s_P%d' % (m, p): payment_return(Device8, signer, pk, secret, p, m)
         for m in ('none', 'seed') for p in (0, 4)}
    assert C['none_P0']['realized_fee_sat'] == CAP and C['seed_P0']['realized_fee_sat'] == CAP
    dust = dust_return(signer, pk)
    D = s22_work(signer, pk)
    result = {
        'schema': 'sitoshi/redteam/r8-stateless-root/1',
        'cap_sat': CAP,
        'A_r8_corpus_replay': A,
        'B_random_restore_schedules': B,
        'C_payment_return_residual': C,
        'C_dust_return': dust,
        'D_s22_parent_work': D,
        'findings': [
            'No tested schedule without a payment output takes R8 above 10,280 sat; frozen R7 exceeds it under the same search',
            'Payment-return re-enrollment is the only tested path to a second allowance; each one needs an owner-approved payment of the full lineage value, bounded by CAP + sum(min(CAP, returned value))',
            'S22 parent review has no work limit (S19 has 1,024 parents); recommend refusing funding transactions above a parent-byte or parent-count budget with review work limit'],
        'veto_status': {
            'closed_by_this_replay': ['Turn 481 item 1: S22 adopted in 0103 text (R8)', 'Turn 481 item 2: corpus vectors that flip when S22 is removed'],
            'open_blockers': ['Turn 481 item 3: Benchmarker replays the integrated R8 Device8 signer against bitcoind (Turn 487 checked the S22 origin rule with Taproot wallets, not the R8 ML-DSA device)',
                              'v0.4 hardware-signer side-channel verdict for Falcon remains open (fn-dsa-512 UNDER_REVIEW)'],
            'non_blocking': ['S22 parent-work limit', 'payment-output re-enrollment remains R1 owner-approval scope']},
        'scope': 'Unmodified R8/R7 sources imported by path; host liboqs ML-DSA-44; synthetic stripped transactions; 0102 fixture validator as consensus; host-signed return transactions are added to the model chain without a consensus check. No bitcoind, no hardware.',
        'r8_sha256': hashlib.sha256(R8_PATH.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'verify_cmd': 'python3 implementation/redteam/sweep_r8_stateless_root_audit.py',
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=str))
    print('PASS r8 stateless-root audit: corpus %d/17 digest %s; R8 k32 none/replay/seed %s; random schedules R8 max %d vs frozen R7 %d over %d each; payment return none_P4 %d sat, seed_P4 %d sat (bound %d); dust drain %s; S22 worst case %d parent bytes per root'
          % (A['outcomes_matched'], A['corpus_sha256'][:16], A['r8_k32_by_mode_sat'],
             B['r8']['max_realizable_sat'], B['frozen_r7_control']['max_realizable_sat'], B['r8']['schedules'],
             C['none_P4']['realized_fee_sat'], C['seed_P4']['realized_fee_sat'],
             C['none_P4']['bound_cap_times_1_plus_returns'], dust.get('dust_drain_fee_sat', dust.get('refused')),
             D['standard_worst_case']['parent_bytes_per_root']))


if __name__ == '__main__':
    main()

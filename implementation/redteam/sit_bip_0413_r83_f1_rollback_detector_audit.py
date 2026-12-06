#!/usr/bin/env python3
"""Red-Team 0413-R83-F1: what actually sets SIT-BIP-0413 R8.3's restore taint?

R8.3 (Turn 1362) rule 5: "After any restore, the R8.2 restore taint blocks every
RESERVE until the external journal has been resynced." In the R8.3 model the
taint bit is set by the environment at the STALE RESTORE event, and the external
journal is assigned the exact pre-restore lock table. R8.3's own no-taint control
already double-signs, so safety rests entirely on that bit, yet the draft names
no detector.

This audit replaces the oracle with concrete detectors and realistic rollbacks
(VM / filesystem snapshot, phone OS restore, cloud-synced journal, a backup set
that holds both journals):

  V0 oracle taint, sync external journal          (R8.3 as modelled; control)
  V1 whole-image rollback, local journal only     (no external witness)
  V2 external journal replicated asynchronously   (taint iff ext.gen > local.gen)
  V3 external journal written before signing, but inside the same backup set
  V4 external journal written before signing, on a separate device
  V5 hardware-signer NV guard, per key            (all host state may roll back)
  V6 hardware-signer NV guard, atomic set         (R8.3 rule 1 moved into the signer)

Explicit-state BFS over all interleavings of 2 payments with 1 backup and
1 rollback at any point; Z3 proves the V6 signer invariant inductive under
arbitrary host rollback, with ablations; exact forgery work after one
double-sign for Lamport-SHA256 (R8.2 reference OTS) and WOTS+ (n=16, w=16).
Wallet rule only; no consensus bytes change.
"""
import hashlib
import json
import math
import os
import statistics
import sys
from collections import deque

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
NK = 2
MAX_ATT = 2

VARIANTS = {
    'V0_r83_oracle_taint': dict(detect='oracle', ext='sync', ext_rolls=False, signer=None),
    'V1_image_rollback_local_only': dict(detect='none', ext='none', ext_rolls=False, signer=None),
    'V2_async_external_journal': dict(detect='gen', ext='async', ext_rolls=False, signer=None),
    'V3_sync_external_same_backup': dict(detect='gen', ext='sync', ext_rolls=True, signer=None),
    'V4_sync_external_separate': dict(detect='gen', ext='sync', ext_rolls=False, signer=None),
    'V5_signer_nv_per_key': dict(detect='none', ext='none', ext_rolls=True, signer='key'),
    'V6_signer_nv_atomic_set': dict(detect='none', ext='none', ext_rolls=True, signer='set'),
}
# (any double-sign, any deadlock-or-stranded key); None = not asserted
EXPECT = {
    'V0_r83_oracle_taint': (False, False),
    'V1_image_rollback_local_only': (True, None),
    'V2_async_external_journal': (True, None),
    'V3_sync_external_same_backup': (True, None),
    'V4_sync_external_separate': (False, False),
    'V5_signer_nv_per_key': (False, True),
    'V6_signer_nv_atomic_set': (False, False),
}
SCENARIOS = {
    'same_coin_two_payments': [(0,), (0,)],
    'swap_shared_pair': [(0, 1), (1, 0)],
}
FIELDS = ('L', 'Lg', 'E', 'Eg', 'pend', 'B', 'S', 'reqs', 'em', 'backed', 'rolled', 'taint')


def successors(s, v, inputs):
    base = dict(zip(FIELDS, s))
    L, Lg, E, Eg, pend, B, S, reqs, em, backed, rolled, taint = s

    def mk(**kw):
        d = dict(base)
        d.update(kw)
        return tuple(d[k] for k in FIELDS)

    def write_local(nl, ng):
        if v['ext'] == 'sync':
            return dict(L=nl, Lg=ng, E=nl, Eg=ng)
        if v['ext'] == 'async':
            return dict(L=nl, Lg=ng, pend=True)
        return dict(L=nl, Lg=ng)

    out = []
    for r, (st, i, att) in enumerate(reqs):
        inp = inputs[r]
        has_sig = any(rr == r for _, rr in em)

        def setreq(t, r=r):
            rq = list(reqs)
            rq[r] = t
            return tuple(rq)

        if st == 'I':
            if taint or (not has_sig and att >= MAX_ATT):
                continue
            natt = att if has_sig else att + 1  # resuming the same digest is free
            if all(L[k] in (None, r) for k in inp):
                nl = list(L)
                for k in inp:
                    nl[k] = r
                out.append((f'RESERVE r{r} {list(inp)}',
                            mk(reqs=setreq(('H', 0, natt)), **write_local(tuple(nl), Lg + 1))))
            elif not has_sig:
                out.append((f'refuse r{r}', mk(reqs=setreq(('I', 0, natt)))))
        elif st == 'H':
            k = inp[i]
            nS, ok = S, True
            if v['signer'] == 'key':
                ok = S[k] in (None, r)
                if ok:
                    t = list(S)
                    t[k] = r
                    nS = tuple(t)
            elif v['signer'] == 'set' and i == 0:
                ok = all(S[kk] in (None, r) for kk in inp)
                if ok:
                    t = list(S)
                    for kk in inp:
                        t[kk] = r
                    nS = tuple(t)
            if ok:
                nreq = ('D', 0, att) if i + 1 == len(inp) else ('H', i + 1, att)
                out.append((f'sign r{r} k{k}', mk(reqs=setreq(nreq), S=nS, em=em | {(k, r)})))
            elif not has_sig:
                nl = tuple(None if o == r else o for o in L)
                out.append((f'signer refuses r{r}; release', mk(reqs=setreq(('I', 0, att)), **write_local(nl, Lg + 1))))
    if pend:
        out.append(('external journal catches up', mk(E=L, Eg=Lg, pend=False)))
    if taint:
        out.append(('resync from external journal', mk(L=E, Lg=Eg, taint=False)))
    if not backed:
        out.append(('BACKUP snapshot', mk(B=(L, Lg, E, Eg), backed=True)))
    elif not rolled:
        bl, blg, be, beg = B
        nE, nEg = (be, beg) if v['ext_rolls'] else (E, Eg)
        rq = tuple(('I', 0, a) if st == 'H' else (st, i, a) for st, i, a in reqs)
        if v['detect'] == 'oracle':
            t = True
        elif v['detect'] == 'gen':
            t = nEg > blg
        else:
            t = False
        out.append(('ROLLBACK to snapshot ' + ('(taint)' if t else '(undetected)'),
                    mk(L=bl, Lg=blg, E=nE, Eg=nEg, pend=False, reqs=rq, rolled=True, taint=t)))
    return out


def double(em):
    by = {}
    for k, r in em:
        by.setdefault(k, set()).add(r)
    return any(len(x) > 1 for x in by.values())


def trace(parent, s):
    out = []
    while parent[s] is not None:
        p, lab = parent[s]
        out.append(lab)
        s = p
    return out[::-1][:20]


def explore(v, inputs, cap=2_000_000):
    none = tuple([None] * NK)
    init = (none, 0, none, 0, False, None, none, tuple(('I', 0, 0) for _ in inputs),
            frozenset(), False, False, False)
    parent = {init: None}
    q = deque([init])
    res = dict(states=0, double_sign=False, double_trace=None, deadlock=False, deadlock_trace=None,
               stranded=False, stranded_trace=None, terminals=0, min_done=None, max_done=None)
    while q:
        s = q.popleft()
        res['states'] += 1
        if res['states'] > cap:
            raise RuntimeError('state cap exceeded')
        reqs, em = s[7], s[8]
        if not res['double_sign'] and double(em):
            res['double_sign'], res['double_trace'] = True, trace(parent, s)
        succ = successors(s, v, inputs)
        if not succ:
            res['terminals'] += 1
            done = sum(1 for st, _, _ in reqs if st == 'D')
            res['min_done'] = done if res['min_done'] is None else min(res['min_done'], done)
            res['max_done'] = done if res['max_done'] is None else max(res['max_done'], done)
            if not res['deadlock'] and any(st == 'H' for st, _, _ in reqs):
                res['deadlock'], res['deadlock_trace'] = True, trace(parent, s)
            if not res['stranded'] and any(reqs[r][0] != 'D' for _, r in em):
                res['stranded'], res['stranded_trace'] = True, trace(parent, s)
        for lab, ns in succ:
            if ns not in parent:
                parent[ns] = (s, lab)
                q.append(ns)
    return res


def z3_signer(R=4, W=16):
    O = [z3.BitVec(f'o{r}', W) for r in range(R)]  # signer NV ownership (not rollbackable)
    G = [z3.BitVec(f'g{r}', W) for r in range(R)]  # signatures emitted per request
    X = z3.BitVec('x', W)
    m = z3.BitVec('m', W)
    Lh = z3.BitVec('host_local', W)
    Eh = z3.BitVec('host_ext', W)

    def inv(Os, Gs):
        c = []
        for i in range(R):
            c.append(Gs[i] & ~Os[i] == 0)
            for j in range(i + 1, R):
                c.append(Os[i] & Os[j] == 0)
        return z3.And(c)

    def others(Os, r):
        acc = z3.BitVecVal(0, W)
        for j in range(R):
            if j != r:
                acc = acc | Os[j]
        return acc

    def setv(arr, r, val):
        return [val if j == r else arr[j] for j in range(R)]

    single = z3.And(m != 0, m & (m - 1) == 0)

    def check(guard, upd):
        verdict = 'unsat'
        for r in range(R):
            O2, G2 = upd(r)
            s = z3.Solver()
            s.add(inv(O, G), guard(r), z3.Not(inv(O2, G2)))
            if s.check() == z3.sat:
                verdict = 'sat'
        return verdict

    out = {}
    out['signer_grant_set_all_free'] = check(
        lambda r: z3.And(z3.Or(O[r] == 0, O[r] == X), X & others(O, r) == 0), lambda r: (setv(O, r, X), G))
    out['signer_sign_owned_key'] = check(
        lambda r: z3.And(single, m & ~O[r] == 0), lambda r: (O, setv(G, r, G[r] | m)))
    out['host_rollback_any_local_and_external'] = check(
        lambda r: z3.And(Lh == Lh, Eh == Eh), lambda r: (O, G))
    s = z3.Solver()
    s.add(inv(O, G), z3.Not(z3.And([G[i] & G[j] == 0 for i in range(R) for j in range(i + 1, R)])))
    out['invariant_implies_one_signer_per_key'] = str(s.check())
    zero = z3.BitVecVal(0, W)
    out['ablation_signer_nv_rolled_back'] = check(
        lambda r: z3.BoolVal(True), lambda r: ([zero] * R, G))
    out['ablation_grant_without_all_free'] = check(
        lambda r: O[r] == 0, lambda r: (setv(O, r, X), G))
    out['ablation_sign_unowned_key'] = check(
        lambda r: single, lambda r: (O, setv(G, r, G[r] | m)))
    return out


def nibbles(b):
    out = []
    for x in b:
        out += [x >> 4, x & 15]
    return out


def wots_digits(msg16):
    d = nibbles(msg16)
    cs = sum(15 - x for x in d) << 4
    return d + nibbles(cs.to_bytes(2, 'big'))[:3]


def wots_forge_count(m1, m2):
    a = [min(x, y) for x, y in zip(wots_digits(m1), wots_digits(m2))]
    dist = [1]
    for ai in a[:32]:
        width = 16 - ai
        pre = [0]
        for x in dist:
            pre.append(pre[-1] + x)
        new = [0] * (len(dist) + width - 1)
        for sidx in range(len(new)):
            lo, hi = max(0, sidx - width + 1), min(sidx, len(dist) - 1)
            if lo <= hi:
                new[sidx] = pre[hi + 1] - pre[lo]
        dist = new
    total = 0
    for sidx, c in enumerate(dist):
        if c and all(x >= y for x, y in zip(nibbles((sidx << 4).to_bytes(2, 'big'))[:3], a[32:])):
            total += c
    return total


def ots_double_sign_price(pairs=1000):
    lam, wots = [], []
    for i in range(pairs):
        d1 = hashlib.sha256(b'sitoshi-r83f1-parent-A' + i.to_bytes(4, 'big')).digest()
        d2 = hashlib.sha256(b'sitoshi-r83f1-parent-B' + i.to_bytes(4, 'big')).digest()
        lam.append(256 - bin(int.from_bytes(d1, 'big') ^ int.from_bytes(d2, 'big')).count('1'))
        wots.append(128 - math.log2(wots_forge_count(d1[:16], d2[:16])))
    ctl = hashlib.sha256(b'sitoshi-r83f1-control').digest()[:16]
    single_wots = 128 - math.log2(wots_forge_count(ctl, ctl))
    return dict(pairs=pairs,
                lamport_sha256=dict(single_sig_bits=256, double_sig_classical_bits_median=statistics.median(lam),
                                    double_sig_classical_bits_min=min(lam),
                                    double_sig_grover_bits_median=statistics.median(lam) / 2,
                                    double_sig_grover_bits_min=min(lam) / 2),
                wots_n16_w16=dict(single_sig_bits=round(single_wots, 3),
                                  double_sig_classical_bits_median=round(statistics.median(wots), 3),
                                  double_sig_classical_bits_min=round(min(wots), 3),
                                  double_sig_grover_bits_median=round(statistics.median(wots) / 2, 3),
                                  double_sig_grover_bits_min=round(min(wots) / 2, 3)),
                model='attacker sees both signatures and grinds its own transaction digest; Lamport: digest must match at every agreeing bit; WOTS+: every chain digit and checksum digit >= per-chain minimum (exact DP)')


def signer_nv_bytes():
    rows = {}
    for n_keys in (1000, 10000, 100000):
        for n_in in (1, 16):
            slots = 8
            rows[f'keys{n_keys}_inputs{n_in}'] = dict(bitmap_B=(n_keys + 7) // 8, inflight_slots=slots,
                                                       slot_B=33 + 4 * n_in,
                                                       total_B=(n_keys + 7) // 8 + slots * (33 + 4 * n_in))
    return rows


def r83_replay():
    try:
        sys.path.insert(0, os.path.join(REPO, 'specs', 'drafts'))
        import sit_bip_0413_r8_3_atomic_set_reservation as R83
    except Exception as e:  # noqa: BLE001
        return dict(loaded=False, error=repr(e))
    rep = dict(loaded=True)
    for p in ('P4_r83_atomic', 'P4_r83_no_taint_control'):
        r = R83.explore(R83.POLICIES[p], [(0, 1), (1, 0)])
        rep[p] = dict(states=r['states'], double_sign=r['s1_violated'])
    rep['oracle'] = 'R8.3 successors(): STALE RESTORE sets tainted=True and ext := pre-restore locks'
    return rep


def main():
    results, failures = {}, []
    for vn, v in VARIANTS.items():
        results[vn] = {sn: explore(v, inp) for sn, inp in SCENARIOS.items()}
        any_double = any(results[vn][s]['double_sign'] for s in SCENARIOS)
        any_stuck = any(results[vn][s]['deadlock'] or results[vn][s]['stranded'] for s in SCENARIOS)
        want_d, want_s = EXPECT[vn]
        if any_double != want_d:
            failures.append(f'{vn} double_sign={any_double} want {want_d}')
        if want_s is not None and any_stuck != want_s:
            failures.append(f'{vn} deadlock/stranded={any_stuck} want {want_s}')
        if vn == 'V6_signer_nv_atomic_set':
            for s in SCENARIOS:
                if (results[vn][s]['min_done'] or 0) < 1:
                    failures.append(f'V6 {s} min_done={results[vn][s]["min_done"]}')
    rep = r83_replay()
    if rep.get('loaded'):
        if rep['P4_r83_atomic']['double_sign'] or not rep['P4_r83_no_taint_control']['double_sign']:
            failures.append('R8.3 replay mismatch')
    z = z3_signer()
    for k, val in z.items():
        want = 'sat' if k.startswith('ablation') else 'unsat'
        if val != want:
            failures.append(f'z3 {k}={val} want {want}')
    ots = ots_double_sign_price()
    if ots['wots_n16_w16']['single_sig_bits'] != 128.0:
        failures.append('WOTS single-signature control != 128 bits')
    reproduced = all(any(results[vn][s]['double_sign'] for s in SCENARIOS)
                     for vn in ('V1_image_rollback_local_only', 'V2_async_external_journal', 'V3_sync_external_same_backup'))
    summary = {vn: {s: dict(states=r['states'], double_sign=r['double_sign'], deadlock=r['deadlock'],
                            stranded=r['stranded'], done=[r['min_done'], r['max_done']])
                    for s, r in sc.items()} for vn, sc in results.items()}
    cex = {vn: {s: dict(double=r['double_trace'], deadlock=r['deadlock_trace'], stranded=r['stranded_trace'])
                for s, r in sc.items() if r['double_trace'] or r['deadlock_trace'] or r['stranded_trace']}
           for vn, sc in results.items()}
    report = dict(audit='Red-Team 0413-R83-F1 restore-taint detector audit',
                  target='specs/drafts/sit_bip_0413_r8_3_atomic_set_reservation.py',
                  verdict='REPRODUCED' if reproduced else 'NOT_REPRODUCED',
                  summary=summary, counterexamples=cex, r83_replay=rep, z3_signer=z,
                  ots_double_sign_price=ots, signer_nv_bytes_computed=signer_nv_bytes(),
                  required_fix=('Rule 5 must name its detector: either (a) an external journal on a separate device, '
                                'acknowledged before any signature, compared by generation at every start, with '
                                'signing refused while it is unreachable (V4), or (b) the hardware signer holds the '
                                'atomic set reservation in rollback-proof memory and refuses any key reserved by another '
                                'digest (V6). A per-key signer guard (V5) prevents double-signs but strands coins.'),
                  scope='Explicit-state model, 2 keys, 2 payments, 2 attempts each (resume free), 1 backup and 1 rollback '
                        'at any point; no crash faults (R8.3 covers them); undeclared live clones are R8.2 residual and out '
                        'of scope; wallet rule; consensus bytes unchanged.',
                  failures=failures, status='PASS' if not failures else 'FAIL')
    print(json.dumps(report, indent=1, sort_keys=True))
    if failures:
        print('FAIL: ' + '; '.join(failures))
        sys.exit(1)
    dbl = [vn.split('_')[0] for vn in VARIANTS if any(results[vn][s]['double_sign'] for s in SCENARIOS)]
    stuck = [vn.split('_')[0] for vn in VARIANTS if any(results[vn][s]['deadlock'] or results[vn][s]['stranded'] for s in SCENARIOS)]
    tot = sum(r['states'] for sc in results.values() for r in sc.values())
    print(f"PASS: 0413-R83-F1 {report['verdict']}; double-sign in {','.join(dbl)}; stranded/deadlock in {','.join(stuck) or 'none'}; "
          f"V4 separate sync journal and V6 signer atomic set safe+live; R8.3 replay {rep.get('loaded')}; "
          f"Z3 signer invariant unsat 4/4, ablations sat 3/3; one double-sign: Lamport median {ots['lamport_sha256']['double_sig_classical_bits_median']} "
          f"classical / {ots['lamport_sha256']['double_sig_grover_bits_median']} Grover bits, WOTS+ median "
          f"{ots['wots_n16_w16']['double_sig_classical_bits_median']} / {ots['wots_n16_w16']['double_sig_grover_bits_median']}; {tot} states")


if __name__ == '__main__':
    main()

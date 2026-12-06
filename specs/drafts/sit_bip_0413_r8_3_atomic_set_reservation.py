#!/usr/bin/env python3
"""SIT-BIP-0413 R8.3 -- atomic set reservation for one-time PQ key inputs.

Question left open by Turn 1352: when two signing requests share a one-time-key
(OTS) input, can a wallet reserve inputs one at a time? Under SIT-BIP-0413 a
second distinct signature under one OTS key discloses it, so the safety
property is per key, not per parent.

R8.3 NORMATIVE WALLET RULE (no consensus bytes change):
  1. A signing request for parent P with OTS input set K(P) and sighash digest
     d(P) acquires K(P) by appending ONE checksummed record
     RESERVE(gen, id(P), d(P), K(P)) and fsyncing it. It is granted iff every
     key in K(P) is free or already reserved by the same (id(P), d(P)). A torn
     record fails its checksum at replay and counts as not granted.
  2. No OTS signature is produced before that record is durable (R8.2 WAL).
  3. If any key in K(P) is reserved by another request, the request is refused
     with zero keys touched. It never waits while holding keys.
  4. A reservation may be released only while no signature exists for it. From
     the first signature on, it is BURNED: its keys may only re-sign d(P) (resume
     after a crash). Fee bumps use R8.2 change-as-anchor.
  5. After any restore, the R8.2 restore taint blocks every RESERVE until the
     external journal has been resynced.

This file model-checks R8.3 against per-input strategies by exhaustive BFS over
all interleavings (with crash and stale-restore faults), proves the R8.3
invariant inductive in Z3 for 4 requests x 16 keys, and checks that dropping
any guard yields a Z3 counterexample.
"""
import json
import sys
from collections import deque

import z3

IDLE, RUN, ABORTING, DONE, ABORT = 'I', 'R', 'X', 'D', 'A'
NKEYS = 3

POLICIES = {
    'P1_seq_sign_release': dict(grant='seq', sign_when='on_acquire', conflict='release', taint=True),
    'P2_seq_sign_hold': dict(grant='seq', sign_when='on_acquire', conflict='hold', taint=True),
    'P3_seq_trylock_then_sign': dict(grant='seq', sign_when='after_all', conflict='release', taint=True),
    'P4_r83_atomic': dict(grant='atomic', sign_when='after_all', conflict='refuse_empty', taint=True),
    'P4_r83_no_taint_control': dict(grant='atomic', sign_when='after_all', conflict='refuse_empty', taint=False),
}

SCENARIOS = {
    'swap_shared_pair': [(0, 1), (1, 0)],
    'three_cycle': [(0, 1), (1, 2), (2, 0)],
    'shared_single_same_order': [(0, 1), (1, 2)],
    'disjoint_pair': [(0, 1), (2,)],
}
# Largest number of parents that can be released without two different
# signatures under one OTS key.
OPTIMUM = {'swap_shared_pair': 1, 'three_cycle': 1, 'shared_single_same_order': 1, 'disjoint_pair': 2}


def successors(state, pol, inputs, maxc, maxr, retries):
    locks, ext, reqs, emitted, crashes, restores, tainted = state
    out = []
    for r, (st, idx, starts) in enumerate(reqs):
        inp = inputs[r]
        n = len(inp)

        def put(label, nreq, nl=None, nem=None):
            rq = list(reqs)
            rq[r] = nreq
            out.append((label, (tuple(locks if nl is None else nl), ext, tuple(rq),
                                emitted if nem is None else nem, crashes, restores, tainted), False))

        def finish_abort():
            return (IDLE, 0, starts) if starts < 1 + retries else (ABORT, 0, starts)

        if st == IDLE:
            if starts < 1 + retries:
                put(f'start r{r}', (RUN, 0, starts + 1))
        elif st == RUN:
            if idx < n:
                if tainted:
                    continue
                if pol['grant'] == 'seq':
                    k = inp[idx]
                    o = locks[k]
                    if o is None or o == r:
                        nl = list(locks)
                        nl[k] = r
                        if pol['sign_when'] == 'on_acquire':
                            nreq = (DONE, 0, starts) if idx + 1 == n else (RUN, idx + 1, starts)
                            put(f'acquire+sign r{r} k{k}', nreq, nl, emitted | {(k, r)})
                        else:
                            put(f'acquire r{r} k{k}', (RUN, idx + 1, starts), nl)
                    elif pol['conflict'] == 'release':
                        put(f'conflict r{r} on k{k} -> releasing', (ABORTING, 0, starts))
                    # 'hold': wait, no transition
                else:
                    if all(locks[k] in (None, r) for k in inp):
                        nl = list(locks)
                        for k in inp:
                            nl[k] = r
                        put(f'RESERVE r{r} {list(inp)}', (RUN, n, starts), nl)
                    else:
                        put(f'refuse r{r} (0 keys touched)', finish_abort())
            else:
                k = inp[idx - n]
                nreq = (DONE, 0, starts) if idx + 1 == 2 * n else (RUN, idx + 1, starts)
                put(f'sign r{r} k{k}', nreq, None, emitted | {(k, r)})
        elif st == ABORTING:
            held = [k for k in inp if locks[k] == r]
            if held:
                nl = list(locks)
                nl[held[0]] = None
                put(f'release r{r} k{held[0]}', (ABORTING, 0, starts), nl)
            else:
                put(f'aborted r{r}', finish_abort())
    if tainted:
        out.append(('resync external journal', (ext, None, reqs, emitted, crashes, restores, False), False))
    if crashes < maxc:
        rq = tuple((RUN, 0, s) if st == RUN else (st, i, s) for st, i, s in reqs)
        out.append(('CRASH', (locks, ext, rq, emitted, crashes + 1, restores, tainted), True))
    if restores < maxr:
        rq = tuple((IDLE, 0, s - 1) if st in (RUN, ABORTING) else (st, i, s) for st, i, s in reqs)
        nl = tuple([None] * len(locks))
        if pol['taint']:
            out.append(('STALE RESTORE (taint)', (nl, locks, rq, emitted, crashes, restores + 1, True), True))
        else:
            out.append(('STALE RESTORE (no taint)', (nl, None, rq, emitted, crashes, restores + 1, False), True))
    return out


def trace(parent, s):
    labels = []
    while parent[s] is not None:
        p, lab = parent[s]
        labels.append(lab)
        s = p
    return labels[::-1]


def s1_violated(emitted):
    by_key = {}
    for k, r in emitted:
        by_key.setdefault(k, set()).add(r)
    return any(len(v) > 1 for v in by_key.values())


def explore(pol, inputs, maxc=1, maxr=1, retries=1, cap=3_000_000):
    init = (tuple([None] * NKEYS), None, tuple((IDLE, 0, 0) for _ in inputs), frozenset(), 0, 0, False)
    parent = {init: None}
    q = deque([init])
    res = dict(states=0, transitions=0, s1_violated=False, s1_trace=None, deadlock=False,
               deadlock_trace=None, s3_violated=False, terminal_states=0, min_done=None,
               max_done=None, zero_done_trace=None)
    while q:
        s = q.popleft()
        res['states'] += 1
        if res['states'] > cap:
            raise RuntimeError('state cap exceeded')
        locks, ext, reqs, emitted, *_ = s
        if s1_violated(emitted) and not res['s1_violated']:
            res['s1_violated'] = True
            res['s1_trace'] = trace(parent, s)
        for r, (st, _, _) in enumerate(reqs):
            if st == DONE and not all((k, r) in emitted for k in inputs[r]):
                res['s3_violated'] = True
        succ = successors(s, pol, inputs, maxc, maxr, retries)
        if not any(not f for _, _, f in succ):
            if any(st in (RUN, ABORTING) for st, _, _ in reqs):
                if not res['deadlock']:
                    res['deadlock'] = True
                    res['deadlock_trace'] = trace(parent, s)
            else:
                done = sum(1 for st, _, _ in reqs if st == DONE)
                res['terminal_states'] += 1
                res['min_done'] = done if res['min_done'] is None else min(res['min_done'], done)
                res['max_done'] = done if res['max_done'] is None else max(res['max_done'], done)
                if done == 0 and res['zero_done_trace'] is None:
                    res['zero_done_trace'] = trace(parent, s)
        for lab, ns, _ in succ:
            res['transitions'] += 1
            if ns not in parent:
                parent[ns] = (s, lab)
                q.append(ns)
    return res


def z3_checks(R=4, W=16):
    H = [z3.BitVec(f'h{r}', W) for r in range(R)]
    S = [z3.BitVec(f's{r}', W) for r in range(R)]
    X = z3.BitVec('x', W)
    m = z3.BitVec('m', W)

    def inv(Hs, Ss):
        c = []
        for i in range(R):
            c.append(Ss[i] & ~Hs[i] == 0)
            for j in range(i + 1, R):
                c.append(Hs[i] & Hs[j] == 0)
        return z3.And(c)

    def s1(Ss):
        return z3.And([Ss[i] & Ss[j] == 0 for i in range(R) for j in range(i + 1, R)])

    def others(Hs, r):
        acc = z3.BitVecVal(0, W)
        for j in range(R):
            if j != r:
                acc = acc | Hs[j]
        return acc

    single = z3.And(m != 0, m & (m - 1) == 0)

    def check(guard_fn, upd_fn):
        verdicts = set()
        for r in range(R):
            H2, S2 = upd_fn(r)
            s = z3.Solver()
            s.add(inv(H, S), guard_fn(r), z3.Not(inv(H2, S2)))
            verdicts.add(str(s.check()))
        return 'sat' if 'sat' in verdicts else 'unsat'

    def setH(r, v):
        return [v if j == r else H[j] for j in range(R)]

    def setS(r, v):
        return [v if j == r else S[j] for j in range(R)]

    out = {}
    out['r83_reserve_all_free'] = check(
        lambda r: z3.And(z3.Or(H[r] == 0, H[r] == X), X & others(H, r) == 0),
        lambda r: (setH(r, X), S))
    out['r83_sign_reserved_key'] = check(
        lambda r: z3.And(single, m & ~H[r] == 0),
        lambda r: (H, setS(r, S[r] | m)))
    out['r83_release_before_any_signature'] = check(
        lambda r: S[r] == 0,
        lambda r: (setH(r, z3.BitVecVal(0, W)), S))
    out['r83_crash_or_tainted_restore_identity'] = check(lambda r: z3.BoolVal(True), lambda r: (H, S))
    s = z3.Solver()
    s.add(inv(H, S), z3.Not(s1(S)))
    out['r83_invariant_implies_one_signer_per_key'] = str(s.check())
    out['ablation_release_after_signature'] = check(
        lambda r: z3.BoolVal(True), lambda r: (setH(r, z3.BitVecVal(0, W)), S))
    out['ablation_reserve_without_all_free'] = check(
        lambda r: H[r] == 0, lambda r: (setH(r, X), S))
    out['ablation_sign_unreserved_key'] = check(
        lambda r: single, lambda r: (H, setS(r, S[r] | m)))
    return out


def journal_bytes():
    # RESERVE: magic 1 + gen 8 + request id 32 + digest 32 + count 1 + n*u32 + sha256 32
    # per-input record: magic 1 + gen 8 + request id 32 + digest 32 + u32 4 + sha256 32
    rows = {}
    for n in (1, 2, 8, 32):
        rows[str(n)] = dict(r83_bytes=106 + 4 * n, r83_fsyncs=1, per_input_bytes=109 * n, per_input_fsyncs=n)
    return rows


def main():
    results = {}
    for pname, pol in POLICIES.items():
        results[pname] = {}
        for sname, inputs in SCENARIOS.items():
            r = explore(pol, inputs)
            for t in ('s1_trace', 'deadlock_trace', 'zero_done_trace'):
                if r[t] is not None:
                    r[t] = r[t][:24]
            results[pname][sname] = r
    z = z3_checks()
    failures = []
    for sname in SCENARIOS:
        r = results['P4_r83_atomic'][sname]
        if r['s1_violated'] or r['deadlock'] or r['s3_violated']:
            failures.append(f'P4 {sname} safety/deadlock')
        if r['min_done'] != OPTIMUM[sname] or r['max_done'] != OPTIMUM[sname]:
            failures.append(f'P4 {sname} done {r["min_done"]}..{r["max_done"]} != {OPTIMUM[sname]}')
    sw = 'swap_shared_pair'
    if not results['P1_seq_sign_release'][sw]['s1_violated']:
        failures.append('P1 control did not double-sign')
    if not results['P2_seq_sign_hold'][sw]['deadlock'] or results['P2_seq_sign_hold'][sw]['s1_violated']:
        failures.append('P2 control did not deadlock cleanly')
    p3 = results['P3_seq_trylock_then_sign'][sw]
    if p3['s1_violated'] or p3['deadlock'] or p3['min_done'] != 0:
        failures.append('P3 control did not show mutual abort')
    if not results['P4_r83_no_taint_control'][sw]['s1_violated']:
        failures.append('no-taint control did not double-sign')
    for k, v in z.items():
        want = 'sat' if k.startswith('ablation') else 'unsat'
        if v != want:
            failures.append(f'z3 {k}={v} want {want}')
    summary = {}
    for pname in POLICIES:
        summary[pname] = {s: dict(states=results[pname][s]['states'],
                                  double_sign=results[pname][s]['s1_violated'],
                                  deadlock=results[pname][s]['deadlock'],
                                  done=[results[pname][s]['min_done'], results[pname][s]['max_done']])
                          for s in SCENARIOS}
    report = dict(spec='SIT-BIP-0413 R8.3 atomic set reservation', summary=summary,
                  counterexamples={p: {s: dict(s1=results[p][s]['s1_trace'], deadlock=results[p][s]['deadlock_trace'],
                                               zero_done=results[p][s]['zero_done_trace'])
                                       for s in SCENARIOS} for p in POLICIES},
                  z3=z, journal_bytes_computed=journal_bytes(),
                  scope='Explicit-state model, 3 keys, 2-3 requests, 1 retry, <=1 crash, <=1 stale restore to a pre-signing backup; RESERVE fsync modelled atomic (torn record = not granted); wallet-side rule; consensus bytes unchanged.',
                  failures=failures, status='PASS' if not failures else 'FAIL')
    print(json.dumps(report, indent=1, sort_keys=True))
    tot = sum(results[p][s]['states'] for p in POLICIES for s in SCENARIOS)
    if failures:
        print('FAIL: ' + '; '.join(failures))
        sys.exit(1)
    print(f'PASS: R8.3 atomic set reservation: 0 double-signs, 0 deadlocks, released parents = optimum in 4/4 scenarios; '
          f'controls: P1 double-signs, P2 deadlocks, P3 mutual-abort (0 parents), no-taint restore double-signs; '
          f'Z3 invariant inductive (4 req x 16 keys) and 3/3 ablations sat; {tot} states explored')


if __name__ == '__main__':
    main()

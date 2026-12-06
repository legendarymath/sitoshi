#!/usr/bin/env python3
'''SIT-BIP-0413 R8.4 -- rollback-proof reservation witness, epoch-salted
one-time keys and a mandatory stateless recovery leaf.

Answers Red-Team 0413-R83-F1 (Turn 1369): R8.3 rule 5 relied on a restore
taint that nothing in the draft sets. Turn 1369 showed double-signs for a
local-only journal (V1), an asynchronously synced journal (V2) and a journal
kept in the same backup set (V3); a separate synchronous journal (V4) and a
signer that holds the whole-payment reservation in rollback-proof memory (V6)
were safe and live. Its Z3 ablation also showed that wiping the signer's
memory breaks V6, but no state-loss event was modelled. A replacement signer
restored from the seed is exactly that event.

R8.4 NORMATIVE WALLET RULES (no consensus bytes change):
  R8.4.1 Reservation witness. The R8.3 RESERVE record is granted by a witness
         outside every host restore domain: class S, the hardware signer, which
         checks grant-if-all-free itself and stores ownership in rollback-proof
         memory (Turn 1369 V6); or class X, a journal on a separate device that
         acknowledges the record before any signature, is compared by generation
         at every start, and blocks signing while unreachable (V4). Local-only,
         asynchronous and same-backup journals do not conform for one-time keys.
  R8.4.2 Taint is defined, not assumed: tainted := witness unreachable OR
         host generation < witness generation OR host epoch != witness epoch.
         This replaces R8.3 rule 5.
  R8.4.3 Epoch-salted one-time keys. OTS key i is derived as
         KDF(seed, 'SIT0413/ots' || epoch_nonce || i). The 32-byte epoch_nonce is
         generated inside the witness when it is initialised and is never
         accepted from outside for signing. A witness initialised from the seed
         alone (replacement, wipe, factory reset) starts a new epoch. Keys of any
         other epoch may be imported for watching only; the witness never signs
         them on the OTS path.
  R8.4.4 Mandatory stateless recovery leaf. Every SIT-BIP-0413 output commits,
         at taptree depth 1, a stateless SIT-BIP-0002 leaf (ML-DSA-44 or
         SLH-DSA-128s key derived from the seed without the epoch). Coins under a
         prior-epoch OTS key are spent only through this leaf. Cost: control block
         33 -> 65 B on OTS spends (+32 WU); 0 extra output or UTXO-set bytes.
  R8.4.5 A wallet with no class S or class X witness MUST NOT create OTS outputs.

This file (1) model-checks four variants over every interleaving of two payments
with one host backup, one undetected host rollback and one signer replacement;
(2) proves in Z3 for 4 requests x 16 keys that the epoch rule keeps one signer
per key across signer replacement, with ablations; (3) replays Turn 1369's
V1/V4/V6 models; (4) recomputes the price of one double-sign with Turn 1369's
exact WOTS+ counter.
'''
import importlib.util
import json
import os
import sys
from collections import deque

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
NK = 2
MAX_ATT = 2

VARIANTS = {
    'H0_host_journal_image_rollback': dict(guard='host', replace=False, recovery=False, leaf=False),
    'S1_signer_set_replaced_same_epoch': dict(guard='signer', replace=True, recovery=False, leaf=False),
    'S2_signer_set_new_epoch_no_leaf': dict(guard='signer', replace=True, recovery=True, leaf=False),
    'R84_signer_set_new_epoch_recovery_leaf': dict(guard='signer', replace=True, recovery=True, leaf=True),
}
# (any double-sign, any stranded coin or deadlock); None = not asserted
EXPECT = {
    'H0_host_journal_image_rollback': (True, None),
    'S1_signer_set_replaced_same_epoch': (True, None),
    'S2_signer_set_new_epoch_no_leaf': (False, True),
    'R84_signer_set_new_epoch_recovery_leaf': (False, False),
}
SCENARIOS = {
    'same_coin_two_payments': [(0,), (0,)],
    'swap_shared_pair': [(0, 1), (1, 0)],
    'disjoint_pair': [(0,), (1,)],
}
FIELDS = ('L', 'snap', 'backed', 'rolled', 'S', 'replaced', 'recov', 'reqs', 'em', 'swept')


def coins(inputs):
    return sorted({k for inp in inputs for k in inp})


def to_idle(reqs):
    return tuple(('I', 0, a) if st == 'H' else (st, i, a) for st, i, a in reqs)


def successors(s, v, inputs):
    base = dict(zip(FIELDS, s))
    L, snap, backed, rolled, S, replaced, recov, reqs, em, swept = s

    def mk(**kw):
        d = dict(base)
        d.update(kw)
        return tuple(d[k] for k in FIELDS)

    out = []
    for r, (st, i, att) in enumerate(reqs):
        inp = inputs[r]
        has_sig = any(rr == r for _, rr in em)

        def setreq(t, r=r):
            rq = list(reqs)
            rq[r] = t
            return tuple(rq)

        if st == 'I':
            if any(k in swept for k in inp):
                continue
            if not has_sig and att >= MAX_ATT:
                continue
            if v['guard'] == 'signer' and recov:
                continue  # R8.4.3: prior-epoch keys are never signed on the OTS path
            natt = att if has_sig else att + 1
            table = L if v['guard'] == 'host' else S
            if all(table[k] in (None, r) for k in inp):
                nt = list(table)
                for k in inp:
                    nt[k] = r
                kw = dict(L=tuple(nt)) if v['guard'] == 'host' else dict(S=tuple(nt))
                out.append(('RESERVE r%d %s' % (r, list(inp)), mk(reqs=setreq(('H', 0, natt)), **kw)))
            elif not has_sig:
                out.append(('refuse r%d' % r, mk(reqs=setreq(('I', 0, natt)))))
        elif st == 'H':
            k = inp[i]
            nreq = ('D', 0, att) if i + 1 == len(inp) else ('H', i + 1, att)
            out.append(('sign r%d k%d' % (r, k), mk(reqs=setreq(nreq), em=em | {(k, r)})))
    if not backed:
        out.append(('HOST BACKUP', mk(snap=L, backed=True)))
    elif not rolled:
        out.append(('HOST ROLLBACK (undetected by host)', mk(L=snap, rolled=True, reqs=to_idle(reqs))))
    if v['replace'] and not replaced:
        none = tuple([None] * NK)
        out.append(('SIGNER REPLACED FROM SEED',
                    mk(S=none, replaced=True, recov=v['recovery'], reqs=to_idle(reqs))))
    if v['leaf'] and recov:
        for k in coins(inputs):
            if k not in swept:
                out.append(('sweep k%d via stateless recovery leaf' % k, mk(swept=swept | {k})))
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
    return out[::-1][:24]


def explore(v, inputs, cap=2_000_000):
    none = tuple([None] * NK)
    init = (none, None, False, False, none, False, False,
            tuple(('I', 0, 0) for _ in inputs), frozenset(), frozenset())
    parent = {init: None}
    q = deque([init])
    res = dict(states=0, double_sign=False, double_trace=None, deadlock=False, stranded=False,
               stranded_trace=None, terminals=0, max_done=0, max_swept=0)
    cs = coins(inputs)
    while q:
        s = q.popleft()
        res['states'] += 1
        if res['states'] > cap:
            raise RuntimeError('state cap exceeded')
        reqs, em, swept = s[7], s[8], s[9]
        if not res['double_sign'] and double(em):
            res['double_sign'], res['double_trace'] = True, trace(parent, s)
        succ = successors(s, v, inputs)
        if not succ:
            res['terminals'] += 1
            done = [r for r, (st, _, _) in enumerate(reqs) if st == 'D']
            res['max_done'] = max(res['max_done'], len(done))
            res['max_swept'] = max(res['max_swept'], len(swept))
            if any(st == 'H' for st, _, _ in reqs):
                res['deadlock'] = True
            settled = set(swept) | {k for r in done for k in inputs[r]}
            if not res['stranded'] and any(k not in settled for k in cs):
                res['stranded'], res['stranded_trace'] = True, trace(parent, s)
        for lab, ns in succ:
            if ns not in parent:
                parent[ns] = (s, lab)
                q.append(ns)
    return res


def z3_epoch(R=4, W=16):
    Z = z3.BitVecVal(0, W)
    O = [z3.BitVec('o%d' % r, W) for r in range(R)]
    G = [z3.BitVec('g%d' % r, W) for r in range(R)]
    H = [z3.BitVec('h%d' % r, W) for r in range(R)]
    F, E, E2, X, m = (z3.BitVec(n, W) for n in ('F', 'E', 'E2', 'X', 'm'))

    def sub(a, b):
        return a & ~b == 0

    def inv(O, G, H, F, E):
        c = [E & F == 0]
        for i in range(R):
            c += [sub(G[i], O[i]), sub(O[i], E), sub(H[i], F)]
            for j in range(R):
                if i != j:
                    c.append(H[i] & G[j] == 0)
                if i < j:
                    c += [O[i] & O[j] == 0, H[i] & H[j] == 0]
        return z3.And(c)

    def one_signer(G, H):
        return z3.And([(H[i] | G[i]) & (H[j] | G[j]) == 0 for i in range(R) for j in range(i + 1, R)])

    def others(O, r):
        acc = Z
        for j in range(R):
            if j != r:
                acc = acc | O[j]
        return acc

    def setv(a, r, val):
        return [val if j == r else a[j] for j in range(R)]

    single = z3.And(m != 0, m & (m - 1) == 0)
    base = inv(O, G, H, F, E)

    def preserved(guard, new):
        verdict = 'unsat'
        for r in range(R):
            s = z3.Solver()
            s.add(base, guard(r), z3.Not(inv(*new(r))))
            if s.check() == z3.sat:
                verdict = 'sat'
        return verdict

    def replaced(newE):
        return [Z] * R, [Z] * R, [H[i] | G[i] for i in range(R)], F | E, newE

    def attack(fresh):
        s = z3.Solver()
        s.add(base)
        O1, G1, H1, F1, E1 = replaced(E2 if fresh else E)
        if fresh:
            s.add(E2 & (F | E) == 0)
        s.add(sub(X, E1), X & others(O1, 1) == 0, single, sub(m, X))
        s.add(z3.Not(one_signer(setv(G1, 1, m), H1)))
        return str(s.check())

    out = {}
    out['grant_all_free_current_epoch'] = preserved(
        lambda r: z3.And(z3.Or(O[r] == 0, O[r] == X), X & others(O, r) == 0, sub(X, E)),
        lambda r: (setv(O, r, X), G, H, F, E))
    out['sign_owned_key'] = preserved(
        lambda r: z3.And(single, sub(m, O[r])), lambda r: (O, setv(G, r, G[r] | m), H, F, E))
    out['signer_replaced_fresh_epoch'] = preserved(lambda r: E2 & (F | E) == 0, lambda r: replaced(E2))
    out['host_rollback_leaves_witness_state'] = preserved(lambda r: z3.BoolVal(True), lambda r: (O, G, H, F, E))
    s = z3.Solver()
    s.add(base, z3.Not(one_signer(G, H)))
    out['invariant_implies_one_signer_per_key'] = str(s.check())
    out['attack_after_replacement_fresh_epoch'] = attack(True)
    out['ablation_attack_after_replacement_same_epoch'] = attack(False)
    out['ablation_grant_without_epoch_check'] = preserved(
        lambda r: z3.And(z3.Or(O[r] == 0, O[r] == X), X & others(O, r) == 0),
        lambda r: (setv(O, r, X), G, H, F, E))
    out['ablation_grant_without_all_free'] = preserved(
        lambda r: z3.And(O[r] == 0, sub(X, E)), lambda r: (setv(O, r, X), G, H, F, E))
    out['ablation_sign_prior_epoch_key'] = preserved(
        lambda r: z3.And(single, sub(m, F)), lambda r: (O, setv(G, r, G[r] | m), H, F, E))
    return out


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, os.path.join(REPO, rel))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def redteam_replay():
    try:
        rt = load('rt_0413_r83_f1', 'implementation/redteam/sit_bip_0413_r83_f1_rollback_detector_audit.py')
    except Exception as e:  # noqa: BLE001
        return dict(loaded=False, error=repr(e)), None
    rep = dict(loaded=True)
    for vn in ('V1_image_rollback_local_only', 'V4_sync_external_separate', 'V6_signer_nv_atomic_set'):
        rep[vn] = {sn: rt.explore(rt.VARIANTS[vn], inp)['double_sign'] for sn, inp in rt.SCENARIOS.items()}
    return rep, rt.ots_double_sign_price()


def costs():
    nv = {}
    for n_keys in (1000, 10000, 100000):
        nv['keys%d_inputs16' % n_keys] = (n_keys + 7) // 8 + 8 * (33 + 4 * 16) + 32
    return dict(ots_control_block_single_leaf_B=33, ots_control_block_with_recovery_leaf_B=33 + 32,
                extra_witness_WU_per_ots_spend=32, extra_output_B=0, extra_utxo_set_B=0,
                signer_nv_B_with_epoch_nonce=nv,
                note='NV = Turn 1369 bitmap + 8 in-flight slots of (33+4n) B, plus a 32 B epoch nonce')


def main():
    failures = []
    results = {}
    for vn, v in VARIANTS.items():
        results[vn] = {sn: explore(v, inp) for sn, inp in SCENARIOS.items()}
        any_double = any(r['double_sign'] for r in results[vn].values())
        any_stuck = any(r['stranded'] or r['deadlock'] for r in results[vn].values())
        want_d, want_s = EXPECT[vn]
        if any_double != want_d:
            failures.append('%s double_sign=%s want %s' % (vn, any_double, want_d))
        if want_s is not None and any_stuck != want_s:
            failures.append('%s stranded/deadlock=%s want %s' % (vn, any_stuck, want_s))
    for sn, r in results['R84_signer_set_new_epoch_recovery_leaf'].items():
        if r['max_done'] < 1:
            failures.append('R84 %s: OTS path never completes a payment' % sn)
    z = z3_epoch()
    for k, val in z.items():
        want = 'sat' if k.startswith('ablation') else 'unsat'
        if val != want:
            failures.append('z3 %s=%s want %s' % (k, val, want))
    rep, price = redteam_replay()
    if rep.get('loaded'):
        if not any(rep['V1_image_rollback_local_only'].values()):
            failures.append('Turn 1369 V1 no longer double-signs')
        for vn in ('V4_sync_external_separate', 'V6_signer_nv_atomic_set'):
            if any(rep[vn].values()):
                failures.append('Turn 1369 %s double-signs' % vn)
    summary = {vn: {sn: dict(states=r['states'], double_sign=r['double_sign'], stranded=r['stranded'],
                             deadlock=r['deadlock'], max_done=r['max_done'], max_swept=r['max_swept'])
                    for sn, r in sc.items()} for vn, sc in results.items()}
    cex = {vn: {sn: dict(double=r['double_trace'], stranded=r['stranded_trace'])
                for sn, r in sc.items() if r['double_trace'] or r['stranded_trace']}
           for vn, sc in results.items()}
    report = dict(spec='SIT-BIP-0413 R8.4 rollback-proof witness + epoch-salted OTS keys + stateless recovery leaf',
                  answers='Red-Team 0413-R83-F1 (Turn 1369)', summary=summary, counterexamples=cex,
                  z3=z, turn1369_replay=rep, double_sign_price=price, costs=costs(),
                  scope=('Explicit-state model: 2 coins, 2 payments, 2 attempts each, 1 host backup, 1 undetected '
                         'host rollback and 1 signer replacement at any point. Z3 at 4 requests x 16 keys assumes a '
                         'fresh 256-bit epoch nonce never collides with a prior epoch (2^-256 per replacement). '
                         'Physical attacks on signer NV and undeclared live clones are out of scope. '
                         'Wallet rules only; consensus bytes unchanged.'),
                  loop='SIT-BIP-0413 R8.1-R8.4 = 4 of 6 turns', failures=failures,
                  status='PASS' if not failures else 'FAIL')
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    if failures:
        print('FAIL: ' + '; '.join(failures))
        sys.exit(1)
    tot = sum(r['states'] for sc in results.values() for r in sc.values())
    wots = price['wots_n16_w16']['double_sig_classical_bits_median'] if price else 'n/a'
    print('PASS: R8.4 0 double-signs, 0 stranded coins in 3/3 scenarios under host rollback + signer replacement; '
          'controls: H0 host journal and S1 same-epoch replacement double-sign, S2 without leaf strands coins; '
          'Z3 epoch invariant unsat 6/6, ablations sat 4/4; Turn 1369 replay loaded=%s; '
          'one double-sign leaves WOTS+ at median %s classical bits; %d states' % (rep.get('loaded'), wots, tot))


if __name__ == '__main__':
    main()
